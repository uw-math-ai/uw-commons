"""Try the same project and MCP flow on a temporary board or with a live UW login."""

import argparse
import os
import signal
import sys
import tempfile
from contextlib import contextmanager
from datetime import UTC, datetime, timedelta
from getpass import getpass
from pathlib import Path
from uuid import UUID, uuid4

import psycopg
from psycopg.rows import dict_row

from board import admin
from board.access.members import admit
from board.access.uw import CALLBACK, NetID
from board.core import Credential, perform
from board.web import create_app  # noqa: F401
from examples.database import database, postgres, postgres_bin, schema
from examples.localhost import server

KEY = "stacks"
TITLE = "Formalizing Stacks and Moduli"
SOURCE = (
    "https://github.com/JarodAlper/stacks-and-moduli/blob/"
    "b3699d1342bfd3344b69d5299bf4b905c1e40afb/"
    "StacksAndModuli/mwe/AlgebraicSpacesAndStacks.lean#L425-L456"
)


class Rehearsal:
    """Only the disposable demo passes this object into the loopback service."""

    demo = True
    oid = UUID("ac580bdb-2b1e-48d4-869a-af0f56dc93b0")

    def authorize(self, state, nonce, verifier):
        return f"{CALLBACK}?state={state}&code=rehearsal"

    def redeem(self, code, nonce, verifier):
        return self.oid


def seed(conn, *, demo=True):
    admin.project(
        conn,
        KEY,
        "Compare Jarod Alper’s definitions with the Lean declarations in the project repository.",
        datetime.now(UTC) + timedelta(days=30),
        title=TITLE,
    )
    if not demo:
        return
    conn.execute("INSERT INTO uw_accounts(object_id) VALUES(%s)", (Rehearsal.oid,))
    admit(
        conn,
        KEY,
        "Mina Chen",
        Rehearsal.oid,
        applications=["codex", "claude"],
        agent_permissions=["post", "work"],
    )
    author = admin.grant(conn, KEY, "Ari", "human", "setup", ["post"])
    credential = Credential(digest=admin.digest(author["token"]))

    def write(op, **kwargs):
        return perform(
            conn, credential, op, dict(project_id=KEY, operation_id=uuid4().hex, **kwargs)
        )

    thread = write(
        "open_thread",
        title="Étale and smooth presentations",
        body="I’d like to prove in Lean that every Deligne–Mumford stack is algebraic. "
        "Please compare Definitions 4.1.4 and 4.1.6 with their Lean declarations. "
        "Please leave the proof to me.\n\n" + SOURCE,
    )
    write(
        "propose_task",
        thread_id=thread["thread_id"],
        goal="Identify the condition on the presentation that changes between the two definitions.",
        leave_to_requester="I’ll prove the implication in Lean.",
        acceptance="Cite both Lean declarations and explain the difference in the hypotheses.",
        stop_when="Stop after comparing the definitions.",
    )
    admin.revoke(conn, author["grant_id"])


@contextmanager
def rehearsal(port=0):
    with database() as db, schema(db) as dsn:
        with psycopg.connect(dsn, row_factory=dict_row) as conn:
            seed(conn)
        with server(dsn, port, portal=Rehearsal()) as url:
            yield url, dsn


def serve(url):
    print(f"Open {url}/ in your browser. Press Ctrl+C here to stop.", flush=True)
    while True:
        signal.pause()


def local(port):
    if not port:
        raise ValueError("Use a fixed port for the UW callback.")
    path = Path("local/uw")
    path.mkdir(mode=0o700, parents=True, exist_ok=True)
    if path.is_symlink() or path.stat().st_mode & 0o077:
        raise ValueError("Make local/uw private before continuing.")
    origin = f"http://localhost:{port}"
    print(f"Register {origin}{CALLBACK} as a Web redirect in UW Entra.")
    if "UW_CERTIFICATE_PATH" in os.environ or "UW_PRIVATE_KEY_PATH" in os.environ:
        provider = NetID.from_env(origin)
    else:
        client = os.getenv("UW_CLIENT_ID") or input("Application (client) ID ").strip()
        key = os.getenv("UW_CLIENT_SECRET") or getpass("Client secret value (hidden) ")
        provider = NetID(origin, client, key)
    with tempfile.TemporaryDirectory(prefix="husky-", dir="/tmp") as sock:
        with postgres(postgres_bin(), sock, path.resolve() / "data") as dsn:
            with psycopg.connect(dsn, row_factory=dict_row) as conn:
                if not conn.execute("SELECT to_regclass('projects') AS table_name").fetchone()[
                    "table_name"
                ]:
                    admin.initialize(conn)
                    seed(conn, demo=False)
                else:
                    admin.upgrade(conn)
            with server(dsn, port, portal=provider, host="localhost") as url:
                address = path / "database"
                fd = os.open(address, os.O_WRONLY | os.O_CREAT | os.O_TRUNC | os.O_NOFOLLOW, 0o600)
                with os.fdopen(fd, "w") as file:
                    file.write(dsn)
                print(
                    "After your first UW sign-in, copy your account ID. In another terminal here run ./uw-pilot --admit."
                )
                serve(url)


def admit_local():
    """The local operator still has to select a specific, verified UW account."""
    address = Path("local/uw/database")
    if not address.is_file():
        raise ValueError("Run ./uw-pilot --start first and keep that terminal open.")
    try:
        oid = UUID(input("Paste the UW account ID from My projects ").strip())
    except ValueError:
        raise ValueError("Use Copy ID on the board after signing in with UW.") from None
    name = input("Your name on the project ").strip()
    with psycopg.connect(address.read_text(), row_factory=dict_row) as conn:
        admit(
            conn,
            KEY,
            name,
            oid,
            applications=["codex", "claude"],
            agent_permissions=["post", "work"],
        )
    print(f"{name} can now open {TITLE}. Click Check for access in the browser.")


def main():
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument(
        "--demo",
        action="store_true",
        help="Use a fictional UW member and discard all data on exit.",
    )
    group.add_argument(
        "--start",
        action="store_true",
        help="Sign in through UW and keep the private board in local/uw.",
    )
    group.add_argument(
        "--admit",
        action="store_true",
        help="Give one verified UW account and its agents access to your local project.",
    )
    parser.add_argument("--port", type=int, default=8765)
    args = parser.parse_args()
    if os.name != "posix" or os.geteuid() == 0:
        sys.exit("Run this example as an ordinary user on macOS or Linux.")
    try:
        if args.admit:
            admit_local()
        elif args.demo:
            print(
                "Local rehearsal. The UW identity and discussion are simulated. The MCP connections are real."
            )
            with rehearsal(args.port) as (url, _):
                serve(url)
        else:
            local(args.port)
    except KeyboardInterrupt:
        return
    except (ValueError, RuntimeError) as exc:
        sys.exit(str(exc))
    except psycopg.OperationalError:
        sys.exit("Check that ./uw-pilot --start is running and try again.")
    except (OSError, psycopg.Error):
        sys.exit("Check the port and the permissions on the local PostgreSQL folder.")


if __name__ == "__main__":
    main()
