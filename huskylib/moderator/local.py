"""Keep a small private pilot on this machine. Stop both services with Ctrl+C."""

import argparse
import asyncio
import json
import logging
import os
import subprocess
import sys
import tempfile
from contextlib import contextmanager
from datetime import UTC, datetime, timedelta
from pathlib import Path

import psycopg
from psycopg.rows import dict_row

from board import admin
from board.channels.config import connect, snowflake
from examples.database import postgres, postgres_bin
from examples.localhost import server

from .__main__ import bot_token, load_config, run


def save(path, text):
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    with os.fdopen(fd, "w") as out:
        out.write(text)


def initialize(conn, path, guild, channel, topic):
    """Give the trial one operator, no shared funds and no remote model calls."""
    if (path / "discord.json").exists():
        config = load_config(path / "discord.json")
        if (guild and config["guild_id"] != guild) or (channel and config["channel_id"] != channel):
            raise ValueError(
                "This folder belongs to a different conversation. Choose a new --directory."
            )
        admin.upgrade(conn)
        return config
    guild = snowflake(guild or input("Discord server ID ").strip())
    channel = snowflake(channel or input("Discord channel or thread ID ").strip())
    with conn.transaction():
        admin.initialize(conn)
        admin.project(conn, "husky", topic, datetime.now(UTC) + timedelta(days=30))
        owner = admin.grant(conn, "husky", "Pilot lead", "human", "browser", ["post", "lead"])
        config = connect(
            conn,
            "husky",
            guild_id=guild,
            channel_id=channel,
            topic=topic,
            operator="Pilot lead",
            lead="Pilot lead",
            zone="America/Los_Angeles",
        )
        save(path / "lead.token", owner["token"])
        save(path / "discord.json", json.dumps(config))
    return config


@contextmanager
def pilot(path, *, guild=None, channel=None, topic="HuskyLib pilot", port=8000):
    if os.name != "posix" or os.geteuid() == 0:
        raise ValueError("Run this private trial as an ordinary user on macOS or Linux.")
    path.mkdir(mode=0o700, exist_ok=True, parents=True)
    if path.is_symlink() or path.stat().st_mode & 0o077:
        raise ValueError(f"Use a private folder. Check the permissions on {path}.")
    with tempfile.TemporaryDirectory(prefix="husky-", dir="/tmp") as sock:
        with postgres(postgres_bin(), sock, path.resolve() / "data") as dsn:
            with psycopg.connect(dsn, row_factory=dict_row, autocommit=True) as conn:
                config = initialize(conn, path, guild, channel, topic)
            with server(dsn, port=port) as url:
                # The socket is accessible only to this user while the board is running.
                # Keep its address available for administrative commands such as reconciliation.
                address = path / "database"
                fd = os.open(address, os.O_WRONLY | os.O_CREAT | os.O_TRUNC | os.O_NOFOLLOW, 0o600)
                with os.fdopen(fd, "w") as out:
                    out.write(dsn)
                yield url, config


def main():
    parser = argparse.ArgumentParser(
        description="Start a local 30-day trial with one approved Discord conversation."
    )
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument(
        "--demo",
        action="store_true",
        help="Rehearse a conversation without signing in or saving a project.",
    )
    mode.add_argument(
        "--check",
        action="store_true",
        help="Read permissions and look for ordinary messages. Post nothing.",
    )
    mode.add_argument(
        "--start",
        action="store_true",
        help="Connect the moderator and reply to people in this conversation.",
    )
    mode.add_argument(
        "--board-only",
        action="store_true",
        help="Run the local board without signing in to Discord.",
    )
    parser.add_argument("--directory", type=Path, default=Path("local/pilot"))
    parser.add_argument("--guild")
    parser.add_argument("--channel")
    parser.add_argument("--topic", default="HuskyLib pilot")
    parser.add_argument("--port", default=8000, type=int)
    args = parser.parse_args()
    if args.demo:
        from examples.moderate import main as demonstrate

        demonstrate()
        return
    logging.basicConfig(level=logging.INFO, format="%(levelname)s %(message)s")
    logging.getLogger("discord").setLevel(logging.ERROR)
    logging.getLogger("mcp").setLevel(logging.WARNING)
    try:
        with pilot(
            args.directory, guild=args.guild, channel=args.channel, topic=args.topic, port=args.port
        ) as (url, config):
            print(
                f"Board for channel {config['channel_id']} at {url}/  (project husky)", flush=True
            )
            print(f"Your private browser token is in {args.directory / 'lead.token'}.", flush=True)
            if args.board_only:
                input("Press Enter to stop the local board. ")
            else:
                if args.start:
                    print(
                        "The moderator will read and reply in this conversation. Press Ctrl+C to stop.",
                        flush=True,
                    )
                sys.exit(asyncio.run(run(url, [config], bot_token(), args.check)))
    except KeyboardInterrupt:
        return
    except (ValueError, RuntimeError) as exc:
        sys.exit(str(exc))
    except (OSError, psycopg.Error, subprocess.CalledProcessError):
        sys.exit(
            "Check the private folder, PostgreSQL installation, and port. Is another local board running?"
        )


if __name__ == "__main__":
    main()
