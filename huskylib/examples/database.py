"""Give a rehearsal its own schema, and optionally its own PostgreSQL server."""

import os
import shutil
import signal
import subprocess
import tempfile
import time
from contextlib import contextmanager
from importlib.util import find_spec
from pathlib import Path
from uuid import uuid4

import psycopg
from psycopg import sql
from psycopg.conninfo import make_conninfo

from board import admin


def postgres_bin():
    initdb = shutil.which("initdb")
    if initdb:
        return Path(initdb).parent
    if shutil.which("pg_config"):
        folder = Path(subprocess.check_output(["pg_config", "--bindir"], text=True).strip())
        if (folder / "initdb").is_file():
            return folder
    package = find_spec("pgserver")
    if package and package.origin:
        return Path(package.origin).parent / "pginstall" / "bin"
    raise RuntimeError("Install PostgreSQL or set TEST_DATABASE_URL. See huskylib/README.md.")


@contextmanager
def database():
    """Use a test database when specified. Never fall back to the service database."""
    if dsn := os.getenv("TEST_DATABASE_URL"):
        yield dsn
        return
    if os.name != "posix" or os.geteuid() == 0:
        raise RuntimeError("Set TEST_DATABASE_URL or run as an ordinary user on macOS or Linux.")
    binaries = postgres_bin()
    # Keep the socket path short. Only the current user can enter this directory.
    with tempfile.TemporaryDirectory(prefix="husky-", dir="/tmp") as directory:
        data = Path(directory) / "data"
        with postgres(binaries, directory, data, temporary=True) as dsn:
            yield dsn


@contextmanager
def postgres(binaries, directory, data, *, temporary=False):
    """Run a private cluster on a socket in an owner-only temporary directory."""
    if not (data / "PG_VERSION").exists():
        subprocess.run(
            [
                binaries / "initdb",
                "-D",
                data,
                "-U",
                "postgres",
                "--locale=C",
                "-E",
                "UTF8",
                "--auth-local=trust",
                "--auth-host=reject",
                *(["--no-sync"] if temporary else []),
            ],
            check=True,
            stdout=subprocess.DEVNULL,
        )
    dsn = make_conninfo(
        host=directory, port=5432, user="postgres", dbname="postgres", connect_timeout=2
    )
    with (Path(directory) / "server.log").open("w") as log:
        process = subprocess.Popen(
            [
                binaries / "postgres",
                "-D",
                data,
                "-p",
                "5432",
                "-k",
                directory,
                "-c",
                "listen_addresses=",
                "-c",
                "unix_socket_permissions=0700",
            ],
            stdout=log,
            stderr=log,
            start_new_session=True,
        )
        try:
            end = time.monotonic() + 15
            while process.poll() is None and time.monotonic() < end:
                try:
                    with psycopg.connect(dsn):
                        break
                except psycopg.OperationalError:
                    time.sleep(0.05)
            else:
                raise RuntimeError(
                    "PostgreSQL could not start. Check the installation or set TEST_DATABASE_URL."
                )
            yield dsn
        finally:
            if process.poll() is None:
                process.send_signal(signal.SIGINT)
            try:
                process.wait(timeout=10)
            except subprocess.TimeoutExpired:
                process.kill()
                process.wait()


@contextmanager
def schema(database_url):
    name = "rehearsal_" + uuid4().hex
    dsn = make_conninfo(database_url, options=f"-csearch_path={name}")
    with psycopg.connect(database_url, autocommit=True) as conn:
        conn.execute(sql.SQL("CREATE SCHEMA {}").format(sql.Identifier(name)))
        try:
            with psycopg.connect(dsn) as init:
                admin.initialize(init)
            yield dsn
        finally:
            conn.execute(sql.SQL("DROP SCHEMA {} CASCADE").format(sql.Identifier(name)))
