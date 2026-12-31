"""Start an isolated board on a private schema and a free loopback port."""

import socket
import threading
import time
from contextlib import contextmanager

import psycopg
import uvicorn
from psycopg.rows import dict_row

from board.auth import Auth
from board.web import create_app
from examples.database import database, schema
from examples.team import seed


@contextmanager
def server(dsn, port=0, *, portal=None, host="127.0.0.1"):
    with socket.socket() as listener:
        listener.bind(("127.0.0.1", port))
        url = "http://" + host + ":" + str(listener.getsockname()[1])
        app = create_app(dsn, Auth(url, portal=portal))
        instance = uvicorn.Server(
            uvicorn.Config(app, log_level="warning", access_log=False, proxy_headers=False)
        )
        thread = threading.Thread(target=instance.run, kwargs={"sockets": [listener]}, daemon=True)
        thread.start()
        try:
            start = time.monotonic()
            while not instance.started:
                if not thread.is_alive() or time.monotonic() - start > 10:
                    raise RuntimeError("The local board failed to start.")
                time.sleep(0.02)
            yield url
        finally:
            instance.should_exit = True
            thread.join(10)
            if thread.is_alive():
                raise RuntimeError("The board did not shut down.")


@contextmanager
def rehearsal():
    with database() as test_db, schema(test_db) as dsn:
        with psycopg.connect(dsn, row_factory=dict_row) as project:
            people = seed(project)
        with server(dsn) as url:
            yield url, {name: person["token"] for name, person in people.items()}
