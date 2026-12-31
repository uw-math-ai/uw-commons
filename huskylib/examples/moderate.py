"""Rehearse the Discord conversation on a local PostgreSQL board, without any external calls."""

import asyncio
from datetime import UTC, datetime
from itertools import count

import aiohttp
import psycopg
from psycopg.rows import dict_row

from board.channels.config import connect
from moderator.service import Moderator, Uncertain

from .clients import Direct
from .database import database, schema
from .localhost import server
from .rehearse import first_worker, second_worker, software_comparison
from .team import seed


class Conversation:
    """Stand in for Discord's message IDs, history, edits and delivery confirmations."""

    def __init__(self):
        self.messages = {}
        self.sent = {}
        self.ids = count(10001)
        self.lose_receipt = False

    def say(self, name, text, *, mid=None, user="11", reply_to=None):
        editing = mid in self.messages
        key = mid or str(next(self.ids))
        entry = {
            "event": "edit" if editing else "create",
            "message_id": key,
            "author_id": user,
            "author_name": name,
            "text": text,
            "author_type": "human",
            "changed_at": datetime.now(UTC).isoformat(),
            "reply_to": reply_to,
            "direct": True,
        }
        self.messages[key] = entry
        return entry

    async def check(self):
        pass

    async def history(self, position):
        for mid, entry in self.messages.items():
            if int(mid) > int(position["through"] or 0):
                yield mid, entry

    async def fetch(self, mid):
        if mid not in self.messages:
            raise LookupError()
        return self.messages[mid]

    async def send(self, payload):
        mid = str(next(self.ids))
        self.sent[mid] = payload
        if self.lose_receipt:
            self.lose_receipt = False
            raise Uncertain()
        return mid

    async def find(self, marker):
        return next((mid for mid, item in self.sent.items() if item["marker"] == marker), None)


async def rehearse(url, config, people):
    conversation = Conversation()
    async with aiohttp.ClientSession() as http:
        moderator = Moderator(http, url, config, conversation)
        original = conversation.say(
            "Ari",
            "Count comparisons for four and eight inputs. I’ll decide how to change the code.",
        )
        print(f"Ari — {original['text']}")
        await moderator.synchronize()
        await moderator.review()
        await moderator.drain()
        (first,) = conversation.sent.values()
        print("Moderator —", first["text"].split("\n\nUW Commons")[0])
        [task] = (await moderator.board.read("resume_channel"))["tasks"]
        await first_worker(url, people["Pip"]["token"], task, software_comparison(False))
        print("\nPip saved the first count over MCP. The moderator restarted.\n")
        question = conversation.say(
            "Sol", "What was the original request, and what has Pip found?", user="12"
        )
        print(f"Sol — {question['text']}")
        moderator = Moderator(http, url, config, conversation)
        await moderator.synchronize()
        await moderator.review()
        await moderator.drain()
        _, status = conversation.sent.values()
        print("Moderator —", status["text"].split("\n\nUW Commons")[0])
        assert "Ari asked" in status["text"] and "6 comparisons" in status["text"]
        second_worker(Direct(url, people["Jun"]["token"]), config["thread_id"], None)
        print("\nJun submitted both counts. Discord lost the delivery confirmation.\n")
        conversation.lose_receipt = True
        await moderator.review()
        await moderator.drain()
        _, _, result = conversation.sent.values()
        assert result["reply_to"] == original["message_id"]
        assert "28" in result["text"]
        print("Moderator —", result["text"].split("\n\nUW Commons")[0])
        state = await moderator.board.read("resume_channel")
        assert not state["promises"] and not state["deliveries"]
        print("\nThe moderator found its own reply. It sent the result once.")


def main():
    print("Rehearsal with fictional Discord messages and a temporary local board.\n")
    with database() as test_db, schema(test_db) as dsn:
        with psycopg.connect(dsn, row_factory=dict_row) as conn:
            people = seed(conn, test_permissions=True)
            config = connect(
                conn,
                "husky",
                guild_id="100",
                channel_id="200",
                operator="Mina",
                lead="Mentor",
                topic="Counting comparisons",
            )
        with server(dsn) as url:
            asyncio.run(rehearse(url, config, people))


if __name__ == "__main__":
    main()
