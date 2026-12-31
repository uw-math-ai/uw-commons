"""Run the Discord moderator while the board service is available."""

import argparse
import asyncio
import getpass
import json
import logging
import os
import sys
from pathlib import Path

import aiohttp
import discord

from .client import endpoint
from .gateway import Gateway
from .model import Interpreter


def load_config(path):
    try:
        if os.name == "posix" and path.stat().st_mode & 0o077:
            raise ValueError(f"Protect {path} with chmod 600 before connecting.")
        config = json.loads(path.read_text())
        suffix = "_client" if "connector_client" in config else "_token"
        for key in (
            "project_id",
            "guild_id",
            "channel_id",
            "connector" + suffix,
            "moderator" + suffix,
        ):
            if not isinstance(config[key], str) or not config[key].strip():
                raise KeyError(key)
        for key in ("guild_id", "channel_id"):
            if not config[key].isdigit():
                raise KeyError(key)
        return config
    except (OSError, TypeError, KeyError, json.JSONDecodeError):
        raise ValueError(f"Check the board connection file {path}.") from None


async def run(url, configs, token, check):
    async with aiohttp.ClientSession(cookie_jar=aiohttp.DummyCookieJar()) as http:
        interpreter = Interpreter.configured(http) if not check else None
        client = Gateway(http, url, configs, interpreter, check_only=check)
        async with client:
            try:
                if check:
                    async with asyncio.timeout(100):
                        await client.start(token, reconnect=False)
                    return 0 if client.checked else 1
                await client.start(token)
            except discord.PrivilegedIntentsRequired:
                sys.exit(
                    "Enable Message Content Intent on the Bot page in the Discord Developer Portal."
                )
            except discord.LoginFailure:
                sys.exit("Discord rejected this bot token. Check it on the Bot page.")
            except (discord.DiscordException, aiohttp.ClientError, OSError, TimeoutError):
                sys.exit(
                    "Could not connect to Discord. Check network access and the bot installation."
                )
    return 0


def bot_token():
    token = os.environ.get("DISCORD_BOT_TOKEN")
    if not token and sys.stdin.isatty():
        token = getpass.getpass("Discord bot token (hidden) ")
    if not token or not token.strip():
        sys.exit("Set DISCORD_BOT_TOKEN or run from a private terminal.")
    return token.strip()


def main():
    parser = argparse.ArgumentParser(
        description="Read and respond in approved Discord channels and threads."
    )
    parser.add_argument(
        "--config",
        action="append",
        type=Path,
        help="Connection file from board connect. Repeat for another destination.",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Check permissions and ordinary messages without posting.",
    )
    parser.add_argument("--board", default=os.environ.get("BOARD_ORIGIN", "http://127.0.0.1:8000"))
    args = parser.parse_args()
    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(name)s %(message)s")
    logging.getLogger("discord").setLevel(logging.WARNING)
    try:
        url = endpoint(args.board, origin=True)
        configs = [load_config(path) for path in (args.config or [Path("local/discord.json")])]
        sys.exit(asyncio.run(run(url, configs, bot_token(), args.check)))
    except ValueError as exc:
        sys.exit(str(exc))
    except KeyboardInterrupt:
        return


if __name__ == "__main__":
    main()
