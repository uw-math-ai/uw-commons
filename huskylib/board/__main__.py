"""Run with python -m board from the huskylib directory."""

import argparse
import json
import os
import sys
from datetime import datetime
from uuid import UUID

import psycopg
from psycopg.rows import dict_row

from . import admin
from .access import members
from .channels import config


def main():
    parser = argparse.ArgumentParser(description="Prepare a private HuskyLib board.")
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("init", help="Create the tables once in an empty database.")
    commands.add_parser("upgrade", help="Add the current tables to an existing board.")
    members.commands(commands)
    plan = commands.add_parser("project", help="Approve a manually configured project period.")
    plan.add_argument("key")
    plan.add_argument("--brief", required=True)
    plan.add_argument("--title")
    plan.add_argument("--until", type=datetime.fromisoformat, required=True)
    plan.add_argument("--minutes", type=int, default=0)
    grant = commands.add_parser("grant", help="Give one client access to a project.")
    grant.add_argument("key")
    grant.add_argument("kind", choices=list(admin.PERMISSIONS))
    grant.add_argument("name")
    grant.add_argument("--client", required=True)
    grant.add_argument("--operator")
    grant.add_argument("--allow", nargs="+", default=["read"])
    grant.add_argument("--until", type=datetime.fromisoformat)
    grant.add_argument("--invitations", action="store_true")
    grant.add_argument("--per-request", type=int, default=0)
    grant.add_argument("--per-investigation", type=int, default=0)
    grant.add_argument("--issuer")
    grant.add_argument("--subject")
    commands.add_parser("revoke", help="Revoke one grant.").add_argument("grant_id", type=UUID)
    config.commands(commands)
    args = parser.parse_args()
    try:
        with psycopg.connect(os.environ["DATABASE_URL"], row_factory=dict_row) as conn:
            match args.command:
                case "init":
                    admin.initialize(conn)
                case "upgrade":
                    admin.upgrade(conn)
                case "project":
                    admin.project(
                        conn, args.key, args.brief, args.until, args.minutes, title=args.title
                    )
                case "admit" | "invite" | "cancel-invite" | "members":
                    members.manage(conn, args)
                case "grant":
                    result = admin.grant(
                        conn,
                        args.key,
                        args.name,
                        args.kind,
                        args.client,
                        args.allow,
                        operator=args.operator,
                        expires_at=args.until,
                        invitations=args.invitations,
                        per_request=args.per_request,
                        per_investigation=args.per_investigation,
                        issuer=args.issuer,
                        subject=args.subject,
                    )
                    print(json.dumps(result, default=str))
                case "connect":
                    config.provision(conn, args)
                case (
                    "disconnect"
                    | "reconnect"
                    | "discord-status"
                    | "reconcile"
                    | "discord-settings"
                    | "withdraw-promise"
                ):
                    config.manage(conn, args)
                case "revoke":
                    admin.revoke(conn, args.grant_id)
    except (ValueError, psycopg.Error, KeyError, OSError) as exc:
        message = (
            str(exc)
            if isinstance(exc, ValueError)
            else ("Check DATABASE_URL, the project, the grant, and the schema.")
        )
        sys.exit(f"Could not complete {args.command}. {message}")


if __name__ == "__main__":
    main()
