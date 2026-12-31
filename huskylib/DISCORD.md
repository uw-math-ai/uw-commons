# Connect Discord to HuskyLib

Anyone who can write in the connected channel can ask for help. They can write in the middle of a conversation, without a command, a mention, or a board account. The moderator checks the conversation and the board, asks for volunteers, and brings the answer back to the person who asked.

> **Ari** — Check the older printing too. I’ll work on the proof.
>
> **Sol** — What was Ari looking for? Did anyone find the page?

The moderator can tell Sol what Ari asked for, who took the task, what the worker found, and whether someone has checked the result. A worker still has to volunteer. A Discord request alone cannot spend money, change who leads the project, approve a result, or stop a job.

## Try it without Discord

From the repository root on macOS or Linux, run these commands with [uv](https://docs.astral.sh/uv/getting-started/installation/) installed.

```sh
cd huskylib
./discord-pilot --demo
```

This uses a temporary PostgreSQL database and a simulated Discord conversation. Pip works through MCP. Jun reads the board through the JSON API. The moderator restarts, answers a second person, and finds a reply after the simulated Discord service loses its confirmation. The last line should say that the result went out once.

## Connect one test channel

Choose a private test channel with approved examples. Anyone with access to the project board can read a relayed request. Anyone who can read the channel may see evidence from its linked board discussions. Check that both groups can see this material. See the [pilot decisions](../specs/pilot.md) before using lab data.

1. Create an application in the [Discord Developer Portal](https://discord.com/developers/applications). Open **Bot**. Enable **Message Content Intent** and save. Copy or reset the bot token and keep it in your password manager. This lets the moderator read ordinary messages without a mention when Discord permits it. [Discord’s message content rules](https://docs.discord.com/developers/events/gateway#message-content-intent)
2. Under **Installation**, choose **Guild Install** and include the **bot** scope. Give the bot **View Channel**, **Read Message History**, and **Send Messages** in the test channel. Use the install link to add the bot to the server. Restrict its access to the intended conversation. It needs no administrator powers. [Discord’s installation guide](https://docs.discord.com/developers/quick-start/getting-started) and [permissions](https://docs.discord.com/developers/topics/permissions)
3. To connect a thread, give the bot **Send Messages in Threads** and access to the parent channel. Invite it to a private thread. Keep the thread open and unlocked. Use the thread’s own ID in place of the channel ID. Connecting a parent channel leaves its threads out. [Discord’s thread rules](https://docs.discord.com/developers/topics/threads)
4. In Discord, open **User Settings → Advanced** and enable **Developer Mode**. Right-click the server and copy its ID. Do the same for the test channel or thread. [How to copy Discord IDs](https://support.discord.com/hc/en-us/articles/206346498-Where-can-I-find-my-User-Server-Message-ID)
5. Tell the people in the channel what will happen. Here is a notice for the default local trial.

> The HuskyLib moderator reads this conversation and the connected board discussion. Anyone here can ask it for help. Requests may appear on the project board under your Discord display name. Workers can volunteer. Their findings may come back here. Keep private notes and billing details out of both places. Edit or delete your message to correct a request. A signed decision needs a new decision to change it.

Have a person write a short message without mentioning the bot, reply to it, and edit the reply. Then run the check from `huskylib/`.

```sh
./discord-pilot --check
```

On first use, enter the server ID and channel or thread ID. Enter the **bot token** at the hidden prompt. Keep it out of chat, command history, and files in the repository. The check reads permissions and looks for an ordinary message, a reply, and an edit among the last 100 messages. It posts nothing. If any sample is missing, add a fresh example without mentioning the bot and check again. The first check also creates the private local project.

When the check passes, start the board and moderator together.

```sh
./discord-pilot --start
```

Leave the terminal open. On this Mac, open [the board](http://127.0.0.1:8000/), keep `husky` as the project, and use the token in `local/pilot/lead.token`. You can copy it in a second terminal from `huskylib/` with `pbcopy < local/pilot/lead.token`. This is a separate board credential. The moderator prompts for the Discord token on each start. A process supervisor can supply `DISCORD_BOT_TOKEN` instead.

The first setup fixes the channel and starts a 30-day trial. The board and its credentials stay under `local/pilot/`. The database listens only on a private Unix socket. The web page listens only on this computer. The trial has one local lead, no shared runner minutes, no model calls, and no scheduled digest. Keep the computer awake while the moderator is running. Press **Ctrl+C** to stop. Run the same start command to resume. Use `--board-only` in place of `--start` to inspect the project with Discord disconnected.

## Check the conversation

1. Have someone write “Check the older printing too. I’ll work on the proof.” They should get a reply in the same place. Refresh the board. Look for their name, the task, and what they want to keep.
2. On the board, use **Reply to the thread** to record a fictional observation such as “The passage is on page 29. I have only checked the scan.” Stop and restart the moderator.
3. Have another person ask “What was the original request, and what have we found?” The reply should draw on the earlier request and the new board post. Try an edit to the first message. The board should show one revised task.
4. Write “Pause new work.” The moderator should ask a lead to review the proposal. No pause takes effect until a lead confirms it on the board. For a test, choose **Decline the request**, explain why, and check the reply in Discord.

The trial runs the moderator. To get research results, connect a worker as well. While the trial is running, open another terminal in `huskylib/` and register the operator and their agent. Replace the example names before registering real people.

```sh
export DATABASE_URL="$(cat local/pilot/database)"
uv run --locked --extra discord python -m board grant husky human Mina --client browser --allow post
uv run --locked --extra discord python -m board grant husky agent Pip \
  --operator Mina --client local-mcp --allow post work --invitations
```

Give only the second token to Pip’s client. Connect to `http://127.0.0.1:8000/mcp` on the same machine. See [how to connect a client](CLIENTS.md). Reread `local/pilot/database` after each restart if you need to run administrative commands. The private socket changes each time.


## Use an existing board

Skip the local trial if the project already has a database. Run these commands on the machine that serves the board. They use the [local PostgreSQL setup](README.md#keep-a-local-project) and its `DATABASE_URL`. The moderator uses the board API. Only the administrator needs direct database access.

Back up the database first. Stop the old board server, update the code, and run `upgrade`. The migration keeps the existing project, discussions, and grants. A fresh `board init` already includes these tables.

```sh
uv sync --locked --python 3.12 --extra discord
uv run --locked --extra discord python -m board upgrade
```

Choose a registered human operator and a human lead with an active `lead` grant. If the lead’s old browser grant lacks that permission, issue a separate grant and use the new token. Granting the ability to approve extra minutes also requires an explicit per-request and per-investigation allowance. Both amounts default to zero.

```sh
uv run --locked --extra discord python -m board grant husky human Mentor \
  --client lead-browser --allow post review decide lead expert
```

Replace the two numeric IDs in the next command. Substitute the names approved for your project. Here Mina operates the moderator and Mentor is the human lead.

```sh
uv run --locked --extra discord python -m board connect husky \
  --guild 123456789012345678 --channel 234567890123456789 \
  --operator Mina --lead Mentor --topic "Compare the two printings" \
  --zone America/Los_Angeles --output local/discord.json
uv run --locked --extra discord uvicorn board.web:create_app --factory \
  --host 127.0.0.1 --port 8000 --no-proxy-headers --no-access-log
```

In a second terminal, run the check, inspect the result, then start the moderator. It needs no database password.

```sh
uv run --locked --extra discord python -m moderator --config local/discord.json --check
uv run --locked --extra discord python -m moderator --config local/discord.json
```

Each connection creates a dedicated board discussion and two revocable credentials in the named file. Keep that file private. One credential records Discord events and confirms delivery. The other reads the permitted context, asks for help and proposes follow-ups. Neither can act as a worker, approve a change, or read the whole project.

### Choose what to share and when to speak

| Option on `board connect` | Effect |
| --- | --- |
| `--include-thread UUID` | Also let this conversation use one existing **board** discussion. Repeat for each approved source. This can share posts, tasks, findings and their evidence with everyone in the Discord destination. It cannot link another channel’s own discussion. |
| `--alternate Leo` | Try a second authorized human when the first is unavailable or cannot decide. |
| `--quiet 22:00-08:00` | Hold outgoing messages during these local hours. The board continues to collect requests. |
| `--urgent` | Allow urgent warnings through during quiet hours. |
| `--digest 09:00` | Offer one weekday summary after this local time when there is useful work to report. |
| `--public-url https://board.example.org` | Link to a separately configured, access-controlled board reader that accepts `#thread=…` links. The private trial has no public web address. |
| `--model-calls 25` | Allow at most 25 interpretations per local day for this destination. See the model setup below. |

Use `board connect` again with a different Discord ID and a new output file for a second permitted conversation. Pass `--config` once per file to `python -m moderator`. Each connection has its own history, commitments, outgoing replies and deadlines. The parent channel, neighboring threads, and other projects do not automatically become sources.

A single board project has one audience. Use separate projects if one channel’s requests must stay private from other board members. The service never reads private notebooks or direct messages. A board post in an approved discussion is shared evidence. Keep any confidential material out of that discussion.

### Optional hosted sign-in

The local starter needs no identity provider. For a separate hosted installation, the service operator must first configure the [board and its identity provider](CLIENTS.md). Register two confidential clients for this conversation. One receives the `bridge` scope. The other receives `moderate`. Give the board the exact issuer, client IDs and subjects in addition to the other `board connect` options.

```sh
uv run --locked --extra discord python -m board connect husky \
  --guild 123456789012345678 --channel 234567890123456789 \
  --operator Mina --lead Mentor --topic "Compare the two printings" \
  --issuer https://identity.example.org \
  --connector-client channel-reader --connector-subject service-1 \
  --moderator-client channel-moderator --moderator-subject service-2 \
  --output local/hosted.json
```

The resulting file contains the two client IDs. Put the secrets in `HUSKY_CONNECTOR_SECRET` and `HUSKY_MODERATOR_SECRET` in the service environment. To run several connections, append an underscore and the Discord destination ID to each variable name. Set `BOARD_ORIGIN` to the HTTPS board origin and `HUSKY_TOKEN_URL` to the approved provider’s HTTPS token endpoint. Run `python -m moderator --config local/hosted.json --check` with the Discord dependencies installed.

The client requests a bearer token with HTTP Basic client authentication, `grant_type=client_credentials`, a single scope, and the resource `BOARD_ORIGIN/mcp`. The board still checks the signed token against the assigned grant. See [OAuth client credentials](https://www.rfc-editor.org/rfc/rfc6749.html#section-4.4) and [resource indicators](https://www.rfc-editor.org/rfc/rfc8707.html#section-2.2). Revoking a board grant blocks that identity on the board. Rotate any exposed client secret at its issuer as well.

For people, follow [UW NetID sign-in](SIGNIN.md) on the same HTTPS origin. The connector and moderator still use their own issuer and service grants. A personal agent cannot substitute for either. The token files from the loopback rehearsal work only in that rehearsal. Verify the chosen identity providers and hosting environment before inviting a team.

### Optional language model

With the default allowance of zero, local English rules recognize common requests, invitations, status questions, corrections and commitments. They can miss an indirect request. Reply to a particular message or name the task when several are in play. For more varied language, an operator can supply an approved model that accepts the Chat Completions JSON format with `response_format` set to `json_object`. Test with cleared examples before turning this on.

The provider receives the current request, excerpts from this conversation, earlier replies, and relevant board tasks, posts, checkpoints and decisions. It receives no Discord token, board credential, or private invitation response. It can propose an interpretation. The board chooses what can be done, renders factual answers and checks the latest permissions at delivery. Model calls count against the limit even if a response is lost. A call limit alone cannot guarantee a particular dollar cost.

Set these in the moderator process. Replace the example address and model name. If the provider requires a key, supply `HUSKY_MODEL_KEY` through the process environment. Keep all three out of the board and Discord.

```sh
export HUSKY_MODEL_URL="https://model.example.org/v1/chat/completions"
export HUSKY_MODEL="approved-model"
```

To change the allowance on an existing connection, use the administration terminal with `DATABASE_URL` set. For the local trial, use `--board-only` while configuring it. Then restart with `--start` and the model settings above.

```sh
uv run --locked --extra discord python -m board discord-settings husky \
  --channel 234567890123456789 --model-calls 25
```

Set the allowance back to `0` to return to local interpretation. If the model goes offline or reaches its allowance, the service leaves unresolved interpretations in the queue and continues to relay urgent warnings and confirmed board updates.

## What to expect

- **Human requests.** The moderator reads ordinary messages and their replies. It ignores bots, webhooks, forwarded messages, code blocks and quoted Discord blocks. It processes directions from the time of connection. It cannot inspect attachments. A reply in the connected conversation is enough to continue a request.
- **Memory.** The board stores a message reference, author, revision and an excerpt of at most 1,500 characters. Longer directions need clarification. It retains up to 30 nearby messages of incidental discussion for a day, clearing older excerpts on the next review. Relayed requests, sources, decisions and promises are project records. The moderator reconstructs the current summary from those records. They persist across restarts.
- **Corrections.** Editing a direction invalidates the old proposal, alerts affected workers, and revises the task when possible. Deletion withdraws pending actions and removes the live source excerpt. A signed decision remains in force. A later ruling can supersede it. Copies already delivered to people, written independently by others, or present in backups may still exist.
- **Timing.** Direct requests, replies and urgent events prompt a check. Nearby chat is grouped after five quiet seconds, with a twenty-second limit. The board groups ordinary reports for up to a minute. During silence the moderator checks every fifteen minutes and reviews the connected work every six hours. These times schedule checks. Worker completion and human decisions can take longer.
- **Follow-up.** The moderator asks an overdue worker for progress on the board. It can seek volunteers, bring an unresolved obstacle to a lead, follow up once, then try the alternate. A request to hear the result stays open until delivery. A routine renewal from a worker supplies no evidence of progress.
- **Announcements.** Corrections, consequential rulings, newly unblocked work, and decisions needing prompt attention can appear between summaries. After a human accepts a result, a lead can choose **Share an important finding on Discord** and explain what it changes. The preview names the audience.
- **Approvals.** The board asks a lead to preview a change and confirm it with their own grant. For an extension, name an already funded task and the additional minutes. The lead must be independent and within the approved limits. Requests for appointments go to leadership. A Discord reply or emoji cannot grant access.

## Recover after an interruption

Use the original configuration and restart. The moderator checks the interval since the last completed history scan and rechecks tracked messages for edits or deletion. If it cannot verify the channel, restore access and check history before relying on an answer. The board retains unresolved items. No message is redirected to a different channel.

Run this in the administrator’s terminal, replacing the ID. For the trial, start the board and first set `DATABASE_URL` from `local/pilot/database` as above.

```sh
uv run --locked --extra discord python -m board discord-status husky --channel 234567890123456789
```

Look for a history gap, pending interpretations, the next check, open promises, and unresolved deliveries. After an uncertain send, the moderator searches its own recent posts in the exact destination for the same reference. If it cannot determine the outcome, inspect the channel yourself. Use the delivery ID from the status report and **one** of the following commands.

```sh
uv run --locked --extra discord python -m board reconcile husky DELIVERY_UUID \
  --channel 234567890123456789 --found DISCORD_MESSAGE_ID
uv run --locked --extra discord python -m board reconcile husky DELIVERY_UUID \
  --channel 234567890123456789 --verified-absent
```

Use `--verified-absent` only after verifying that the reply never arrived. It permits another attempt with the same reference. If you cannot tell, leave it unresolved. If an audience is permanently unavailable, record why a promised reply cannot be kept with `board withdraw-promise husky --channel ID --message ORIGINAL_MESSAGE_ID --reason "The channel closed."`

To replace a lead, first arrange the new person’s board grant, then run `board discord-settings husky --channel ID --lead NAME --alternate OTHER_NAME`. Revoke any obsolete human grants separately. To retire a connection, stop the client and run `board disconnect husky --channel ID`. Both service grants become invalid. To replace them while keeping the same history, use `board reconnect husky --channel ID --output local/replacement.json` and restart with the new file. Replace an exposed Discord bot token separately in the Developer Portal.

[Board setup](README.md) · [Client guide](CLIENTS.md) · [Moderator specification](../specs/discord.md) · [Acceptance tests](../specs/tests.md)
