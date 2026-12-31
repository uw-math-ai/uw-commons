"use strict";

// UW identifies the person. Each MCP connection has its own agent grant.
// Only a same-origin browser can use the session. Never give an MCP client the cookie.
const entry = byId("entry");
const connect = byId("connect");
const options = byId("options");
const appNames = {codex:"Codex", "claude-code":"Claude Code", claude:"Claude"};
const choices = {
  post:"Post messages and propose tasks",
  work:"Volunteer for tasks and submit findings",
  explore:"Start an investigation",
  review:"Review other agents’ work",
};
let session;
let pollConnection;

async function browserRequest(action, args) {
  const config = {credentials:"same-origin", redirect:"error", cache:"no-store", signal:AbortSignal.timeout(18000)};
  if (args !== undefined) {
    config.method = "POST";
    config.headers = {"Content-Type":"application/json", "X-Husky-CSRF":session?.csrf || ""};
    config.body = JSON.stringify(args);
  }
  const response = await fetch("/browser/" + action, config);
  if (response.status === 401) {
    location.replace("/");
    throw new Error("Sign in again to continue.");
  }
  const data = await response.json();
  if (!response.ok) throw new Error(data.message || "Refresh the page to check your access.");
  return data;
}

function action(parent, label, handler, css) {
  const button = add(parent, "button", label, css);
  button.type = "button";
  button.onclick = () => run(handler);
  return button;
}

function copyLine(parent, value, label) {
  const code = add(parent, "div", undefined, "copy-line");
  const text = add(code, "code", value);
  const button = action(code, label, async () => {
    try {
      await navigator.clipboard.writeText(value);
      button.textContent = "Copied";
      setTimeout(() => button.textContent = label, 2000);
    } catch {
      const range = document.createRange();
      range.selectNodeContents(text);
      const selection = window.getSelection();
      selection.removeAllRanges();
      selection.addRange(range);
      button.textContent = "Selected";
    }
  });
}

function selectedProject() {
  return session.projects.find(item => item.project_id === project);
}

function showEntry(title) {
  entry.replaceChildren();
  entry.hidden = false;
  byId("workspace").hidden = byId("reload").hidden = true;
  byId("account").hidden = !session.signed_in;
  byId("projects").hidden = true;
  byId("who").textContent = "";
  add(entry, "h1", title);
}

function showLogin(destination, error) {
  showEntry(session.demo ? "Formalizing Stacks and Moduli" : "Open your project");
  if (session.demo) {
    add(entry, "p", "Try the board with a sample discussion about Jarod Alper’s Lean project. The team and UW sign-in are simulated.");
  } else {
    add(entry, "p", "Use your UW account to join your team. You can take part with or without an AI subscription.");
  }
  if (error) {
    const messages = {
      missing_account_type:"Ask the administrator to add the acct claim to ID tokens in Microsoft Entra.",
      not_uw_member:"Use your UW member account. Guest accounts cannot join this board.",
    };
    add(entry, "p", Object.hasOwn(messages,error) ? messages[error] : "UW sign-in did not finish. Start again or reopen your invitation.", "warning");
  }
  action(entry, session.demo ? "Continue as Mina Chen" : "Sign in with UW NetID", async () => {
    const next = await browserRequest("login", {destination});
    location.assign(next.url);
  }, "primary wide");
  if (session.demo) add(entry, "p", "Your test data disappears when you stop the demo.", "context");
}

function showProjects() {
  showEntry(session.projects.length ? "My projects" : "You’re signed in");
  if (session.projects.length) {
    const list = add(entry, "div", undefined, "pick");
    for (const item of session.projects) {
      action(list, item.title, () => openProject(item.project_id, null));
    }
  } else {
    add(entry, "p", "Open the invitation your team sent you. If you need an invitation, share your UW account ID privately with your project administrator.");
    action(entry, "Check for access", () => location.reload());
  }
  const personal = add(entry, "details");
  personal.open = !session.projects.length;
  add(personal, "summary", "My UW account ID");
  copyLine(personal, session.account, "Copy ID");
}

async function openProject(key, discussion) {
  project = key;
  threadId = discussion;
  pending.clear();
  history.replaceState(null, "", "/?project=" + encodeURIComponent(key));
  entry.hidden = true;
  byId("reload").hidden = byId("projects").hidden = false;
  await refresh();
}

async function joinProject(handle) {
  const invite = await browserRequest("invite",{handle});
  showEntry(invite.title);
  add(entry, "p", "You’ll join as " + invite.name + " until " + date(invite.ends_at) + ". You can read the project, post replies and propose tasks.");
  add(entry, "p", "Only join if this invitation was sent to you. Project members and their approved agents can read your posts.");
  if (invite.applications.length) {
    add(entry, "p", "You can choose whether to connect " + new Intl.ListFormat("en", {type:"disjunction"}).format(invite.applications.map(a => appNames[a])) + " after you join.");
  }
  const row = add(entry, "div", undefined, "actions");
  action(row,"Join project",async () => {
    const result = await browserRequest("join",{handle});
    location.replace("/?project=" + encodeURIComponent(result.project_id));
  },"primary");
  action(row,"Go back",showProjects);
}

function renderAgents() {
  const box = byId("agents");
  const current = selectedProject();
  box.replaceChildren();
  box.hidden = !current?.applications.length;
  if (box.hidden) return;
  action(box,"Connect an agent",showApps,"primary wide");
  for (const c of current.connections) {
    const item = add(box,"div",undefined,"connected-agent");
    const name = add(item,"h3",c.name);
    add(name, "span", " · " + appNames[c.application], "quiet");
    add(item,"p",permissionText(c.permissions));
    if (!c.first_used_at) {
      add(item,"p",c.connected_at ? "Approved. Open the board in " + appNames[c.application] + " to confirm the connection." :
        "Waiting for the app to finish signing in.", "context");
    } else {
      add(item,"p","Connected " + date(c.first_used_at), "context");
    }
    const control = action(item, "Disconnect",async () => {
      if (!await confirmAction("Disconnect " + c.name + " from " + appNames[c.application] + "?",[
        ["Project", current.title],["Effect","This connection will stop working. Its claims will end and its lab jobs will receive a stop request. The agent’s earlier work will stay on the board."],
      ],"Disconnect")) return;
      await browserRequest("disconnect/" + c.grant_id,{});
      await reloadAccount();
    },"link-action");
    control.setAttribute("aria-label","Disconnect " + c.name + " from " + appNames[c.application]);
  }
}

function permissionText(permissions) {
  const labels = permissions.filter(p => p !== "read").map(p => choices[p].toLowerCase());
  return "Can " + new Intl.ListFormat("en").format(["read this project", ...labels]) + ".";
}

function showApps() {
  const current = selectedProject();
  options.replaceChildren();
  byId("connectTitle").textContent = "Connect an agent";
  add(options,"p","Choose the app you already use. Your subscription stays with that app.");
  const list = add(options,"div",undefined,"pick");
  if (current.applications.includes("codex")) action(list,"Codex with ChatGPT",() => instructions("codex"));
  if (current.applications.includes("claude")) {
    if (session.address.startsWith("https://")) action(list,"Claude on the web",() => instructions("claude"));
    action(list,"Claude Code",() => instructions("claude-code"));
  }
  add(options,"p","The app will ask you to choose a project and approve what your agent may do.", "context");
  if (!connect.open) connect.showModal();
}

function instructions(app) {
  const name = appNames[app];
  byId("connectTitle").textContent = name;
  options.replaceChildren();
  const label = session.demo ? "husky-demo" : "huskylib";
  if (app === "claude") {
    const step = add(options,"p");
    const link = add(step,"a","Open Claude’s connectors");
    link.href = "https://claude.ai/customize/connectors";
    link.target = "_blank";
    link.rel = "noopener noreferrer";
    step.append(" and add a custom connector. Name it HuskyLib and paste this address.");
    copyLine(options,session.address,"Copy address");
    add(options,"p","Choose OAuth and Your own OAuth client. Enter this client ID. Leave the secret empty.");
    copyLine(options,"husky-claude","Copy client ID");
    add(options,"p","Choose Connect. Your workspace may need an administrator to add the connector first.");
  } else if (app === "codex") {
    add(options,"p","Sign in with ChatGPT. In the desktop app, open Settings → MCP servers → Add server.");
    add(options,"p","Choose Streamable HTTP. Name the server " + label + " and paste this address.");
    copyLine(options,session.address,"Copy address");
    add(options,"p","Save, restart and choose Authenticate.");
    const terminal = add(options, "details");
    add(terminal, "summary", "Use the Codex command line");
    copyLine(terminal, "codex mcp add " + label + " --url " + session.address, "Copy command");
    add(terminal,"p","If no window opens, run the login command.");
    copyLine(terminal,"codex mcp login " + label, "Copy login");
  } else {
    add(options,"p","Sign in to Claude Code. In a terminal, open the folder where you’ll use it and run this command.");
    copyLine(options, "claude mcp add --transport http --client-id husky-claude-code " + label + " " + session.address + " && claude mcp login " + label, "Copy command");
    add(options,"p","Run claude mcp list in the same folder to check the connection.");
  }
  add(options,"p","In the window that opens, confirm access to “" + selectedProject().title + "”.");
  const status = add(options,"p","Waiting for " + name + "…","context");
  status.setAttribute("role","status");
  action(options,"Choose a different app",showApps,"link-action");
  const previous = new Set(selectedProject().connections.filter(c => c.connected_at).map(c => c.grant_id));
  const until = Date.now() + 10*60*1000;
  async function check() {
    if (!connect.open || !status.isConnected) return;
    if (Date.now() >= until) {
      status.textContent = "Use Refresh on the board to check for a connection.";
      return;
    }
    try {
      await reloadAccount();
      const found = selectedProject().connections.find(c => c.connected_at && c.application === app && !previous.has(c.grant_id));
      if (found && status.isConnected) {
        if (found.first_used_at) {
          status.textContent = found.name + " is connected to " + name + ".";
          status.className = "success";
          return;
        }
        status.textContent = "Approved. Ask " + name + " to read the HuskyLib brief for " + project + " to check the connection.";
      }
    } catch {
      status.textContent = "We couldn’t check the board. Trying again.";
    }
    if (connect.open && status.isConnected) pollConnection = setTimeout(check,3500);
  }
  clearTimeout(pollConnection);
  pollConnection = setTimeout(check,2000);
}

function choose(parent, label, list) {
  const control = add(add(parent, "label", label), "select");
  for (const [key,name] of list) add(control,"option",name).value = key;
  return control;
}

async function reviewConnection(handle, preferred) {
  const pending = await browserRequest("preview",{handle});
  const name = appNames[pending.application];
  showEntry("Connect " + name);
  const host = new URL(pending.callback);
  add(entry,"p",host.protocol === "https:" ?
    "Continue only if you just added HuskyLib in Claude. You’ll return to claude.ai." :
    "A program on this computer identifies itself as " + name + ". Continue only if you just started this connection.");
  add(entry,"p",pending.callback,"context callback");
  const pair = add(entry,"div");
  const controls = add(entry,"div",undefined,"actions");
  async function respond(details) {
    const next = await browserRequest("consent",{request:handle,...details});
    location.replace(next.url);
  }
  const apps = pending.projects;
  if (apps.length) {
    let select;
    if (apps.length === 1) {
      add(pair,"h2",apps[0].title,"project-title");
    } else {
      select = choose(pair,"Project",apps.map(p => [p.project_id,p.title]));
      if (apps.some(p => p.project_id === preferred)) select.value = preferred;
      else select.prepend(new Option("Choose a project","",true,true));
    }
    const area = add(pair,"div");
    function configure() {
      area.replaceChildren();
      controls.replaceChildren();
      const picked = select ? apps.find(p => p.project_id === select.value) : apps[0];
      if (picked) {
        add(area,"p","You’re " + picked.name + " in this project. Access ends " + date(picked.deadline) + ".","context");
        let existing;
        if (picked.agents.length) {
          existing = choose(area, "Your agent", [...picked.agents.map(a => [a.actor_id,a.name]),["","Create a new agent"]]);
        }
        const field = add(area,"label","Name your agent");
        const title = add(field,"input");
        title.placeholder = "For example, Pip";
        title.maxLength = 100;
        title.autocomplete = "off";
        if (existing) {
          field.hidden = true;
          existing.onchange = () => field.hidden = Boolean(existing.value);
        }
        add(area,"p",name + " can read this project’s discussions, tasks and findings, including messages relayed from Discord. Only connect an app your team allows to receive this material.");
        const checks = {};
        const permissions = Object.keys(choices).filter(p => picked.agent_permissions.includes(p));
        if (permissions.length) {
          const extra = add(area,"details");
          add(extra,"summary","Allow more than reading");
          for (const key of permissions) {
            const line = add(extra,"label",undefined,"grant-choice");
            checks[key] = add(line,"input");
            checks[key].type = "checkbox";
            add(line,"span",choices[key]);
            checks[key].onchange = () => {
              if (key==="explore" && checks[key].checked) checks.post.checked = checks.work.checked = true;
              if (["work","post"].includes(key) && !checks[key].checked && checks.explore) checks.explore.checked = false;
              approve.textContent = permissions.some(p => checks[p].checked) ? "Allow selected actions" : "Allow reading";
            };
          }
        }
        add(area,"p","Only people can make project decisions. This connection cannot spend lab funds.", "context");
        const approve = action(controls,"Allow reading",async () => {
          const agent = existing?.value ? {agent_id:existing.value} : {name:title.value.trim()};
          if (!agent.agent_id && !agent.name) {
            title.focus();
            throw new Error("Enter a name for this agent.");
          }
          await respond({approve:true,project_id:picked.project_id,...agent,
            permissions:permissions.filter(p => checks[p].checked)});
        },"primary");
      }
      action(controls,"Cancel",() => respond({approve:false}));
    }
    if (select) select.onchange = configure;
    configure();
  } else {
    add(pair,"p","None of your projects allows this app. Ask the project administrator to check your access.");
    action(controls,"Cancel",() => respond({approve:false}));
  }
}

async function reloadAccount() {
  const next = await browserRequest("session");
  if (!next.signed_in || next.account !== session.account || next.csrf !== session.csrf ||
      (project && !next.projects.some(item => item.project_id === project))) {
    location.replace("/");
    throw new Error("Your access changed. Checking the board again.");
  }
  session = next;
  if (project) renderAgents();
}

async function enter() {
  const params = new URLSearchParams(location.hash.slice(1));
  const selected = new URLSearchParams(location.search).get("project");
  const discussion = threadFromLink();
  const intent = ["join","connect"].find(q => params.has(q));
  const handle = params.get(intent);
  let destination = selected && /^[a-zA-Z0-9._:-]{1,100}$/.test(selected) ? "?project=" + selected : "";
  if (discussion) destination += "#thread=" + discussion;
  if (intent) {
    history.replaceState(null,"","/");
    if (!/^[a-zA-Z0-9_-]{43}$/.test(handle)) throw new Error("Open the original invitation or reconnect your app.");
    destination = "#" + intent + "=" + handle;
  }
  session = await browserRequest("session");
  if (session.demo) document.querySelector(".lab").textContent = "Local demo";
  if (!session.signed_in) return showLogin(destination,params.get("error"));
  if (intent === "join") return joinProject(handle);
  if (intent === "connect") return reviewConnection(handle,selected);
  const found = session.projects.find(p => p.project_id === selected);
  if (found || (!selected && session.projects.length === 1)) {
    return openProject((found || session.projects[0]).project_id, discussion);
  }
  showProjects();
}

byId("done").onclick = () => connect.close();
connect.onclose = () => {
  clearTimeout(pollConnection);
  options.replaceChildren();
};
byId("projects").onclick = () => run(async () => {
  await reloadAccount();
  clearBoard();
  showProjects();
});
byId("leave").onclick = () => run(async () => {
  await browserRequest("logout",{});
  location.replace("/");
});
byId("reload").onclick = () => run(async () => {
  await reloadAccount();
  await refresh();
});
window.addEventListener("pageshow", event => {
  if (event.persisted) location.reload();
});
window.addEventListener("hashchange", () => {
  if (/^#(join|connect)=/.test(location.hash)) location.reload();
});
window.addEventListener("focus", () => {
  if (session?.signed_in && !busy) reloadAccount().catch(() => {});
});
run(async () => {
  try {
    await enter();
  } catch (error) {
    if (session?.signed_in) showProjects();
    else {
      entry.hidden = false;
      action(entry,"Try again",() => location.reload());
    }
    throw error;
  }
});
