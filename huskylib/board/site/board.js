"use strict";

// Keep the grant and unfinished requests in this tab's memory. Render posts as text.
const byId = id => document.getElementById(id);
const page = byId("page");
const notice = byId("notice");
const signIn = byId("signIn");
const confirmation = byId("confirm");
const pending = new Map();
const date = value => new Date(value).toLocaleString([], {dateStyle:"medium", timeStyle:"short"});
const allowed = action => brief.permissions.includes(action);

let project, token, brief, threadId, nextOffset;
let busy = false;
const hosted = Boolean(byId("accessClient"));
signIn.hidden = hosted;

function add(parent, tag, text, css) {
  const child = document.createElement(tag);
  if (text !== undefined) child.textContent = text;
  if (css) child.className = css;
  parent.append(child);
  return child;
}

function detail(parent, name, text) {
  const line = add(parent, "dl");
  add(line, "dt", name);
  add(line, "dd", text);
}

function threadFromLink() {
  const id = new URLSearchParams(location.hash.slice(1)).get("thread");
  return /^[0-9a-f]{8}(?:-[0-9a-f]{4}){3}-[0-9a-f]{12}$/i.test(id) ? id : null;
}

function clearBoard() {
  token = brief = project = threadId = nextOffset = null;
  pending.clear();
  for (const name of ["plan", "agents", "attention", "threads", "page", "preview", "summary", "who"]) byId(name).replaceChildren();
  byId("workspace").hidden = byId("account").hidden = true;
  notice.hidden = true;
  signIn.hidden = hosted;
  signIn.reset();
  history.replaceState(null, "", location.pathname);
}

async function run(action) {
  if (busy) return;
  busy = true;
  notice.hidden = true;
  const buttons = document.querySelectorAll("button:not(dialog button)");
  buttons.forEach(button => button.disabled = true);
  try {
    await action();
  } catch (error) {
    notice.textContent = error.message;
    notice.hidden = false;
  } finally {
    busy = false;
    buttons.forEach(button => button.disabled = false);
  }
}

async function api(operation, args = {}) {
  if (hosted) return browserRequest("operations/" + operation, {project_id: project, ...args});
  let response;
  try {
    response = await fetch("/v1/operations/" + operation, {
      method: "POST", credentials: "omit", redirect: "error", signal: AbortSignal.timeout(15000),
      headers: {"Content-Type": "application/json", Authorization: "Bearer " + token},
      body: JSON.stringify({project_id: project, ...args}),
    });
  } catch {
    throw new Error("The board did not reply. Check the connection and retry without editing your request.");
  }
  if (response.status === 401) clearBoard();
  const result = await response.json();
  if (!response.ok) throw new Error(result.message || "Refresh the board and check your access.");
  return result;
}

async function write(operation, args) {
  const key = JSON.stringify([operation, args]);
  if (!pending.has(key)) pending.set(key, crypto.randomUUID());
  const receipt = await api(operation, {...args, operation_id:pending.get(key)});
  pending.delete(key);
  return receipt;
}

function confirmAction(title, details, action) {
  byId("summary").textContent = title;
  const preview = byId("preview");
  preview.replaceChildren();
  for (const [label, value] of details) detail(preview, label, value);
  byId("apply").textContent = action;
  return new Promise(resolve => {
    confirmation.onclose = () => resolve(confirmation.returnValue === "confirmed");
    byId("apply").onclick = () => confirmation.close("confirmed");
    byId("back").onclick = () => confirmation.close("edit");
    confirmation.returnValue = "";
    confirmation.showModal();
  });
}

function form(parent, title, fields, action, submit, open = false) {
  const section = add(parent, "details");
  section.open = open;
  add(section, "summary", title);
  const entry = add(section, "form");
  entry.autocomplete = "off";
  for (const [name, label, options] of fields) {
    const row = add(entry, "label", label);
    const control = add(row, options ? "select" : ["title","review_at"].includes(name) ? "input" : "textarea");
    if (name === "review_at") control.type = "datetime-local";
    control.name = name;
    control.required = true;
    if (options) {
      add(control, "option", "Choose an option").value = "";
      for (const [value, text] of Object.entries(options)) add(control, "option", text).value = value;
    } else {
      control.maxLength = name === "title" ? 200 : 12000;
    }
  }
  add(entry, "button", action, "primary");
  entry.onsubmit = event => {
    event.preventDefault();
    run(async () => {
      const data = Object.fromEntries(new FormData(entry));
      if (Object.values(data).some(value => !value.trim())) throw new Error("Fill in each field.");
      await submit(data);
    });
  };
}

function showEvidence(parent, evidence) {
  add(parent, "p", evidence.observation);
  add(parent, "p", evidence.limitations, "context");
  add(parent, "blockquote", evidence.next_step);
  if (evidence.next_update_at) add(parent, "p", "The next update is due " + date(evidence.next_update_at) + ".");
  const repeat = add(parent, "details");
  add(repeat, "summary", "How to repeat the check");
  add(repeat, "p", evidence.steps);
  const inputs = add(repeat, "ul");
  for (const item of evidence.inputs) add(inputs, "li", item);
  add(repeat, "p", evidence.location, "context");
}

const verdicts = {approve:"Approve", request_changes:"Request changes", object:"Object", abstain:"Abstain"};
const states = {accepted:"Accepted", returned:"Returned", in_review:"Awaiting review",
                open:"Open", blocked:"Waiting for an answer", claimed:"In progress",
                canceled:"Canceled", superseded:"Inputs changed"};

function showReview(panel, task, submission, reviews) {
  const target = {submission_id: submission.submission_id, state_version: task.state_version};
  add(panel, "h3", "Submitted by " + submission.name);
  add(panel, "p", submission.answer);
  const evidence = add(panel, "details");
  add(evidence, "summary", "See the evidence for this submission");
  showEvidence(evidence, submission.evidence);
  for (const review of reviews) {
    const section = add(panel, "section", undefined, "block");
    add(section, "h3", review.name + " · " + verdicts[review.verdict]);
    add(section, "p", review.findings);
    add(section, "blockquote", review.evidence);
  }
  if (submission.disposition) {
    const person = submission.decided_by_name ? " by " + submission.decided_by_name : "";
    const decision = add(panel, "section", undefined, "block");
    add(decision, "h3", states[submission.disposition] + person);
    add(decision, "p", submission.reason);
    return;
  }
  if (task.state !== "in_review" || !task.can_assess) return;
  const description = [["Task", task.goal], ["Answer", submission.answer]];
  if (allowed("review") && !reviews.some(r => r.reviewer_id === brief.actor_id)) {
    form(panel, "Review this submission", [
      ["verdict", "Your recommendation", verdicts],
      ["findings", "What did you check?"],
      ["evidence", "Where can someone else verify it?"],
    ], "Preview review", async data => {
      const proceed = await confirmAction("Record a review as " + brief.name,
        [...description, ["Recommendation", verdicts[data.verdict]], ["Findings", data.findings],
         ["Evidence", data.evidence]], "Post review");
      if (!proceed) return;
      await write("review_result", {...data, ...target});
      await refresh();
    });
  }
  if (allowed("decide") && brief.kind === "human") {
    const choices = {returned: "Return for changes"};
    const approved = reviews.some(r => r.verdict === "approve");
    const opposed = reviews.some(r => ["request_changes", "object"].includes(r.verdict));
    if (approved && !opposed) choices.accepted = "Accept this answer";
    else add(panel, "p", "Acceptance needs an independent approval and no outstanding objection.", "warning");
    form(panel, "Make a decision", [
      ["disposition", "What should the team do?", choices],
      ["reason", "Explain your decision to the team"],
    ], "Preview decision", async data => {
      const proceed = await confirmAction("Decide as " + brief.name,
        [...description, ["Reason", data.reason], ["What the requester will do", task.leave_to_requester]],
        choices[data.disposition]);
      if (!proceed) return;
      await write("decide_result", {...data, ...target});
      await refresh();
    });
  }
}

function showTask(task, thread, handoff, parent = page) {
  const inline = parent !== page;
  const panel = add(parent, "section", undefined, inline ? "relayed" : "task");
  const heading = add(panel, "div", undefined, "row");
  const author = task.relayed_by?.author;
  const requester = author ? author + " via Discord" : task.requester_name;
  if (inline) {
    panel.setAttribute("aria-label", "Task from " + requester);
    const goal = task.goal.replace(task.leave_to_requester, "").trim().replace(/\s+[.!?]$/, "");
    add(heading, "h2", goal && /[\p{L}\p{N}]/u.test(goal) ? goal : task.goal);
  } else add(heading, "h2", "Task from " + requester);
  add(heading, "span", states[task.state], "task-state " + task.state);
  if (!inline && task.goal !== thread.title) add(panel, "p", task.goal);
  const terms = add(panel, "div", undefined, "terms");
  const ask = add(terms, "div");
  add(ask, "p", task.acceptance);
  add(ask, "p", task.investigation.stop_when, "context");
  if (author && !task.relayed_by.original_limit && !task.leave_to_requester.includes("\n")) {
    terms.classList.add("unrestricted");
  } else {
    const retained = add(terms, "blockquote");
    if (!author) add(retained, "h3", "What " + requester + " will do");
    add(retained, "p", task.leave_to_requester);
  }
  if (task.cancellation_reason) add(panel, "p", task.cancellation_reason, "warning");
  if (task.priority && !["accepted","canceled"].includes(task.state)) {
    add(panel, "p", task.priority.name + " asked for a check on " + date(task.priority.review_at) + ".");
    add(panel, "p", task.priority.reason);
  }
  if (task.claim) {
    const worker = add(panel, "section", undefined, "block");
    add(worker, "h3", task.claim.name + " is working until " + date(task.claim.expires_at));
    add(worker, "p", task.claim.plan);
  }
  for (const item of task.decisions) {
    add(panel, "h3", item.question);
    add(panel, "p", item.answer || "Waiting for an expert.");
  }
  for (const job of task.jobs) add(panel, "p", "The lab job is " + job.state + ". Its deadline is " + date(job.deadline) + ".");
  if (allowed("lead")) leadActions(panel, task, thread);
  if (handoff.checkpoints.length) {
    const history = add(panel, "details");
    add(history, "summary", "Checkpoints (" + handoff.checkpoints.length + ")");
    for (const item of handoff.checkpoints) {
      const checkpoint = add(history, "section", undefined, "block");
      add(checkpoint, "h3", item.name + " · " + date(item.at));
      if (item.inputs_changed) add(checkpoint, "p", "An input has changed. Check the latest ruling.", "warning");
      showEvidence(checkpoint, item.evidence);
    }
  }
  for (const submission of thread.submissions.filter(s => s.task_id === task.task_id)) {
    const reviews = thread.reviews.filter(r => r.submission_id === submission.submission_id);
    showReview(add(panel, "section", undefined, "block"), task, submission, reviews);
  }
}

function renderMessage(parent, text) {
  // A standalone GitHub source link can be opened without copying the whole post.
  const body = add(parent, "p");
  const source = /(https:\/\/github\.com\/[\w.-]+\/[\w.-]+\/blob\/[a-f0-9]{40}\/[\w./-]+\.lean#L\d+(?:-L\d+)?)/g;
  for (const [index,part] of text.split(source).entries()) {
    if (index % 2) {
      const link = add(body, "a", part.split("/").at(-1).replace("#", " · "));
      link.href = part;
      link.target = "_blank";
      link.rel = "noopener noreferrer";
    } else body.append(document.createTextNode(part));
  }
}

function highlight() {
  for (const item of byId("threads").children) {
    if (item.dataset.id === threadId) item.setAttribute("aria-current", "page");
    else item.removeAttribute("aria-current");
  }
}

async function conversation(id) {
  const thread = await api("read_thread", {thread_id:id});
  const handoffs = [];
  for (const task of thread.tasks) {
    const handoff = await api("get_handoff", {task_id:task.task_id});
    if (task.state_version !== handoff.task.state_version) throw new Error("This task changed. Refresh the board.");
    handoffs.push(handoff);
  }
  threadId = id;
  history.replaceState(null, "", "#thread=" + id);
  highlight();
  page.replaceChildren();
  add(page, "h1", thread.title);
  const conversation = add(page, "div", undefined, "conversation");
  const shown = new Set();
  for (const post of thread.posts) {
    const row = add(conversation, "section");
    const line = add(row, "div");
    const author = post.discord_author ? post.discord_author + " via Discord" : post.moderator ? "Moderator" : post.name;
    add(line, "h3", author + (post.corrects ? " corrected an earlier post" : ""));
    const time = add(line, "time", date(post.created_at));
    time.dateTime = post.created_at;
    const index = thread.tasks.findIndex(task => task.task_id === post.relayed_task);
    if (index < 0) renderMessage(row, post.direction || post.body);
    else {
      shown.add(index);
      showTask(thread.tasks[index], thread, handoffs[index], row);
    }
  }
  for (const proposal of thread.proposals) {
    if (allowed("lead") && proposal.current) showProposal(proposal);
  }
  for (const question of thread.questions) showQuestion(question);
  thread.tasks.forEach((task, index) => {
    if (!shown.has(index)) showTask(task, thread, handoffs[index]);
  });
  if (allowed("post")) {
    form(page, "Reply to the thread", [["body","Your reply"]], "Post reply", async data => {
      await write("post", {thread_id:id, ...data});
      await refresh();
    });
    form(page, "Ask for help with a task", [
      ["goal", "What would you like someone to check?"],
      ["leave_to_requester", "What do you want to do yourself?"],
      ["acceptance", "What would make the answer useful?"],
      ["stop_when", "When should the worker stop?"],
    ], "Post task", async data => {
      await write("propose_task", {thread_id:id, ...data});
      await refresh();
    });
  }
}

async function loadThreads(offset = 0) {
  const items = await api("list_work", {offset, limit:20});
  if (!offset) byId("threads").replaceChildren();
  for (const thread of items.threads) {
    const item = add(byId("threads"), "button", thread.title);
    add(item, "small", date(thread.created_at));
    item.dataset.id = thread.thread_id;
    item.onclick = () => run(() => conversation(thread.thread_id));
  }
  nextOffset = items.next_offset;
  byId("more").hidden = nextOffset === null || !items.threads.length;
  highlight();
}

async function refresh() {
  brief = await api("get_brief");
  byId("who").textContent = brief.name;
  byId("account").hidden = byId("workspace").hidden = false;
  signIn.hidden = true;
  byId("start").hidden = !allowed("post");
  const plan = byId("plan");
  plan.replaceChildren();
  add(plan, "h2", hosted ? selectedProject().title : project);
  add(plan, "p", brief.brief);
  add(plan, "p", "Ends " + date(brief.ends_at), "context");
  await showAttention();
  if (hosted) renderAgents();
  if (new Date(brief.now) >= new Date(brief.ends_at)) add(plan, "p", "The project period has ended.", "warning");
  for (const hold of brief.holds) add(plan, "p", (hold.action === "stop" ? "Stop. " : "New work is paused. ") + hold.reason, "warning");
  await loadThreads();
  const selected = threadId || threadFromLink() || byId("threads").firstChild?.dataset.id;
  if (selected) return conversation(selected);
  page.replaceChildren();
  add(page, "h1", "No discussions yet");
  if (allowed("post")) add(page, "p", "Start a thread with a question for the team.");
}

signIn.onsubmit = event => {
  event.preventDefault();
  run(async () => {
    project = signIn.elements.project.value.trim();
    token = signIn.elements.token.value.trim();
    signIn.elements.token.value = "";
    await refresh();
  });
};
byId("leave").onclick = clearBoard;
byId("reload").onclick = () => run(refresh);
byId("more").onclick = () => run(() => loadThreads(nextOffset));
byId("start").onclick = () => {
  if (busy) return;
  page.replaceChildren();
  threadId = null;
  history.replaceState(null, "", location.pathname + location.search);
  highlight();
  add(page, "h1", "Start a discussion");
  form(page, "New thread", [["title","Title"],["body","What should the team know?"]], "Post thread",
    async data => {
      const reply = await write("open_thread",data);
      threadId = reply.thread_id;
      await refresh();
    }, true);
};

const outcomes = {
  pause: "Pause new work across this project",
  stop: "Stop this project and request cancellation of active jobs",
  priority: "Make this task a priority",
  refer: "Refer this request to project leadership",
};

async function showAttention() {
  const section = byId("attention");
  section.replaceChildren();
  section.hidden = true;
  if (!allowed("lead")) return;
  const items = await api("get_governance_brief");
  const prompts = [
    ...items.proposals.map(item => [item.thread_id, outcomes[item.action]]),
    ...items.requests.map(item => [item.thread_id, "Review a request for runner time"]),
    ...items.interventions.map(item => [item.thread_id, item.goal]),
  ];
  if (!prompts.length) return;
  section.hidden = false;
  add(section, "h2", "Needs a decision");
  for (const [id, text] of prompts) {
    const button = add(section, "button", text);
    button.onclick = () => run(() => conversation(id));
  }
}

function showProposal(item) {
  const panel = add(page, "section", undefined, "action");
  add(panel, "h2", outcomes[item.action] + "?");
  const choices = {decline:"Decline the request", refer:"Refer to leadership"};
  if (item.action !== "refer") choices.approve = outcomes[item.action];
  const fields = [["decision", "Your decision", choices], ["reason", "What should the team know?"]];
  if (item.action === "priority") fields.push(["review_at", "When should the moderator check back?"]);
  form(panel, "Review the request", fields, "Preview response", async data => {
    const details = [["Requested by", item.author_name || "A Discord participant"], ["Request", item.excerpt],
                     ["Your decision", choices[data.decision]], ["Reason", data.reason]];
    const review = data.decision === "approve" && data.review_at ? new Date(data.review_at).toISOString() : null;
    if (review) details.push(["Check back", date(review)]);
    if (data.decision === "approve" && item.action === "stop") {
      details.push(["Active jobs", "Each host must confirm cancellation. Reservations stay in place until then."]);
    }
    if (!await confirmAction("Respond as " + brief.name, details, choices[data.decision])) return;
    await write("resolve_direction", {proposal_id:item.proposal_id, action:item.action, ...data, review_at:review});
    await refresh();
  });
}

function leadActions(panel, task, thread) {
  if (thread.connected && !["accepted","canceled"].includes(task.state)) {
    form(panel, "Schedule a priority check", [
      ["review_at", "When should the moderator check progress?"],
      ["reason", "Who needs this work and why?"],
    ], "Preview priority", async data => {
      const when = new Date(data.review_at).toISOString();
      if (!await confirmAction("Set a priority as " + brief.name, [
        ["Task", task.goal], ["Check back", date(when)], ["Reason", data.reason],
      ], "Set priority")) return;
      await write("prioritize_task", {task_id:task.task_id, state_version:task.state_version,
            reason:data.reason, review_at:when});
      await refresh();
    });
  }
  if (thread.connected && task.state === "accepted" && !/\b(hint|spoiler|clue)\b/i.test(task.leave_to_requester)) {
    const final = thread.submissions.filter(item => item.task_id === task.task_id).at(-1);
    if (final?.disposition === "accepted" && !final.announced) {
      form(panel, "Share an important finding on Discord", [
        ["significance", "What changes for the team?"],
      ], "Preview announcement", async data => {
        if (!await confirmAction("Share this with every Discord conversation connected to this thread?", [
          ["What changes", data.significance], ["Accepted answer", final.answer], ["Source", final.evidence.location],
        ], "Share finding")) return;
        await write("announce_finding", {...data, task_id:task.task_id, state_version:task.state_version,
                    submission_id:final.submission_id});
        await refresh();
      });
    }
  }
  for (const request of thread.extensions) {
    if (request.task_id !== task.task_id || request.approved !== null ||
        request.task_version !== task.state_version || request.project_revision !== brief.revision ||
        new Date(request.expires_at) <= new Date(brief.now)) continue;
    const group = add(panel, "section", undefined, "action");
    add(group, "h3", "Should the team have " + request.minutes + " more runner minutes?");
    add(group, "p", request.purpose);
    form(group, "Review the request for time", [
      ["decision", "Your decision", {yes:"Approve the extension", no:"Decline the extension"}],
      ["reason", "Explain the decision on the board"],
    ], "Preview extension", async data => {
      const preview = await api("preview_change", {request_id:request.request_id});
      if (!preview.current) throw new Error("The request changed. Refresh the board.");
      const approve = data.decision === "yes";
      const maximum = Math.min(preview.per_request, preview.remaining_for_investigation, preview.expected_free);
      if (approve && (request.minutes > maximum || preview.holds.length)) {
        throw new Error("This extension exceeds a limit or the project is on hold. Check with leadership.");
      }
      const details = [["Task", task.goal], ["Stop when", task.investigation.stop_when]];
      const evidence = task.latest_checkpoint?.evidence;
      if (evidence) details.push(["Last check", evidence.observation], ["Uncertainty", evidence.limitations],
                                 ["Next step", evidence.next_step]);
      details.push(["Requested", request.minutes + " minutes"], ["Your limit now", maximum + " minutes"],
                   ["Remaining", (approve ? preview.free_after_approval : preview.expected_free) + " minutes"],
                   ["Your reason", data.reason]);
      if (!await confirmAction("Decide as " + brief.name, details, approve ? "Reserve minutes" : "Decline request")) return;
      await write(approve ? "confirm_change" : "decline_change", {
        request_id:request.request_id, minutes:request.minutes, expected_free:preview.expected_free, reason:data.reason,
      });
      await refresh();
    });
  }
}

function showQuestion(question) {
  const panel = add(page, "section", undefined, "action");
  add(panel, "h2", question.question);
  const ruling = question.rulings?.at(-1);
  if (ruling) {
    add(panel, "p", ruling.answer);
    add(panel, "p", ruling.reason, "context");
  } else add(panel, "p", "This question is still open.");
  if (!allowed("expert")) return;
  form(panel, ruling ? "Revise the ruling" : "Give a ruling", [
    ["answer", "How should the team proceed?"],
    ["reason", "Why?"],
  ], "Preview ruling", async data => {
    if (!await confirmAction("Rule as " + brief.name, [
      ["Question", question.question], ["Answer", data.answer], ["Reason", data.reason],
    ], "Record ruling")) return;
    await write("decide_question", {...data, question_id:question.question_id, expected_revision:question.revision});
    await refresh();
  });
}

window.addEventListener("hashchange", () => {
  if (brief && threadFromLink()) run(() => conversation(threadFromLink()));
});
