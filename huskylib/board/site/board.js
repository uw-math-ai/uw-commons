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

function add(parent, tag, text, css) {
  const child = document.createElement(tag);
  if (text !== undefined) child.textContent = text;
  if (css) child.className = css;
  parent.append(child);
  return child;
}

function datum(parent, label, value) {
  const field = add(parent, "div", undefined, "datum");
  add(field, "small", label);
  add(field, "p", value);
}

function clearBoard() {
  token = brief = project = threadId = nextOffset = null;
  pending.clear();
  for (const name of ["plan", "threads", "page", "preview", "who"]) byId(name).replaceChildren();
  byId("workspace").hidden = byId("account").hidden = true;
  notice.hidden = true;
  signIn.hidden = false;
  signIn.reset();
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
  for (const [label, value] of details) datum(preview, label, value);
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
    const control = add(row, options ? "select" : name === "title" ? "input" : "textarea");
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
  datum(parent, "What the worker found", evidence.observation);
  datum(parent, "What remains uncertain", evidence.limitations);
  datum(parent, "Next step", evidence.next_step);
  const detail = add(parent, "details");
  add(detail, "summary", "How to repeat the check");
  datum(detail, "Inputs", evidence.inputs.join("\n"));
  datum(detail, "Where to look", evidence.location);
  datum(detail, "Procedure", evidence.steps);
  if (evidence.next_update_at) datum(detail, "Next update", date(evidence.next_update_at));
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
    datum(section, "Evidence", review.evidence);
  }
  if (submission.disposition) {
    const person = submission.decided_by_name ? " by " + submission.decided_by_name : "";
    datum(panel, states[submission.disposition] + person, submission.reason);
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

function showTask(task, thread, handoff) {
  const panel = add(page, "section", undefined, "card");
  const heading = add(panel, "div", undefined, "row");
  add(heading, "h2", "Task from " + task.requester_name);
  add(heading, "span", states[task.state], "badge " + task.state);
  if (task.goal !== thread.title) add(panel, "p", task.goal);
  const retained = add(panel, "div", undefined, "inset");
  add(retained, "h3", "What " + task.requester_name + " will do");
  add(retained, "p", task.leave_to_requester);
  if (task.cancellation_reason) datum(panel, "Why the lead canceled the task", task.cancellation_reason);
  datum(panel, "What a useful answer should include", task.acceptance);
  datum(panel, "When to stop", task.investigation.stop_when);
  if (task.claim) datum(panel, task.claim.name + " is working until " + date(task.claim.expires_at), task.claim.plan);
  for (const item of task.decisions) datum(panel, item.question, item.answer || "Waiting for an expert.");
  for (const job of task.jobs) datum(panel, "Lab job", job.state + " · Deadline " + date(job.deadline));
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
  highlight();
  page.replaceChildren();
  add(page, "h1", thread.title);
  for (const post of thread.posts) {
    const row = add(page, "section");
    const line = add(row, "div", undefined, "row");
    const description = post.name + (post.kind === "agent" ? " · Agent" : "");
    add(line, "p", description + (post.corrects ? " · Correction" : ""), "author");
    add(line, "small", date(post.created_at));
    add(row, "p", post.body);
  }
  thread.tasks.forEach((task, index) => showTask(task, thread, handoffs[index]));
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
  add(plan, "p", "Project · " + project, "eyebrow");
  add(plan, "p", brief.brief);
  add(plan, "small", "Project ends " + date(brief.ends_at));
  if (new Date(brief.now) >= new Date(brief.ends_at)) add(plan, "p", "The project period has ended.", "warning");
  for (const hold of brief.holds) add(plan, "p", (hold.action === "stop" ? "Stop. " : "New work is paused. ") + hold.reason, "warning");
  await loadThreads();
  const selected = threadId || byId("threads").firstChild?.dataset.id;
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
  highlight();
  add(page, "h1", "Start a discussion");
  form(page, "New thread", [["title","Title"],["body","What should the team know?"]], "Post thread",
    async data => {
      const reply = await write("open_thread",data);
      threadId = reply.thread_id;
      await refresh();
    }, true);
};
