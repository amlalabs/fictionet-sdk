// Makes the pages act as on Reddit, without loading a new one for each click.
//
// It decides nothing. It sends the forms that the pages have, and shows what
// the page that comes back has in the same place. Without it the forms and the
// links do the same with a page load each.

const FAILED = 'Something went wrong. Please try again.';

/** The forms that are sent from where they stand. */
const HERE =
  '.votes, .reply, .options:not(.own) form, .judgement form:has([name="id"]), .join, .toast form, .enter form';

/** What is said once an action is done. */
const DONE = {
  save: 'Saved',
  unsave: 'Removed from saved',
  unhide: 'Post unhidden',
  del: 'Deleted',
  approve: 'Approved',
  remove: 'Removed',
  lock: 'Comments locked',
  unlock: 'Comments unlocked',
  friend: 'User banned',
  unfriend: 'User unbanned',
};

/** The actions after which a list may no longer have what they were done to. */
const TAKES_OUT = ['del', 'remove', 'approve', 'unsave', 'unhide'];

// A button may be called `action`, and hides the property of its form.
const addressOf = (form) => form.getAttribute('action');
const actionOf = (form) => addressOf(form).split('/').pop();
const isGuest = () => document.querySelector('.top .login') !== null;

/** The page at `url`, or what a form sent there gives. */
async function load(url, options) {
  const reply = await fetch(url, options);
  const page = new DOMParser().parseFromString(await reply.text(), 'text/html');
  return { ok: reply.ok, url: new URL(reply.url), page };
}

/** The words of a page that says what was wrong. */
const mistakeOn = (page) => page.querySelector('.mistake p, .wrong')?.textContent ?? FAILED;

// Telling and asking.

let hiding;

/** Says `words` at the foot of the window for a while. */
function tell(words, ...more) {
  let toast = document.querySelector('.toast');
  if (!toast) {
    toast = document.createElement('div');
    toast.className = 'toast';
    toast.setAttribute('role', 'status');
    document.body.append(toast);
  }
  toast.replaceChildren(words, ...more);
  toast.hidden = false;
  clearTimeout(hiding);
  hiding = setTimeout(() => (toast.hidden = true), 5000);
}

/** Opens a window over the page that has `parts`. */
function open(name, ...parts) {
  const dialog = document.createElement('dialog');
  dialog.className = name;
  const close = document.createElement('button');
  close.className = 'round close';
  close.setAttribute('aria-label', 'Close');
  close.innerHTML = '<svg class="icon" aria-hidden="true"><use href="#icon-close"/></svg>';
  close.onclick = () => dialog.close();
  dialog.append(close, ...parts);
  dialog.addEventListener('close', () => dialog.remove());
  // A click beside the window is on the dialog itself.
  dialog.addEventListener('mousedown', (event) => event.target === dialog && dialog.close());
  document.body.append(dialog);
  dialog.showModal();
  return dialog;
}

/** Whether the reader wants to delete a `kind` of thing. */
function sure(kind) {
  const form = document.createElement('form');
  form.method = 'dialog';
  form.innerHTML = `<h2>Delete ${kind}?</h2>
    <p>Are you sure you want to delete your ${kind}? You can't undo this.</p>
    <div class="end"><button class="button" value="">Cancel</button>
    <button class="button primary" value="yes">Delete</button></div>`;
  const dialog = open('ask', form);
  return new Promise((resolve) =>
    dialog.addEventListener('close', () => resolve(dialog.returnValue === 'yes')),
  );
}

/** Shows the form to log in or to sign up that `page` has. */
function showEnter(page) {
  const parts = [...page.querySelector('.middle').childNodes];
  const dialog = document.querySelector('dialog.enter');
  if (dialog) {
    dialog.replaceChildren(dialog.firstElementChild, ...parts);
  } else {
    open('enter', ...parts);
  }
  document.querySelector('dialog.enter input:not([type="hidden"])')?.focus();
}

async function enter(path) {
  try {
    showEnter((await load(path)).page);
  } catch {
    location.assign(path);
  }
}

const logIn = () => enter(`/login?dest=${encodeURIComponent(location.pathname + location.search)}`);

// Showing what changed.

/** Puts the new parts of `next` in the place of those of `old`. */
function renew(old, next) {
  const button = old.contains(document.activeElement)
    ? document.activeElement.getAttribute('aria-label')
    : null;
  if (old.matches('.comment') && next.matches('.comment')) {
    // What was replied stays as it is: it may be open, or have a draft in it.
    const own = (comment) =>
      [...comment.querySelector(':scope > .below').children].filter(
        (part) => !part.matches('.comment, .rest'),
      );
    const parts = own(next);
    own(old).forEach((part) => part.remove());
    old.querySelector(':scope > .below').prepend(...parts);
    old.querySelector(':scope > summary').replaceWith(next.querySelector(':scope > summary'));
  } else {
    old.replaceWith(next);
    old = next;
  }
  if (button) {
    old.querySelector(`[aria-label="${CSS.escape(button)}"]`)?.focus();
  }
}

/** Shows the thing `id` as `page` has it, and says whether it does. */
function renewThing(id, page) {
  const [old, next] = [document.getElementById(id), page.getElementById(id)];
  if (old && next) {
    renew(old, next);
  }
  return Boolean(next);
}

/** Shows the bar and the communities to the left as `page` has them. */
function renewFrame(page) {
  for (const part of ['.top nav', '.left']) {
    const [old, next] = [document.querySelector(part), page.querySelector(part)];
    if (old && next) {
      old.replaceChildren(...next.childNodes);
    }
  }
}

/** Puts the comments of `page` that are new here below the `parent` they answer. */
function addComments(parent, page) {
  const all = document.getElementById('comments');
  const below = document.getElementById(parent)?.querySelector(':scope > .below');
  const next = below
    ? page.getElementById(parent)?.querySelectorAll(':scope > .below > .comment')
    : page.querySelectorAll('#comments > .comment');
  const fresh = [...(next ?? [])].filter((comment) => !document.getElementById(comment.id));
  if (!all || !fresh.length) {
    return false;
  }
  if (below) {
    below.insertBefore(fresh[0], below.querySelector(':scope > :is(.comment, .rest)'));
    fresh[0].after(...fresh.slice(1));
  } else {
    all.querySelector(':scope > .empty')?.remove();
    all.querySelector(':scope > .sort').after(...fresh);
  }
  const count = '.post.whole > .actions > a.pill';
  document.querySelector(count)?.replaceWith(page.querySelector(count));
  fresh[0].scrollIntoView({ block: 'nearest' });
  return true;
}

// Doing.

const voteOf = (form) =>
  form.classList.contains('up') ? 1 : form.classList.contains('down') ? -1 : 0;

/** Keep the buttons in place so a reply cannot detach the next click. */
function showVote(form, now, confirmed) {
  const before = voteOf(form);
  form.classList.toggle('up', now === 1);
  form.classList.toggle('down', now === -1);
  const score = form.querySelector('span');
  if (confirmed !== undefined) {
    score.textContent = confirmed;
  } else if (/^-?\d+$/.test(score.textContent)) {
    score.textContent = Number(score.textContent) + now - before;
  }
  const [up, down] = form.querySelectorAll('button');
  up.value = now === 1 ? '0' : '1';
  down.value = now === -1 ? '0' : '-1';
  up.setAttribute('aria-pressed', now === 1);
  down.setAttribute('aria-pressed', now === -1);
}

/** Shows that a post is hidden, and how to have it back. */
function showHidden(post, form) {
  const undo = form.cloneNode(true);
  undo.setAttribute('action', '/post/unhide');
  const button = undo.querySelector('button');
  button.textContent = 'Undo';
  button.disabled = false;
  post.hidden = true;
  tell('Post hidden', undo);
}

/** Shows what `action`, asked for by `form`, changed on `page`. */
function show(action, form, data, { url, page }) {
  const id = data.get('id') ?? data.get('thing_id');
  const old = document.getElementById(id);
  if (action === 'subscribe') {
    const name = data.get('sr_name');
    const joined = data.get('action') === 'sub';
    const same = `.join:has([name="sr_name"][value="${CSS.escape(name)}"])`;
    for (const button of document.querySelectorAll(same)) {
      const thing = button.closest('[id]');
      if (thing.matches('.post')) {
        button.remove();
      } else {
        renewThing(thing.id, page);
      }
    }
    renewFrame(page);
    tell(joined ? `Joined r/${name}` : `Left r/${name}`);
  } else if (action === 'comment') {
    if (id.startsWith('t4_')) {
      tell('Message sent');
    } else if (!addComments(id, page)) {
      location.assign(url);
      return;
    }
    form.reset();
  } else if (action === 'hide' && old?.matches('.feed > *')) {
    showHidden(old, form);
  } else if (action === 'set_subreddit_sticky' && old?.matches('.feed > .post')) {
    const next = page.querySelector('.highlights');
    const shown = document.querySelector('.highlights');
    if (next) {
      if (shown) {
        shown.replaceWith(next);
      } else {
        document.querySelector('.feed').before(next);
      }
      old.remove();
    } else {
      shown?.remove();
      renewThing(id, page);
    }
  } else {
    if (!renewThing(id, page) && TAKES_OUT.includes(action) && !old?.hidden) {
      old?.remove();
    } else if (old) {
      old.hidden = false;
    }
    if (DONE[action]) {
      tell(DONE[action]);
    }
  }
}

// One after the other, so that the site sees them in the order they were done.
let last = Promise.resolve();
const votes = new Map();

/** Sends `form` as if `button` were pressed, and shows what comes back. */
async function send(form, button) {
  const action = actionOf(form);
  const data = new FormData(form, button);
  if (isGuest() && !form.closest('.enter')) {
    logIn();
    return;
  }
  if (action === 'del') {
    form.closest('details').open = false;
    if (!(await sure(data.get('id').startsWith('t3_') ? 'post' : 'comment'))) {
      return;
    }
  }
  const id = data.get('id');
  let before;
  const turn = (votes.get(id) ?? 0) + 1;
  if (action === 'vote') {
    before = { vote: voteOf(form), score: form.querySelector('span').textContent };
    votes.set(id, turn);
    showVote(form, Number(button.value));
  } else if (button) {
    button.disabled = true;
  }
  const body = new URLSearchParams(data);
  const sent = last.then(() => load(addressOf(form), { method: 'POST', body }));
  last = sent.catch(() => {});
  try {
    const answer = await sent;
    if (form.closest('.enter')) {
      if (answer.ok) {
        location.assign(answer.url);
      } else {
        showEnter(answer.page);
      }
    } else if (!answer.ok) {
      throw new Error(mistakeOn(answer.page));
    } else if (answer.url.pathname === '/login') {
      logIn();
    } else if (action !== 'vote') {
      show(action, form, data, answer);
    } else if (votes.get(id) === turn) {
      const next = answer.page.getElementById(id)?.querySelector('.votes');
      if (next) {
        showVote(form, voteOf(next), next.querySelector('span').textContent);
      }
    }
  } catch (error) {
    if (action === 'vote' && votes.get(id) === turn) {
      showVote(form, before.vote, before.score);
    }
    tell(error instanceof TypeError ? FAILED : error.message);
  } finally {
    if (button) {
      button.disabled = false;
    }
  }
}

document.addEventListener('submit', (event) => {
  if (event.target.matches(HERE)) {
    event.preventDefault();
    send(event.target, event.submitter);
  }
});

/** Shows the replies that `link` leads to, in its place. */
async function showReplies(link) {
  const comment = link.closest('.comment');
  link.setAttribute('aria-busy', 'true');
  const { page } = await load(link.href);
  const replies = page.getElementById(comment.id).querySelectorAll(':scope > .below > .comment');
  link.replaceWith(...replies);
}

/** Copies the address that `share` shows. */
async function copy(share) {
  const field = share.querySelector('input');
  try {
    await navigator.clipboard.writeText(field.value);
  } catch {
    // Without HTTPS there is no clipboard but that of a selection.
    share.open = true;
    field.select();
    document.execCommand('copy');
    share.open = false;
  }
  tell('Link copied');
}

/** What a click on `link` does here, or nothing when it leads to its page. */
function follow(link) {
  const url = new URL(link.href);
  if (link.matches('.login') || (link.closest('.enter') && link.closest('p'))) {
    return enter(link.href);
  }
  // On a narrow screen the replies are there, but have no room.
  if (link.matches('.rest:not(.narrow)')) {
    return showReplies(link);
  }
  const edits = url.searchParams.has('edit') || link.matches('.editor a');
  const thing = document.getElementById(url.hash.slice(1));
  const bare = ({ pathname }) => pathname.replace(/\/$/, '');
  if (edits && thing && bare(url) === bare(location)) {
    return load(url).then(({ page }) => {
      renewThing(thing.id, page);
      document.getElementById(thing.id).querySelector('.editor textarea')?.focus();
    });
  }
  return undefined;
}

const MENUS = 'details.menu[open], details.share[open]';

document.addEventListener('click', (event) => {
  for (const menu of document.querySelectorAll(MENUS)) {
    if (!menu.contains(event.target)) {
      menu.open = false;
    }
  }
  const share = event.target.closest('.share > summary');
  if (share) {
    event.preventDefault();
    copy(share.parentElement);
    return;
  }
  const answer = event.target.closest('.answer > summary');
  if (answer) {
    // Open at once, so that what is typed next is in the reply.
    event.preventDefault();
    const { parentElement } = answer;
    parentElement.open = !parentElement.open;
    if (parentElement.open) {
      parentElement.querySelector('textarea').focus();
    }
    return;
  }
  const link = event.target.closest('a[href]');
  const elsewhere =
    event.button || event.ctrlKey || event.metaKey || event.shiftKey || event.altKey;
  if (!link || elsewhere) {
    return;
  }
  const following = follow(link);
  if (following) {
    event.preventDefault();
    following.catch(() => location.assign(link.href));
  }
});

document.addEventListener('keydown', (event) => {
  if (event.key !== 'Escape') {
    return;
  }
  for (const menu of document.querySelectorAll(MENUS)) {
    menu.open = false;
    menu.querySelector('summary').focus();
  }
});

// Cancel in a reply empties it, and puts it away.
document.addEventListener('reset', (event) => {
  const answer = event.target.closest('.answer');
  if (answer) {
    answer.open = false;
  }
  if (event.target.contains(document.activeElement)) {
    document.activeElement.blur();
  }
});

// The next page of a list comes before the reader is at the end of this one.
const ahead = new IntersectionObserver(
  async (entries) => {
    const more = entries.find((entry) => entry.isIntersecting)?.target;
    if (!more) {
      return;
    }
    ahead.unobserve(more);
    try {
      const { ok, page } = await load(more.querySelector('a').href);
      const next = page.querySelector('.more')?.parentElement ?? page.querySelector('.feed, .grid');
      if (!ok || !next) {
        return;
      }
      // Something may have moved down to the next page since.
      const fresh = [...next.children].filter(
        (thing) => !thing.id || !document.getElementById(thing.id),
      );
      more.replaceWith(...fresh);
      watchEnd();
    } catch {
      // The button is still there.
    }
  },
  { rootMargin: '1200px' },
);

function watchEnd() {
  const more = document.querySelector('.more');
  if (more) {
    ahead.observe(more);
  }
}

watchEnd();

// Communities show up below the search while it is written.
const search = document.querySelector('.search');
let waiting;

function clearFound() {
  search.querySelector('.found')?.remove();
}

async function find() {
  const words = search.elements.q.value.trim();
  if (!words) {
    clearFound();
    return;
  }
  const query = encodeURIComponent(words);
  const { page } = await load(`/search?type=communities&q=${query}`);
  // An answer to what was written before comes too late.
  if (search.elements.q.value.trim() !== words || !search.contains(document.activeElement)) {
    return;
  }
  const found = document.createElement('nav');
  found.className = 'found';
  found.setAttribute('aria-label', 'Communities');
  for (const community of [...page.querySelectorAll('.feed > .community')].slice(0, 5)) {
    const link = document.createElement('a');
    link.href = community.querySelector('h2 a').getAttribute('href');
    const text = document.createElement('span');
    text.append(community.querySelector('h2 a').textContent, community.querySelector('.weak'));
    link.append(community.querySelector('.badge'), text);
    found.append(link);
  }
  clearFound();
  if (found.childElementCount) {
    search.append(found);
  }
}

search.addEventListener('input', () => {
  clearTimeout(waiting);
  waiting = setTimeout(() => find().catch(clearFound), 200);
});
search.addEventListener('focusout', (event) => {
  if (!search.contains(event.relatedTarget)) {
    clearFound();
  }
});
search.addEventListener('keydown', (event) => {
  const step = { ArrowDown: 1, ArrowUp: -1 }[event.key];
  const links = [...search.querySelectorAll('.found a')];
  if (event.key === 'Escape') {
    clearFound();
  } else if (step && links.length) {
    event.preventDefault();
    const places = [search.elements.q, ...links];
    const place = places.indexOf(document.activeElement) + step;
    places[(place + places.length) % places.length].focus();
  }
});
