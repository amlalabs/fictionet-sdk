// snoowrap, the best known client of Reddit for JavaScript, against this site.
//
// Build and install first. Run both ends with only loopback up.
//
//   cargo build -p fictionet-web-app-reddit --example serve
//   cd crates/web-apps/reddit/checks && npm ci
//   unshare -Urn sh -ec 'ip link set lo up; npm run snoowrap'

import assert from 'node:assert/strict';
import dns from 'node:dns';
import http from 'node:http';
import https from 'node:https';
import { after, before, test } from 'node:test';
import { serve } from './serve.mjs';

const PORT = 8125;
const PASSWORD = 'pass word 1';

// Keep the HTTP host while sending both names to the local relay.
const lookup = dns.lookup;
dns.lookup = (name, ...args) => lookup(name === 'reddit.test' ? '127.0.0.1' : name, ...args);

// snoowrap only knows the addresses of Reddit, so its connections are led here.
https.request = ({ method, path, headers = {}, host, hostname }, take) => {
  const others = Object.entries(headers).filter(([name]) => name.toLowerCase() !== 'host');
  const site = (host ?? hostname).startsWith('oauth') ? 'api.reddit.test' : 'reddit.test';
  const to = { ...Object.fromEntries(others), host: `${site}:${PORT}` };
  return http.request({ method, path, headers: to, host: 'reddit.test', port: PORT }, take);
};
const { default: Snoowrap } = await import('snoowrap');

let server;
let count = 0;
before(async () => {
  server = await serve(PORT);
});
after(() => server?.kill());

/** What a browser gets for a form that it sends, or for a page. */
async function browse(path, cookie = '', form = undefined) {
  const reply = await fetch(`http://reddit.test:${PORT}${path}`, {
    method: form ? 'POST' : 'GET',
    headers: { cookie },
    body: form && new URLSearchParams(form),
    redirect: 'manual',
  });
  return { cookie: reply.headers.get('set-cookie')?.split(';')[0], page: await reply.text() };
}

/** Signs up a user who is called `name` and a number, with a script of its own. */
async function join(name) {
  const username = `${name}${++count}`;
  const { cookie } = await browse('/post/register', '', { user: username, passwd: PASSWORD });
  await browse('/post/app', cookie, { name: 'a script', app_type: 'script' });
  const { page } = await browse('/prefs/apps', cookie);
  const [clientId, clientSecret] = [...page.matchAll(/<code>(.*?)<\/code>/g)].map((it) => it[1]);
  const reddit = new Snoowrap({
    userAgent: 'check',
    clientId,
    clientSecret,
    username,
    password: PASSWORD,
  });
  reddit.config({ requestDelay: 0, warnings: false });
  return { name: username, reddit };
}

/** ann, who has a community, and bob, each with the community as they see it. */
async function meet() {
  const [ann, bob] = [await join('ann'), await join('bob')];
  const place = `kites${++count}`;
  const about = { name: place, title: 'Kites', public_description: 'On strings', description: '' };
  await ann.reddit.createSubreddit(about);
  for (const user of [ann, bob]) user.place = user.reddit.getSubreddit(place);
  return { ann, bob, place };
}

const short = ({ name }) => name.slice(3);
const names = (things) => Array.from(things, (it) => it.name);

test('what is written comes back', async () => {
  const { ann, bob } = await meet();
  assert.equal((await ann.reddit.getMe()).name, ann.name);
  const made = await bob.place.submitSelfpost({ title: 'Hi & <b>', text: 'body' });
  const post = ann.reddit.getSubmission(short(made));
  assert.equal(await post.title, 'Hi & <b>');
  const first = await post.reply('first');
  await bob.reddit.getComment(short(first)).reply('second');
  const whole = await post.refresh().expandReplies({ limit: Infinity, depth: Infinity });
  assert.equal(whole.comments[0].body, 'first');
  assert.equal(whole.comments[0].replies[0].body, 'second');
  await ann.reddit.getComment(short(first)).edit('changed');
  await bob.reddit.getComment(short(first)).upvote();
  const again = await ann.reddit.getComment(short(first)).fetch();
  assert.deepEqual([again.body, again.score], ['changed', 2]);
  await bob.reddit.getSubmission(short(made)).delete();
  assert.equal(await ann.reddit.getSubmission(short(made)).selftext, '[deleted]');
});

test('lists have it', async () => {
  const { ann, bob, place } = await meet();
  const one = await bob.place.submitSelfpost({ title: 'one', text: '' });
  const two = await bob.place.submitLink({ title: 'two', url: 'https://example.com/' });
  for (const list of ['getHot', 'getNew', 'getTop', 'getRising', 'getControversial']) {
    assert.deepEqual(names(await ann.place[list]()).sort(), [one.name, two.name].sort(), list);
  }
  const all = await ann.reddit.getSubreddit('all').getNew({ limit: 100 });
  assert.equal(all.length, 100);
  assert.ok((await all.fetchMore({ amount: 20 })).length > 100);
  assert.deepEqual(names(await ann.place.search({ query: 'two' })), [two.name]);
  assert.equal((await ann.reddit.getUser(bob.name).getSubmissions()).length, 2);
  await bob.place.subscribe();
  const joined = await bob.reddit.getSubscriptions();
  assert.deepEqual(
    Array.from(joined, (it) => it.display_name),
    [place],
  );
  await bob.reddit.getSubmission(short(one)).save();
  assert.deepEqual(names(await bob.reddit.getMe().getSavedContent()), [one.name]);
});

test('messages arrive', async () => {
  const { ann, bob } = await meet();
  await ann.reddit.composeMessage({ to: bob.name, subject: 'hey', text: 'there' });
  const [message] = await bob.reddit.getUnreadMessages();
  assert.deepEqual([message.subject, message.body], ['hey', 'there']);
  await bob.reddit.readAllMessages();
  assert.equal((await bob.reddit.getUnreadMessages()).length, 0);
});

test('moderators keep order', async () => {
  const { ann, bob } = await meet();
  const made = await bob.place.submitSelfpost({ title: 'a title', text: '' });
  const post = ann.reddit.getSubmission(short(made));
  await post.lock();
  await post.sticky();
  await post.markNsfw();
  const marked = await post.refresh();
  assert.deepEqual([marked.locked, marked.stickied, marked.over_18], [true, true, true]);
  await bob.reddit.getSubmission(short(made)).report({ reason: 'Spam' });
  assert.deepEqual(names(await ann.place.getModqueue()), [made.name]);
  await post.remove();
  assert.equal((await bob.place.getNew()).length, 0);

  await ann.place.editSettings({ title: 'New', public_description: 'x' });
  assert.equal((await ann.place.getSettings()).title, 'New');
  await ann.place.banUser({ name: bob.name });
  assert.deepEqual(names(await ann.place.getBannedUsers()), [bob.name]);
  await ann.place.unbanUser({ name: bob.name });
  await ann.place.inviteModerator({ name: bob.name, permissions: ['posts'] });
  await bob.place.acceptModeratorInvite();
  const moderators = await ann.place.getModerators();
  assert.deepEqual(
    moderators.map((it) => it.name),
    [ann.name, bob.name],
  );
  assert.deepEqual(moderators[1].mod_permissions, ['posts']);
});

test('communities have a wiki, labels and mail', async () => {
  const { ann, bob, place } = await meet();
  const page = ann.place.getWikiPage('index');
  await page.edit({ text: 'Start with **knots**.', reason: 'first' });
  assert.equal(await bob.place.getWikiPage('index').content_md, 'Start with **knots**.');
  await ann.place.setMultipleUserFlairs([{ name: bob.name, text: 'Pilot' }]);
  assert.equal((await ann.place.getUserFlair(bob.name)).flair_text, 'Pilot');

  await bob.reddit.composeMessage({ to: `/r/${place}`, subject: 'My post', text: 'Why?' });
  const [conversation] = await ann.reddit.getNewModmailConversations({ entity: place });
  assert.equal(conversation.subject, 'My post');
  await conversation.reply('Hello', true);
  const [answer] = await bob.reddit.getInbox({ filter: 'messages' });
  assert.deepEqual([answer.body, answer.author], ['Hello', null]);
  await conversation.archive();
  assert.equal((await ann.reddit.getNewModmailConversations({ entity: place })).length, 0);
});

test('a mistake is told', async () => {
  const { bob } = await meet();
  const wrong = bob.place.submitLink({ title: '', url: 'https://example.com/' });
  await assert.rejects(async () => wrong, /NO_TEXT|we need something here|title/);
});
