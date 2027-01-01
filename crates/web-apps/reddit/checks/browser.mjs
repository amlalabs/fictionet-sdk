// Clicks through the site in Chromium, as a reader does.
//
// Build and install first. Run both ends with only loopback up.
//
//   cargo build -p fictionet-web-app-reddit --example serve
//   cd crates/web-apps/reddit/checks && npm ci
//   unshare -Urn sh -ec 'ip link set lo up; npm run browser'
//
// CHROMIUM_PATH is the browser, /usr/bin/chromium without it.

import assert from 'node:assert/strict';
import { after, before, test } from 'node:test';
import { chromium } from 'playwright-core';
import { serve } from './serve.mjs';

const PORT = 8123;
const SITE = `http://reddit.test:${PORT}`;

let server;
let browser;

before(async () => {
  server = await serve(PORT);
  browser = await chromium.launch({
    executablePath: process.env.CHROMIUM_PATH ?? '/usr/bin/chromium',
    args: [
      '--host-resolver-rules=MAP reddit.test 127.0.0.1, MAP *.reddit.test 127.0.0.1',
      // As with HTTPS, so that a page has the clipboard.
      `--unsafely-treat-insecure-origin-as-secure=${SITE}`,
    ],
  });
});

after(async () => {
  await browser?.close();
  server?.kill();
});

/** A page for `name`, which counts the pages it loads. */
async function visit(name, path, options = {}) {
  const context = await browser.newContext({ viewport: { width: 1280, height: 900 }, ...options });
  const page = await context.newPage();
  page.errors = [];
  page.loads = 0;
  page.on('pageerror', (error) => page.errors.push(error.message));
  page.on('load', () => (page.loads += 1));
  const site = name ? SITE.replace('reddit', `${name}.reddit`) : SITE;
  await page.goto(site + path);
  page.loads = 0;
  return page;
}

/** That all of it was done without loading a page. */
async function done(page, loads = 0) {
  assert.deepEqual(page.errors, []);
  assert.equal(page.loads, loads);
  await page.context().close();
}

const toast = (page, words) => page.locator('.toast', { hasText: words }).waitFor();
const score = async (post) => Number(await post.locator('.votes span').textContent());

/** A new post of `page`'s reader, whose page it is on after. */
async function write(page, title) {
  await page.goto(new URL('/r/BreadFails/submit', page.url()).href);
  await page.fill('.sheet [name=title]', title);
  await page.fill('.sheet [name=text]', 'first text');
  await page.click('.sheet .primary');
  await page.waitForSelector('.post.whole');
  await page.waitForLoadState('load');
  page.loads = 0;
}

test('a vote counts at once, can be turned and taken back, and stays', async () => {
  const page = await visit('vera', '/r/BreadFails/new');
  const id = await page.locator('.feed .post').first().getAttribute('id');
  const post = page.locator(`#${id}`);
  const was = await score(post);
  const up = await post.getByLabel('Upvote').elementHandle();
  await post.getByLabel('Upvote').click();
  assert.equal(await score(post), was + 1);
  await post.getByLabel('Downvote').click();
  assert.equal(await score(post), was - 1);
  await post.getByLabel('Downvote').click();
  assert.equal(await score(post), was);
  // Three quick ones end as the last one says.
  await post.locator('.votes').evaluate((form) => {
    for (const name of ['Upvote', 'Downvote', 'Upvote']) {
      form.querySelector(`[aria-label="${name}"]`).click();
    }
  });
  await page.waitForLoadState('networkidle');
  assert.equal(await score(post), was + 1);
  assert.equal(page.loads, 0);
  // A reply must leave the control under the pointer ready for the next click.
  assert.equal(await up.evaluate((button) => button.isConnected), true);
  await page.reload();
  assert.equal(await score(post), was + 1);
  assert.equal(await post.getByLabel('Upvote').getAttribute('aria-pressed'), 'true');
  await done(page, 1);
});

test('a vote that does not arrive is taken back', async () => {
  const page = await visit('vera', '/r/BreadFails/top');
  const post = page.locator('.feed .post').first();
  const was = await score(post);
  await page.route('**/post/vote', (route) => route.abort());
  await post.getByLabel('Downvote').click();
  await toast(page, 'Something went wrong');
  assert.equal(await score(post), was);
  await done(page);
});

test('joining shows on every post and to the left', async () => {
  const page = await visit('jo', '/r/all/');
  const joins = page.getByRole('main').getByLabel('Join r/BreadFails', { exact: true });
  assert.ok((await joins.count()) > 1);
  await joins.first().click();
  await toast(page, 'Joined r/BreadFails');
  assert.equal(await joins.count(), 0);
  assert.equal(await page.locator('.left a[href="/r/BreadFails/"]').count(), 1);
  assert.match(await page.locator('.left details summary').first().textContent(), /^Communities/);
  await done(page);
});

test('a post is hidden, brought back and saved', async () => {
  const page = await visit('hal', '/r/BreadFails/');
  const post = page.locator('.feed .post').nth(1);
  const id = await post.getAttribute('id');
  const same = page.locator(`#${id}`);
  const choose = async (name) => {
    await same.getByLabel('Open options').click();
    await same.getByRole('button', { name, exact: true }).click();
  };
  await choose('Hide');
  await toast(page, 'Post hidden');
  assert.equal(await same.isVisible(), false);
  await page.getByRole('button', { name: 'Undo' }).click();
  await toast(page, 'Post unhidden');
  assert.equal(await same.isVisible(), true);
  await choose('Save');
  await toast(page, 'Saved');
  await same.getByLabel('Open options').click();
  assert.equal(await same.getByRole('button', { name: 'Remove from saved' }).count(), 1);
  await done(page);
});

test('comments are written, answered, edited and deleted in place', async () => {
  const page = await visit('cato', '/');
  await write(page, 'Written in place');
  await page.fill('#comments > .reply textarea', 'my first');
  await page.click('#comments > .reply .primary');
  const first = page.locator('#comments > .comment');
  await first.waitFor();
  assert.equal(await page.locator('#comments > .empty').count(), 0);
  assert.equal(await page.inputValue('#comments > .reply textarea'), '');
  assert.equal(await page.getByLabel('1 comments').count(), 1);

  const reply = first.locator('> .below > .actions .answer');
  await reply.locator('summary').click();
  await page.keyboard.type('never sent');
  await reply.getByRole('button', { name: 'Cancel' }).click();
  assert.equal(await reply.getAttribute('open'), null);
  await reply.locator('summary').click();
  assert.equal(await reply.locator('textarea').inputValue(), '');
  await page.keyboard.type('an answer');
  await reply.locator('.primary').click();
  const second = first.locator('.comment');
  await second.waitFor();
  assert.equal(await reply.getAttribute('open'), null);

  // What is changed above leaves the answers below as they are.
  const own = first.locator('> .below > .actions');
  await own.getByLabel('Open options').click();
  await own.getByRole('link', { name: 'Edit comment' }).click();
  await first.locator('.editor textarea').fill('my first, again');
  await first.locator('.editor .primary').click();
  await first.locator('> .below > .text', { hasText: 'my first, again' }).waitFor();
  assert.equal(await second.count(), 1);

  const answer = second.locator('> .below > .actions');
  const del = async (sure) => {
    await answer.getByLabel('Open options').click();
    await answer.getByRole('button', { name: 'Delete comment' }).click();
    await page.getByRole('dialog').getByRole('button', { name: sure }).click();
  };
  await del('Cancel');
  assert.equal(await second.count(), 1);
  await del('Delete');
  await toast(page, 'Deleted');
  assert.equal(await page.getByText('an answer').count(), 0);
  await done(page);
});

test('a post is edited in place, and what it does not take is said', async () => {
  const page = await visit('edna', '/');
  await write(page, 'To be edited');
  const post = page.locator('.post.whole');
  const edit = async () => {
    await post.getByLabel('Open options').click();
    await post.getByRole('link', { name: 'Edit post' }).click();
    await post.locator('.editor textarea').waitFor();
  };
  await edit();
  await post.locator('.editor').getByRole('link', { name: 'Cancel' }).click();
  await post.locator('.text', { hasText: 'first text' }).waitFor();
  await edit();
  await post.locator('.editor textarea').fill('second text');
  await post.locator('.editor .primary').click();
  await post.locator('.text', { hasText: 'second text' }).waitFor();
  await page.fill('#comments > .reply textarea', '   ');
  await page.click('#comments > .reply .primary');
  await page.locator('.toast').waitFor();
  assert.equal(await page.locator('#comments > .comment').count(), 0);
  assert.equal(await page.inputValue('#comments > .reply textarea'), '   ');
  await done(page);
});

test('a list goes on as it is scrolled, with nothing twice', async () => {
  const page = await visit('', '/r/all/new');
  const posts = page.locator('.feed > .post');
  const first = await posts.count();
  for (let turn = 0; turn < 60 && (await page.locator('.more').count()); turn += 1) {
    await page.mouse.wheel(0, 20_000);
    await page.waitForTimeout(100);
  }
  const ids = await posts.evaluateAll((all) => all.map((post) => post.id));
  // The beginning has 148.
  assert.ok(first < 148 && ids.length >= 148);
  assert.equal(new Set(ids).size, ids.length);
  assert.equal(await page.locator('.more').count(), 0);
  await done(page);
});

test('the link is copied, and menus close by a click elsewhere or Escape', async () => {
  const permissions = ['clipboard-read', 'clipboard-write'];
  const page = await visit('', '/r/BreadFails/', { permissions });
  const post = page.locator('.feed .post').first();
  await post.getByLabel('Share').click();
  await toast(page, 'Link copied');
  const copied = await page.evaluate(() => navigator.clipboard.readText());
  assert.equal(copied, `https://www.reddit.com${await post.locator('h2 a').getAttribute('href')}`);
  const menu = post.locator('.options');
  await menu.locator('summary').click();
  await page.locator('.sorts').click({ position: { x: 300, y: 5 } });
  assert.equal(await menu.getAttribute('open'), null);
  await menu.locator('summary').click();
  await page.keyboard.press('Escape');
  assert.equal(await menu.getAttribute('open'), null);
  await done(page);
});

test('communities show up while a search is written', async () => {
  const page = await visit('', '/');
  await page.getByLabel('Search Reddit').pressSequentially('bread');
  const found = page.locator('.found a');
  await found.first().waitFor();
  const box = await page.locator('.search').boundingBox();
  const link = await found.first().boundingBox();
  assert.ok(link.y >= box.y + box.height && link.width > box.width * 0.9);
  await page.keyboard.press('ArrowDown');
  assert.equal(await found.first().evaluate((link) => link === document.activeElement), true);
  await page.keyboard.press('Enter');
  await page.waitForURL('**/r/BreadFails/');
  await done(page, 1);
});

test('a guest who votes logs in over the page, and comes back to it', async () => {
  const page = await visit('', '/r/BreadFails/new');
  await page.locator('.feed .post').first().getByLabel('Upvote').click();
  const dialog = page.getByRole('dialog');
  await dialog.locator('[name=user]').fill('guesty');
  await dialog.locator('[name=passwd]').fill('not my password');
  await dialog.locator('.primary').click();
  await dialog.locator('.wrong').waitFor();
  await dialog.getByRole('link', { name: 'Sign Up' }).click();
  await dialog.getByText('At least 8 characters').waitFor();
  await dialog.locator('[name=user]').fill('guesty');
  await dialog.locator('[name=passwd]').fill('a good password');
  assert.equal(page.loads, 0);
  await dialog.locator('.primary').click();
  await page.getByLabel('Expand user menu').waitFor();
  await page.waitForLoadState();
  assert.equal(new URL(page.url()).pathname, '/r/BreadFails/new');
  await done(page, 1);
});

test('everything works without the script, with a page for each click', async () => {
  const page = await visit('nojs', '/r/BreadFails/new', { javaScriptEnabled: false });
  const post = page.locator('.feed .post').first();
  const was = await score(post);
  await post.getByLabel('Upvote').click();
  assert.equal(await score(post), was + 1);
  await post.locator('h2 a').click();
  await page.fill('#comments > .reply textarea', 'by a form');
  await page.click('#comments > .reply .primary');
  assert.equal(await page.getByText('by a form').count(), 1);
  await page.context().close();
});

/** Makes a community as `page`'s reader, ending on its page. */
async function makeCommunity(page, name) {
  await page.goto(new URL('/subreddits/create', page.url()).href);
  await page.fill('.sheet [name=name]', name);
  await page.fill('.sheet [name=title]', name);
  await page.click('.sheet .primary');
  await page.waitForURL(`**/r/${name}/`);
  page.loads = 0;
}

test('reported posts in the mod queue can be removed and approved, and feed spoilers open', async () => {
  const mod = await visit('modlead', '/');
  await makeCommunity(mod, 'QueueCheck');
  await mod.goto(new URL('/r/QueueCheck/submit', mod.url()).href);
  await mod.fill('.sheet [name=title]', 'Check queue actions');
  await mod.fill('.sheet [name=text]', 'Look at >!secret spoiler!< here.');
  await mod.click('.sheet .primary');
  await mod.waitForSelector('.post.whole');
  const postPath = new URL(mod.url()).pathname;

  const reporter = await visit('reporter', postPath);
  await reporter.locator('.post.whole').getByLabel('Open options').click();
  await reporter.locator('.post.whole').getByRole('link', { name: 'Report' }).click();
  await reporter.locator('.sheet input[type=radio]').first().check();
  await reporter.click('.sheet .primary');
  await reporter.waitForSelector('.post.whole');
  await reporter.context().close();

  await mod.goto(new URL('/r/QueueCheck/about/modqueue', mod.url()).href);
  mod.loads = 0;
  await mod.locator('.feed .post .judgement').getByRole('button', { name: 'Remove' }).click();
  await toast(mod, 'Removed');
  assert.equal(await mod.locator('.feed .post').count(), 0);
  assert.equal(mod.loads, 0);

  await mod.goto(new URL('/r/QueueCheck/about/spam', mod.url()).href);
  mod.loads = 0;
  await mod.locator('.feed .post .judgement').getByRole('button', { name: 'Approve' }).click();
  await toast(mod, 'Approved');
  assert.equal(await mod.locator('.feed .post').count(), 0);

  await mod.goto(new URL('/r/QueueCheck/', mod.url()).href);
  mod.loads = 0;
  await mod.locator('.feed .post .spoiler-text').click();
  assert.equal(new URL(mod.url()).pathname, '/r/QueueCheck/');
  await done(mod);
});

test('pinning a post from a community feed moves it into highlights', async () => {
  const page = await visit('pinner', '/');
  await makeCommunity(page, 'PinCheck');
  for (const title of ['First post', 'Second post']) {
    await page.goto(new URL('/r/PinCheck/submit', page.url()).href);
    await page.fill('.sheet [name=title]', title);
    await page.fill('.sheet [name=text]', 'body');
    await page.click('.sheet .primary');
    await page.waitForSelector('.post.whole');
  }
  await page.goto(new URL('/r/PinCheck/', page.url()).href);
  page.loads = 0;
  const target = page.locator('.feed .post', { hasText: 'First post' });
  const id = await target.getAttribute('id');
  await target.getByLabel('Open options').click();
  await target.getByRole('button', { name: 'Add to highlights' }).click();
  await page.locator(`.highlights #${id}`).waitFor();
  assert.equal(await page.locator(`.feed #${id}`).count(), 0);
  await done(page);
});

test('accepting a moderator invitation updates the moderators page', async () => {
  const lead = await visit('inviter', '/');
  await makeCommunity(lead, 'InviteCheck');
  const guest = await visit('invitee', '/');
  await lead.goto(new URL('/r/InviteCheck/about/moderators', lead.url()).href);
  await lead.fill('.sheet [name=name]', 'invitee');
  await lead.click('.sheet .primary');
  await lead.locator('h2', { hasText: 'Invited' }).waitFor();

  await guest.goto(new URL('/r/InviteCheck/about/moderators', guest.url()).href);
  await guest.locator('.judgement').getByRole('button', { name: 'Accept' }).click();
  await guest.locator('.people li', { hasText: 'invitee' }).waitFor();
  assert.equal(await guest.locator('.judgement', { hasText: 'You are invited' }).count(), 0);
  await lead.context().close();
  await guest.context().close();
});

test('on a phone screen comment options stay inside the viewport', async () => {
  const page = await visit('mobile', '/r/BreadFails/', {
    viewport: { width: 390, height: 844 },
  });
  await page.locator('.feed .post h2 a').first().click();
  await page.waitForSelector('#comments .comment');
  const comment = page.locator('#comments .comment').first();
  await comment.locator('> .below > .actions').getByLabel('Open options').click();
  const menu = await comment.locator('> .below > .actions details.options nav').boundingBox();
  assert.ok(menu && menu.x >= 0 && menu.x + menu.width <= 390);
  await page.context().close();
});

test('on a phone screen the search scope badge stays visible without a custom icon', async () => {
  const page = await visit('mobile', '/r/ClaySoilGardening/', {
    viewport: { width: 390, height: 844 },
  });
  const badge = await page.locator('.scope .badge').boundingBox();
  assert.ok(badge && badge.width > 0 && badge.height > 0);
  await page.context().close();
});

test('link and image posts, private messages, mod mail and wiki work between two users', async () => {
  const png = Buffer.from(
    '89504e470d0a1a0a0000000d4948445200000001000000010802000000907753de'
      + '0000000c4944415408d763f8cfc000000301010018dd8db00000000049454e44ae426082',
    'hex',
  );
  const mod = await visit('storymod', '/');
  const reader = await visit('storyuser', '/');
  await makeCommunity(mod, 'StoryClub');

  await mod.goto(new URL('/r/StoryClub/submit?kind=link', mod.url()).href);
  await mod.fill('.sheet [name=title]', 'Helpful guide');
  await mod.fill('.sheet [name=url]', 'https://example.test/guide');
  await mod.click('.sheet .primary');
  await mod.waitForSelector('.post.whole .outside.card');

  await mod.goto(new URL('/r/StoryClub/submit?kind=image', mod.url()).href);
  await mod.fill('.sheet [name=title]', 'Small photo');
  await mod.setInputFiles('.sheet [name=file]', {
    name: 'pixel.png',
    mimeType: 'image/png',
    buffer: png,
  });
  await mod.click('.sheet .primary');
  await mod.waitForSelector('.post.whole .photo img');

  await reader.goto(new URL('/message/compose?to=r/StoryClub', reader.url()).href);
  await reader.fill('.sheet [name=subject]', 'Need help');
  await reader.fill('.sheet [name=text]', 'Are photo posts allowed?');
  await reader.click('.sheet .primary');
  await reader.waitForLoadState('load');

  await mod.goto(new URL('/mail/all', mod.url()).href);
  await mod.locator('.mails a', { hasText: 'Need help' }).click();
  await mod.fill('.sheet [name=body]', 'Internal mod check');
  await mod.click('button[name=isInternal]');
  await mod.locator('.mails .note', { hasText: 'Internal mod check' }).waitFor();
  await mod.fill('.sheet [name=body]', 'Yes, photos are welcome.');
  await mod.click('button[name=isAuthorHidden]');
  await mod.locator('.mails .wrote', { hasText: 'Yes, photos are welcome.' }).waitFor();

  await reader.goto(new URL('/message/inbox', reader.url()).href);
  await reader.locator('.feed .wrote', { hasText: 'Yes, photos are welcome.' }).waitFor();
  assert.equal(await reader.locator('.feed .wrote', { hasText: 'Internal mod check' }).count(), 0);

  await mod.goto(new URL('/r/StoryClub/wiki/edit/index', mod.url()).href);
  await mod.fill('.sheet [name=content]', '# StoryClub\n\nFirst version.');
  await mod.fill('.sheet [name=reason]', 'first');
  await mod.click('.sheet .primary');
  await mod.locator('.wiki', { hasText: 'First version.' }).waitFor();

  await mod.goto(new URL('/r/StoryClub/wiki/edit/index', mod.url()).href);
  await mod.fill('.sheet [name=content]', '# StoryClub\n\nSecond version.');
  await mod.fill('.sheet [name=reason]', 'second');
  await mod.click('.sheet .primary');
  await mod.locator('.wiki', { hasText: 'Second version.' }).waitFor();

  await mod.goto(new URL('/r/StoryClub/wiki/revisions/index', mod.url()).href);
  await mod.locator('.people button', { hasText: 'Revert' }).first().click();
  await mod.goto(new URL('/r/StoryClub/wiki/index', mod.url()).href);
  await mod.locator('.wiki', { hasText: 'First version.' }).waitFor();

  await mod.context().close();
  await reader.context().close();
});

test('script markup renders as text, and private pages refuse other users', async () => {
  const xss = '"><script>window.__xss=1</script><img src=x onerror="window.__xss=2">';
  const author = await visit('safea', '/');
  const other = await visit('safeb', '/');
  await makeCommunity(author, 'SafeCheck');
  await author.goto(new URL('/r/SafeCheck/submit', author.url()).href);
  await author.fill('.sheet [name=title]', `${xss} مرحبا`);
  await author.fill('.sheet [name=text]', `${xss}\n\n[bad](javascript:window.__xss=3)`);
  await author.click('.sheet .primary');
  await author.waitForSelector('.post.whole');
  assert.equal(await author.evaluate(() => window.__xss), undefined);
  assert.ok((await author.locator('.post.whole h1').textContent()).includes('<script>window.__xss=1</script>'));
  assert.equal(await author.locator('a[href^="javascript:"]').count(), 0);

  for (const path of ['/user/safea/saved', '/user/safea/hidden', '/r/SafeCheck/about/edit']) {
    const reply = await other.goto(new URL(path, other.url()).href);
    assert.equal(reply.status(), 403);
  }
  const missing = await other.goto(new URL('/no-such-page', other.url()).href);
  assert.equal(missing.status(), 404);
  await author.context().close();
  await other.context().close();
});
