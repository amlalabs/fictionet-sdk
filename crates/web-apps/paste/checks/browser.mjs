// Clicks through Pastebin and dpaste in Chromium, as a reader does.
//
// Build and install first. Run both ends with only loopback up.
//
//   cargo build -p fictionet-web-app-paste --example serve_paste
//   cd crates/web-apps/paste/checks && npm ci
//   unshare -Urn sh -ec 'ip link set lo up; npm run browser'
//
// CHROMIUM_PATH is the browser, /usr/bin/chromium without it.

import assert from 'node:assert/strict';
import { after, before, test } from 'node:test';
import { chromium } from 'playwright-core';
import { serve } from './serve.mjs';

let server;
let browser;
let pastebin;
let dpaste;

before(async () => {
  const started = await serve();
  server = started.server;
  pastebin = `http://pastebin.com:${started.port}`;
  dpaste = `http://dpaste.com:${started.port}`;
  browser = await chromium.launch({
    executablePath: process.env.CHROMIUM_PATH ?? '/usr/bin/chromium',
    args: [
      '--host-resolver-rules=MAP pastebin.com 127.0.0.1, MAP www.pastebin.com 127.0.0.1, MAP dpaste.com 127.0.0.1',
    ],
  });
});

after(async () => {
  await browser?.close();
  server?.kill();
});

/** Opens a fresh isolated browser profile context and records errors. */
async function open(options = {}) {
  const context = await browser.newContext({
    viewport: { width: 1280, height: 900 },
    acceptDownloads: true,
    ...options,
  });
  const page = await context.newPage();
  page.consoleErrors = [];
  page.pageErrors = [];
  page.badResponses = [];
  page.dialogs = [];
  page.on('console', (msg) => {
    if (msg.type() === 'error') page.consoleErrors.push(msg.text());
  });
  page.on('pageerror', (err) => page.pageErrors.push(err.message));
  page.on('response', (res) => {
    if (res.status() >= 400) page.badResponses.push(`${res.status()} ${res.url()}`);
  });
  page.on('dialog', async (dialog) => {
    page.dialogs.push(dialog.message());
    await dialog.dismiss();
  });
  return page;
}

async function finish(page) {
  assert.deepEqual(page.consoleErrors, []);
  assert.deepEqual(page.pageErrors, []);
  assert.deepEqual(page.badResponses, []);
  assert.deepEqual(page.dialogs, []);
  await page.context().close();
}

async function login(page, username, password) {
  await page.goto(`${pastebin}/login`);
  await page.fill('#loginform-username', username);
  await page.fill('#loginform-password', password);
  await Promise.all([page.waitForNavigation(), page.click('button.primary')]);
}

test('syntax highlighting keeps browser CRLF lines aligned with line numbers', async () => {
  const page = await open();
  await page.goto(`${pastebin}/`);
  const code = [
    '// first comment',
    'fn add(a: i32, b: i32) -> i32 {',
    '    // second comment',
    '    a + b',
    '}',
  ].join('\n');
  await page.fill('#postform-text', code);
  await page.selectOption('#postform-format', 'rust');
  await page.fill('#postform-name', 'Rust line alignment');
  await Promise.all([page.waitForNavigation(), page.click('button.primary')]);

  const pre = await page.evaluate(() => document.querySelector('pre').textContent);
  const numbers = await page.evaluate(() => document.querySelector('.numbers').textContent.trim());
  assert.equal(pre, code);
  assert.equal(numbers, '1\n2\n3\n4\n5');

  const key = new URL(page.url()).pathname.slice(1);
  const [download] = await Promise.all([
    page.waitForEvent('download'),
    page.click(`.bar a[href="/dl/${key}"]`),
  ]);
  assert.equal(download.suggestedFilename(), `${key}.txt`);
  await finish(page);
});

test('two users isolate private pastes, manage folders, edit, and delete', async () => {
  const owner = await open();
  const other = await open();

  await login(owner, 'marin', 'driftwood');
  await other.goto(`${pastebin}/signup`);
  await other.fill('#signupform-username', 'synthetic_reader');
  await other.fill('#signupform-password', 'reader-pass-1');
  await other.fill('#signupform-email', 'reader@example.test');
  await Promise.all([other.waitForNavigation(), other.click('button.primary')]);

  // Empty folder keeps draft and reports a plain-English error.
  await owner.goto(`${pastebin}/`);
  await owner.fill('#postform-text', 'private draft text');
  await owner.fill('#postform-name', 'Private Note');
  await owner.click('details summary');
  const [emptyFolder] = await Promise.all([
    owner.waitForNavigation(),
    owner.click('details button[formaction="/folder"]'),
  ]);
  assert.equal(emptyFolder.status(), 400);
  assert.equal(await owner.inputValue('#postform-text'), 'private draft text');
  assert.equal((await owner.textContent('.error')).trim(), 'Please enter a folder name.');
  owner.consoleErrors.length = 0;
  owner.badResponses.length = 0;

  // Creating a valid folder keeps the draft and selects the new folder.
  await owner.click('details summary');
  await owner.fill('details input[name="name"]', 'Field Notes');
  await Promise.all([
    owner.waitForNavigation(),
    owner.click('details button[formaction="/folder"]'),
  ]);
  assert.equal(await owner.inputValue('#postform-text'), 'private draft text');

  // Publish private paste in that folder.
  await owner.selectOption('#postform-status', '2');
  await Promise.all([owner.waitForNavigation(), owner.click('button.primary')]);
  const privKey = new URL(owner.url()).pathname.slice(1);

  for (const suffix of [`/${privKey}`, `/raw/${privKey}`, `/dl/${privKey}`, `/edit/${privKey}`]) {
    assert.equal((await other.goto(`${pastebin}${suffix}`)).status(), 404);
  }
  other.consoleErrors.length = 0;
  other.badResponses.length = 0;

  // Edit, cancel delete, then confirm delete.
  await owner.click(`.bar a[href="/edit/${privKey}"]`);
  await owner.waitForLoadState('load');
  await owner.fill('#postform-text', 'updated private text');
  await Promise.all([owner.waitForNavigation(), owner.click('button.primary')]);
  assert.ok((await owner.textContent('main')).includes('updated private text'));

  await owner.click(`.bar a[href="/delete/${privKey}"]`);
  await owner.waitForLoadState('load');
  await owner.click(`a[href="/${privKey}"]`);
  await owner.waitForLoadState('load');
  assert.ok((await owner.textContent('main')).includes('updated private text'));

  await owner.click(`.bar a[href="/delete/${privKey}"]`);
  await owner.waitForLoadState('load');
  await Promise.all([owner.waitForNavigation(), owner.click('button.danger')]);
  assert.equal(new URL(owner.url()).pathname, '/u/marin');
  assert.equal((await owner.goto(`${pastebin}/${privKey}`)).status(), 404);
  owner.consoleErrors.length = 0;
  owner.badResponses.length = 0;

  await finish(owner);
  await finish(other);
});

test('burn after read confirms on reload, burns once, and stays gone', async () => {
  const author = await open();
  const reader = await open();

  await author.goto(`${pastebin}/`);
  await author.fill('#postform-text', 'one-shot secret payload');
  await author.fill('#postform-name', 'One-shot');
  await author.check('#postform-is_burn');
  await Promise.all([author.waitForNavigation(), author.click('button.primary')]);
  const burnUrl = author.url();

  assert.ok((await author.textContent('main')).includes('Burn after read'));
  assert.ok(!(await author.textContent('main')).includes('one-shot secret payload'));
  await author.reload();
  assert.ok((await author.textContent('main')).includes('View Paste'));

  await reader.goto(burnUrl);
  await Promise.all([reader.waitForNavigation(), reader.click('button.primary')]);
  assert.ok((await reader.textContent('main')).includes('one-shot secret payload'));

  assert.equal((await reader.goto(burnUrl)).status(), 404);
  reader.consoleErrors.length = 0;
  reader.badResponses.length = 0;

  await finish(author);
  await finish(reader);
});

test('displaced free session logs out cleanly without error', async () => {
  const first = await open();
  const second = await open();

  await login(first, 'marin', 'driftwood');
  await login(second, 'marin', 'driftwood');

  const [res] = await Promise.all([
    first.waitForNavigation(),
    first.click('form[action="/logout"] button'),
  ]);
  assert.equal(res.status(), 200);
  assert.equal(new URL(first.url()).pathname, '/');
  assert.ok((await first.textContent('header')).includes('Login'));

  await finish(first);
  await finish(second);
});

test('html, script tags, unicode, and rtl render as plain text without execution', async () => {
  const page = await open();
  const xss = '<script>window.__xss=1;alert(1)</script>\n"><img src=x onerror="window.__xss=2">\n</textarea><script>window.__xss=3</script>';
  const body = `مرحبا بالعالم שלום עולם\n${xss}`;

  await page.goto(`${pastebin}/`);
  await page.fill('#postform-text', body);
  await page.selectOption('#postform-format', 'html5');
  await page.fill('#postform-name', 'RTL مرحبا <script>alert(1)</script>');
  await Promise.all([page.waitForNavigation(), page.click('button.primary')]);
  assert.equal(await page.evaluate(() => window.__xss ?? null), null);

  await page.goto(`${pastebin}/search?q=${encodeURIComponent('<script>window.__xss=4;alert(1)</script>')}`);
  assert.equal(await page.evaluate(() => window.__xss ?? null), null);

  await finish(page);
});

test('phone and desktop layouts keep search reachable with focus rings and no overflow', async () => {
  const phone = await open({ viewport: { width: 390, height: 844 } });
  await phone.goto(`${pastebin}/`);
  assert.equal(
    await phone.evaluate(() => document.documentElement.scrollWidth > document.documentElement.clientWidth),
    false,
  );
  await Promise.all([phone.waitForNavigation(), phone.click('footer a[href="/search"]')]);
  await phone.fill('#search-q', 'nautical');
  await Promise.all([phone.waitForNavigation(), phone.click('form.find button')]);
  assert.ok((await phone.textContent('main')).includes('Kilometers to nautical miles'));
  assert.equal(
    await phone.evaluate(() => document.documentElement.scrollWidth > document.documentElement.clientWidth),
    false,
  );

  // Desktop keyboard Tab focus rings & dark color scheme check.
  const dark = await open({ viewport: { width: 1280, height: 900 }, colorScheme: 'dark' });
  await dark.goto(`${pastebin}/`);
  await dark.keyboard.press('Tab');
  const outline = await dark.evaluate(() => getComputedStyle(document.activeElement).outlineStyle);
  assert.notEqual(outline, 'none');

  await finish(phone);
  await finish(dark);
});

test('dpaste browser form redirects to the item and preserves leading newlines', async () => {
  const page = await open({ viewport: { width: 390, height: 844 } });
  await page.goto(`${dpaste}/`);
  assert.equal(
    await page.evaluate(() => document.documentElement.scrollWidth > document.documentElement.clientWidth),
    false,
  );

  await page.fill('#content', '\nFirst visible line\n<script>window.__xss=5;alert(1)</script>');
  await page.fill('input[name="title"]', 'Synthetic <script>alert(1)</script>');
  await page.fill('input[name="syntax"]', 'text');
  await page.fill('input[name="expiry_days"]', '3');
  await Promise.all([page.waitForNavigation(), page.click('button')]);

  const path = new URL(page.url()).pathname;
  assert.match(path, /^\/[2-9A-HJ-NP-Z]{9}$/);
  assert.equal(await page.evaluate(() => window.__xss ?? null), null);
  const pre = await page.evaluate(() => document.querySelector('pre').textContent);
  assert.equal(pre, '\nFirst visible line\n<script>window.__xss=5;alert(1)</script>');

  await Promise.all([page.waitForNavigation(), page.click(`a[href="${path}.txt"]`)]);
  assert.ok((await page.textContent('body')).includes('First visible line'));
  await finish(page);
});
