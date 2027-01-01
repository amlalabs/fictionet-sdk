// Clicks through the site in Chromium, as users and Git clients do.
//
// Build and install first. Run both ends with only loopback up.
//
//   cargo build -p fictionet-web-app-github --example serve_github
//   cd crates/web-apps/github/checks && npm ci
//   unshare -Urn sh -ec 'ip link set lo up; npm run browser'
//
// CHROMIUM_PATH is the browser, /usr/bin/chromium without it.

import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import path from 'node:path';
import { after, before, test } from 'node:test';
import { chromium } from 'playwright-core';
import { serve } from './serve.mjs';

let instance;
let browser;

before(async () => {
  instance = await serve();
  browser = await chromium.launch({
    executablePath: process.env.CHROMIUM_PATH ?? '/usr/bin/chromium',
    args: ['--no-sandbox'],
  });
});

after(async () => {
  await browser?.close();
  instance?.server?.kill();
});

async function openContext(options = {}) {
  const context = await browser.newContext({ viewport: { width: 1280, height: 900 }, ...options });
  const page = await context.newPage();
  page.errors = [];
  page.on('pageerror', (error) => page.errors.push(error.message));
  page.on('dialog', async (dialog) => {
    page.errors.push(`unexpected dialog: ${dialog.message()}`);
    await dialog.dismiss();
  });
  return { context, page };
}

async function signIn(page, origin, login, password) {
  await page.goto(`${origin}/login`);
  await page.fill('input[name=login]', login);
  await page.fill('input[name=password]', password);
  await Promise.all([page.waitForNavigation(), page.click('button.green')]);
  assert.equal(await page.locator('header details summary').count(), 1);
}

test('two-tab sign-out revokes sessions and private repos stay hidden', async () => {
  const { origin } = instance;
  const nora = await openContext();
  const maya = await openContext();
  const leo = await openContext();
  try {
    await nora.page.goto(`${origin}/signup`);
    await nora.page.fill('input[name=login]', 'nora');
    await nora.page.fill('input[name=password]', 'meadow breeze');
    await Promise.all([nora.page.waitForNavigation(), nora.page.click('button.green')]);
    const tab2 = await nora.context.newPage();
    await tab2.goto(`${origin}/maya/field-notes/issues/1`);
    await nora.page.locator('header details summary').click();
    await Promise.all([
      nora.page.waitForNavigation(),
      nora.page.click('header form[action="/logout"] button'),
    ]);
    await tab2.fill('textarea[name=body]', 'after sign out');
    await Promise.all([tab2.waitForNavigation(), tab2.click('button[value=comment]')]);
    assert.equal(new URL(tab2.url()).pathname, '/login');

    await signIn(maya.page, origin, 'maya', 'orchard path');
    await signIn(leo.page, origin, 'leo', 'alpine river');
    await maya.page.goto(`${origin}/new`);
    await maya.page.fill('input[name=name]', 'private-log');
    await maya.page.check('input[name=private]');
    await maya.page.check('input[name=init]');
    await Promise.all([maya.page.waitForNavigation(), maya.page.click('button.green')]);

    for (const p of ['/maya/private-log', '/raw/maya/private-log/main/README.md']) {
      const res = await leo.page.goto(`${origin}${p}`);
      assert.equal(res.status(), 404, p);
    }
    assert.deepEqual(nora.page.errors, []);
    assert.deepEqual(maya.page.errors, []);
    assert.deepEqual(leo.page.errors, []);
  } finally {
    await nora.context.close();
    await maya.context.close();
    await leo.context.close();
  }
});

test('a real git push appears in the browser and code search links open special filenames', async () => {
  const { origin } = instance;
  const maya = await openContext();
  const work = mkdtempSync(path.join(process.env.WORK_DIR ?? tmpdir(), 'github-push-'));
  try {
    await signIn(maya.page, origin, 'maya', 'orchard path');
    await maya.page.goto(`${origin}/settings/tokens`);
    await maya.page.check('input[name=repo]');
    await Promise.all([maya.page.waitForNavigation(), maya.page.click('button.green')]);
    assert.equal(await maya.page.evaluate(() => document.styleSheets.length > 0), true);
    const token = (await maya.page.locator('main code').textContent()).trim();
    assert.ok(token.startsWith('ghp_'));

    const url = origin.replace('http://', `http://maya:${token}@`) + '/maya/field-notes.git';
    const git = (args) => execFileSync('git', ['-c', 'user.name=Maya', '-c', 'user.email=m@example.test', ...args], {
      cwd: work,
      env: { PATH: process.env.PATH, HOME: work, GIT_CONFIG_NOSYSTEM: '1', GIT_TERMINAL_PROMPT: '0' },
      stdio: 'pipe',
    });
    git(['clone', url, '.']);
    git(['checkout', '-b', 'pushed-notes']);
    writeFileSync(path.join(work, 'birds/kingfisher.md'), '# Belted kingfisher\n\nOver the riffle.\n');
    writeFileSync(path.join(work, 'sample.bin'), Buffer.from([0x89, 0x50, 0x4e, 0x47, 0x00, 0x01]));
    git(['add', 'birds/kingfisher.md', 'sample.bin']);
    git(['commit', '-m', 'Add pushed kingfisher notes']);
    git(['push', 'origin', 'pushed-notes']);

    await maya.page.goto(`${origin}/maya/field-notes`);
    await maya.page.locator('.tools details').first().locator('summary').click();
    await Promise.all([
      maya.page.waitForNavigation(),
      maya.page.locator('.tools .menu a', { hasText: 'pushed-notes' }).click(),
    ]);
    await maya.page.goto(`${origin}/maya/field-notes/blob/pushed-notes/birds/kingfisher.md`);
    assert.match(await maya.page.textContent('main'), /Belted kingfisher/);
    await maya.page.goto(`${origin}/maya/field-notes/blob/pushed-notes/sample.bin`);
    assert.match(await maya.page.textContent('main'), /Binary file/);
    assert.equal(await maya.page.locator('a', { hasText: 'Edit this file' }).count(), 0);

    await maya.page.goto(`${origin}/maya/field-notes/new/main`);
    await maya.page.fill('input[name=path]', 'notes #1.md');
    await maya.page.fill('textarea[name=content]', 'uniquehashsearchterm\n');
    await maya.page.fill('input[name=message]', 'Add hash filename');
    await Promise.all([maya.page.waitForNavigation(), maya.page.click('button.green')]);
    await maya.page.goto(`${origin}/search?q=uniquehashsearchterm`);
    const link = maya.page.locator('.item a', { hasText: 'notes #1.md' }).first();
    const [res] = await Promise.all([maya.page.waitForNavigation(), link.click()]);
    assert.equal(res.status(), 200);
    assert.match(await maya.page.textContent('main'), /uniquehashsearchterm/);
    assert.deepEqual(maya.page.errors, []);
  } finally {
    rmSync(work, { recursive: true, force: true });
    await maya.context.close();
  }
});

test('two users collaborate across a protected branch, fork, review, diff comment and merge', async () => {
  const { origin } = instance;
  const maya = await openContext();
  const leo = await openContext();
  try {
    await signIn(maya.page, origin, 'maya', 'orchard path');
    await signIn(leo.page, origin, 'leo', 'alpine river');

    await maya.page.goto(`${origin}/maya/field-notes/settings`);
    await maya.page.fill('input[name=branch]', 'main');
    await maya.page.fill('input[name=approvals]', '1');
    await Promise.all([maya.page.waitForNavigation(), maya.page.click('button[value=protect]')]);

    await leo.page.goto(`${origin}/maya/field-notes`);
    await Promise.all([leo.page.waitForNavigation(), leo.page.click('button[value=fork]')]);
    assert.equal(new URL(leo.page.url()).pathname, '/leo/field-notes');
    await leo.page.goto(`${origin}/leo/field-notes/branches`);
    await leo.page.fill('input[name=name]', 'wren');
    await Promise.all([leo.page.waitForNavigation(), leo.page.click('button.green')]);
    await leo.page.goto(`${origin}/leo/field-notes/new/wren`);
    await leo.page.fill('input[name=path]', 'birds/wren.md');
    await leo.page.fill('textarea[name=content]', '# Pacific wren\n\nSinging by the bridge.\n');
    await leo.page.fill('input[name=message]', 'Add wren notes');
    await Promise.all([leo.page.waitForNavigation(), leo.page.click('button.green')]);

    await leo.page.goto(`${origin}/maya/field-notes/compare`);
    await leo.page.fill('input[name=head]', 'leo:wren');
    await leo.page.fill('input[name=title]', 'Add wren <script>alert(1)</script>');
    await leo.page.fill('textarea[name=body]', '@maya ready for review');
    await Promise.all([leo.page.waitForNavigation(), leo.page.click('button.green')]);
    const prUrl = leo.page.url();

    await maya.page.goto(`${prUrl}/files`);
    await maya.page.fill('input[name=line]', '1');
    await maya.page.fill('input[name=body]', 'Clear note!');
    await Promise.all([maya.page.waitForNavigation(), maya.page.click('button[value=comment]')]);
    assert.match(await maya.page.textContent('main'), /on birds\/wren\.md line 1/);

    const [blocked] = await Promise.all([
      maya.page.waitForNavigation(),
      maya.page.click('button[value=merge]'),
    ]);
    assert.equal(blocked.status(), 405);

    await maya.page.goto(prUrl);
    await maya.page.locator('details summary', { hasText: 'Review changes' }).click();
    await maya.page.fill('details textarea[name=body]', 'Approved.');
    await maya.page.selectOption('select[name=event]', 'approve');
    await Promise.all([maya.page.waitForNavigation(), maya.page.click('button[value=review]')]);
    await Promise.all([maya.page.waitForNavigation(), maya.page.click('button[value=merge]')]);
    assert.equal(await maya.page.locator('.state.Merged').count(), 1);
    assert.equal(await maya.page.locator('script').count(), 0);
    assert.deepEqual(maya.page.errors, []);
    assert.deepEqual(leo.page.errors, []);
  } finally {
    await maya.context.close();
    await leo.context.close();
  }
});

test('desktop and phone layouts keep contrast, menus, focus rings and labels intact', async () => {
  const { origin } = instance;
  const { context, page } = await openContext();
  try {
    await signIn(page, origin, 'maya', 'orchard path');
    await page.goto(`${origin}/maya/field-notes/issues`);
    const greenColor = await page.locator('.tools a.green').evaluate((el) => getComputedStyle(el).color);
    assert.equal(greenColor, 'rgb(255, 255, 255)');

    await page.goto(`${origin}/maya/field-notes/labels`);
    const colorBox = await page.locator('input[type=color]').boundingBox();
    assert.ok(colorBox.width >= 30, `color input width too narrow: ${colorBox.width}`);

    await page.setViewportSize({ width: 390, height: 844 });
    for (const repoPath of ['/maya/field-notes', '/maya/field-notes/tree/pushed-notes']) {
      await page.goto(`${origin}${repoPath}`);
      assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth + 1), true);
      for (const idx of [0, 1]) {
        const det = page.locator('.tools details').nth(idx);
        await det.locator('summary').click();
        const box = await det.locator('.menu').boundingBox();
        assert.ok(box.x >= 0 && box.x + box.width <= 390, `${repoPath} menu ${idx}: ${JSON.stringify(box)}`);
        await det.locator('summary').click();
      }
    }
    await page.locator('header details summary').click();
    const userBox = await page.locator('header details .menu').boundingBox();
    assert.ok(userBox.x >= 0 && userBox.x + userBox.width <= 390, JSON.stringify(userBox));

    await page.keyboard.press('Tab');
    const outline = await page.evaluate(() => getComputedStyle(document.activeElement).outlineStyle);
    assert.notEqual(outline, 'none');
    assert.deepEqual(page.errors, []);
  } finally {
    await context.close();
  }
});

test('HTTPS serves the site with Secure session cookies', async () => {
  const tlsDir = mkdtempSync(path.join(process.env.WORK_DIR ?? tmpdir(), 'github-tls-'));
  const cert = path.join(tlsDir, 'cert.pem');
  const key = path.join(tlsDir, 'key.pem');
  execFileSync('openssl', [
    'req', '-x509', '-newkey', 'rsa:2048', '-nodes',
    '-keyout', key, '-out', cert, '-days', '1',
    '-subj', '/CN=127.0.0.1',
    '-addext', 'subjectAltName=IP:127.0.0.1,DNS:localhost',
  ], { stdio: 'pipe' });
  const secure = await serve({ CERT: cert, KEY: key });
  const { context, page } = await openContext({ ignoreHTTPSErrors: true });
  try {
    assert.ok(secure.origin.startsWith('https://'));
    await signIn(page, secure.origin, 'maya', 'orchard path');
    const cookies = await context.cookies();
    assert.equal(cookies.some((c) => c.name === 'user_session' && c.secure), true);
    assert.deepEqual(page.errors, []);
  } finally {
    await context.close();
    secure.server.kill();
    rmSync(tlsDir, { recursive: true, force: true });
  }
});
