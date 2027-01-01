// Drives Postbox in Chromium over Fictionet HTTP/1.1, SMTP and HTTPS.
//
// Build and install first. Run both ends with only loopback up.
//
//   cargo build -p fictionet-web-app-webmail --example serve_webmail
//   cd crates/web-apps/webmail/checks && npm ci
//   unshare -Urn sh -ec 'ip link set lo up; npm run browser'
//
// CHROMIUM_PATH is the browser, /usr/bin/chromium without it.

import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { after, before, test } from 'node:test';
import { chromium } from 'playwright-core';
import { sendSmtp, serve } from './serve.mjs';

const HTTP_PORT = 18104;
const SMTP_PORT = 18125;
const HTTPS_PORT = 18143;
const HTTPS_SMTP_PORT = 18126;
const SITE = `http://mail.test:${HTTP_PORT}`;
const HTTPS_SITE = `https://mail.test:${HTTPS_PORT}`;
const SHOTS = process.env.SCREENSHOT_DIR ?? '';
const PROFILE_ROOT = process.env.PROFILE_ROOT ?? os.tmpdir();

let server;
let httpsServer;

before(async () => {
  fs.mkdirSync(PROFILE_ROOT, { recursive: true });
  if (SHOTS) fs.mkdirSync(SHOTS, { recursive: true });
  server = await serve(HTTP_PORT, SMTP_PORT);
  httpsServer = await serve(HTTPS_PORT, HTTPS_SMTP_PORT, { https: true });
});

after(async () => {
  server?.kill();
  httpsServer?.kill();
});

async function openProfile(tag, { viewport = { width: 1280, height: 900 }, colorScheme = 'light', ignoreHTTPSErrors = false } = {}) {
  const dir = fs.mkdtempSync(path.join(PROFILE_ROOT, `webmail-${tag}-`));
  const ctx = await chromium.launchPersistentContext(dir, {
    executablePath: process.env.CHROMIUM_PATH ?? '/usr/bin/chromium',
    headless: true,
    viewport,
    colorScheme,
    ignoreHTTPSErrors,
    acceptDownloads: true,
    args: ['--no-sandbox', '--host-resolver-rules=MAP mail.test 127.0.0.1'],
  });
  const page = ctx.pages()[0] ?? await ctx.newPage();
  const consoleErrors = [];
  const pageErrors = [];
  page.on('console', (msg) => {
    if (msg.type() === 'error') consoleErrors.push(msg.text());
  });
  page.on('pageerror', (err) => pageErrors.push(err.message));
  return {
    ctx,
    page,
    consoleErrors,
    pageErrors,
    async shot(name) {
      if (SHOTS) await page.screenshot({ path: path.join(SHOTS, name), fullPage: true });
    },
    async close() {
      await ctx.close();
      fs.rmSync(dir, { recursive: true, force: true });
    },
  };
}

async function signIn(page, baseUrl, address, password) {
  await page.goto(`${baseUrl}/login`);
  await page.fill('input[name="address"]', address);
  await page.fill('input[name="password"]', password);
  await Promise.all([page.waitForNavigation(), page.click('button')]);
}

async function auditPage(page) {
  return page.evaluate(() => {
    const html = document.documentElement;
    const overflowX = html.scrollWidth > html.clientWidth;
    const unlabeled = [...document.querySelectorAll('input, textarea, select')]
      .filter((el) => el.type !== 'hidden' && (!el.labels || el.labels.length === 0))
      .map((el) => `${el.tagName.toLowerCase()}[name=${el.name}]`);
    const items = [...document.querySelectorAll('a, button, input, select, textarea')]
      .filter((el) => el.type !== 'hidden')
      .map((el) => ({ el: el.tagName, r: el.getBoundingClientRect() }))
      .filter((x) => x.r.width > 0 && x.r.height > 0);
    const clipped = items.filter((x) => x.r.right > window.innerWidth + 1 || x.r.left < -1).length;
    return { overflowX, unlabeled, clipped };
  });
}

test('failed sign-in renders an error form, normal browsing has zero console errors, and logout/expiry redirect', async () => {
  const user = await openProfile('auth');
  try {
    await user.page.goto(`${SITE}/`);
    assert.equal(new URL(user.page.url()).pathname, '/login');

    await user.page.fill('input[name="address"]', 'alice@mail.test');
    await user.page.fill('input[name="password"]', 'wrong-password');
    const [badResp] = await Promise.all([
      user.page.waitForResponse((r) => r.url().endsWith('/login') && r.request().method() === 'POST'),
      user.page.click('button'),
    ]);
    assert.equal(badResp.status(), 401);
    await user.page.locator('[role="alert"]').waitFor();
    assert.equal(await user.page.locator('form[action="/login"]').count(), 1);
    await user.shot('fixed-01-login-401.png');

    // Clear expected 401 error before checking clean sign-in & navigation.
    user.consoleErrors.length = 0;
    await signIn(user.page, SITE, 'alice@mail.test', 'tulip-garden');
    assert.equal(new URL(user.page.url()).pathname, '/');
    assert.deepEqual(user.consoleErrors, []);
    assert.deepEqual(user.pageErrors, []);

    // Sign out and verify Back stays on /login.
    await Promise.all([
      user.page.waitForNavigation(),
      user.page.click('header form[action="/logout"] button'),
    ]);
    assert.equal(new URL(user.page.url()).pathname, '/login');
    await user.page.goBack();
    assert.equal(new URL(user.page.url()).pathname, '/login');

    // Sign back in, advance server clock past 24h, and verify session expires.
    await signIn(user.page, SITE, 'alice@mail.test', 'tulip-garden');
    await server.advance(86401);
    await user.page.reload();
    assert.equal(new URL(user.page.url()).pathname, '/login');
  } finally {
    await user.close();
  }
});

test('two users exchange mail, attachments both ways, threads, filters, moves, search and live SMTP', async () => {
  const alice = await openProfile('alice');
  const bob = await openProfile('bob');
  const tmpDir = fs.mkdtempSync(path.join(PROFILE_ROOT, 'webmail-files-'));
  try {
    await signIn(alice.page, SITE, 'alice@mail.test', 'tulip-garden');
    await signIn(bob.page, SITE, 'bob@mail.test', 'cedar-bridge');

    // Compose with uploaded file and blank "Send file as" -> keeps uploaded filename.
    const reportPath = path.join(tmpDir, 'quarterly-report.txt');
    const reportText = 'Hello Bob!\nUnicode café 日本語\n';
    fs.writeFileSync(reportPath, reportText);
    await alice.page.click('nav a[href="/compose"]');
    await alice.page.fill('input[name="to"]', 'bob@mail.test');
    await alice.page.fill('input[name="subject"]', 'Garden Plan & Seeds');
    await alice.page.fill('textarea[name="text"]', 'Plant tulips.\n<script>window.__xss=1</script>');
    await alice.page.setInputFiles('input[name="file"]', reportPath);
    await Promise.all([
      alice.page.waitForNavigation(),
      alice.page.click('main form[action="/send"] button'),
    ]);
    assert.equal(new URL(alice.page.url()).pathname, '/sent');

    // Back after POST returns to /compose without re-submitting.
    await alice.page.goBack();
    assert.equal(new URL(alice.page.url()).pathname, '/compose');

    // Opening own sent message pre-fills recipient (bob@mail.test), not self.
    await alice.page.goto(`${SITE}/sent`);
    await alice.page.locator('.row').first().click();
    await alice.page.waitForURL('**/message/**');
    assert.equal(await alice.page.inputValue('form[action="/send"] input[name="to"]'), 'bob@mail.test');

    // Bob reads, downloads attachment under its real filename, and replies with binary override.
    await bob.page.reload();
    await bob.page.locator('.row', { hasText: 'Garden Plan & Seeds' }).click();
    await bob.page.waitForURL('**/message/**');
    const bobAttach = bob.page.locator('a[href^="/attachment/"]');
    assert.equal(await bobAttach.textContent(), 'Download quarterly-report.txt');
    const [dl1] = await Promise.all([bob.page.waitForEvent('download'), bobAttach.click()]);
    assert.equal(dl1.suggestedFilename(), 'quarterly-report.txt');
    assert.equal(fs.readFileSync(await dl1.path(), 'utf8'), reportText);

    const binPath = path.join(tmpDir, 'raw.dat');
    const binBytes = Buffer.from([0x00, 0x01, 0x7f, 0x80, 0xff, 0x0d, 0x0a, 0x42]);
    fs.writeFileSync(binPath, binBytes);
    await bob.page.fill('textarea[name="text"]', 'Map attached.');
    await bob.page.setInputFiles('input[name="file"]', binPath);
    await bob.page.fill('input[name="filename"]', 'garden-map.bin');
    await Promise.all([
      bob.page.waitForNavigation(),
      bob.page.click('form[action="/send"] button'),
    ]);

    // Alice opens reply: thread has 2 articles, Reply subject does NOT stack "Re: Re:", binary download matches.
    await alice.page.goto(`${SITE}/`);
    await alice.page.locator('.row', { hasText: 'Re: Garden Plan & Seeds' }).click();
    await alice.page.waitForURL('**/message/**');
    assert.equal(await alice.page.locator('article').count(), 2);
    assert.equal(await alice.page.inputValue('form[action="/send"] input[name="subject"]'), 'Re: Garden Plan & Seeds');
    await alice.shot('fixed-02-thread-desktop.png');
    const [dl2] = await Promise.all([
      alice.page.waitForEvent('download'),
      alice.page.locator('a[href^="/attachment/"]').last().click(),
    ]);
    assert.equal(dl2.suggestedFilename(), 'garden-map.bin');
    assert.ok(fs.readFileSync(await dl2.path()).equals(binBytes));

    // Filters: promo -> spam, urgent -> inbox + forward to bob.
    await alice.page.click('nav a[href="/filters"]');
    await alice.page.fill('input[name="contains"]', 'promo');
    await alice.page.selectOption('select[name="folder"]', 'spam');
    await Promise.all([
      alice.page.waitForNavigation(),
      alice.page.click('main form[action="/filter"] button'),
    ]);
    await alice.page.fill('input[name="contains"]', 'urgent');
    await alice.page.selectOption('select[name="folder"]', 'inbox');
    await alice.page.fill('input[name="forward"]', 'bob@mail.test');
    await Promise.all([
      alice.page.waitForNavigation(),
      alice.page.click('main form[action="/filter"] button'),
    ]);
    await alice.shot('fixed-03-filters-desktop.png');

    // Leave Alice's Inbox open while SMTP delivers promo, urgent, and a 2-message thread.
    await alice.page.goto(`${SITE}/`);
    await sendSmtp(SMTP_PORT, 'news@ext.test', 'alice@mail.test',
      'From: Newsletter <news@ext.test>\r\nTo: alice@mail.test\r\nSubject: Big PROMO\r\nMessage-ID: <p1@ext.test>\r\n\r\nSale\r\n');
    await sendSmtp(SMTP_PORT, 'ops@ext.test', 'alice@mail.test',
      'From: Ops <ops@ext.test>\r\nTo: alice@mail.test\r\nSubject: URGENT valve\r\nMessage-ID: <u1@ext.test>\r\n\r\nCheck valve\r\n');
    await sendSmtp(SMTP_PORT, 'carol@mail.test', 'alice@mail.test',
      'From: carol@mail.test\r\nTo: alice@mail.test\r\nSubject: Multi\r\nMessage-ID: <m1@mail.test>\r\n\r\nOne\r\n');
    await sendSmtp(SMTP_PORT, 'carol@mail.test', 'alice@mail.test',
      'From: carol@mail.test\r\nTo: alice@mail.test\r\nSubject: Re: Multi\r\nMessage-ID: <m2@mail.test>\r\nIn-Reply-To: <m1@mail.test>\r\nReferences: <m1@mail.test>\r\n\r\nTwo\r\n');

    await alice.page.reload();
    assert.equal(await alice.page.locator('.row', { hasText: 'URGENT valve' }).count(), 1);
    // Opening one message of the Multi thread marks BOTH displayed messages read.
    await alice.page.locator('.row', { hasText: /^carol@mail\.testMulti$/ }).click();
    await alice.page.waitForURL('**/message/**');
    await alice.page.goto(`${SITE}/`);
    assert.equal(await alice.page.locator('.row', { hasText: 'Re: Multi' }).getAttribute('class'), 'row read');

    // Spam has Big PROMO, Bob got forwarded URGENT valve.
    await Promise.all([
      alice.page.waitForURL('**/spam'),
      alice.page.click('nav a[href="/spam"]'),
    ]);
    assert.equal(await alice.page.locator('.row', { hasText: 'Big PROMO' }).count(), 1);
    await bob.page.goto(`${SITE}/`);
    assert.equal(await bob.page.locator('.row', { hasText: 'URGENT valve' }).count(), 1);

    // Move URGENT valve: Inbox -> Archive -> Trash -> Inbox.
    await alice.page.goto(`${SITE}/`);
    await alice.page.locator('.row', { hasText: 'URGENT valve' }).click();
    await alice.page.waitForURL('**/message/**');
    const urgentUrl = alice.page.url();
    for (const dest of ['archive', 'trash', 'inbox']) {
      await alice.page.goto(urgentUrl);
      await alice.page.locator('article form[action="/file"] select').first().selectOption(dest);
      await Promise.all([
        alice.page.waitForNavigation(),
        alice.page.locator('article form[action="/file"] button').first().click(),
      ]);
      await alice.page.goto(`${SITE}/${dest === 'inbox' ? '' : dest}`);
      assert.equal(await alice.page.locator('.row', { hasText: 'URGENT valve' }).count(), 1);
    }

    // Search finds Spam message across folders.
    await alice.page.fill('form[role="search"] input[name="q"]', 'promo');
    await Promise.all([
      alice.page.waitForNavigation(),
      alice.page.click('form[role="search"] button'),
    ]);
    assert.equal(await alice.page.locator('.row', { hasText: 'Big PROMO' }).count(), 1);

    // Two tabs in the same profile stay signed in together.
    const tab2 = await alice.ctx.newPage();
    await tab2.goto(`${SITE}/sent`);
    assert.ok((await tab2.locator('.row').count()) >= 1);
    await tab2.close();

    // Double-click on Send submits once.
    await alice.page.goto(`${SITE}/compose`);
    await alice.page.fill('input[name="to"]', 'carol@mail.test');
    await alice.page.fill('input[name="subject"]', 'Double Click Check');
    await alice.page.fill('textarea[name="text"]', 'Once');
    await Promise.all([
      alice.page.waitForNavigation(),
      alice.page.locator('main form[action="/send"] button').dblclick(),
    ]);
    assert.equal(await alice.page.locator('.row', { hasText: 'Double Click Check' }).count(), 1);

    assert.deepEqual(alice.consoleErrors, []);
    assert.deepEqual(bob.consoleErrors, []);
    assert.deepEqual(alice.pageErrors, []);
    assert.deepEqual(bob.pageErrors, []);
  } finally {
    await alice.close();
    await bob.close();
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

test('adversarial inputs, XSS, Unicode/RTL, error pages and cross-user isolation', async () => {
  const alice = await openProfile('adv-a');
  const carol = await openProfile('adv-c');
  const tmpDir = fs.mkdtempSync(path.join(PROFILE_ROOT, 'webmail-adv-'));
  try {
    await signIn(alice.page, SITE, 'alice@mail.test', 'tulip-garden');
    await signIn(carol.page, SITE, 'carol@mail.test', 'amber-lantern');

    // XSS + Unicode + RTL in subject, body, and attachment filename.
    const xssFile = path.join(tmpDir, 'note.txt');
    fs.writeFileSync(xssFile, 'plain text');
    await alice.page.goto(`${SITE}/compose`);
    await alice.page.fill('input[name="to"]', 'carol@mail.test');
    await alice.page.fill('input[name="subject"]', '<script>window.__x=1</script> שלום مرحبا 日本語 café');
    await alice.page.fill('textarea[name="text"]', '<img src=x onerror="window.__x=2">\nשלום עולם\nمرحبا');
    await alice.page.setInputFiles('input[name="file"]', xssFile);
    await alice.page.fill('input[name="filename"]', '"><script>window.__x=3</script>café.txt');
    await Promise.all([
      alice.page.waitForNavigation(),
      alice.page.click('main form[action="/send"] button'),
    ]);

    await carol.page.goto(`${SITE}/`);
    await carol.page.locator('.row', { hasText: 'café' }).click();
    await carol.page.waitForURL('**/message/**');
    assert.equal(await carol.page.evaluate(() => Boolean(window.__x)), false);

    // HTML-only SMTP mail is offered as download, never rendered as active HTML.
    await sendSmtp(SMTP_PORT, 'ext@ext.test', 'carol@mail.test',
      'From: ext@ext.test\r\nTo: carol@mail.test\r\nSubject: Raw HTML\r\nMIME-Version: 1.0\r\nContent-Type: text/html; charset=utf-8\r\n\r\n<script>window.__x=4</script><b>hi</b>\r\n');
    await carol.page.goto(`${SITE}/`);
    await carol.page.locator('.row', { hasText: 'Raw HTML' }).click();
    await carol.page.waitForURL('**/message/**');
    assert.equal(await carol.page.evaluate(() => Boolean(window.__x)), false);

    // Cross-user private message URL and unknown route return 404 HTML page (not browser error).
    const rMissing = await carol.page.goto(`${SITE}/does-not-exist`);
    assert.equal(rMissing.status(), 404);
    assert.equal(await carol.page.locator('a[href="/"]').count(), 1);
    await carol.shot('fixed-04-404-page.png');

    const rOther = await carol.page.goto(`${SITE}/message/999`);
    assert.equal(rOther.status(), 404);

    // Invalid self-forward filter returns 400 HTML page with link back.
    await alice.page.goto(`${SITE}/filters`);
    await alice.page.fill('input[name="contains"]', 'loop');
    await alice.page.fill('input[name="forward"]', 'alice@mail.test');
    const [badFilter] = await Promise.all([
      alice.page.waitForResponse((r) => r.url().endsWith('/filter') && r.request().method() === 'POST'),
      alice.page.click('main form[action="/filter"] button'),
    ]);
    assert.equal(badFilter.status(), 400);
    await alice.page.locator('[role="alert"]').waitFor();
    await alice.shot('fixed-05-filter-400.png');
  } finally {
    await alice.close();
    await carol.close();
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

test('layout, labels, keyboard navigation on 1280px, 390px and dark scheme, plus HTTPS', async () => {
  for (const cfg of [
    { tag: 'desktop', viewport: { width: 1280, height: 900 }, colorScheme: 'light' },
    { tag: 'mobile', viewport: { width: 390, height: 844 }, colorScheme: 'light' },
    { tag: 'dark', viewport: { width: 1280, height: 900 }, colorScheme: 'dark' },
  ]) {
    const u = await openProfile(cfg.tag, cfg);
    try {
      await u.page.goto(`${SITE}/login`);
      assert.deepEqual(await auditPage(u.page), { overflowX: false, unlabeled: [], clipped: 0 });
      // Keyboard-only sign-in.
      await u.page.keyboard.press('Tab');
      await u.page.keyboard.type('alice@mail.test');
      await u.page.keyboard.press('Tab');
      await u.page.keyboard.type('tulip-garden');
      await Promise.all([u.page.waitForNavigation(), u.page.keyboard.press('Enter')]);

      for (const route of ['/', '/compose', '/filters']) {
        await u.page.goto(`${SITE}${route}`);
        const audit = await auditPage(u.page);
        assert.deepEqual(audit, { overflowX: false, unlabeled: [], clipped: 0 }, `${cfg.tag} ${route}`);
      }
      if (cfg.tag === 'mobile') {
        await u.page.goto(`${SITE}/filters`);
        await u.shot('fixed-06-filters-mobile-390.png');
        await u.page.goto(`${SITE}/`);
        await u.page.locator('.row').first().click();
        await u.page.waitForURL('**/message/**');
        assert.deepEqual(await auditPage(u.page), { overflowX: false, unlabeled: [], clipped: 0 });
        await u.shot('fixed-07-message-mobile-390.png');
      }
      assert.deepEqual(u.consoleErrors, []);
      assert.deepEqual(u.pageErrors, []);
    } finally {
      await u.close();
    }
  }

  // HTTPS over Fictionet Server::https.
  const tls = await openProfile('https', { ignoreHTTPSErrors: true });
  try {
    await tls.page.goto(`${HTTPS_SITE}/login`);
    await tls.page.fill('input[name="address"]', 'alice@mail.test');
    await tls.page.fill('input[name="password"]', 'tulip-garden');
    const [loginRes] = await Promise.all([
      tls.page.waitForResponse((r) => r.url().endsWith('/login') && r.request().method() === 'POST'),
      tls.page.click('button'),
    ]);
    assert.equal(loginRes.status(), 303);
    const cookie = await loginRes.headerValue('set-cookie');
    assert.match(cookie ?? '', /;\s*Secure\b/i);
    await tls.page.waitForURL(`${HTTPS_SITE}/`);
    assert.deepEqual(tls.consoleErrors, []);
    assert.deepEqual(tls.pageErrors, []);
  } finally {
    await tls.close();
  }
});
