// Serves Postbox over Fictionet HTTP/1.1 (or HTTPS) and SMTP as
// `examples/serve_webmail.rs` does. SERVE names another binary to run.

import { spawn } from 'node:child_process';
import { readFileSync } from 'node:fs';
import { networkInterfaces } from 'node:os';
import { once } from 'node:events';
import net from 'node:net';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

// Refuse before launching either end, even with a custom server.
const devices = readFileSync('/proc/net/dev', 'utf8').trim().split('\n').slice(2);
const mapping = readFileSync('/proc/self/uid_map', 'utf8').trim().split(/\s+/);
if (mapping.length !== 3 || mapping[0] !== '0' || mapping[2] !== '1'
    || devices.length !== 1 || !devices[0].trimStart().startsWith('lo:')
    || !networkInterfaces().lo?.some((a) => a.address === '127.0.0.1')) {
  throw new Error('Run under unshare -Urn with only loopback up');
}

const file = (rel) => fileURLToPath(new URL(rel, import.meta.url));

/** The server, once it listens on `httpPort` and `smtpPort`. */
export async function serve(httpPort, smtpPort, { https = false } = {}) {
  const defaultBin = process.env.CARGO_TARGET_DIR
    ? path.join(process.env.CARGO_TARGET_DIR, 'debug/examples/serve_webmail')
    : file('../../../../target/debug/examples/serve_webmail');
  const program = process.env.SERVE ?? defaultBin;
  const args = [String(httpPort), String(smtpPort)];
  if (https) args.push('--https');
  const proc = spawn(program, args, { stdio: ['pipe', 'pipe', 'pipe'] });
  const ready = new Promise((resolve, reject) => {
    let buf = '';
    const onData = (chunk) => {
      buf += chunk.toString('utf8');
      if (buf.includes('\n')) {
        proc.stdout.off('data', onData);
        resolve(buf.split('\n')[0].trim());
      }
    };
    proc.stdout.on('data', onData);
    proc.once('exit', (code) => reject(new Error(`Server exited with ${code}`)));
  });
  await ready;
  proc.stdout.resume();
  return {
    proc,
    async advance(seconds) {
      proc.stdin.write(`advance ${seconds}\n`);
      await new Promise((r) => setTimeout(r, 80));
    },
    kill() {
      proc.kill('SIGTERM');
    },
  };
}

/** Deliver one raw RFC 5322 message over loopback SMTP. */
export function sendSmtp(port, from, to, rawMessage) {
  return new Promise((resolve, reject) => {
    const sock = net.createConnection({ host: '127.0.0.1', port });
    let buf = '';
    let step = 0;
    const cmds = [
      'EHLO client.test\r\n',
      `MAIL FROM:<${from}>\r\n`,
      `RCPT TO:<${to}>\r\n`,
      'DATA\r\n',
      `${rawMessage.replace(/\r?\n\./g, '\r\n..')}\r\n.\r\n`,
      'QUIT\r\n',
    ];
    const log = [];
    sock.on('data', (chunk) => {
      buf += chunk.toString('utf8');
      while (buf.includes('\r\n')) {
        const idx = buf.indexOf('\r\n');
        const line = buf.slice(0, idx);
        buf = buf.slice(idx + 2);
        log.push(line);
        if (/^\d{3} /.test(line)) {
          if (step < cmds.length) {
            sock.write(cmds[step++]);
          } else {
            sock.end();
            resolve(log);
          }
        }
      }
    });
    sock.on('error', reject);
    sock.on('close', () => resolve(log));
  });
}
