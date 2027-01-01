// Serves the example of the site as `examples/serve_paste.rs` does. SERVE is
// another program to do it.

import { spawn } from 'node:child_process';
import { readFileSync } from 'node:fs';
import { networkInterfaces } from 'node:os';
import { once } from 'node:events';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';

// Refuse before launching either end, even with a custom server.
const devices = readFileSync('/proc/net/dev', 'utf8').trim().split('\n').slice(2);
const mapping = readFileSync('/proc/self/uid_map', 'utf8').trim().split(/\s+/);
if (mapping.length !== 3 || mapping[0] !== '0' || mapping[2] !== '1'
    || devices.length !== 1 || !devices[0].trimStart().startsWith('lo:')
    || !networkInterfaces().lo?.some((a) => a.address === '127.0.0.1')) {
  throw new Error('Run under unshare -Urn with only loopback up');
}

const file = (path) => fileURLToPath(new URL(path, import.meta.url));

/** The server and its listening port. */
export async function serve(seed) {
  const target = process.env.CARGO_TARGET_DIR
    ? join(process.env.CARGO_TARGET_DIR, 'debug/examples/serve_paste')
    : file('../../../../target/debug/examples/serve_paste');
  const program = process.env.SERVE ?? target;
  const server = spawn(program, seed ? [seed] : [], { stdio: ['ignore', 'pipe', 'inherit'] });
  const [chunk] = await Promise.race([
    once(server.stdout, 'data'),
    once(server, 'exit').then(([code]) => { throw new Error(`Server exited with ${code}`); }),
  ]);
  const { port } = new URL(chunk.toString().trim().split('\n')[0]);
  return { server, port };
}
