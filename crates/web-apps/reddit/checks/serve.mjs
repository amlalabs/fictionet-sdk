// Serves the example of the site as `examples/serve.rs` does. SERVE is another
// program to do it.

import { spawn } from 'node:child_process';
import { once } from 'node:events';
import { fileURLToPath } from 'node:url';

const file = (path) => fileURLToPath(new URL(path, import.meta.url));

/** The server, once it listens at `port`. */
export async function serve(port) {
  const program = process.env.SERVE ?? file('../../../../target/debug/examples/serve');
  const server = spawn(program, [file('../examples/sample'), String(port)]);
  await once(server.stdout, 'data');
  return server;
}
