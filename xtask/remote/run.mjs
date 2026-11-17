// Runs `cargo xtask <arguments>` in a fresh E2B sandbox on an uploaded
// snapshot, for `cargo xtask aeneas|verify --remote`.
//
//   node run.mjs <bundle> <ref> <commit> <patch file> <arguments>...
//
// Each call gets its own sandbox from the image (image.mjs), shares nothing
// with other calls, and is killed at the end, on failure, and on SIGINT or
// SIGTERM. The sandbox imports <commit> from <ref> in the uploaded bundle,
// deletes the bundle, then runs xtask with the output streamed here. Whatever xtask
// changed in the tree comes back as a binary diff in <patch file>, empty when
// nothing did. The exit status is xtask's.
//
// E2B_API_KEY is read from the environment, or else from
// $HOME/.config/fictionet/e2b-api-key.

import { execFileSync } from 'node:child_process'
import { readFileSync, writeFileSync } from 'node:fs'
import { Sandbox } from 'e2b'
import { NAME, DIGEST, FINGERPRINT } from './image.mjs'

const HOME = '/home/souvik'
const BUNDLE = `${HOME}/snapshot.bundle`
const PATCH = `${HOME}/remote.patch`
// The sandbox has 8 GiB of memory, the most E2B allows the team; xtask lets
// one translation or Lean build use up to 16 GB, so swap makes up the rest.
const SWAP = '16G'
// How long the sandbox may live: E2B's limit for the team's plan.
const LIFETIME_MS = 24 * 3_600_000

const [bundle, ref, commit, patch, ...xtask] = process.argv.slice(2)
if (!bundle || !ref || !/^[0-9a-f]{40}$/.test(commit ?? '') || !patch || xtask.length === 0) {
  console.error('usage: node run.mjs <bundle> <ref> <commit> <patch file> <arguments>...')
  process.exit(2)
}
process.env.E2B_API_KEY ??= readFileSync(`${process.env.HOME}/.config/fictionet/e2b-api-key`, 'utf8').trim()

// Single-quoted for bash.
const quote = (word) => `'${word.replaceAll("'", "'\\''")}'`

// The script the sandbox runs as souvik. Exit status 90 to 99 means the tree
// could not be set up, so xtask never ran.
const script = `
set -uo pipefail
export PATH="$HOME/.elan/bin:$PATH" XDG_RUNTIME_DIR=/run/user/1001
export CARGO_TARGET_DIR="$HOME/target" CARGO_INCREMENTAL=0
git init --quiet "$HOME/sdk" && cd "$HOME/sdk" || exit 90
git fetch --quiet ${BUNDLE} ${quote(`${ref}:refs/remote`)}
fetched=$?
rm -f ${BUNDLE}
[ $fetched -eq 0 ] || exit 91
[ "$(git rev-parse refs/remote)" = ${commit} ] || { echo "${ref} does not hold ${commit}" >&2; exit 92; }
git checkout --quiet --detach ${commit} || exit 93
cargo xtask ${xtask.map(quote).join(' ')}
status=$?
git add --all && git diff --cached --binary ${commit} > ${PATCH} || exit 94
exit $status
`

const local = execFileSync('bash', ['-c', DIGEST], { encoding: 'utf8' })
const started = Date.now()
const seconds = () => ((Date.now() - started) / 1000).toFixed(0)
const sandbox = await Sandbox.create(NAME, { timeoutMs: LIFETIME_MS })
const kill = () => sandbox.kill().catch((error) => console.error(`could not kill sandbox ${sandbox.sandboxId}: ${error}`))
for (const signal of ['SIGINT', 'SIGTERM']) {
  process.on(signal, async () => {
    await kill()
    process.exit(130)
  })
}
console.error(`remote: sandbox ${sandbox.sandboxId}`)

let status = 1
try {
  const image = await sandbox.files.read(FINGERPRINT, { user: 'souvik' })
  if (image !== local) {
    throw new Error(
      'the translators or the Aeneas Lean library here differ from the image; rebuild it: node xtask/remote/image.mjs',
    )
  }
  await sandbox.commands.run(
    `fallocate -l ${SWAP} /swapfile && chmod 600 /swapfile && mkswap -q /swapfile && swapon /swapfile`,
    { user: 'root' },
  )
  await sandbox.files.write(BUNDLE, readFileSync(bundle), { user: 'souvik' })
  const result = await sandbox.commands
    .run(script, {
      user: 'souvik',
      cwd: HOME,
      timeoutMs: 0,
      onStdout: (data) => process.stdout.write(data),
      onStderr: (data) => process.stderr.write(data),
    })
    .catch((error) => {
      // A nonzero exit arrives as an error that carries the exit code.
      if (typeof error?.exitCode === 'number') return error
      throw error
    })
  status = result.exitCode
  if (status >= 90 && status <= 99) {
    console.error(`remote: the tree could not be set up (status ${status})`)
  } else {
    writeFileSync(patch, await sandbox.files.read(PATCH, { format: 'bytes', user: 'souvik' }))
    console.error(`remote: xtask exited ${status} after ${seconds()} s`)
  }
} finally {
  await kill()
}
process.exit(status)
