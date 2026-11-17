// Builds the E2B image (an E2B template) that `cargo xtask aeneas --remote`
// and `cargo xtask verify --remote` run in.
//
// The image holds this machine's verification toolchain, copied byte for
// byte to the same absolute paths, so the lakefiles' absolute requires and
// xtask's defaults work unchanged:
// - the pinned Aeneas and Charon source checkouts and their executables
//   (bin/aeneas, bin/charon, bin/charon-driver), plus the Aeneas Lean library's
//   built .lake (Mathlib included);
// - elan and the Lean toolchain the lean-toolchain files name;
// - the Rust toolchains of the SDK's rust-toolchain.toml and of Charon.
// It runs on Arch Linux like this machine, so the binaries find the same
// glibc and shared libraries. Commands run as user souvik with HOME
// /home/souvik; systemd is the sandbox's init, and lingering gives souvik a
// user manager, so xtask's `systemd-run --user --scope` works as it does here.
//
// It is built in two templates. A build gets a 20 GB disk and grows it to
// the requested free space only at the end, and the toolchain does not fit in
// 20 GB, so LEAN (the Lean toolchain and library, 10 GB) is built first, and
// NAME adds the rest on top of LEAN's grown disk.
//
// Run with E2B_API_KEY set: `node xtask/remote/image.mjs`. Uploads and
// unchanged layers are cached by content, so a rebuild after a new Aeneas
// binary takes minutes. The SDK spools its upload archives (gigabytes) in
// TMPDIR.

import { execFileSync } from 'node:child_process'
import { lstatSync, mkdtempSync, readdirSync, rmSync } from 'node:fs'
import { join } from 'node:path'
import { Template, defaultBuildLogger } from 'e2b'

export const NAME = 'fictionet-toolchain'
const LEAN = 'fictionet-toolchain-lean'
const HOME = '/home/souvik'
const AENEAS = 'tools/aeneas-xcrate'
// The Lean toolchain the lean-toolchain files name.
const LEAN_TOOLCHAIN = 'leanprover--lean4---v4.36.0-rc2'
// The SDK's rust-toolchain.toml, then Charon's charon/charon/rust-toolchain.
const RUST = ['1.99.0-x86_64-unknown-linux-gnu', 'nightly-2026-09-17-x86_64-unknown-linux-gnu']

// A shell command printing a digest of the translators and the Aeneas Lean
// library's sources. The image keeps the digest of its copies in FINGERPRINT;
// run.mjs refuses to run when this machine's differs, since the remote run
// would then translate or check with other tools than a local run.
export const DIGEST = `cd ${HOME} && { sha256sum ${AENEAS}/bin/aeneas ${AENEAS}/bin/charon ${AENEAS}/bin/charon-driver; find ${AENEAS}/backends/lean -name .lake -prune -o -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum; } | sha256sum`
export const FINGERPRINT = `${HOME}/toolchain.sha256`

// E2B fails to copy a layer of more than about a gigabyte (Mathlib's build is 6 GB),
// so a folder larger than this is copied as one layer per entry in it.
const LAYER_BYTES = 2 ** 30

// Bytes under a path, symbolic links not followed.
function size(path) {
  const stats = lstatSync(path)
  if (!stats.isDirectory()) return stats.size
  return readdirSync(path).reduce((total, name) => total + size(join(path, name)), 0)
}

// The path (relative to HOME), or the pieces of it no larger than
// LAYER_BYTES where it can be split.
function pieces(path) {
  const full = join(HOME, path)
  if (!lstatSync(full).isDirectory() || size(full) <= LAYER_BYTES) return [path]
  return readdirSync(full)
    .sort()
    .flatMap((name) => pieces(join(path, name)))
}

// Copies paths relative to HOME to the same place under HOME, as souvik.
const copies = (paths) =>
  paths.flatMap(pieces).map((path) => ({ src: path, dest: `${HOME}/${path}`, user: 'souvik' }))

// The definitions walk the copied folders to split them, so they are made
// only when building.
const lean = () =>
  Template({ fileContextPath: HOME })
    .fromArchImage('base-devel')
    .setUser('root')
    .runCmd([
      'pacman -Syu --noconfirm --needed git rustup openssh',
      'useradd --create-home --uid 1001 --shell /bin/bash souvik',
      'loginctl enable-linger souvik',
    ])
    .copyItems(copies([`${AENEAS}/backends/lean/.lake`, '.elan/bin', '.elan/settings.toml', `.elan/toolchains/${LEAN_TOOLCHAIN}`]))

const image = (bundles) =>
  Template({ fileContextPath: HOME })
    .fromTemplate(LEAN)
    .setUser('root')
    .copyItems(
      copies([
        `${AENEAS}/bin/aeneas`,
        `${AENEAS}/bin/charon`,
        `${AENEAS}/bin/charon-driver`,
        ...bundles.map(({ file }) => file),
        ...RUST.map((toolchain) => `.rustup/toolchains/${toolchain}`),
      ]),
    )
    // A copy owns what it copies to souvik, but not the folders it creates
    // above, such as those of a folder copied in pieces.
    .runCmd(`find ${HOME} -type d ! -user souvik -exec chown souvik:souvik {} +`)
    .setUser('souvik')
    .runCmd([
      ...bundles.map(({ checkout, file }) => {
        const repo = `${HOME}/${checkout}`
        const bundle = `${HOME}/${file}`
        return [
          `git init -q ${repo}`,
          `git -C ${repo} fetch -q ${bundle} HEAD`,
          `git -C ${repo} checkout -q --detach FETCH_HEAD`,
          `rm ${bundle}`,
        ].join(' && ')
      }),
      `printf 'version = "12"\\ndefault_toolchain = "${RUST[0]}"\\n' > ${HOME}/.rustup/settings.toml`,
      // Every dynamic library the binaries need is found.
      `! ldd ${HOME}/${AENEAS}/bin/aeneas ${HOME}/${AENEAS}/bin/charon | grep 'not found'`,
      `${HOME}/${AENEAS}/bin/aeneas -help > /dev/null`,
      `${HOME}/${AENEAS}/bin/charon version`,
      `${HOME}/.elan/toolchains/${LEAN_TOOLCHAIN}/bin/lean --version`,
      `cargo +${RUST[0]} --version`,
      `cargo +${RUST[1]} --version`,
      `ls -la --time-style=full-iso ${HOME}/${AENEAS}/bin`,
      `du -sh ${HOME}/${AENEAS} ${HOME}/.elan ${HOME}/.rustup`,
      'df -h /',
      `(${DIGEST}) > ${FINGERPRINT}`,
    ])

if (import.meta.url === `file://${process.argv[1]}`) {
  const sizes = { cpuCount: 8, memoryMB: 8192, minFreeDiskMb: 51200, onBuildLogs: defaultBuildLogger() }
  const staging = mkdtempSync(join(HOME, '.fictionet-toolchain-'))
  try {
    const bundles = [
      { checkout: AENEAS, name: 'aeneas' },
      { checkout: `${AENEAS}/charon`, name: 'charon' },
    ].map(({ checkout, name }) => {
      const cwd = join(HOME, checkout)
      const status = execFileSync('git', ['--no-optional-locks', 'status', '--porcelain'], { cwd })
      if (status.length > 0) throw new Error(`${cwd} must be clean before building the toolchain image`)
      const file = `${staging.slice(HOME.length + 1)}/${name}.bundle`
      execFileSync('git', ['bundle', 'create', join(HOME, file), 'HEAD'], { cwd })
      return { checkout, file }
    })
    console.log(JSON.stringify(await Template.build(lean(), LEAN, sizes)))
    console.log(JSON.stringify(await Template.build(image(bundles), NAME, sizes)))
  } finally {
    rmSync(staging, { recursive: true, force: true })
  }
}
