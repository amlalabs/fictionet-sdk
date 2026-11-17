# Merge queue

Run `cargo xtask ci-server` in a persistent session. It takes the existing
lander lock, so another server or the shell lander cannot run alongside it.
Only this process advances main. Workers verify immutable candidates.

Submit a branch or commit with `cargo xtask ci-submit <ref> [targets...]`.
The reference is resolved immediately and retained under a local Git ref;
later branch changes cannot change the request. Targets are additional crate
names or relative Lean package directories. The candidate diff always adds
its required checks. The default waits for the result: exit zero means landed,
one means failed, conflicting or cancelled, and two means infrastructure or a
stopped server. Infrastructure leaves the request queued. `--no-wait` returns
after the request has been durably accepted.

`cargo xtask ci-status` shows backend activity, pending and parked requests,
and recent terminal results. `cargo xtask ci-release <request>` releases a
parked request. `cargo xtask ci-cancel <request>` cancels a request before it
enters a batch; running requests cannot be cancelled.

The queue lives beside the SDK in `.fictionet-comp-work/land/ci`. Its state,
attempt descriptors, leases, verification logs and receipts survive restarts.
`FICTIONET_CI_DIR` can select another land directory for an isolated queue.
Decisions are appended to `land/lander.log`; legacy result files remain in
`land/done`. Existing `.req`, `.req.solo` and `.hold` files are imported once.
Parked files stay parked until explicitly released.

Requests are considered oldest first. Ownership is the deepest Cargo or Lake
manifest directory for every path in `main...commit`, including package
boundaries added or deleted by the request. Requests in a batch have disjoint
ownership. Shared workspace files require an exclusive batch. Rust workspace
dependencies and Lake requirements determine downstream rebuild footprints.
Heavy requests are separated from cheap ones. Observed verification times and
passing or failing batches adjust backend estimates and footprint budgets;
there is no maximum request count per batch.

The Mac has one warm slot, local verification uses the warm land-batch checkout
with CPUWeight 1000, and two independent E2B slots run ordinary batches and
bisections. Each backend implements the same verification trait. Package
failures partition a failed batch by downstream impact; unattributed failures
split it into balanced halves. Both halves can use spare backends. Machine
failures retain requests and retry elsewhere, with a cooldown for the failed
backend.

Verified batches land in queue order under the landing lock. If main advanced,
the candidate merges the new main and verifies again on a warm backend before
landing. E2B candidates use the Mac for that warm recheck. There is no
speculative merge train.

Restarting the server adopts active worker leases. A worker's durable receipt
prevents duplicate verification. A worker that disappears without a receipt
is recorded as an infrastructure interruption. Inherited backend leases protect
surviving child verifications. Recovery checks pinned request ancestry on main
before acknowledging results, including a crash after the fast forward.

The Mac receives Git bundles over SSH and SCP. Its Rust supervisor holds a
remote lease before changing the warm checkout, checks the Miri sysroot and
disk reserves, compacts the build image and cleans release artifacts when
necessary, and stops its own verification tree if reserves are exhausted.
E2B uses `cargo xtask verify --remote`, which uploads a history-free Git bundle
directly to the sandbox without pushing or using a deploy key.

`cargo xtask verify xtask` checks formatting, tests, Clippy with warnings denied,
benchmarks and documentation. Diff-aware verification of tooling changes retains
the full existing translation and Lean gate as well.

The worker and Mac supervisor subcommands are internal implementation details.
