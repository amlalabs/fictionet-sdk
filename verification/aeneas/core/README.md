# Core proof extraction

Proof work stopped at an unsupported translation of the shipping allocator.
No Lean theorem was established, no Lean source was generated, and neither
requested proof is complete. There is no Lean build configuration: an empty
successful build would not establish either requested result.

Run from the repository root:

```sh
bash verification/aeneas/core/extract.sh mem
bash verification/aeneas/core/extract.sh over
```

The script translates the shipping crate, without copying or editing Rust.
It uses the supplied Charon and Aeneas paths, the requested target directory,
and the requested systemd memory scope. Only the allocator command was run.
The Over command retains the earlier extraction's opaque allocator boundary;
it cannot establish the allocator's behavior.

## Observed allocator failure

Charon completed successfully. Aeneas exited with status two before emitting
Lean. Its diagnostics included:

```text
[Error] Returns inside of nested loops are not supported yet
Source: 'core/src/mem.rs', lines 1506:4-1594:5
[Error] Ignoring the body of 'fictionet_core::mem::{fictionet_core::mem::Mem<B>}::audit' because of previous error
[Error] Returns inside of nested loops are not supported yet
Source: 'core/src/mem.rs', lines 1630:4-1662:5
[Error] Ignoring the body of 'fictionet_core::mem::{fictionet_core::mem::Mem<B>}::audit_slabs' because of previous error
[Error] Internal error, please file an issue
Source: '/rustc/library/core/src/iter/traits/iterator.rs', lines 2496:4-2500:35
[Error] Unimplemented: found an occurrence of a lifetime constraint relating
         a higher-ranked lifetime to a free lifetime.
Source: 'core/src/mem.rs', lines 410:4-418:5
Fatal error: exception Aeneas.Errors.CFailure(_)
```

Other diagnostics named the deque iterator and map iterator `try_fold`, and
function items for `Buffer::twin`, `Buffer::is_empty`, and `Waiter::twin`.
The failed intermediate extraction was removed. No source function was made
opaque to bypass these errors. The corrected fact and sharing requirements
are not the reason for this stop.

## Requirements when the source changes

The memory work must resolve translation of the nested loop returns in
`core/src/mem.rs::audit` and `audit_slabs`, and the iterator and function-item
paths in `alloc`, `twin`, `Waiter::twin`, and `core/src/mem/packet.rs`.
Alternatively, Aeneas must support these constructs. Those files and the
translator are outside this job's write scope. Making allocator transitions
opaque would not prove the requested source-level preservation theorem.

After memory merges, regenerate the allocator extraction and prove an initial
representation invariant, preservation by every public transition and waiter
grant, exact account ledger equality, and writable-span disjointness. Include
sharing, splitting, transfer, closing descendants, and final reclamation.
The generic backing needs a storage contract relating `all`, `all_mut`,
`reach`, and `limit`. Handle reasoning must account for world association
across forks and wrapping generations. These obligations are unproved.

After composition merges, regenerate the Over extraction and prove the actual
carry functions, settlement loop, and outer step under child contracts.
Changes to their branches or the machine and kind interfaces require new
proofs over the regenerated definitions. Child contracts must specify outputs
only on matching pulls, ownership and per-key order, valid consumption counts,
acceptance of advertised data, and unconditional acceptance of facts.
Cached advertisements must remain consistent with child state, including
when callers can mutate public children. A terminating settlement theorem
also requires terminating children and a decreasing work budget. Its caller
must respect the outer advertisements and initialization contract.
These are required proof obligations and assumptions, not established results.

## Checks performed

The Lean build failed because there is no build configuration after the
translation failure. Searching Lean files for unfinished proofs returned no
matches because there are no Lean files, not because verification succeeded.
The requested package formatting check also failed on existing long lines in
`core/src/mem.rs` at lines 1323 and 1339; that source was left untouched.
