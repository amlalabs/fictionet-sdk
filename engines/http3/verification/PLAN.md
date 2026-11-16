# HTTP/3 and QPACK specification additions

- Complete: rename the protocol and engine Lean libraries, update their importers,
  and require the protocol packages from the engine package.
- Complete: audit the RFC requirements against the existing definitions, add the
  MUST tables and missing RFC checks without changing any rule, and check one
  accepted and one rejected engine run.
- Complete: build every affected Lean package and dependent, run the crate merge
  bar and applicable Cargo checks, and review the additions twice without an
  in-scope issue in either final review.
- Integration: merge current main, repeat the build bar, commit the checked
  additions, and fast-forward main. The final integration result and commit are
  recorded in the external report. No specification work remains for this task.

QUIC specification files are read-only. Rule discrepancies are reported rather
than repaired in this additions task.

All three renamed spec libraries build together with warnings treated as errors.
The prefix-integer proof package builds with its own existing Spec imports.
The HTTP/3 and QPACK Rust tests pass. Workspace formatting and strict Clippy
diagnostics in unchanged codec and core files are recorded in the external report.
