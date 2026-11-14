- Comments and commit messages are plain words. Never put review,
  finding, ticket or unit IDs in code, tests, docs or commits.
- When a test fails, fix the code. Never loosen a test, skip it or
  add a wait to make it pass.
- Don't add scripts, checkers, registries, allowlists or generated
  metadata without asking.
- Use cargo test, cargo bench, clippy, rustfmt and cargo doc.
  Anything that needs its own tool goes in cargo xtask.
- Prefer deleting code to adding it.
- A change to a signature in rustls/, quinn-proto/, smoltcp/ or
  src/world/ ports fv/ in the same commit. fv/ has its own lock and is
  outside the workspace, so check it with
  `cargo check --manifest-path fv/Cargo.toml --all-targets`. Before
  such a change merges, also run `cargo xtask fv breakages --place`,
  which checks without building that every breakage record still finds
  its code.
- After a change to src/world/ merges, run `cargo xtask explore
  world-core`. Every case must give its expected verdict: the worlds
  that hold, hold, and every control finds what it names.
- After a change to src/stdlib/web/httpd/http2.rs, its http2/ module or
  src/stdlib/layer/ merges, run the HTTP/2 explorations: `cargo xtask
  explore http2-layer http2-streams http2-flow-rules http2-composition
  http2-switch`, with the same bar.
