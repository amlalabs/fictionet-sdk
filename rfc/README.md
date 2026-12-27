# The RFC rules

What the RFCs ask, written in Lean, one folder for each protocol. The proofs in
`crates/` are about these rules. Each rule quotes the RFC it comes from.

- A `DEVIATIONS.md` in a folder lists where our code does something else than the
  RFC, or picks one of several readings, and why.
- An `OBSERVED.md` lists what other implementations were seen to do.
- [`texts/`](texts/) has the RFCs themselves, unchanged.

`cargo xtask rfc-quotes` checks each quote against the texts. `lake build`
checks the Lean.
