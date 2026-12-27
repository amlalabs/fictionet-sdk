module

public import HpackProofs.Effect.Decode

@[expose] public section

set_option autoImplicit false

/-! # Loop iterations

Each translated loop's iteration characterization (`IntRun`, `EvictRun`,
`DrainRun`, `HufRun`, `DecodeIter`) lives in the owning `Effect/` module
of that loop (`HpackProofs.Effect.Integer`, `HpackProofs.Effect.TableEvict`,
`HpackProofs.Effect.Strings`, and `HpackProofs.Effect.Decode`) and is
re-exported here via `HpackProofs.Effect.Decode`. -/
