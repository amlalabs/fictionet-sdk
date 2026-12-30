module
public import Aeneas

/-! # The octets of a text

Written by hand: Aeneas gives `str::as_bytes` no meaning. The generated files read this definition in its place
(`MODELED` in `tools/xtask/src/main.rs`). A `Str` in Lean is the octets of the text, so they are its answer. -/

public section
open Aeneas.Std Result

namespace fictionet_engine_dns

/-- `str::as_bytes`. -/
@[expose] def core.str.Str.as_bytes (text : Str) : Result (Slice U8) := ok text

end fictionet_engine_dns
