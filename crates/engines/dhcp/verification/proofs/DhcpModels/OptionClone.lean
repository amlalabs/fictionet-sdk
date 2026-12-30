module
public import Aeneas

/-! # The clone of an `Option`

Written by hand: Aeneas has no model of it. The generated files read this definition in its place (`MODELED` in
`tools/xtask/src/main.rs`). -/

public section
open Aeneas.Std Result

namespace fictionet_engine_dhcp

/-- `Option::clone`: nothing, or the clone of the value. -/
@[expose] def core.option.Option.Insts.CoreCloneClone.clone {T : Type} (cloneCloneInst : core.clone.Clone T) :
    Option T → Result (Option T)
  | none => ok none
  | some value => do
    let value ← cloneCloneInst.clone value
    ok (some value)

end fictionet_engine_dhcp
