import LinkLayer.Inv.State.Frame
import LinkLayer.Record.SameTactic

/-! # `state_frame_rest`: the `StateInv` fields a step touched

`state_frame_rest` opens `inv_frame`'s `rest` premise field by field: a
field that reads none of the changed parts is dismissed by `decide`, and
each touched field is left as a goal tagged with its `Fld` name (`case
owedLenLe => …`), stated as in `StateInv`. -/

set_option autoImplicit false

namespace LinkStateFrame

/-- Leave one goal per touched `StateInv` field. -/
macro "state_frame_rest" : tactic =>
  `(tactic| (intro f hf; cases f <;> rename_i f <;> cases f <;> first
      | (exfalso; revert hf; decide)
      | (try dsimp (config := { proj := false, zeta := false }) only [LinkStateFrame.Fld.holds, LinkStateFrame.ConfFld.holds,
          LinkStateFrame.ArpFld.holds, LinkStateFrame.OwedFld.holds,
          LinkStateFrame.OwnFld.holds, LinkStateFrame.CacheFld.holds,
          LinkStateFrame.NdFld.holds])))

end LinkStateFrame
