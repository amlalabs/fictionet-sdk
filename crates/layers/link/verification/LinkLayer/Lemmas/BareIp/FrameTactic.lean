import LinkLayer.Lemmas.BareIp.Frame
import LinkLayer.Record.SameTactic

/-! # `bare_frame_rest`: the `BareIpInv` fields a step touched

`bare_frame_rest` opens `inv_frame`'s `rest` premise field by field: a
field that reads none of the changed parts is dismissed by `decide`, and
each touched field is left as a goal tagged with its `BareFld` name
(`case owedUpEq => …`), stated as in `BareIpInv`. -/

set_option autoImplicit false

namespace LinkBareIpFrame

/-- Leave one goal per touched `BareIpInv` field. -/
macro "bare_frame_rest" : tactic =>
  `(tactic| (intro f hf; cases f <;> first
      | (exfalso; revert hf; decide)
      | (try dsimp (config := { proj := false, zeta := false }) only [LinkBareIpFrame.BareFld.holds])))

end LinkBareIpFrame
