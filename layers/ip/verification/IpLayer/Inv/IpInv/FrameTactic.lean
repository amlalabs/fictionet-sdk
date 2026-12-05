import IpLayer.Inv.IpInv.Frame
import IpLayer.Record.SameTactic

/-! # `ip_frame_rest`: the `IpInv0` or `IpInv` fields a step touched

`ip_frame_rest` opens the `rest` premise of `IpInv0.frame` or `IpInv.frame`
field by field: a field that reads none of the changed parts is dismissed by
`decide`, and each touched field is left as a goal tagged with its field name
(`case owed => …`), stated as in the invariant. -/

set_option autoImplicit false

namespace IpInvFrame

/-- Leave one goal per touched `IpInv0` or `IpInv` field. -/
macro "ip_frame_rest" : tactic =>
  `(tactic| (intro f hf; cases f; (try (case' base g => cases g)); all_goals first
      | (exfalso; revert hf; decide)
      | (try dsimp (config := { proj := false, zeta := false }) only
          [IpInvFrame.InvFld.holds, IpInvFrame.Fld.holds])))

end IpInvFrame
