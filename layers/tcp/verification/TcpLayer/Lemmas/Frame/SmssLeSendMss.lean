import TcpLayer.Lemmas.Frame.Fields

/-! # The frame of `RowMatchesInc.smss_le_send_mss`

The field reads the row's state, its send MSS and its SMSS (`congestion.mss`). A step
keeps it when it makes a row live only where it was live, and lowers the send MSS no
further than the SMSS (`smss_le_send_mss_frame`); `smss_le_send_mss_kept` is the case of
a step that keeps the state, the agreement and the congestion state.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopFrame

section
variable {deviceMtu : Aeneas.Std.U32} {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB lwB' : PoolProofs.Lawful bR bM} {lwE lwE' : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}

/-- `smss_le_send_mss` after a step that makes a row live only where it was live, with
the new SMSS at most the old one and the new send MSS at least the old one. -/
theorem smss_le_send_mss_frame (h : Fld.smss_le_send_mss.holds deviceMtu lwB lwE l nm row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (smss : row'.congestion.mss.val ≤ row.congestion.mss.val)
    (sendMss : row.agreed.send_mss.val ≤ row'.agreed.send_mss.val) :
    Fld.smss_le_send_mss.holds deviceMtu lwB' lwE' l' nm' row' inc' := by
  intro hft
  have old := h (four hft)
  omega

/-- `smss_le_send_mss` after a step that keeps the row's state, agreement and congestion
state. -/
theorem smss_le_send_mss_kept (h : Fld.smss_le_send_mss.holds deviceMtu lwB lwE l nm row inc)
    (state : row'.state = row.state) (agreed : row'.agreed = row.agreed)
    (congestion : row'.congestion = row.congestion) :
    Fld.smss_le_send_mss.holds deviceMtu lwB' lwE' l' nm' row' inc' :=
  smss_le_send_mss_frame h (by rw [state]; exact id) (by rw [congestion]) (by rw [agreed])

/-- `smss_le_send_mss` after a step that makes a row live only where it was live and keeps
its agreement and its SMSS. -/
theorem smss_le_send_mss_of_mss (h : Fld.smss_le_send_mss.holds deviceMtu lwB lwE l nm row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (agreed : row'.agreed = row.agreed) (mss : row'.congestion.mss = row.congestion.mss) :
    Fld.smss_le_send_mss.holds deviceMtu lwB' lwE' l' nm' row' inc' :=
  smss_le_send_mss_frame h four (by rw [mss]) (by rw [agreed])

/-- `smss_le_send_mss` of a row whose SMSS equals its send MSS. -/
theorem smss_le_send_mss_of_eq (same : row'.congestion.mss = row'.agreed.send_mss) :
    Fld.smss_le_send_mss.holds deviceMtu lwB' lwE' l' nm' row' inc' :=
  fun _ => by rw [same]

end

end TcpLayerTopFrame
