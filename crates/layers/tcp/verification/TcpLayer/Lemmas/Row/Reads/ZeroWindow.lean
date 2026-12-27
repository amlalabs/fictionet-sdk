import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback

/-! # The window is closed in the log when it is in the row -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame (Fld)

set_option autoImplicit false

namespace TcpLayerTopDataArriveQuietResidual

/-- For any non-`TimeWait` row satisfying `Fld.snd_sync` with SYN acknowledged (`ISS < SND.UNA ≤ SND.MAX`),
`zeroWindowRegime inc.agreed inc.proto` agrees with `decide (c.send.window = 0#u64)`. -/
theorem zeroWindowRegime_of_row_snd_sync {deviceMtu : U32} {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {l : List (CallsEv Msg)} {nm : Nat}
    {inc : Inc Msg}
    (hsnd : Fld.snd_sync.holds deviceMtu lwB lwE l nm c inc)
    (hft : HasFourTuple c.state) (hnot_tw : c.state ≠ .TimeWait)
    (hiu : c.send.iss.val < c.send.una.val)
    (hum : c.send.una.val ≤ c.send.max.val) :
    zeroWindowRegime inc.agreed inc.proto = decide (c.send.window = 0#u64) := by
  have hss := hsnd hft (Nat.lt_of_lt_of_le hiu hum)
  have hsa : (sndState inc.agreed inc.proto).synAcked = true := by
    rw [hss.2.2.2.1]; exact decide_eq_true hiu
  have hwnd_some :=
    TcpLayerTopTimersRtoRfc.sndState_wnd_isSome_of_synAcked inc.agreed inc.proto hsa
  cases hw : (sndState inc.agreed inc.proto).wnd with
  | none => rw [hw] at hwnd_some; cases hwnd_some
  | some w =>
    obtain ⟨_, _, hw_eq⟩ := hss.2.2.2.2.2.1 hnot_tw w.1 w.2.1 w.2.2 hw
    unfold zeroWindowRegime adoptedZero effectiveWindow
    dsimp only
    rw [hsa, hw]
    simp only [Bool.true_and, Option.map_some, Option.any_some, hw_eq]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun hv => UScalar.eq_of_val_eq hv, fun hv => congrArg UScalar.val hv⟩

end TcpLayerTopDataArriveQuietResidual
