import Endpoints
import TcpProtoSpec.Replies
import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitActive

section ValidTraceAndReopen

variable {M Bf Rn Rw Ow : Type}

/-- **100% unconditional TIME-WAIT non-expiry bound** (`ValidTraceUntimed` TIME-WAIT clause):
whenever a TIME-WAIT row's 2-MSL timer is strictly ahead of `s'.clock`, `s'.clock < twAnchor + 2 * mslMs`. -/
theorem not_timeWait_expired_after_emit
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hNB : NotBeforeInv mem laws s' cs l)
    (hact : ActiveRowInc mem laws s' cs l at_ row inc)
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (htw_live : s'.clock.val < row.timers.time_wait.val) :
    timeWait inc.agreed inc.proto = true →
      s'.clock.val < twAnchor inc.agreed inc.proto + 2 * mslMs := by
  intro htw
  have hst : row.state = .TimeWait := by
    have hs := (hrm0.state_sync hft).1
    rw [htw] at hs
    cases h : row.state <;> simp [h] at hs
    rfl
  have hex := (hNB.time_wait_exact at_ row inc hact hst).1
  rw [hex] at htw_live
  exact lt_of_lt_of_le htw_live (Nat.min_le_left _ _)

end ValidTraceAndReopen

section CoreActiveFields

/-! ## Section 2: Core Active `RowMatchesInc` Fields -/

private theorem le32_of_nat_le {a b : Nat} (hle : a ≤ b) (hdiff : b - a < 2147483648) :
    le32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  rw [← TcpProtoSpec.SerialEquivalence.le32_eq]
  unfold TcpProtoSpec.Before.le32 TcpProtoSpec.Before.lt32
  have hsub : (UInt32.ofNat b - UInt32.ofNat a).toNat = b - a := by
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
    omega
  rw [hsub]
  by_cases he : UInt32.ofNat a = UInt32.ofNat b
  · rw [he]; exact Bool.or_eq_true_iff.mpr (Or.inl (beq_self_eq_true _))
  · have hbeq : (UInt32.ofNat a == UInt32.ofNat b) = false := beq_false_of_ne he
    rw [hbeq]
    simp only [Bool.false_or, Bool.and_eq_true, decide_eq_true_eq]
    have hne : a ≠ b := fun h => he (congrArg UInt32.ofNat h)
    omega

end CoreActiveFields

section AliveKarnRetransEcnActiveFields

/-- No segment is a window probe (`isProbe`, RFC 3168 §6.1.6) while the
native send window is open: `isProbe` reads the effective window, which
`snd_sync` ties to `send.window` once a window is adopted, and before that
nothing is a probe. -/
theorem isProbe_false_of_window_pos {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hiss_max : row.send.iss.val < row.send.max.val)
    (hntw : row.state ≠ .TimeWait)
    (hwin : 0 < row.send.window.val) (s : Segment) :
    isProbe inc.agreed inc.proto s = false := by
  obtain ⟨_, _, _, _, _, hwnd, -⟩ := hrm0.snd_sync hft hiss_max
  unfold isProbe effectiveWindow
  dsimp only
  cases hwd : (sndState inc.agreed inc.proto).wnd with
  | none => simp
  | some w =>
    obtain ⟨_, _, heff⟩ := hwnd hntw w.1 w.2.1 w.2.2 hwd
    have hne : row.send.window.val ≠ 0 := by omega
    simp [heff, hne]

end AliveKarnRetransEcnActiveFields

#print axioms not_timeWait_expired_after_emit
#print axioms isProbe_false_of_window_pos
end TcpLayerTopTimersRowEmitActive
