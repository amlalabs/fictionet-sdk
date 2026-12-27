import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Effect.Seq.Constants

/-! # A native persist-probe expiry is the specification's lone zero-window probe

The RTO step exempts a persist probe from the congestion cut (`rtoProbe`: SYN acknowledged,
SND.WND = 0, nothing outstanding beyond the one octet at SND.UNA first sent as a probe,
`retrans.probe_at = SND.UNA`). With something outstanding, the row match (`probe_at_sync`,
`snd_sync`) makes that the specification's `onlyZeroWindowProbeOutstanding`: the effective window
is zero, exactly one octet is in flight and the probe latch is set (RFC 9293 section 3.8.6.1,
RFC 6298 section 5). So an expiry the specification does not exempt is one the native code cuts. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopStreamProbeRto

/-- Past the SYN, outside TIME-WAIT, the log's adopted window is zero exactly when the row's
SND.WND is (`snd_sync`: the effective width is SND.WND). -/
theorem _root_.TcpLayerTopRowEmitRecords.adoptedZero_iff_window {Bf Rn : Type}
    {iR : core.convert.AsRef Bf (Slice U8)} {iM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait) (hiu : row.send.iss.val < row.send.una.val)
    (hum : row.send.una.val ≤ row.send.max.val) :
    adoptedZero inc.agreed inc.proto = true ↔ row.send.window = 0#u64 := by
  have hss := hm.snd_sync hft (Nat.lt_of_lt_of_le hiu hum)
  have hsa_t : (sndState inc.agreed inc.proto).synAcked = true := by
    rw [hss.2.2.2.1]; exact decide_eq_true hiu
  have hwnd_some :=
    TcpLayerTopTimersRtoRfc.sndState_wnd_isSome_of_synAcked inc.agreed inc.proto hsa_t
  cases hw : (sndState inc.agreed inc.proto).wnd with
  | none => rw [hw] at hwnd_some; cases hwnd_some
  | some w =>
    obtain ⟨_, _, hw_eq⟩ := hss.2.2.2.2.2.1 hntw w.1 w.2.1 w.2.2 hw
    have hadz : adoptedZero inc.agreed inc.proto = (row.send.window.val == 0) := by
      unfold adoptedZero effectiveWindow
      dsimp only
      rw [hw]
      simp only [Option.map_some, Option.any_some]
      rw [hw_eq]
    rw [hadz]
    constructor
    · intro hz
      have hzv : row.send.window.val = 0 := by simpa using hz
      exact UScalar.eq_of_val_eq hzv
    · intro hz
      rw [hz]; rfl


variable {Bf Rn : Type}
  {iR : core.convert.AsRef Bf (Slice U8)} {iM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat}

/-- **A native persist-probe expiry is a lone zero-window probe.** A synchronized row outside
TIME-WAIT with something outstanding whose RTO step takes the probe exemption (`rtoProbe`) is,
in the specification, one octet outstanding, first sent as a probe into a zero effective
window that is still zero: `onlyZeroWindowProbeOutstanding`. -/
theorem onlyZeroWindowProbe_of_rtoProbe {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait) (hiss_le : row.send.iss.val ≤ row.send.una.val)
    (hflight : row.send.una.val < row.send.max.val)
    (hprobe : TcpLayerTopTimersTickRtoShape.rtoProbe row = true) :
    onlyZeroWindowProbeOutstanding inc.agreed inc.proto = true := by
  unfold TcpLayerTopTimersTickRtoShape.rtoProbe at hprobe
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hprobe
  obtain ⟨⟨hne, hw0⟩, hnb⟩ := hprobe
  unfold TcpLayerTier1.flightBeyondProbe TcpLayerTier1.probeOctets at hnb
  simp only [decide_eq_false_iff_not, Nat.not_lt] at hnb
  have hiu : row.send.iss.val < row.send.una.val := by
    rcases Nat.lt_or_ge row.send.iss.val row.send.una.val with h | h
    · exact h
    · exact absurd (UScalar.eq_of_val_eq (by omega)).symm hne
  have hpa : row.retrans.probe_at = row.send.una := by
    by_contra h
    change ¬ row.incarnation.retrans.probe_at = row.incarnation.send.una at h
    rw [ite_eq_right h] at hnb
    change row.send.max.val - row.send.una.val ≤ 0 at hnb
    omega
  have hone : row.send.max.val = row.send.una.val + 1 := by
    change row.incarnation.retrans.probe_at = row.incarnation.send.una at hpa
    rw [ite_eq_left hpa] at hnb
    change row.send.max.val - row.send.una.val ≤ 1 at hnb
    omega
  have hlatch : probeLatched inc.agreed inc.proto = true := by
    rcases TcpLayerTopFrame.probeAt_of_live hm.probe_at_sync hft hntw with h0 | ⟨-, -, h2⟩
    · exfalso
      have hfar : seq.FAR.val = 2 ^ 64 - 1 := seq.FAR_val
      have hb := row.send.max.hBounds
      have e := congrArg UScalar.val (hpa.symm.trans h0)
      simp only [UScalarTy.numBits] at hb
      omega
    · exact (h2 hpa).2
  have hzero : adoptedZero inc.agreed inc.proto = true :=
    (TcpLayerTopRowEmitRecords.adoptedZero_iff_window hm hft hntw hiu (le_of_lt hflight)).2 hw0
  have hss := hm.snd_sync hft (Nat.lt_of_le_of_lt hiss_le hflight)
  have hfs : flightSize inc.agreed inc.proto = 1 := by
    unfold flightSize
    simp only [hss.1, Option.isSome_some, ↓reduceIte, hss.2.1, hss.2.2.1, hone]
    grind
  rw [onlyZeroWindowProbeOutstanding_eq, hzero, hfs, hlatch]
  rfl

/-- Converse of `onlyZeroWindowProbe_of_rtoProbe`: when the specification says only a
zero-window persist probe is outstanding, `ProbeAtSync` pins `probe_at = SND.UNA`, so the
native RTO step takes the persist-probe exemption (`rtoProbe = true`). -/
theorem rtoProbe_of_onlyZeroWindowProbe {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait) (hiss_le : row.send.iss.val ≤ row.send.una.val)
    (hflight : row.send.una.val < row.send.max.val)
    (hspan : row.send.max.val - row.send.una.val < 2147483648)
    (hz : onlyZeroWindowProbeOutstanding inc.agreed inc.proto = true) :
    TcpLayerTopTimersTickRtoShape.rtoProbe row = true := by
  rw [TcpLayerTopInv.onlyZeroWindowProbeOutstanding_eq] at hz
  simp only [Bool.and_eq_true, beq_iff_eq] at hz
  obtain ⟨⟨hzero, hfs⟩, hlatch⟩ := hz
  have hss := hm.snd_sync hft (Nat.lt_of_le_of_lt hiss_le hflight)
  have hsyn : (sndState inc.agreed inc.proto).synAcked = true :=
    TcpLayerTopInv.synAcked_of_probeLatched inc.agreed inc.proto hlatch
  have hiu : row.send.iss.val < row.send.una.val := by
    rw [hss.2.2.2.1] at hsyn
    exact of_decide_eq_true hsyn
  have hw0 : row.send.window = 0#u64 :=
    (TcpLayerTopRowEmitRecords.adoptedZero_iff_window hm hft hntw hiu (le_of_lt hflight)).1 hzero
  have hpa : row.retrans.probe_at = row.send.una :=
    TcpLayerTopFrame.probeAt_of_latched hm.probe_at_sync hft hntw hlatch
  have hone : row.send.max.val - row.send.una.val = 1 := by
    unfold flightSize at hfs
    simp only [hss.1, Option.isSome_some, ↓reduceIte, hss.2.1, hss.2.2.1] at hfs
    have hsub : (UInt32.ofNat row.send.max.val - UInt32.ofNat row.send.una.val).toNat =
        row.send.max.val - row.send.una.val := by
      grind
    rw [hsub] at hfs
    exact hfs
  have hne : row.send.una ≠ row.send.iss := by
    intro h; have := congrArg UScalar.val h; omega
  unfold TcpLayerTopTimersTickRtoShape.rtoProbe TcpLayerTier1.flightBeyondProbe
    TcpLayerTier1.probeOctets
  change (!(decide (row.send.una = row.send.iss)) && (row.send.window == 0#u64)) &&
    !(decide ((if row.retrans.probe_at = row.send.una then 1 else 0) <
      row.send.max.val - row.send.una.val)) = true
  simp [hne, hw0, hpa, hone]

theorem not_onlyZeroWindowProbe_of_rtoProbe_false {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait) (hiss_le : row.send.iss.val ≤ row.send.una.val)
    (hflight : row.send.una.val < row.send.max.val)
    (hspan : row.send.max.val - row.send.una.val < 2147483648)
    (hnp : TcpLayerTopTimersTickRtoShape.rtoProbe row = false) :
    onlyZeroWindowProbeOutstanding inc.agreed inc.proto = false := by
  cases hz : onlyZeroWindowProbeOutstanding inc.agreed inc.proto with
  | false => rfl
  | true =>
    exact absurd ((rtoProbe_of_onlyZeroWindowProbe hm hft hntw hiss_le hflight hspan hz).symm.trans hnp)
      (by decide)

end TcpLayerTopStreamProbeRto
