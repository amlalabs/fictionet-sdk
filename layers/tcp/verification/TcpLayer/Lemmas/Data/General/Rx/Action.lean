import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core

/-! # The allowed actions on an open row (`TcpLayerTopDataGeneralRxAction`)

`ActionOk` and `SyncedActionOk` of `rfc/tcp`, read for a connection in a
synchronized state other than TIME-WAIT, under the layer's local
configuration (`tcpLocalConfigOf`: RFC 5961's three mitigations, ACK
throttling, no stricter <RST> TSecr test). One lemma per outcome of RFC 9293
section 3.10.7.4's checks, in their order:

* `actionOk_reject`: PAWS R1 rejects, an ACK is owed (RFC 7323 section 5.3);
* `actionOk_missing`: a segment missing its TSopt is dropped (section 3.2);
* `actionOk_outside`: not acceptable, no zero-window allowance: an ACK is
  owed (first check);
* `actionOk_synced`: an <RST>, an acceptable segment, or one the zero-window
  allowance lets through: `SyncedActionOk`;
* `synced_rst_at`, `synced_rst_challenge`, `synced_rst_drop`,
  `synced_syn`, `synced_no_ack`, `synced_ack`: `SyncedActionOk`'s second,
  fourth and fifth checks.

All are statements about `rfc/tcp` alone.
-/

open TcpProtoSpec TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralRxAction

open Aeneas Aeneas.Std

/-- The layer never applies the stricter <RST> TSecr test. -/
theorem rstEchoAccepted_local (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx) :
    rstEchoAccepted (tcpLocalConfigOf rb key) a p x = true := by
  unfold rstEchoAccepted
  dsimp only
  split
  · rfl
  · split <;> rfl

/-- In SYN-RECEIVED or a synchronized state other than TIME-WAIT, `ActionOk` is
the cascade of the first checks (`ActionOk` reads both phases in one branch). -/
theorem actionOk_sync_iff (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx)
    (hph : phase a p = .synchronized ∨ phase a p = .synReceived) (htw : timeWait a p = false) :
    ActionOk (tcpLocalConfigOf rb key) a p x ↔
      (if x.d.verdict = .rejectSendAck then x.d.action = .replyAck
       else if x.d.verdict = .dropMissingTs then x.d.action = .dropSilent
       else if x.seg.header.flags.rst = true ∧ (tcpLocalConfigOf rb key).rfc5961Rst = true then SyncedActionOk (tcpLocalConfigOf rb key) a p x x.d.action
       else if x.d.inWindow = true then SyncedActionOk (tcpLocalConfigOf rb key) a p x x.d.action
       else if x.d.rcvWnd = 0 ∧ x.seg.header.flags.syn = false ∧ x.seg.header.seq = x.d.rcvNxt ∧
           (x.seg.header.flags.rst = true ∨ x.seg.header.flags.urg = true) then
         SyncedActionOk (tcpLocalConfigOf rb key) a p x x.d.action
       else
         x.d.action = (if x.seg.header.flags.rst then RxAction.dropSilent else RxAction.replyAck) ∨
         (x.seg.header.flags.syn = true ∧ x.seg.header.flags.rst = false ∧ (tcpLocalConfigOf rb key).rfc5961Syn = true ∧
           (phase a p == .synReceived && passiveOpen p) = false ∧ ChallengeOk (tcpLocalConfigOf rb key) x.d.throttled x.d.action) ∨
         (x.d.rcvWnd = 0 ∧ x.seg.header.flags.syn = false ∧
           (x.seg.header.seq = x.d.rcvNxt ∨ (x.seg.header.flags.ack = true ∧ x.seg.header.seq = x.d.rcvNxt + 1)) ∧
           SyncedActionOk (tcpLocalConfigOf rb key) a p x x.d.action)) := by
  have hecho := rstEchoAccepted_local rb key a p x
  unfold ActionOk
  rcases hph with hph | hph <;>
    simp only [hph, hecho, htw, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      false_and, false_or]

theorem actionOk_reject (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx)
    (hph : phase a p = .synchronized) (htw : timeWait a p = false)
    (hv : x.d.verdict = .rejectSendAck) (hact : x.d.action = .replyAck) :
    ActionOk (tcpLocalConfigOf rb key) a p x := by
  rw [actionOk_sync_iff rb key a p x (Or.inl hph) htw]
  simp only [hv, ↓reduceIte, hact]

theorem actionOk_missing (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx)
    (hph : phase a p = .synchronized) (htw : timeWait a p = false)
    (hv : x.d.verdict = .dropMissingTs) (hact : x.d.action = .dropSilent) :
    ActionOk (tcpLocalConfigOf rb key) a p x := by
  rw [actionOk_sync_iff rb key a p x (Or.inl hph) htw]
  simp only [hv, reduceCtorEq, ↓reduceIte, hact]

/-- Not acceptable, not an <RST>, and no zero-window allowance: an ACK is owed. -/
theorem actionOk_outside (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx)
    (hph : phase a p = .synchronized) (htw : timeWait a p = false)
    (hv1 : x.d.verdict ≠ .rejectSendAck) (hv2 : x.d.verdict ≠ .dropMissingTs)
    (hrst : x.seg.header.flags.rst = false) (hin : x.d.inWindow = false)
    (hzw : ¬ (x.d.rcvWnd = 0 ∧ x.seg.header.flags.syn = false ∧
      x.seg.header.seq = x.d.rcvNxt ∧ x.seg.header.flags.urg = true))
    (hact : x.d.action = .replyAck) :
    ActionOk (tcpLocalConfigOf rb key) a p x := by
  rw [actionOk_sync_iff rb key a p x (Or.inl hph) htw]
  simp only [hv1, hv2, hrst, hin, ↓reduceIte, Bool.false_eq_true, false_and, false_or]
  simp only [hzw, ↓reduceIte]
  exact Or.inl hact

/-- An <RST>, an acceptable segment, or one let through by the zero-window
allowance: `SyncedActionOk` decides. -/
theorem actionOk_synced (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx)
    (hph : phase a p = .synchronized) (htw : timeWait a p = false)
    (hv1 : x.d.verdict ≠ .rejectSendAck) (hv2 : x.d.verdict ≠ .dropMissingTs)
    (hpass : x.seg.header.flags.rst = true ∨ x.d.inWindow = true ∨
      (x.d.rcvWnd = 0 ∧ x.seg.header.flags.syn = false ∧
        (x.seg.header.seq = x.d.rcvNxt ∨
          (x.seg.header.flags.ack = true ∧ x.seg.header.seq = x.d.rcvNxt + 1))))
    (hs : SyncedActionOk (tcpLocalConfigOf rb key) a p x x.d.action) :
    ActionOk (tcpLocalConfigOf rb key) a p x := by
  rw [actionOk_sync_iff rb key a p x (Or.inl hph) htw]
  have h5961 : (tcpLocalConfigOf rb key).rfc5961Rst = true := rfl
  simp only [hv1, hv2, ↓reduceIte, h5961, and_true]
  by_cases hr : x.seg.header.flags.rst = true
  · simp only [hr, ↓reduceIte]; exact hs
  · simp only [hr, ↓reduceIte]
    by_cases hi : x.d.inWindow = true
    · simp only [hi, ↓reduceIte]; exact hs
    · simp only [hi, ↓reduceIte]
      rcases hpass with h | h | ⟨hw, hsy, hseq⟩
      · exact absurd h hr
      · exact absurd h hi
      · by_cases h5 : x.d.rcvWnd = 0 ∧ x.seg.header.flags.syn = false ∧
            x.seg.header.seq = x.d.rcvNxt ∧ (false = true ∨ x.seg.header.flags.urg = true)
        · simp only [h5, ↓reduceIte]; exact hs
        · simp only [h5, ↓reduceIte]
          exact Or.inr (Or.inr ⟨hw, hsy, hseq, hs⟩)

/-! ## `SyncedActionOk` in a synchronized state -/

private theorem passiveRcvd_false (a : Agreed) (p : List Event) (hph : phase a p = .synchronized) :
    (phase a p == .synReceived && passiveOpen p) = false := by
  rw [hph]; rfl

theorem synced_rst_at (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx) (act : RxAction)
    (hph : phase a p = .synchronized)
    (hrst : x.seg.header.flags.rst = true) (hseq : x.seg.header.seq = x.d.rcvNxt)
    (hact : act = .reset) :
    SyncedActionOk (tcpLocalConfigOf rb key) a p x act := by
  unfold SyncedActionOk
  simp only [hrst, ↓reduceIte, passiveRcvd_false a p hph, Bool.false_eq_true, hseq, ne_eq,
    not_true_eq_false, and_false, hact]

theorem synced_rst_challenge (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx) (act : RxAction)
    (hrst : x.seg.header.flags.rst = true) (hseq : x.seg.header.seq ≠ x.d.rcvNxt)
    (hwin : rstInCurrentWindow 0 (effectiveRcvWnd a p x)
      ((x.seg.header.seq - x.d.rcvNxt).toNat : Int))
    (hact : ChallengeOk (tcpLocalConfigOf rb key) x.d.throttled act) :
    SyncedActionOk (tcpLocalConfigOf rb key) a p x act := by
  unfold SyncedActionOk
  have h5961 : (tcpLocalConfigOf rb key).rfc5961Rst = true := rfl
  simp only [hrst, ↓reduceIte, h5961, true_and, hseq, ne_eq, not_false_eq_true]
  split
  · exact hact
  · contradiction

theorem synced_rst_drop (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx) (act : RxAction)
    (hrst : x.seg.header.flags.rst = true) (hseq : x.seg.header.seq ≠ x.d.rcvNxt)
    (hwin : ¬ rstInCurrentWindow 0 (effectiveRcvWnd a p x)
      ((x.seg.header.seq - x.d.rcvNxt).toNat : Int))
    (hact : act = .dropSilent) :
    SyncedActionOk (tcpLocalConfigOf rb key) a p x act := by
  unfold SyncedActionOk
  have h5961 : (tcpLocalConfigOf rb key).rfc5961Rst = true := rfl
  simp only [hrst, ↓reduceIte, h5961, true_and, hseq, ne_eq, not_false_eq_true]
  simp only [hwin, ↓reduceIte]
  exact hact

theorem synced_syn (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx) (act : RxAction)
    (hph : phase a p = .synchronized)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = true)
    (hact : ChallengeOk (tcpLocalConfigOf rb key) x.d.throttled act) :
    SyncedActionOk (tcpLocalConfigOf rb key) a p x act := by
  unfold SyncedActionOk
  have h5961 : (tcpLocalConfigOf rb key).rfc5961Syn = true := rfl
  simp only [hrst, hsyn, Bool.false_eq_true, ↓reduceIte, passiveRcvd_false a p hph, h5961,
    and_self]
  exact hact

theorem synced_no_ack (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx) (act : RxAction)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = false) (hact : act = .dropSilent) :
    SyncedActionOk (tcpLocalConfigOf rb key) a p x act := by
  unfold SyncedActionOk
  simp only [hrst, hsyn, hack, Bool.false_eq_true, ↓reduceIte, false_and, hact]

theorem synced_ack (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx) (act : RxAction)
    (hph : phase a p = .synchronized)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hact : act = ackAction true false (sndState a p).una (sndState a p).nxt
      (ackReach (tcpLocalConfigOf rb key) a p) x.seg.header.ack) :
    SyncedActionOk (tcpLocalConfigOf rb key) a p x act := by
  unfold SyncedActionOk
  simp only [hrst, hsyn, hack, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, false_and,
    hph]
  rw [hact]
  rfl

end TcpLayerTopDataGeneralRxAction
