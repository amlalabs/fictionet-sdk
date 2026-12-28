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

variable {deviceMtu : Aeneas.Std.U32}

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralRxAction

open Aeneas Aeneas.Std

/-- The layer never applies the stricter <RST> TSecr test. -/
theorem rstEchoAccepted_local (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx) :
    rstEchoAccepted (tcpLocalConfigOf rb deviceMtu key) a p x = true := by
  unfold rstEchoAccepted
  dsimp only
  split
  · rfl
  · split <;> rfl

/-- Whether an unacceptable-segment reply on `p` can be paced under `tcpLocalConfigOf`. -/
def oowPaceableOf (a : Agreed) (p : List Event) (x : Rx) : Bool :=
  (x.seg.header.flags.syn && phase a p == .synchronized && !timeWait a p) ||
    (x.seg.data.isEmpty && !x.seg.header.flags.syn && !x.seg.header.flags.fin)

theorem passiveSynRetry_of_synchronized (a : Agreed) (p : List Event) (x : Rx)
    (phaseRead : phase a p = .synchronized) : passiveSynRetry a p x = false := by
  simp [passiveSynRetry, relistens, phaseRead,
    show (Phase.synchronized == Phase.synReceived) = false from rfl]

/-- The action required for an unacceptable segment under `tcpLocalConfigOf`. -/
noncomputable def oowReplyActionOf (deviceMtu : Aeneas.Std.U32) (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx) : RxAction :=
  let retry := passiveSynRetry a p x
  if (retry && (ourSyns p).isEmpty) ||
      ((retry || oowPaceableOf a p x) && invalidAckPaced (tcpLocalConfigOf rb deviceMtu key) a p x.t) then
    .dropSilent
  else .replyAck

theorem oowReplyActionOf_passive_retry (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx) (retry : passiveSynRetry a p x = true) :
    oowReplyActionOf deviceMtu rb key a p x =
      if (ourSyns p).isEmpty || invalidAckPaced (tcpLocalConfigOf rb deviceMtu key) a p x.t
      then .dropSilent else .replyAck := by
  simp [oowReplyActionOf, retry]

/-- In SYN-RECEIVED or a synchronized state other than TIME-WAIT, `ActionOk` is
the cascade of the first checks (`ActionOk` reads both phases in one branch). -/
theorem actionOk_sync_iff {net : TcpProtoSpec.Network} (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx)
    (hph : phase a p = .synchronized ∨ phase a p = .synReceived) (htw : timeWait a p = false) :
    ActionOk net (tcpLocalConfigOf rb deviceMtu key) a p x ↔
      (if x.d.verdict = .rejectSendAck then x.d.action = oowReplyActionOf deviceMtu rb key a p x
       else if x.d.verdict = .dropMissingTs then x.d.action = .dropSilent
       else if x.seg.header.flags.rst = true ∧ (tcpLocalConfigOf rb deviceMtu key).rfc5961Rst = true then SyncedActionOk (tcpLocalConfigOf rb deviceMtu key) a p x x.d.action
       else if x.d.inWindow = true then SyncedActionOk (tcpLocalConfigOf rb deviceMtu key) a p x x.d.action
       else if x.d.rcvWnd = 0 ∧ x.seg.header.flags.syn = false ∧ x.seg.header.seq = x.d.rcvNxt ∧
           (x.seg.header.flags.rst = true ∨ x.seg.header.flags.urg = true) then
         SyncedActionOk (tcpLocalConfigOf rb deviceMtu key) a p x x.d.action
       else
         x.d.action = (if x.seg.header.flags.rst then RxAction.dropSilent else oowReplyActionOf deviceMtu rb key a p x) ∨
         (x.seg.header.flags.syn = true ∧ x.seg.header.flags.rst = false ∧ (tcpLocalConfigOf rb deviceMtu key).rfc5961Syn = true ∧
           relistens a p = false ∧ ChallengeOk (tcpLocalConfigOf rb deviceMtu key) x.d.throttled x.d.action) ∨
         (x.d.rcvWnd = 0 ∧ x.seg.header.flags.syn = false ∧
           (x.seg.header.seq = x.d.rcvNxt ∨ (x.seg.header.flags.ack = true ∧ x.seg.header.seq = x.d.rcvNxt + 1)) ∧
           SyncedActionOk (tcpLocalConfigOf rb deviceMtu key) a p x x.d.action ∧
           (zeroWindowEmptyAck x = true →
             x.d.throttled = invalidAckPaced (tcpLocalConfigOf rb deviceMtu key) a p x.t))) := by
  have hecho := rstEchoAccepted_local (deviceMtu := deviceMtu) rb key a p x
  unfold ActionOk oowReplyActionOf oowPaceableOf
  rcases hph with hph | hph <;>
    simp only [hph, hecho, htw, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      false_and, false_or]

theorem actionOk_reject {net : TcpProtoSpec.Network} (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx)
    (hph : phase a p = .synchronized) (htw : timeWait a p = false)
    (hv : x.d.verdict = .rejectSendAck) (hact : x.d.action = oowReplyActionOf deviceMtu rb key a p x) :
    ActionOk net (tcpLocalConfigOf rb deviceMtu key) a p x := by
  rw [actionOk_sync_iff rb key a p x (Or.inl hph) htw]
  simp only [hv, ↓reduceIte, hact]

theorem actionOk_missing {net : TcpProtoSpec.Network} (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx)
    (hph : phase a p = .synchronized) (htw : timeWait a p = false)
    (hv : x.d.verdict = .dropMissingTs) (hact : x.d.action = .dropSilent) :
    ActionOk net (tcpLocalConfigOf rb deviceMtu key) a p x := by
  rw [actionOk_sync_iff rb key a p x (Or.inl hph) htw]
  simp only [hv, reduceCtorEq, ↓reduceIte, hact]

/-- Not acceptable, not an <RST>, and no zero-window allowance: an ACK is owed
unless paced. -/
theorem actionOk_outside {net : TcpProtoSpec.Network} (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx)
    (hph : phase a p = .synchronized) (htw : timeWait a p = false)
    (hv1 : x.d.verdict ≠ .rejectSendAck) (hv2 : x.d.verdict ≠ .dropMissingTs)
    (hrst : x.seg.header.flags.rst = false) (hin : x.d.inWindow = false)
    (hzw : ¬ (x.d.rcvWnd = 0 ∧ x.seg.header.flags.syn = false ∧
      x.seg.header.seq = x.d.rcvNxt ∧ x.seg.header.flags.urg = true))
    (hact : x.d.action = oowReplyActionOf deviceMtu rb key a p x) :
    ActionOk net (tcpLocalConfigOf rb deviceMtu key) a p x := by
  rw [actionOk_sync_iff rb key a p x (Or.inl hph) htw]
  simp only [hv1, hv2, hrst, hin, ↓reduceIte, Bool.false_eq_true, false_and, false_or]
  simp only [hzw, ↓reduceIte]
  exact Or.inl hact

/-- An <RST>, an acceptable segment, or one let through by the zero-window
allowance: `SyncedActionOk` decides. A processed segment without text or FIN
let through by the allowance says whether the pacing withheld its reply. -/
theorem actionOk_synced {net : TcpProtoSpec.Network} (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx)
    (hph : phase a p = .synchronized) (htw : timeWait a p = false)
    (hv1 : x.d.verdict ≠ .rejectSendAck) (hv2 : x.d.verdict ≠ .dropMissingTs)
    (hpass : x.seg.header.flags.rst = true ∨ x.d.inWindow = true ∨
      (x.d.rcvWnd = 0 ∧ x.seg.header.flags.syn = false ∧
        (x.seg.header.seq = x.d.rcvNxt ∨
          (x.seg.header.flags.ack = true ∧ x.seg.header.seq = x.d.rcvNxt + 1))))
    (hpaced : zeroWindowEmptyAck x = true →
      x.d.throttled = invalidAckPaced (tcpLocalConfigOf rb deviceMtu key) a p x.t)
    (hs : SyncedActionOk (tcpLocalConfigOf rb deviceMtu key) a p x x.d.action) :
    ActionOk net (tcpLocalConfigOf rb deviceMtu key) a p x := by
  rw [actionOk_sync_iff rb key a p x (Or.inl hph) htw]
  have h5961 : (tcpLocalConfigOf rb deviceMtu key).rfc5961Rst = true := rfl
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
          exact Or.inr (Or.inr ⟨hw, hsy, hseq, hs, hpaced⟩)

/-- `actionOk_synced` for a segment that is not processed: no reply of it is paced
under the zero-window allowance. -/
theorem actionOk_synced_unprocessed {net : TcpProtoSpec.Network} (rb : Usize)
    (key : Std.Array U8 32#usize) (a : Agreed) (p : List Event) (x : Rx)
    (hph : phase a p = .synchronized) (htw : timeWait a p = false)
    (hv1 : x.d.verdict ≠ .rejectSendAck) (hv2 : x.d.verdict ≠ .dropMissingTs)
    (hpass : x.seg.header.flags.rst = true ∨ x.d.inWindow = true ∨
      (x.d.rcvWnd = 0 ∧ x.seg.header.flags.syn = false ∧
        (x.seg.header.seq = x.d.rcvNxt ∨
          (x.seg.header.flags.ack = true ∧ x.seg.header.seq = x.d.rcvNxt + 1))))
    (hact : x.d.action ≠ .process)
    (hs : SyncedActionOk (tcpLocalConfigOf rb deviceMtu key) a p x x.d.action) :
    ActionOk net (tcpLocalConfigOf rb deviceMtu key) a p x :=
  actionOk_synced rb key a p x hph htw hv1 hv2 hpass (fun h => by
    simp [zeroWindowEmptyAck, hact] at h) hs

/-! ## `SyncedActionOk` in a synchronized state -/

private theorem passiveRcvd_false (a : Agreed) (p : List Event) (hph : phase a p = .synchronized) :
    relistens a p = false := by
  unfold relistens; rw [hph]; rfl

theorem synced_rst_at (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx) (act : RxAction)
    (hph : phase a p = .synchronized)
    (hrst : x.seg.header.flags.rst = true) (hseq : x.seg.header.seq = x.d.rcvNxt)
    (hact : act = .reset) :
    SyncedActionOk (tcpLocalConfigOf rb deviceMtu key) a p x act := by
  unfold SyncedActionOk
  simp only [hrst, ↓reduceIte, passiveRcvd_false a p hph, Bool.false_eq_true, hseq, ne_eq,
    not_true_eq_false, and_false, hact]

theorem synced_rst_challenge (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx) (act : RxAction)
    (hrst : x.seg.header.flags.rst = true) (hseq : x.seg.header.seq ≠ x.d.rcvNxt)
    (hwin : rstInCurrentWindow 0 (effectiveRcvWnd a p x)
      ((x.seg.header.seq - x.d.rcvNxt).toNat : Int))
    (hact : ChallengeOk (tcpLocalConfigOf rb deviceMtu key) x.d.throttled act) :
    SyncedActionOk (tcpLocalConfigOf rb deviceMtu key) a p x act := by
  unfold SyncedActionOk
  have h5961 : (tcpLocalConfigOf rb deviceMtu key).rfc5961Rst = true := rfl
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
    SyncedActionOk (tcpLocalConfigOf rb deviceMtu key) a p x act := by
  unfold SyncedActionOk
  have h5961 : (tcpLocalConfigOf rb deviceMtu key).rfc5961Rst = true := rfl
  simp only [hrst, ↓reduceIte, h5961, true_and, hseq, ne_eq, not_false_eq_true]
  simp only [hwin, ↓reduceIte]
  exact hact

theorem synced_syn (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx) (act : RxAction)
    (hph : phase a p = .synchronized)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = true)
    (hact : ChallengeOk (tcpLocalConfigOf rb deviceMtu key) x.d.throttled act) :
    SyncedActionOk (tcpLocalConfigOf rb deviceMtu key) a p x act := by
  unfold SyncedActionOk
  have h5961 : (tcpLocalConfigOf rb deviceMtu key).rfc5961Syn = true := rfl
  simp only [hrst, hsyn, Bool.false_eq_true, ↓reduceIte, passiveRcvd_false a p hph, h5961,
    and_self]
  exact hact

theorem synced_no_ack (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx) (act : RxAction)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = false) (hact : act = .dropSilent) :
    SyncedActionOk (tcpLocalConfigOf rb deviceMtu key) a p x act := by
  unfold SyncedActionOk
  simp only [hrst, hsyn, hack, passiveSynRetry_of_no_syn hsyn, Bool.false_eq_true, ↓reduceIte, false_and,
    hact]

theorem synced_ack (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx) (act : RxAction)
    (hph : phase a p = .synchronized)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hact : act = ackAction true false (ackCheckUna (tcpLocalConfigOf rb deviceMtu key) a p) (sndState a p).nxt
      (ackReach (tcpLocalConfigOf rb deviceMtu key) a p) x.seg.header.ack)
    (hne : act ≠ .replyAck := by decide) :
    SyncedActionOk (tcpLocalConfigOf rb deviceMtu key) a p x act := by
  unfold SyncedActionOk
  simp only [hrst, hsyn, hack, passiveSynRetry_of_no_syn hsyn, Bool.false_eq_true,
    Bool.true_eq_false, ↓reduceIte, false_and, hph]
  have hbase : ackAction (tcpLocalConfigOf rb deviceMtu key).rfc5961Ack (Phase.synchronized == .synReceived)
      (ackCheckUna (tcpLocalConfigOf rb deviceMtu key) a p) (sndState a p).nxt
      (ackReach (tcpLocalConfigOf rb deviceMtu key) a p) x.seg.header.ack = act :=
    hact.symm
  have hnb : (act == .replyAck) = false := by
    cases act <;> first | exact (hne rfl).elim | rfl
  simp only [hbase, hnb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem synced_ack_bad (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx) (act : RxAction)
    (hph : phase a p = .synchronized)
    (hsyns : (ourSyns p).isEmpty = false)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hbad : ackAction true false (ackCheckUna (tcpLocalConfigOf rb deviceMtu key) a p) (sndState a p).nxt
      (ackReach (tcpLocalConfigOf rb deviceMtu key) a p) x.seg.header.ack = .replyAck)
    (hact : act = if x.seg.data.isEmpty && !x.seg.header.flags.fin &&
        invalidAckPaced (tcpLocalConfigOf rb deviceMtu key) a p x.t
      then .dropSilent else .replyAck) :
    SyncedActionOk (tcpLocalConfigOf rb deviceMtu key) a p x act := by
  unfold SyncedActionOk
  simp only [hrst, hsyn, hack, passiveSynRetry_of_no_syn hsyn, Bool.false_eq_true,
    Bool.true_eq_false, ↓reduceIte, false_and, hph]
  have hbase : ackAction (tcpLocalConfigOf rb deviceMtu key).rfc5961Ack (Phase.synchronized == .synReceived)
      (ackCheckUna (tcpLocalConfigOf rb deviceMtu key) a p) (sndState a p).nxt
      (ackReach (tcpLocalConfigOf rb deviceMtu key) a p) x.seg.header.ack =
      .replyAck := hbad
  simp only [hbase, beq_self_eq_true, hsyns, Bool.not_false, Bool.true_and, Bool.and_true]
  split <;> simp_all

/-! ## `invalidAckPaceEligible` by branch under `tcpLocalConfigOf` -/

private theorem not_reopen_or_rst {act : RxAction} (h : act = .dropSilent ∨ act = .replyAck) :
    (act == .process) = false ∧ (act == .reopen || act == .replyRst) = false := by
  rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem invalidAckPaceEligible_missing (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx)
    (hrst : x.seg.header.flags.rst = false) (hv : x.d.verdict = .dropMissingTs) :
    invalidAckPaceEligible (tcpLocalConfigOf rb deviceMtu key) a p x = false := by
  unfold invalidAckPaceEligible
  have outside : (PawsVerdict.dropMissingTs == PawsVerdict.outsideWindow) = false := rfl
  simp only [zeroWindowEmptyAck, hrst, hv, outside, Bool.and_false, Bool.false_and,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  split <;> [rfl; split <;> [rfl; split <;> rfl]]

theorem invalidAckPaceEligible_rst_drop (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx)
    (hact : x.d.action ≠ .process)
    (hrst : x.seg.header.flags.rst = true)
    (hwin : ¬ rstInCurrentWindow 0 (effectiveRcvWnd a p x)
      ((x.seg.header.seq - x.d.rcvNxt).toNat : Int)) :
    invalidAckPaceEligible (tcpLocalConfigOf rb deviceMtu key) a p x = false := by
  unfold invalidAckPaceEligible
  simp only [beq_eq_false_iff_ne.mpr hact, hrst, ↓reduceIte, rstEchoAccepted_local, Bool.not_true, Bool.false_eq_true,
    decide_eq_false hwin, Bool.and_false]
  split <;> [rfl; split <;> rfl]

theorem invalidAckPaceEligible_rst_challenge (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx)
    (hph : phase a p = .synchronized ∨ phase a p = .synReceived)
    (hact : x.d.action = .dropSilent ∨ x.d.action = .replyAck)
    (hrst : x.seg.header.flags.rst = true) (hseq : x.seg.header.seq ≠ x.d.rcvNxt)
    (hwin : rstInCurrentWindow 0 (effectiveRcvWnd a p x)
      ((x.seg.header.seq - x.d.rcvNxt).toNat : Int)) :
    invalidAckPaceEligible (tcpLocalConfigOf rb deviceMtu key) a p x = true := by
  have h5961 : (tcpLocalConfigOf rb deviceMtu key).rfc5961Rst = true := rfl
  have hne : (x.seg.header.seq != x.d.rcvNxt) = true := by simp [hseq]
  unfold invalidAckPaceEligible
  rcases hph with hph | hph <;>
    simp only [hph, not_reopen_or_rst hact, hrst, rstEchoAccepted_local, h5961, hne,
      decide_eq_true hwin, beq_self_eq_true, Bool.or_true, Bool.true_or, Bool.not_true,
      Bool.false_eq_true, Bool.true_and, ↓reduceIte]

theorem invalidAckPaceEligible_paws (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx)
    (hph : phase a p = .synchronized ∨ phase a p = .synReceived)
    (htw : timeWait a p = false)
    (hact : x.d.action = .dropSilent ∨ x.d.action = .replyAck)
    (hrst : x.seg.header.flags.rst = false) (hv : x.d.verdict = .rejectSendAck) :
    invalidAckPaceEligible (tcpLocalConfigOf rb deviceMtu key) a p x = oowPaceableOf a p x := by
  have hnm : (PawsVerdict.rejectSendAck == PawsVerdict.dropMissingTs) = false := by decide
  have notRetry : passiveSynRetry a p x = false := by
    simp [passiveSynRetry, hv, show (PawsVerdict.rejectSendAck == PawsVerdict.outsideWindow) = false from rfl,
      show (PawsVerdict.rejectSendAck == PawsVerdict.accept) = false from rfl]
  unfold invalidAckPaceEligible oowPaceableOf
  rcases hph with hph | hph <;>
    simp only [hph, htw, not_reopen_or_rst hact, hrst, hv, hnm, notRetry, beq_self_eq_true, reduceCtorEq,
      Bool.or_true, Bool.true_or, Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_true,
      Bool.false_eq_true, Bool.true_and, ↓reduceIte, Bool.and_assoc]

theorem invalidAckPaceEligible_passive_retry (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx) (phaseRead : phase a p = .synReceived)
    (act : x.d.action = .dropSilent ∨ x.d.action = .replyAck)
    (retry : passiveSynRetry a p x = true) :
    invalidAckPaceEligible (tcpLocalConfigOf rb deviceMtu key) a p x = !(ourSyns p).isEmpty := by
  have noReset : x.seg.header.flags.rst = false := by
    cases reset : x.seg.header.flags.rst
    · rfl
    · simp [passiveSynRetry, reset] at retry
  have verdict : (x.d.verdict == .dropMissingTs) = false := by
    cases read : x.d.verdict <;> try rfl
    simp [passiveSynRetry, read,
      show (PawsVerdict.dropMissingTs == PawsVerdict.outsideWindow) = false from rfl,
      show (PawsVerdict.dropMissingTs == PawsVerdict.accept) = false from rfl] at retry
  simp only [invalidAckPaceEligible, phaseRead, not_reopen_or_rst act, noReset, verdict, retry,
    beq_self_eq_true, Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

theorem invalidAckPaceEligible_oow (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx)
    (hph : phase a p = .synchronized ∨ phase a p = .synReceived)
    (htw : timeWait a p = false)
    (hact : x.d.action = .dropSilent ∨ x.d.action = .replyAck)
    (hrst : x.seg.header.flags.rst = false)
    (hv2 : x.d.verdict ≠ .dropMissingTs)
    (hin : x.d.inWindow = false) (hzw : zeroWindowAllowed x = false)
    (hRetry : passiveSynRetry a p x = false) :
    invalidAckPaceEligible (tcpLocalConfigOf rb deviceMtu key) a p x = oowPaceableOf a p x := by
  have hvm : (x.d.verdict == .dropMissingTs) = false := by cases h : x.d.verdict <;> simp_all
  unfold invalidAckPaceEligible oowPaceableOf
  rcases hph with hph | hph <;>
    simp only [hph, htw, not_reopen_or_rst hact, hrst, hvm, hin, hzw, hRetry, beq_self_eq_true,
      Bool.or_true, Bool.true_or, Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_true,
      Bool.false_eq_true, Bool.true_and, ↓reduceIte, Bool.and_assoc]

theorem invalidAckPaceEligible_syn_challenge (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx)
    (hph : phase a p = .synchronized ∨ phase a p = .synReceived)
    (htw : timeWait a p = false)
    (hact : x.d.action = .dropSilent ∨ x.d.action = .replyAck)
    (hrst : x.seg.header.flags.rst = false)
    (hv1 : x.d.verdict ≠ .rejectSendAck) (hv2 : x.d.verdict ≠ .dropMissingTs)
    (hpass : x.d.inWindow = true ∨ zeroWindowAllowed x = true)
    (hsyn : x.seg.header.flags.syn = true)
    (hnotRelistening : relistens a p = false) :
    invalidAckPaceEligible (tcpLocalConfigOf rb deviceMtu key) a p x = true := by
  have hvr : (x.d.verdict == .rejectSendAck) = false := by cases h : x.d.verdict <;> simp_all
  have hvm : (x.d.verdict == .dropMissingTs) = false := by cases h : x.d.verdict <;> simp_all
  have hnot_oow : (!x.d.inWindow && !zeroWindowAllowed x) = false := by
    rcases hpass with h | h <;> simp [h]
  have h5961 : (tcpLocalConfigOf rb deviceMtu key).rfc5961Syn = true := rfl
  unfold invalidAckPaceEligible passiveSynRetry
  rcases hph with hph | hph <;>
    simp only [hph, htw, not_reopen_or_rst hact, hrst, hvr, hvm, hnot_oow, hsyn, h5961, hnotRelistening,
      beq_self_eq_true, Bool.or_true, Bool.true_or, Bool.false_or, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, Bool.not_false, Bool.and_true, ↓reduceIte]

theorem invalidAckPaceEligible_no_ack (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx)
    (hact : x.d.action ≠ .process)
    (htw : timeWait a p = false)
    (hrst : x.seg.header.flags.rst = false)
    (hv1 : x.d.verdict ≠ .rejectSendAck) (hv2 : x.d.verdict ≠ .dropMissingTs)
    (hpass : x.d.inWindow = true ∨ zeroWindowAllowed x = true)
    (hsyn : x.seg.header.flags.syn = false) (hack : x.seg.header.flags.ack = false) :
    invalidAckPaceEligible (tcpLocalConfigOf rb deviceMtu key) a p x = false := by
  have hvr : (x.d.verdict == .rejectSendAck) = false := by cases h : x.d.verdict <;> simp_all
  have hvm : (x.d.verdict == .dropMissingTs) = false := by cases h : x.d.verdict <;> simp_all
  have hnot_oow : (!x.d.inWindow && !zeroWindowAllowed x) = false := by
    rcases hpass with h | h <;> simp [h]
  unfold invalidAckPaceEligible passiveSynRetry
  simp only [beq_eq_false_iff_ne.mpr hact, htw, hrst, hvr, hvm, hnot_oow, hsyn, hack, Bool.false_and, Bool.and_false, Bool.false_or,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  split <;> [rfl; split <;> rfl]

/-- A SYN before the window of a connection that goes back to LISTEN is not paced, whatever its
ACK: it has text or a FIN. -/
theorem invalidAckPaceEligible_old_syn (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx)
    (hact : x.d.action ≠ .process)
    (htw : timeWait a p = false)
    (hrst : x.seg.header.flags.rst = false)
    (hv1 : x.d.verdict ≠ .rejectSendAck) (hv2 : x.d.verdict ≠ .dropMissingTs)
    (hpass : x.d.inWindow = true ∨ zeroWindowAllowed x = true)
    (hsyn : x.seg.header.flags.syn = true) (listens : relistens a p = true)
    (retry : passiveSynRetry a p x = false) :
    invalidAckPaceEligible (tcpLocalConfigOf rb deviceMtu key) a p x = false := by
  have hvr : (x.d.verdict == .rejectSendAck) = false := by cases h : x.d.verdict <;> simp_all
  have hvm : (x.d.verdict == .dropMissingTs) = false := by cases h : x.d.verdict <;> simp_all
  have hnot_oow : (!x.d.inWindow && !zeroWindowAllowed x) = false := by
    rcases hpass with h | h <;> simp [h]
  unfold invalidAckPaceEligible
  simp only [beq_eq_false_iff_ne.mpr hact, htw, hrst, hvr, hvm, hnot_oow, hsyn, listens, retry,
    Bool.false_and, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split <;> [rfl; split <;> rfl]

theorem invalidAckPaceEligible_bad_ack (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx)
    (hph : phase a p = .synchronized ∨ phase a p = .synReceived)
    (htw : timeWait a p = false)
    (hact : x.d.action = .dropSilent ∨ x.d.action = .replyAck)
    (hrst : x.seg.header.flags.rst = false)
    (hv1 : x.d.verdict ≠ .rejectSendAck) (hv2 : x.d.verdict ≠ .dropMissingTs)
    (hpass : x.d.inWindow = true ∨ zeroWindowAllowed x = true)
    (hsyn : x.seg.header.flags.syn = false) (hack : x.seg.header.flags.ack = true)
    (hsyns : (ourSyns p).isEmpty = false)
    (hbad : ackAction true (phase a p == .synReceived) (ackCheckUna (tcpLocalConfigOf rb deviceMtu key) a p) (sndState a p).nxt
      (ackReach (tcpLocalConfigOf rb deviceMtu key) a p) x.seg.header.ack = .replyAck) :
    invalidAckPaceEligible (tcpLocalConfigOf rb deviceMtu key) a p x =
      (x.seg.data.isEmpty && !x.seg.header.flags.fin) := by
  have hvr : (x.d.verdict == .rejectSendAck) = false := by cases h : x.d.verdict <;> simp_all
  have hvm : (x.d.verdict == .dropMissingTs) = false := by cases h : x.d.verdict <;> simp_all
  have hnot_oow : (!x.d.inWindow && !zeroWindowAllowed x) = false := by
    rcases hpass with h | h <;> simp [h]
  unfold invalidAckPaceEligible passiveSynRetry
  have hbase : ackAction (tcpLocalConfigOf rb deviceMtu key).rfc5961Ack (phase a p == .synReceived)
      (ackCheckUna (tcpLocalConfigOf rb deviceMtu key) a p) (sndState a p).nxt
      (ackReach (tcpLocalConfigOf rb deviceMtu key) a p) x.seg.header.ack =
      .replyAck := hbad
  rcases hph with hph | hph <;>
    simp only [hph, htw, not_reopen_or_rst hact, hrst, hvr, hvm, hnot_oow, hsyn, hack, hsyns,
      beq_self_eq_true, Bool.or_true, Bool.true_or, Bool.false_or, Bool.not_true, Bool.not_false,
      Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hbase ⊢ <;>
    simp [hbase]

theorem invalidAckPaceEligible_unsent_ack (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx)
    (hact : x.d.action ≠ .process)
    (htw : timeWait a p = false)
    (hrst : x.seg.header.flags.rst = false)
    (hv1 : x.d.verdict ≠ .rejectSendAck) (hv2 : x.d.verdict ≠ .dropMissingTs)
    (hpass : x.d.inWindow = true ∨ zeroWindowAllowed x = true)
    (hsyn : x.seg.header.flags.syn = false) (hack : x.seg.header.flags.ack = true)
    (hsyns : ourSyns p = []) :
    invalidAckPaceEligible (tcpLocalConfigOf rb deviceMtu key) a p x = false := by
  have hvr : (x.d.verdict == .rejectSendAck) = false := by cases h : x.d.verdict <;> simp_all
  have hvm : (x.d.verdict == .dropMissingTs) = false := by cases h : x.d.verdict <;> simp_all
  have hnot_oow : (!x.d.inWindow && !zeroWindowAllowed x) = false := by
    rcases hpass with h | h <;> simp [h]
  unfold invalidAckPaceEligible passiveSynRetry
  simp only [beq_eq_false_iff_ne.mpr hact, htw, hrst, hvr, hvm, hnot_oow, hsyn, hack, hsyns, List.isEmpty_nil,
    Bool.false_and, Bool.and_false, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split <;> [rfl; split <;> rfl]

end TcpLayerTopDataGeneralRxAction
