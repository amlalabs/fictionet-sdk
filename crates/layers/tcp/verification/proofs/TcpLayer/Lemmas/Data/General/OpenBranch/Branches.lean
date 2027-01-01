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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.Frames
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Data.Fast.ArriveSackRecoverySpec
import TcpLayer.Lemmas.Data.General.OpenBranch.ReplyPaced
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.SackEcn.JoinEarlyHeldEcnEq
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.ArriveOpenGeneralWith
import TcpLayer.Effect.Arrive.SynAckEcn
import TcpLayer.Effect.Conn.InvalidAckPaced

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopDataGeneralOpenBranch

open TcpLayerReplyPaced (answer_outside_shape)

open TcpLayerTopCloseArriveTextSpec (TextHostFrame)

open TcpLayerArrive (ok_inj has_rst has_syn has_ack has_urg has_cwr paws_rejects_eq)

/-! # `arrive_open_general_with`: its branches (`TcpLayerTopDataGeneralOpenBranch`)

Each theorem here reads one branch of `arrive.Conn.arrive_open_general_with`
(RFC 9293 section 3.10.7.4's checks in the Rust's order) from its effect
lemma, `TcpEffect.arrive_open_general_with_effect`, and states what it left
through the callees' own results:

* `aogw_rst`: an `<RST>`, `arrive_reset`;
* `aogw_checks`: PAWS rejects (`ack_owed` and `owes` set), or not acceptable
  and no zero-window allowance (`time_wait_again` on that);
* `aogw_syn_handled`: the SYN check (`arrive_open_syn`) handled the segment;
* `aogw_no_ack`: past the SYN check (`PostSyn`), no `<ACK>`: the row is unchanged;
* `aogw_ack`: past the SYN check, `arrive_ack_with`; a `Step` other than `Go`
  ends the run with `owes` raised by `ack_owed`, and `Go` answers `None`.

The Rust values the checks use (`receive_window`, `segment_length`,
`acceptable`, `lift_seq`, the PAWS verdict) are named by their own results;
`TcpLayerArrive` gives each one's meaning. The `Go` tail retains its actual text input and output. Its bookkeeping
preserves the output timer, clock and RTT, and its prefix preserves those
fields from the ACK row when the receive cursor is below the sequence limit.
-/

/-- The PAWS verdict of `paws_rejects` on row `c` for segment `sg`. -/
def pawsRejects {B E : Type} (c : conn.Conn B E) (sg : arrive.Seg) : Bool :=
  if (TcpProtoSpec.Flags.ofNat sg.flags.val).rst then false
  else match c.agreed.stamps with
    | .Off => false
    | .On => match sg.stamps with
      | none => false
      | some p => TcpProtoSpec.lt32 (UInt32.ofNat p.1.val) (UInt32.ofNat c.ts_recent.val) &&
        decide (c.now.val - c.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs)

/-- The checks before the SYN check passed: PAWS kept the segment and it is
acceptable or has the zero-window allowance. -/
def ChecksPass {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) : Prop :=
  pawsRejects c sg = false ∧
  ∀ L W isAcc ls, arrive.segment_length sg = ok L →
    conn.Conn.receive_window iR iM eR eM c = ok W →
    arrive.acceptable c.recv.next W sg.seq L = ok isAcc →
    seq.lift_seq c.recv.next sg.seq = ok ls →
    (isAcc = true ∨ zeroWindowAllow c sg W ls = true)

section Reads

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {c : conn.Conn B E} {sg : arrive.Seg} {r : TcpEffect.OpenReads}

/-- `<RST>` read clear is the segment's RST flag clear. -/
theorem rst_of_read (clear : arrive.has sg.flags arrive.RST = ok false) :
    (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false :=
  ok_inj ((has_rst sg.flags).symm.trans clear)

/-- Checks past `<RST>` read the segment's RST flag clear. -/
theorem checks_rst (checks : TcpEffect.OpenChecks iR iM eR eM c sg r) :
    (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false :=
  rst_of_read checks.readRst

/-- The SYN read of the checks is the segment's SYN flag. -/
theorem checks_syn (checks : TcpEffect.OpenChecks iR iM eR eM c sg r) :
    r.syn = (TcpProtoSpec.Flags.ofNat sg.flags.val).syn :=
  ok_inj (checks.readSyn.symm.trans (has_syn sg.flags))

/-- The ACK read of the checks is the segment's ACK flag. -/
theorem checks_ack (checks : TcpEffect.OpenChecks iR iM eR eM c sg r) :
    r.ack = (TcpProtoSpec.Flags.ofNat sg.flags.val).ack :=
  ok_inj (checks.readAck.symm.trans (has_ack sg.flags))

/-- The URG read of the checks is the segment's URG flag. -/
theorem checks_urg (checks : TcpEffect.OpenChecks iR iM eR eM c sg r) :
    r.urg = (TcpProtoSpec.Flags.ofNat sg.flags.val).urg :=
  ok_inj (checks.readUrg.symm.trans (has_urg sg.flags))

/-- The PAWS read of the checks is `pawsRejects`. -/
theorem checks_paws (checks : TcpEffect.OpenChecks iR iM eR eM c sg r) :
    r.paws = pawsRejects c sg :=
  ok_inj (checks.pawsRejects.symm.trans (paws_rejects_eq iR iM eR eM c sg))

/-- The zero-window allowance of the checks is `zeroWindowAllow`. -/
theorem checks_zero_window (checks : TcpEffect.OpenChecks iR iM eR eM c sg r) :
    r.zeroWindow c.incarnation.recv.next = zeroWindowAllow c sg r.window r.lifted := by
  simp only [TcpEffect.OpenReads.zeroWindow, zeroWindowAllow, checks_syn checks, checks_ack checks,
    checks_urg checks]

/-- With this end's SYN,ACK sent, PAWS rejects as `pawsRejects` says. -/
theorem checks_paws_hit (checks : TcpEffect.OpenChecks iR iM eR eM c sg r)
    (hunsent : user.Conn.syn_ack_unsent iR iM eR eM c = ok false) :
    r.pawsHit = pawsRejects c sg := by
  have sent : r.unsent = false := ok_inj (checks.synAckUnsent.symm.trans hunsent)
  simp only [TcpEffect.OpenReads.pawsHit, sent, Bool.not_false, Bool.and_true, checks_paws checks]

/-- The checks `ChecksPass` passes do not turn the segment away. -/
theorem checks_accepted (checks : TcpEffect.OpenChecks iR iM eR eM c sg r)
    (hpass : ChecksPass iR iM eR eM c sg) :
    r.rejected c.incarnation.recv.next = false := by
  have paws : r.paws = false := (checks_paws checks).trans hpass.1
  have go := hpass.2 r.length r.window r.acceptable r.lifted checks.segmentLength
    checks.receiveWindow checks.acceptable checks.liftSeq
  rw [← checks_zero_window checks] at go
  simp only [TcpEffect.OpenReads.rejected, TcpEffect.OpenReads.pawsHit, paws, Bool.false_and,
    Bool.false_or, Bool.and_eq_false_iff, Bool.not_eq_false']
  rcases go with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- Checks that do not turn the segment away found it acceptable or within the
zero-window allowance. -/
theorem checks_go (checks : TcpEffect.OpenChecks iR iM eR eM c sg r)
    (accepted : r.rejected c.incarnation.recv.next = false) :
    r.acceptable = true ∨ zeroWindowAllow c sg r.window r.lifted = true := by
  rw [← checks_zero_window checks]
  simp only [TcpEffect.OpenReads.rejected, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    Bool.not_eq_false'] at accepted
  exact accepted.2

/-- A segment without SYN is not retried. -/
theorem retry_needs_syn {out : conn.Conn B E} {lifted : U64} {paws unsent : Bool} {reply : arrive.Reply}
    (retry : arrive.Conn.retry_passive_syn iR iM eR eM c sg lifted paws unsent = ok (some reply, out))
    (noSyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false) : False := by
  have syn := ok_inj ((has_syn sg.flags).symm.trans
    (TcpEffect.retry_passive_syn_guard iR iM eR eM retry).readSyn)
  rw [noSyn] at syn; cases syn

/-- A segment with ACK is not retried. -/
theorem retry_needs_no_ack {out : conn.Conn B E} {lifted : U64} {paws unsent : Bool}
    {reply : arrive.Reply}
    (retry : arrive.Conn.retry_passive_syn iR iM eR eM c sg lifted paws unsent = ok (some reply, out))
    (ack : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true) : False := by
  have masked := congrArg (fun f : U8 => f.val.testBit 4)
    (TcpEffect.retry_passive_syn_guard iR iM eR eM retry).flags
  have bit : sg.flags.val.testBit 4 = true := ack
  simp only [UScalar.val_and, UScalar.val_or, Nat.testBit_and, Nat.testBit_or, bit,
    arrive.SYN_eq, arrive.ACK_eq] at masked
  exact absurd masked (by decide)

/-- Checks that turned the segment away without PAWS found it outside the
window and without the zero-window allowance. -/
theorem checks_outside (checks : TcpEffect.OpenChecks iR iM eR eM c sg r)
    (rejected : r.rejected c.incarnation.recv.next = true) (miss : r.pawsHit = false) :
    r.acceptable = false ∧ zeroWindowAllow c sg r.window r.lifted = false := by
  rw [← checks_zero_window checks]
  simp only [TcpEffect.OpenReads.rejected, miss, Bool.false_or, Bool.and_eq_true,
    Bool.not_eq_true'] at rejected
  exact rejected

end Reads

/-- The `<RST>` branch. -/
theorem aogw_rst {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' : conn.Conn B E)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = true) :
    reply = .None ∧ arrive.Conn.arrive_reset iR iM eR eM c sg.seq = ok c' := by
  have clear (read : arrive.has sg.flags arrive.RST = ok false) : False := by
    rw [rst_of_read read] at hr; cases hr
  match (TcpEffect.arrive_open_general_with_effect iR iM eR eM c sg bytes sack sack_len ce
    reply c').mp h with
  | .reset (reset := reset) .. => exact ⟨rfl, reset⟩
  | .unacceptable (checks := checks) ..
  | .passiveRetry (checks := checks) .. => exact (clear checks.readRst).elim
  | .syn (checks := checks) .. => exact (clear checks.readRst).elim
  | .noAck (checks := checks) .. => exact (clear checks.readRst).elim
  | .beforeSynAck (checks := checks) .. => exact (clear checks.readRst).elim
  | .stopped (checks := checks) .. => exact (clear checks.readRst).elim
  | .go (checks := checks) .. => exact (clear checks.readRst).elim

/-- The ordinary rejection path after the passive retry has declined. -/
def OrdinaryChecks {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (r : TcpEffect.OpenReads)
    (reply : arrive.Reply) (c' : conn.Conn B E) : Prop :=
  let pl : U64 :=
    if (TcpProtoSpec.Flags.ofNat sg.flags.val).syn && TcpEffect.synPaced c.incarnation.state
    then 0#u64 else r.length
  let challenge : conn.Conn B E := TcpEffect.oowAckRow c pl
  arrive.Conn.retry_passive_syn iR iM eR eM c sg r.lifted r.pawsHit r.unsent = ok (none, c) ∧
  (pawsRejects c sg = true → reply = .None ∧ c' = challenge) ∧
  (pawsRejects c sg = false → r.acceptable = false →
    zeroWindowAllow c sg r.window r.lifted = false →
    reply = .None ∧
      ∃ crossed,
      (if (TcpEffect.invalidAckPacedRow c pl).1 = false ∧
          sg.flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK) then
        arrive.Conn.crossing_syn_ack_arrived iR iM eR eM challenge sg
      else ok challenge) = ok crossed ∧
      arrive.Conn.time_wait_again iR iM eR eM crossed sg.flags sg.seq sg.text = ok c')

theorem aogw_checks_or_retry {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' : conn.Conn B E)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hunsent : user.Conn.syn_ack_unsent iR iM eR eM c = ok false) :
    ∃ r, TcpEffect.OpenChecks iR iM eR eM c sg r ∧
      (arrive.Conn.retry_passive_syn iR iM eR eM c sg r.lifted r.pawsHit r.unsent = ok (some reply, c') ∨
       OrdinaryChecks iR iM eR eM c sg r reply c') := by
  -- A run past the checks that did not turn the segment away meets neither clause.
  have passed {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r)
      (accepted : r.rejected c.incarnation.recv.next = false)
      (declined : arrive.Conn.retry_passive_syn iR iM eR eM c sg r.lifted r.pawsHit r.unsent =
        ok (none, c)) :
      OrdinaryChecks iR iM eR eM c sg r reply c' := by
    simp only [TcpEffect.OpenReads.rejected, checks_paws_hit checks hunsent,
      checks_zero_window checks, Bool.or_eq_false_iff] at accepted
    refine ⟨declined, fun hp => ?_, fun _ hna hnz => ?_⟩
    · rw [hp] at accepted; cases accepted.1
    · rw [hna, hnz] at accepted; cases accepted.2
  have ackDeclined {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r)
      (ack : r.ack = true) := TcpEffect.retry_passive_syn_of_ack iR iM eR eM c sg r.lifted
        r.pawsHit r.unsent (checks.readAck.trans (congrArg ok ack))
  match (TcpEffect.arrive_open_general_with_effect iR iM eR eM c sg bytes sack sack_len ce
    reply c').mp h with
  | .reset (readRst := readRst) .. => rw [ok_inj ((has_rst sg.flags).symm.trans readRst)] at hr; cases hr
  | .unacceptable (r := r) (paced := paced) (row0 := row0) (row1 := row1) (checks := checks)
      (retry := retry) (pacing := pacing) (answer := answer) (after := after) .. =>
    have hplEq : r.pacedLength c.incarnation.state =
        (if (TcpProtoSpec.Flags.ofNat sg.flags.val).syn && TcpEffect.synPaced c.incarnation.state
          then 0#u64 else r.length) := by
      unfold TcpEffect.OpenReads.pacedLength
      rw [ok_inj (checks.readSyn.symm.trans (has_syn sg.flags))]
    rw [hplEq, TcpEffect.invalid_ack_paced_eq] at pacing
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (ok_inj pacing)
    have hrow1Eq : row1 = TcpEffect.oowAckRow c
        (if (TcpProtoSpec.Flags.ofNat sg.flags.val).syn && TcpEffect.synPaced c.incarnation.state
          then 0#u64 else r.length) := answer
    rw [hrow1Eq] at after
    refine ⟨r, checks, Or.inr ⟨retry, fun hp => ?_, fun hp _ _ => ?_⟩⟩
    · match after with
      | .paws .. => exact ⟨rfl, rfl⟩
      | .crossing (miss := miss) .. =>
        rw [checks_paws_hit checks hunsent, hp] at miss; cases miss
      | .outside (miss := miss) .. =>
        rw [checks_paws_hit checks hunsent, hp] at miss; cases miss
    · match after with
      | .paws (hit := hit) .. =>
        rw [checks_paws_hit checks hunsent, hp] at hit; cases hit
      | .crossing (row2 := row2) (synAck := synAck) (crossed := crossed) (timeWait := timeWait) .. =>
        refine ⟨rfl, row2, ?_, timeWait⟩
        rw [ite_eq_left synAck]
        exact crossed
      | .outside (notSynAck := notSynAck) (timeWait := timeWait) .. =>
        refine ⟨rfl, _, ?_, timeWait⟩
        rw [ite_eq_right notSynAck]
  | .passiveRetry (checks := checks) (retry := retry) .. =>
    exact ⟨_, checks, Or.inl retry⟩
  | .syn (checks := checks) (accepted := accepted) (retry := retry) .. =>
    exact ⟨_, checks, Or.inr (passed checks accepted retry)⟩
  | .noAck (checks := checks) (accepted := accepted) (retry := retry) .. =>
    exact ⟨_, checks, Or.inr (passed checks accepted retry)⟩
  | .beforeSynAck (checks := checks) (accepted := accepted) (ack := ack) .. =>
    exact ⟨_, checks, Or.inr (passed checks accepted (ackDeclined checks ack))⟩
  | .stopped (checks := checks) (accepted := accepted) (ack := ack) .. =>
    exact ⟨_, checks, Or.inr (passed checks accepted (ackDeclined checks ack))⟩
  | .go (checks := checks) (accepted := accepted) (ack := ack) .. =>
    exact ⟨_, checks, Or.inr (passed checks accepted (ackDeclined checks ack))⟩

theorem aogw_checks {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' : conn.Conn B E)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hunsent : user.Conn.syn_ack_unsent iR iM eR eM c = ok false)
    (noRetry : ∀ r, TcpEffect.OpenChecks iR iM eR eM c sg r →
      arrive.Conn.retry_passive_syn iR iM eR eM c sg r.lifted r.pawsHit r.unsent ≠ ok (some reply, c')) :
    ∃ L W isAcc ls,
      arrive.segment_length sg = ok L ∧
      conn.Conn.receive_window iR iM eR eM c = ok W ∧
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc ∧
      seq.lift_seq c.recv.next sg.seq = ok ls ∧
      let pl : U64 :=
        if (TcpProtoSpec.Flags.ofNat sg.flags.val).syn && TcpEffect.synPaced c.incarnation.state
        then 0#u64 else L
      let challenge : conn.Conn B E := TcpEffect.oowAckRow c pl
      (pawsRejects c sg = true → reply = .None ∧ c' = challenge) ∧
      (pawsRejects c sg = false → isAcc = false → zeroWindowAllow c sg W ls = false →
        reply = .None ∧ ∃ crossed,
          (if (TcpEffect.invalidAckPacedRow c pl).1 = false ∧
              sg.flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK) then
            arrive.Conn.crossing_syn_ack_arrived iR iM eR eM challenge sg
          else ok challenge) = ok crossed ∧
          arrive.Conn.time_wait_again iR iM eR eM crossed sg.flags sg.seq sg.text = ok c') := by
  obtain ⟨r, checks, retry | ordinary⟩ :=
    aogw_checks_or_retry iR iM eR eM c sg bytes sack sack_len ce reply c' h hr hunsent
  · exact (noRetry r checks retry).elim
  · refine ⟨_, _, _, _, checks.segmentLength, checks.receiveWindow, checks.acceptable,
      checks.liftSeq, ordinary.2.1, ordinary.2.2⟩

/-- A SYN that ends at the fourth check: dropped, `arrive_open_syn`'s row. -/
theorem aogw_syn_handled {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' : conn.Conn B E)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hpass : ChecksPass iR iM eR eM c sg)
    (ends : ∀ r, TcpEffect.OpenChecks iR iM eR eM c sg r → r.synEnds c = true)
    (noRetry : ∀ r, TcpEffect.OpenChecks iR iM eR eM c sg r →
      arrive.Conn.retry_passive_syn iR iM eR eM c sg r.lifted r.pawsHit r.unsent ≠ ok (some reply, c')) :
    reply = .None ∧ arrive.Conn.arrive_open_syn iR iM eR eM c sg = ok c' := by
  have ended {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r)
      (goesOn : r.synEnds c = false) : False := by
    rw [ends r checks] at goesOn; cases goesOn
  match (TcpEffect.arrive_open_general_with_effect iR iM eR eM c sg bytes sack sack_len ce
    reply c').mp h with
  | .reset (readRst := readRst) .. => rw [ok_inj ((has_rst sg.flags).symm.trans readRst)] at hr; cases hr
  | .unacceptable (checks := checks) (rejected := rejected) .. =>
    rw [checks_accepted checks hpass] at rejected; cases rejected
  | .passiveRetry (checks := checks) (retry := retry) .. => exact (noRetry _ checks retry).elim
  | .syn (openSyn := openSyn) .. => exact ⟨rfl, openSyn⟩
  | .noAck (checks := checks) (goesOn := goesOn) .. => exact (ended checks goesOn).elim
  | .beforeSynAck (checks := checks) (goesOn := goesOn) .. => exact (ended checks goesOn).elim
  | .stopped (checks := checks) (goesOn := goesOn) .. => exact (ended checks goesOn).elim
  | .go (checks := checks) (goesOn := goesOn) .. => exact (ended checks goesOn).elim

/- From the checks to the ACK stage on the `PostSyn` row `c1`. -/
/-- No `<ACK>`: the receive stops before applying CE. -/
theorem aogw_no_ack {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' c1 : conn.Conn B E)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hpass : ChecksPass iR iM eR eM c sg)
    (hpost : PostSyn iR iM eR eM c sg c1)
    (hna : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = false) :
    reply = .None ∧ c' = c1 := by
  obtain ⟨past, hc1⟩ := hpost
  rw [hc1]
  have isAck {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r)
      (ack : r.ack = true) : False := by
    rw [checks_ack checks, hna] at ack; cases ack
  match (TcpEffect.arrive_open_general_with_effect iR iM eR eM c sg bytes sack sack_len ce
    reply c').mp h with
  | .reset (readRst := readRst) .. => rw [ok_inj ((has_rst sg.flags).symm.trans readRst)] at hr; cases hr
  | .unacceptable (checks := checks) (rejected := rejected) .. =>
    rw [checks_accepted checks hpass] at rejected; cases rejected
  | .passiveRetry (checks := checks) (retry := retry) .. => cases ok_inj ((past _ checks).2.symm.trans retry)
  | .syn (checks := checks) (syn := syn) .. => rw [(past _ checks).1] at syn; cases syn
  | .noAck .. => exact ⟨rfl, rfl⟩
  | .beforeSynAck (checks := checks) (ack := ack) .. => exact (isAck checks ack).elim
  | .stopped (checks := checks) (ack := ack) .. => exact (isAck checks ack).elim
  | .go (checks := checks) (ack := ack) .. => exact (isAck checks ack).elim

section GoFrames

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The `Go` tail up to the text keeps, from the ACK row `row1` (with RCV.NXT
below the sequence limit), the retransmit timer, the clock, the RTT state,
the receive state, the row state, the receive buffer and its early runs,
the text bookkeeping, the host frame, a sound cold mask, the ECN hold and
the TIME-WAIT reopen mark. -/
theorem go_entered {row1 row2 row3 row4 entered : conn.Conn B E} {sg : arrive.Seg}
    {ce acc cwr syn : Bool}
    (heard : alive.Conn.heard iR iM eR eM row1 row1.now = ok row2)
    (stamp : TcpEffect.GoStamp iR iM eR eM row2 sg acc row3)
    (mark : TcpEffect.GoMark iR iM eR eM row3 ce acc cwr row4)
    (synAck : TcpEffect.GoSynAckEcn iR iM eR eM row4 sg syn entered)
    (bounded : row1.recv.next.val < seq.LIMIT.val) :
    entered.timers.retransmit = row1.timers.retransmit ∧ entered.now = row1.now ∧ entered.rtt = row1.rtt ∧
      entered.recv = row1.recv ∧ entered.state = row1.state ∧ entered.recv_buffer = row1.recv_buffer ∧
      entered.early = row1.early ∧ recvTextFields entered = recvTextFields row1 ∧
      TextHostFrame row1 entered ∧
      (TcpLayerTopInv.ColdMaskSound row1 → TcpLayerTopInv.ColdMaskSound entered) ∧
      entered.ecn.timer_hold = row1.ecn.timer_hold ∧ entered.reopen.from_tw = row1.reopen.from_tw := by
  obtain ⟨hrecv, htimer, hnow, hrtt, hstate, hring, hearly, hfin, hhost, hsound, hhold, hreopen⟩ :=
    heard_timer_frame iR iM eR eM row1 row2 heard
  have stamped : row3.timers.retransmit = row2.timers.retransmit ∧ row3.now = row2.now ∧
      row3.rtt = row2.rtt ∧ row3.recv = row2.recv ∧ row3.state = row2.state ∧
      row3.recv_buffer = row2.recv_buffer ∧ row3.early = row2.early ∧
      recvTextFields row3 = recvTextFields row2 ∧ TextHostFrame row2 row3 ∧
      (TcpLayerTopInv.ColdMaskSound row2 → TcpLayerTopInv.ColdMaskSound row3) ∧
      row3.ecn.timer_hold = row2.ecn.timer_hold ∧ row3.reopen.from_tw = row2.reopen.from_tw := by
    match stamp with
    | .noted (note := note) .. =>
      exact timestamp_timer_frame iR iM eR eM row2 row3 sg (by rw [hrecv]; exact bounded) note
    | .kept .. => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, id, rfl, rfl⟩
  have marked : row4.timers.retransmit = row3.timers.retransmit ∧ row4.now = row3.now ∧
      row4.rtt = row3.rtt ∧ row4.recv = row3.recv ∧ row4.state = row3.state ∧
      row4.recv_buffer = row3.recv_buffer ∧ row4.early = row3.early ∧
      recvTextFields row4 = recvTextFields row3 ∧ TextHostFrame row3 row4 ∧
      (TcpLayerTopInv.ColdMaskSound row3 → TcpLayerTopInv.ColdMaskSound row4) ∧
      row4.ecn.timer_hold = row3.ecn.timer_hold ∧ row4.reopen.from_tw = row3.reopen.from_tw := by
    match mark with
    | .marked (refresh := refresh) .. =>
      obtain ⟨mask, eq, deferred, sound⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec
        iR iM eR eM { row3 with incarnation.ecn := { row3.incarnation.ecn with ece_owed := true } }
      rw [refresh] at eq
      obtain rfl := ok_inj eq
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, deferred⟩,
        fun _ => sound, rfl, rfl⟩
    | .unmarked .. =>
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, rfl⟩
      · intro sound
        unfold TcpEffect.ecnCleared
        split
        · split
          · exact TcpLayerTopCloseArriveSyncSpec.cold_mask_clear_ece sound
          · exact sound
        · exact sound
      · unfold TcpEffect.ecnCleared
        split
        · split <;> rfl
        · rfl
  have settled : entered.timers.retransmit = row4.timers.retransmit ∧ entered.now = row4.now ∧
      entered.rtt = row4.rtt ∧ entered.recv = row4.recv ∧ entered.state = row4.state ∧
      entered.recv_buffer = row4.recv_buffer ∧ entered.early = row4.early ∧
      recvTextFields entered = recvTextFields row4 ∧ TextHostFrame row4 entered ∧
      (TcpLayerTopInv.ColdMaskSound row4 → TcpLayerTopInv.ColdMaskSound entered) ∧
      entered.ecn.timer_hold = row4.ecn.timer_hold ∧
      entered.reopen.from_tw = row4.reopen.from_tw := by
    cases syn with
    | true =>
      obtain ⟨_, settle, refresh⟩ := synAck
      obtain ⟨ece, cwr, -, -, rfl⟩ := (TcpEffect.syn_ack_ecn_effect iR iM eR eM _ _ _).mp settle
      obtain ⟨mask, eq, deferred, sound⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec
        iR iM eR eM (TcpEffect.ecnOffIf (!(ece && !cwr)) row4)
      rw [refresh] at eq
      obtain rfl := ok_inj eq
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, deferred⟩,
        fun _ => sound, rfl, rfl⟩
    | false =>
      obtain rfl : entered = row4 := synAck
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, id, rfl, rfl⟩
  obtain ⟨stimer, snow, srtt, srecv, sstate, sring, searly, sfin, shost, ssound, shold, sreopen⟩ :=
    stamped
  obtain ⟨mtimer, mnow, mrtt, mrecv, mstate, mring, mearly, mfin, mhost, msound, mhold, mreopen⟩ :=
    marked
  obtain ⟨atimer, anow, artt, arecv, astate, aring, aearly, afin, ahost, asound, ahold, areopen⟩ :=
    settled
  exact ⟨atimer.trans (mtimer.trans (stimer.trans htimer)),
    anow.trans (mnow.trans (snow.trans hnow)), artt.trans (mrtt.trans (srtt.trans hrtt)),
    arecv.trans (mrecv.trans (srecv.trans hrecv)), astate.trans (mstate.trans (sstate.trans hstate)),
    aring.trans (mring.trans (sring.trans hring)), aearly.trans (mearly.trans (searly.trans hearly)),
    afin.trans (mfin.trans (sfin.trans hfin)), ((hhost.trans shost).trans mhost).trans ahost,
    fun sound => asound (msound (ssound (hsound sound))), ahold.trans (mhold.trans (shold.trans hhold)),
    areopen.trans (mreopen.trans (sreopen.trans hreopen))⟩

/-- Without SYN the ECN setting of a SYN,ACK is not taken. -/
theorem go_syn_ack_kept {row4 entered : conn.Conn B E} {sg : arrive.Seg} {syn : Bool}
    (readSyn : (ok syn : Result Bool) = ok (TcpProtoSpec.Flags.ofNat sg.flags.val).syn)
    (noSyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (synAck : TcpEffect.GoSynAckEcn iR iM eR eM row4 sg syn entered) : entered = row4 := by
  rw [ok_inj readSyn, noSyn] at synAck
  exact synAck

/-- The last step of the `Go` tail: a CLOSED row as it is, any other with
`owes` raised by `moreOwed`. -/
theorem go_owes_shape {row6 row' : conn.Conn B E}
    (owes : TcpEffect.GoOwes iR iM eR eM row6 row') :
    (row6.incarnation.state = .Closed ∧ row' = row6) ∨
      (row6.incarnation.state ≠ .Closed ∧ ∃ u, conn.Conn.unsent iR iM eR eM row6 = ok u ∧
        row' = { row6 with owes := row6.owes || TcpEffect.moreOwed row6 u }) := by
  match owes with
  | .closed (closed := closed) .. => exact Or.inl ⟨closed, rfl⟩
  | .live (u := u) (live := live) (unsent := unsent) .. =>
    refine Or.inr ⟨live, u, unsent, ?_⟩
    by_cases more : TcpEffect.moreOwed row6 u = true
    · rw [ite_eq_left more, more, Bool.or_true]
    · rw [ite_eq_right more, Bool.eq_false_iff.mpr more, Bool.or_false]

end GoFrames

/-- With `<ACK>`, past the first four checks (`passed`): `arrive_ack_with`; a `Step` other than
`Go` ends the run. The segment may be an old SYN. -/
theorem aogw_ack_with_text_passed {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' : conn.Conn B E)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hunsent : user.Conn.syn_ack_unsent iR iM eR eM c = ok false)
    (passed : ∀ r, TcpEffect.OpenChecks iR iM eR eM c sg r →
      r.rejected c.incarnation.recv.next = false ∧ r.synEnds c = false)
    (hya : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true) :
    ∃ step c2,
      arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (step, c2) ∧
      (step ≠ .Go → reply = stepReply step ∧ c' = { c2 with owes := c2.ack_owed || c2.owes }) ∧
      (step = .Go → reply = .None ∧
        (c'.state ≠ .Closed → c'.send.fin = .Queued → c'.owes = true) ∧
        ∃ textInput textOutput,
          arrive.Conn.arrive_text iR iM eR eM textInput sg bytes = ok textOutput ∧
          c'.timers.retransmit = textOutput.timers.retransmit ∧
          c'.now = textOutput.now ∧ c'.rtt = textOutput.rtt ∧
          (c2.recv.next.val < seq.LIMIT.val →
            textInput.timers.retransmit = c2.timers.retransmit ∧
            textInput.now = c2.now ∧ textInput.rtt = c2.rtt ∧
            textInput.recv = c2.recv ∧ textInput.state = c2.state ∧ textInput.recv_buffer = c2.recv_buffer ∧
        textInput.early = c2.early ∧ recvTextFields textInput = recvTextFields c2 ∧
            TextHostFrame c2 textInput ∧
            (TcpLayerTopInv.ColdMaskSound c2 → TcpLayerTopInv.ColdMaskSound textInput) ∧
            textInput.ecn.timer_hold = c2.ecn.timer_hold ∧
            textInput.reopen.from_tw = c2.reopen.from_tw) ∧
          c'.state = textOutput.state ∧
          (TcpLayerTopInv.ColdMaskSound textOutput → TcpLayerTopInv.ColdMaskSound c') ∧
          c'.recv = textOutput.recv ∧ c'.recv_buffer = textOutput.recv_buffer ∧
          c'.early = textOutput.early ∧ recvTextFields c' = recvTextFields textOutput ∧
          TextHostFrame textOutput c' ∧
          (textOutput.ack_owed = true → c'.ack_owed = true) ∧
          (c'.state ≠ .Closed → textOutput.ack_owed = true → c'.owes = true) ∧
          c'.ecn.timer_hold = textOutput.ecn.timer_hold) := by
  match (TcpEffect.arrive_open_general_with_effect iR iM eR eM c sg bytes sack sack_len ce
    reply c').mp h with
  | .reset (readRst := readRst) .. => rw [ok_inj ((has_rst sg.flags).symm.trans readRst)] at hr; cases hr
  | .unacceptable (checks := checks) (rejected := rejected) .. =>
    rw [(passed _ checks).1] at rejected; cases rejected
  | .passiveRetry (retry := retry) .. => exact (retry_needs_no_ack retry hya).elim
  | .syn (checks := checks) (syn := syn) .. => rw [(passed _ checks).2] at syn; cases syn
  | .noAck (checks := checks) (noAck := noAck) .. => rw [checks_ack checks, hya] at noAck; cases noAck
  | .beforeSynAck (checks := checks) (unsent := unsent) .. =>
    rw [ok_inj (checks.synAckUnsent.symm.trans hunsent)] at unsent; cases unsent
  | .stopped (step := step) (row1 := row1) (ackWith := ackWith) (notGo := notGo) .. =>
    exact ⟨step, row1, ackWith, fun _ => ⟨rfl, rfl⟩, fun go => absurd go notGo⟩
  | .go (r := r) (row1 := row1) (ackWith := ackWith) (tail := tail) .. =>
    refine ⟨.Go, row1, ackWith, fun ng => absurd rfl ng, fun _ => ?_⟩
    match tail with
    | .run (entered := entered) (row5 := row5) (heard := heard) (stamp := stamp) (mark := mark)
        (synAck := synAck) (text := text) (owes := owes) .. =>
    obtain ⟨owed, at_, answered, keepsOwed, _⟩ := answer_outside_shape r.acceptable r.length row5
    rw [answered] at owes
    rcases go_owes_shape iR iM eR eM owes with ⟨closed, rfl⟩ | ⟨live, u, _, rfl⟩
    · refine ⟨rfl, fun live => absurd closed live, entered, row5, text, rfl, rfl, rfl,
        go_entered iR iM eR eM heard stamp mark synAck, rfl, id, rfl, rfl, rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl⟩, keepsOwed, fun live => absurd closed live, rfl⟩
    · refine ⟨rfl, fun _ queued => ?_, entered, row5, text, rfl, rfl, rfl,
        go_entered iR iM eR eM heard stamp mark synAck, rfl, id, rfl, rfl, rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl⟩, keepsOwed, fun _ acked => ?_, rfl⟩
      · have pending : TcpEffect.finPending { row5 with
            incarnation.ack_owed := owed
            incarnation.recv_cold.invalid_ack_at := at_ } = true := by
          unfold TcpEffect.finPending
          rw [show row5.incarnation.send.fin = .Queued from queued]
        show (_ || TcpEffect.moreOwed _ u) = true
        simp only [TcpEffect.moreOwed, pending, Bool.or_true, Bool.true_or]
      · show (_ || TcpEffect.moreOwed _ u) = true
        simp only [TcpEffect.moreOwed, keepsOwed acked, Bool.or_true, Bool.true_or]

/-- With `<ACK>`: `arrive_ack_with`; a `Step` other than `Go` ends the run. -/
theorem aogw_ack_with_text {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' c1 : conn.Conn B E)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hunsent : user.Conn.syn_ack_unsent iR iM eR eM c = ok false)
    (hpass : ChecksPass iR iM eR eM c sg)
    (hpost : PostSyn iR iM eR eM c sg c1)
    (hya : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true) :
    ∃ step c2,
      arrive.Conn.arrive_ack_with iR iM eR eM c1 sg sack sack_len = ok (step, c2) ∧
      (step ≠ .Go → reply = stepReply step ∧ c' = { c2 with owes := c2.ack_owed || c2.owes }) ∧
      (step = .Go → reply = .None ∧
        (c'.state ≠ .Closed → c'.send.fin = .Queued → c'.owes = true) ∧
        ∃ textInput textOutput,
          arrive.Conn.arrive_text iR iM eR eM textInput sg bytes = ok textOutput ∧
          c'.timers.retransmit = textOutput.timers.retransmit ∧
          c'.now = textOutput.now ∧ c'.rtt = textOutput.rtt ∧
          (c2.recv.next.val < seq.LIMIT.val →
            textInput.timers.retransmit = c2.timers.retransmit ∧
            textInput.now = c2.now ∧ textInput.rtt = c2.rtt ∧
            textInput.recv = c2.recv ∧ textInput.state = c2.state ∧ textInput.recv_buffer = c2.recv_buffer ∧
        textInput.early = c2.early ∧ recvTextFields textInput = recvTextFields c2 ∧
            TextHostFrame c2 textInput ∧
            (TcpLayerTopInv.ColdMaskSound c2 → TcpLayerTopInv.ColdMaskSound textInput) ∧
            textInput.ecn.timer_hold = c2.ecn.timer_hold ∧
            textInput.reopen.from_tw = c2.reopen.from_tw) ∧
          c'.state = textOutput.state ∧
          (TcpLayerTopInv.ColdMaskSound textOutput → TcpLayerTopInv.ColdMaskSound c') ∧
          c'.recv = textOutput.recv ∧ c'.recv_buffer = textOutput.recv_buffer ∧
          c'.early = textOutput.early ∧ recvTextFields c' = recvTextFields textOutput ∧
          TextHostFrame textOutput c' ∧
          (textOutput.ack_owed = true → c'.ack_owed = true) ∧
          (c'.state ≠ .Closed → textOutput.ack_owed = true → c'.owes = true) ∧
          c'.ecn.timer_hold = textOutput.ecn.timer_hold) := by
  obtain ⟨past, rfl⟩ := hpost
  exact aogw_ack_with_text_passed iR iM eR eM _ sg bytes sack sack_len ce reply c' h hr hunsent
    (fun r checks => ⟨checks_accepted checks hpass, (past r checks).1⟩) hya

/-- A completed run on a segment that goes past the first four checks (`passed`), with `<ACK>`,
whose ACK check answered `Go` from `c2`: no reply and the `Go` tail from
`c2`, with the acceptance of the checks. The segment may be an old SYN. -/
theorem aogw_go_run_passed {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' c2 : conn.Conn B E)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (passed : ∀ r, TcpEffect.OpenChecks iR iM eR eM c sg r →
      r.rejected c.incarnation.recv.next = false ∧ r.synEnds c = false)
    (hya : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) :
    reply = .None ∧ ∃ r, TcpEffect.OpenChecks iR iM eR eM c sg r ∧
      TcpEffect.GoTail iR iM eR eM c2 sg bytes ce r.acceptable r.length c' := by
  have hunsent := TcpLayerSackEcn.syn_ack_unsent_false_of_ack_go iR iM eR eM c c2 sg sack sack_len hgo
  match (TcpEffect.arrive_open_general_with_effect iR iM eR eM c sg bytes sack sack_len ce
    reply c').mp h with
  | .reset (readRst := readRst) .. => rw [ok_inj ((has_rst sg.flags).symm.trans readRst)] at hr; cases hr
  | .unacceptable (checks := checks) (rejected := rejected) .. =>
    rw [(passed _ checks).1] at rejected; cases rejected
  | .passiveRetry (retry := retry) .. => exact (retry_needs_no_ack retry hya).elim
  | .syn (checks := checks) (syn := syn) .. =>
    rw [(passed _ checks).2] at syn; cases syn
  | .noAck (checks := checks) (noAck := noAck) .. => rw [checks_ack checks, hya] at noAck; cases noAck
  | .beforeSynAck (checks := checks) (unsent := unsent) .. =>
    rw [ok_inj (checks.synAckUnsent.symm.trans hunsent)] at unsent; cases unsent
  | .stopped (ackWith := ackWith) (notGo := notGo) .. =>
    rw [hgo] at ackWith
    exact absurd (Prod.mk.inj (ok_inj ackWith)).1.symm notGo
  | .go (checks := checks) (ackWith := ackWith) (tail := tail) .. =>
    rw [hgo] at ackWith
    obtain rfl := (Prod.mk.inj (ok_inj ackWith)).2
    exact ⟨rfl, _, checks, tail⟩

/-- A segment without SYN that the checks keep goes past the first four checks. -/
theorem passed_of_no_syn {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c : conn.Conn B E} {sg : arrive.Seg}
    (hpass : ChecksPass iR iM eR eM c sg)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false) :
    ∀ r, TcpEffect.OpenChecks iR iM eR eM c sg r →
      r.rejected c.incarnation.recv.next = false ∧ r.synEnds c = false :=
  fun _ checks => ⟨checks_accepted checks hpass,
    TcpEffect.OpenReads.synEnds_of_no_syn c ((checks_syn checks).trans hsyn)⟩

/-- `aogw_go_run_passed` for a segment without SYN. -/
theorem aogw_go_run {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' c2 : conn.Conn B E)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hpass : ChecksPass iR iM eR eM c sg)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hya : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) :
    reply = .None ∧ ∃ r, TcpEffect.OpenChecks iR iM eR eM c sg r ∧
      TcpEffect.GoTail iR iM eR eM c2 sg bytes ce r.acceptable r.length c' :=
  aogw_go_run_passed iR iM eR eM c sg bytes sack sack_len ce reply c' c2 h hr
    (passed_of_no_syn hpass hsyn) hya hgo

#print axioms aogw_ack_with_text
#print axioms aogw_rst
#print axioms aogw_checks
#print axioms aogw_syn_handled
#print axioms aogw_no_ack
end TcpLayerTopDataGeneralOpenBranch
