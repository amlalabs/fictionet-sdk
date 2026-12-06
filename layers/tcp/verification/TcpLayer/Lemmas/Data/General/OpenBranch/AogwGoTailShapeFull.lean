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
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Data.Fast.ArriveSackRecoverySpec
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.SackEcn.JoinEarlyHeldEcnEq
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.ArriveOpenGeneralWith

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerTopDataGeneralOpenBranch

open TcpLayerTopCloseArriveTextSpec (TextHostFrame)

open TcpLayerArrive (ok_inj has_rst has_syn has_ack has_urg has_cwr paws_rejects_eq)

/-! # `arrive_open_general_with`: its branches (`TcpLayerTopDataGeneralOpenBranch`)

Each theorem here reads one branch of `arrive.Conn.arrive_open_general_with`
(RFC 9293 section 3.10.7.4's checks in the Rust's order) from its effect
lemma, `TcpEffect.arrive_open_general_with_effect`, and states what it left
through the callees' own results:

* `aogw_rst`: an `<RST>`, `arrive_reset`;
* `aogw_missing`: Timestamps negotiated and no TSopt (RFC 7323 section 3.2),
  the row as it was;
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

/-- Timestamps are negotiated and the segment carries no TSopt. -/
def missingStamp {B E : Type} (c : conn.Conn B E) (sg : arrive.Seg) : Bool :=
  (match c.agreed.stamps with | .On => true | .Off => false) && core.option.Option.is_none sg.stamps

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

/-- Checks that turned the segment away without PAWS found it outside the
window and without the zero-window allowance. -/
theorem checks_outside (checks : TcpEffect.OpenChecks iR iM eR eM c sg r)
    (rejected : r.rejected c.incarnation.recv.next = true) (miss : r.pawsHit = false) :
    r.acceptable = false ∧ zeroWindowAllow c sg r.window r.lifted = false := by
  rw [← checks_zero_window checks]
  simp only [TcpEffect.OpenReads.rejected, miss, Bool.false_or, Bool.and_eq_true,
    Bool.not_eq_true'] at rejected
  exact rejected

/-- `missingStamp`: Timestamps on and no TSopt. -/
theorem missing_iff : missingStamp c sg = true ↔
    (c.incarnation.agreed.stamps = .On ∧ sg.stamps = none) := by
  unfold missingStamp
  simp only [conn.Conn.agreed]
  cases c.incarnation.agreed.stamps <;> cases sg.stamps <;> simp

/-- The TSopt test of the checks rules out `missingStamp`. -/
theorem checks_missing (checks : TcpEffect.OpenChecks iR iM eR eM c sg r)
    (hunsent : user.Conn.syn_ack_unsent iR iM eR eM c = ok false)
    (hm : missingStamp c sg = true) : False := by
  have sent : r.unsent = false := ok_inj (checks.synAckUnsent.symm.trans hunsent)
  obtain ⟨on, noStamp⟩ := missing_iff.mp hm
  exact checks.stampsKept ⟨on, noStamp, sent⟩

/-- `Timestamps on, no TSopt` is `missingStamp`. -/
theorem missing_of (on : c.incarnation.agreed.stamps = .On) (noStamp : sg.stamps = none) :
    missingStamp c sg = true :=
  missing_iff.mpr ⟨on, noStamp⟩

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
  | .stampMissing (readRst := readRst) .. => exact (clear readRst).elim
  | .unacceptable (checks := checks) .. => exact (clear checks.readRst).elim
  | .syn (checks := checks) .. => exact (clear checks.readRst).elim
  | .noAck (checks := checks) .. => exact (clear checks.readRst).elim
  | .beforeSynAck (checks := checks) .. => exact (clear checks.readRst).elim
  | .stopped (checks := checks) .. => exact (clear checks.readRst).elim
  | .go (checks := checks) .. => exact (clear checks.readRst).elim

/-- Timestamps negotiated and no TSopt: dropped, the row as it was. -/
theorem aogw_missing {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' : conn.Conn B E)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hunsent : user.Conn.syn_ack_unsent iR iM eR eM c = ok false)
    (hm : missingStamp c sg = true) :
    reply = .None ∧ c' = c := by
  match (TcpEffect.arrive_open_general_with_effect iR iM eR eM c sg bytes sack sack_len ce
    reply c').mp h with
  | .reset (readRst := readRst) .. => rw [ok_inj ((has_rst sg.flags).symm.trans readRst)] at hr; cases hr
  | .stampMissing .. => exact ⟨rfl, rfl⟩
  | .unacceptable (checks := checks) .. => exact (checks_missing checks hunsent hm).elim
  | .syn (checks := checks) .. => exact (checks_missing checks hunsent hm).elim
  | .noAck (checks := checks) .. => exact (checks_missing checks hunsent hm).elim
  | .beforeSynAck (checks := checks) .. => exact (checks_missing checks hunsent hm).elim
  | .stopped (checks := checks) .. => exact (checks_missing checks hunsent hm).elim
  | .go (checks := checks) .. => exact (checks_missing checks hunsent hm).elim

/-- PAWS rejects, or the segment is not acceptable and has no zero-window
allowance: an ACK is owed. -/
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
    (hm : missingStamp c sg = false) :
    ∃ L W isAcc ls,
      arrive.segment_length sg = ok L ∧
      conn.Conn.receive_window iR iM eR eM c = ok W ∧
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc ∧
      seq.lift_seq c.recv.next sg.seq = ok ls ∧
      (pawsRejects c sg = true →
        reply = .None ∧ c' = { c with owes := true, incarnation.ack_owed := true }) ∧
      (pawsRejects c sg = false → isAcc = false → zeroWindowAllow c sg W ls = false →
        let challenge : conn.Conn B E := { c with owes := true, incarnation.ack_owed := true }
        reply = .None ∧ ∃ crossed,
          (if sg.flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK) then
            arrive.Conn.crossing_syn_ack_arrived iR iM eR eM challenge sg
          else ok challenge) = ok crossed ∧
          arrive.Conn.time_wait_again iR iM eR eM crossed sg.flags sg.seq sg.text = ok c') := by
  -- A run past the checks that did not turn the segment away meets neither clause.
  have passed {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r)
      (accepted : r.rejected c.incarnation.recv.next = false) :
      (pawsRejects c sg = true →
        reply = .None ∧ c' = { c with owes := true, incarnation.ack_owed := true }) ∧
      (pawsRejects c sg = false → r.acceptable = false →
        zeroWindowAllow c sg r.window r.lifted = false →
        let challenge : conn.Conn B E := { c with owes := true, incarnation.ack_owed := true }
        reply = .None ∧ ∃ crossed,
          (if sg.flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK) then
            arrive.Conn.crossing_syn_ack_arrived iR iM eR eM challenge sg
          else ok challenge) = ok crossed ∧
          arrive.Conn.time_wait_again iR iM eR eM crossed sg.flags sg.seq sg.text = ok c') := by
    simp only [TcpEffect.OpenReads.rejected, checks_paws_hit checks hunsent,
      checks_zero_window checks, Bool.or_eq_false_iff] at accepted
    refine ⟨fun hp => ?_, fun _ hna hnz => ?_⟩
    · rw [hp] at accepted; cases accepted.1
    · rw [hna, hnz] at accepted; cases accepted.2
  match (TcpEffect.arrive_open_general_with_effect iR iM eR eM c sg bytes sack sack_len ce
    reply c').mp h with
  | .reset (readRst := readRst) .. => rw [ok_inj ((has_rst sg.flags).symm.trans readRst)] at hr; cases hr
  | .stampMissing (on := on) (missing := noStamp) .. => rw [missing_of on noStamp] at hm; cases hm
  | .unacceptable (r := r) (checks := checks) (answer := answer) (after := after) .. =>
    subst answer
    refine ⟨r.length, r.window, r.acceptable, r.lifted, checks.segmentLength, checks.receiveWindow,
      checks.acceptable, checks.liftSeq, fun hp => ?_, fun hp _ _ => ?_⟩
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
        refine ⟨rfl, TcpEffect.ackOwed c, ?_, timeWait⟩
        rw [ite_eq_right notSynAck]
        rfl
  | .syn (checks := checks) (accepted := accepted) .. =>
    exact ⟨_, _, _, _, checks.segmentLength, checks.receiveWindow, checks.acceptable,
      checks.liftSeq, passed checks accepted⟩
  | .noAck (checks := checks) (accepted := accepted) .. =>
    exact ⟨_, _, _, _, checks.segmentLength, checks.receiveWindow, checks.acceptable,
      checks.liftSeq, passed checks accepted⟩
  | .beforeSynAck (checks := checks) (accepted := accepted) .. =>
    exact ⟨_, _, _, _, checks.segmentLength, checks.receiveWindow, checks.acceptable,
      checks.liftSeq, passed checks accepted⟩
  | .stopped (checks := checks) (accepted := accepted) .. =>
    exact ⟨_, _, _, _, checks.segmentLength, checks.receiveWindow, checks.acceptable,
      checks.liftSeq, passed checks accepted⟩
  | .go (checks := checks) (accepted := accepted) .. =>
    exact ⟨_, _, _, _, checks.segmentLength, checks.receiveWindow, checks.acceptable,
      checks.liftSeq, passed checks accepted⟩

/-- The SYN check handled the segment: dropped, `arrive_open_syn`'s row. -/
theorem aogw_syn_handled {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' : conn.Conn B E)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hunsent : user.Conn.syn_ack_unsent iR iM eR eM c = ok false)
    (hm : missingStamp c sg = false)
    (hpass : ChecksPass iR iM eR eM c sg)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = true) :
    reply = .None ∧ arrive.Conn.arrive_open_syn iR iM eR eM c sg = ok c' := by
  have isSyn {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r)
      (noSyn : r.syn = false) : False := by
    rw [checks_syn checks, hsyn] at noSyn; cases noSyn
  match (TcpEffect.arrive_open_general_with_effect iR iM eR eM c sg bytes sack sack_len ce
    reply c').mp h with
  | .reset (readRst := readRst) .. => rw [ok_inj ((has_rst sg.flags).symm.trans readRst)] at hr; cases hr
  | .stampMissing (on := on) (missing := noStamp) .. => rw [missing_of on noStamp] at hm; cases hm
  | .unacceptable (checks := checks) (rejected := rejected) .. =>
    rw [checks_accepted checks hpass] at rejected; cases rejected
  | .syn (openSyn := openSyn) .. => exact ⟨rfl, openSyn⟩
  | .noAck (checks := checks) (noSyn := noSyn) .. => exact (isSyn checks noSyn).elim
  | .beforeSynAck (checks := checks) (noSyn := noSyn) .. => exact (isSyn checks noSyn).elim
  | .stopped (checks := checks) (noSyn := noSyn) .. => exact (isSyn checks noSyn).elim
  | .go (checks := checks) (noSyn := noSyn) .. => exact (isSyn checks noSyn).elim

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
    (hunsent : user.Conn.syn_ack_unsent iR iM eR eM c = ok false)
    (hm : missingStamp c sg = false)
    (hpass : ChecksPass iR iM eR eM c sg)
    (hpost : PostSyn iR iM eR eM c sg c1)
    (hna : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = false) :
    reply = .None ∧ c' = c1 := by
  obtain ⟨hsyn, hc1⟩ := hpost
  rw [hc1]
  have isAck {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r)
      (ack : r.ack = true) : False := by
    rw [checks_ack checks, hna] at ack; cases ack
  match (TcpEffect.arrive_open_general_with_effect iR iM eR eM c sg bytes sack sack_len ce
    reply c').mp h with
  | .reset (readRst := readRst) .. => rw [ok_inj ((has_rst sg.flags).symm.trans readRst)] at hr; cases hr
  | .stampMissing (on := on) (missing := noStamp) .. => rw [missing_of on noStamp] at hm; cases hm
  | .unacceptable (checks := checks) (rejected := rejected) .. =>
    rw [checks_accepted checks hpass] at rejected; cases rejected
  | .syn (checks := checks) (syn := syn) .. => rw [checks_syn checks, hsyn] at syn; cases syn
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
theorem go_entered {row1 row2 row3 row4 : conn.Conn B E} {sg : arrive.Seg} {ce acc cwr : Bool}
    (heard : alive.Conn.heard iR iM eR eM row1 row1.now = ok row2)
    (stamp : TcpEffect.GoStamp iR iM eR eM row2 sg acc row3)
    (mark : TcpEffect.GoMark iR iM eR eM row3 ce acc cwr row4)
    (bounded : row1.recv.next.val < seq.LIMIT.val) :
    row4.timers.retransmit = row1.timers.retransmit ∧ row4.now = row1.now ∧ row4.rtt = row1.rtt ∧
      row4.recv = row1.recv ∧ row4.state = row1.state ∧ row4.recv_buffer = row1.recv_buffer ∧
      row4.early = row1.early ∧ recvTextFields row4 = recvTextFields row1 ∧
      TextHostFrame row1 row4 ∧
      (TcpLayerTopInv.ColdMaskSound row1 → TcpLayerTopInv.ColdMaskSound row4) ∧
      row4.ecn.timer_hold = row1.ecn.timer_hold ∧ row4.reopen.from_tw = row1.reopen.from_tw := by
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
  obtain ⟨stimer, snow, srtt, srecv, sstate, sring, searly, sfin, shost, ssound, shold, sreopen⟩ :=
    stamped
  obtain ⟨mtimer, mnow, mrtt, mrecv, mstate, mring, mearly, mfin, mhost, msound, mhold, mreopen⟩ :=
    marked
  exact ⟨mtimer.trans (stimer.trans htimer), mnow.trans (snow.trans hnow),
    mrtt.trans (srtt.trans hrtt), mrecv.trans (srecv.trans hrecv),
    mstate.trans (sstate.trans hstate), mring.trans (sring.trans hring),
    mearly.trans (searly.trans hearly), mfin.trans (sfin.trans hfin),
    (hhost.trans shost).trans mhost, fun sound => msound (ssound (hsound sound)),
    mhold.trans (shold.trans hhold), mreopen.trans (sreopen.trans hreopen)⟩

/-- After the text, the row differs from the text's row `row` only in
`ack_owed`, which an ACK owed outside the window raises. -/
theorem answer_outside_shape (acc : Bool) (row : conn.Conn B E) :
    ∃ owed, TcpEffect.answerOutside acc row = { row with incarnation.ack_owed := owed } ∧
      (row.incarnation.ack_owed = true → owed = true) ∧
      (acc = false → row.incarnation.state ≠ .Closed → owed = true) := by
  unfold TcpEffect.answerOutside
  cases acc
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hs : row.incarnation.state
    case Closed =>
      refine ⟨row.incarnation.ack_owed, ?_, id, fun _ live => absurd rfl live⟩
      dsimp only
      rw [← hs]
    all_goals exact ⟨true, rfl, fun _ => rfl, fun _ _ => rfl⟩
  · simp only [↓reduceIte]
    exact ⟨row.incarnation.ack_owed, rfl, id, fun h => by cases h⟩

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
    (hm : missingStamp c sg = false)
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
  obtain ⟨hsyn, hc1⟩ := hpost
  rw [hc1]
  match (TcpEffect.arrive_open_general_with_effect iR iM eR eM c sg bytes sack sack_len ce
    reply c').mp h with
  | .reset (readRst := readRst) .. => rw [ok_inj ((has_rst sg.flags).symm.trans readRst)] at hr; cases hr
  | .stampMissing (on := on) (missing := noStamp) .. => rw [missing_of on noStamp] at hm; cases hm
  | .unacceptable (checks := checks) (rejected := rejected) .. =>
    rw [checks_accepted checks hpass] at rejected; cases rejected
  | .syn (checks := checks) (syn := syn) .. => rw [checks_syn checks, hsyn] at syn; cases syn
  | .noAck (checks := checks) (noAck := noAck) .. => rw [checks_ack checks, hya] at noAck; cases noAck
  | .beforeSynAck (checks := checks) (unsent := unsent) .. =>
    rw [ok_inj (checks.synAckUnsent.symm.trans hunsent)] at unsent; cases unsent
  | .stopped (step := step) (row1 := row1) (ackWith := ackWith) (notGo := notGo) .. =>
    exact ⟨step, row1, ackWith, fun _ => ⟨rfl, rfl⟩, fun go => absurd go notGo⟩
  | .go (r := r) (row1 := row1) (ackWith := ackWith) (tail := tail) .. =>
    refine ⟨.Go, row1, ackWith, fun ng => absurd rfl ng, fun _ => ?_⟩
    match tail with
    | .run (row4 := row4) (row5 := row5) (heard := heard) (stamp := stamp) (mark := mark)
        (text := text) (owes := owes) .. =>
    obtain ⟨owed, answered, keepsOwed, _⟩ := answer_outside_shape r.acceptable row5
    rw [answered] at owes
    rcases go_owes_shape iR iM eR eM owes with ⟨closed, rfl⟩ | ⟨live, u, _, rfl⟩
    · refine ⟨rfl, fun live => absurd closed live, row4, row5, text, rfl, rfl, rfl,
        go_entered iR iM eR eM heard stamp mark, rfl, id, rfl, rfl, rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl⟩, keepsOwed, fun live => absurd closed live, rfl⟩
    · refine ⟨rfl, fun _ queued => ?_, row4, row5, text, rfl, rfl, rfl,
        go_entered iR iM eR eM heard stamp mark, rfl, id, rfl, rfl, rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl⟩, keepsOwed, fun _ acked => ?_, rfl⟩
      · have pending : TcpEffect.finPending { row5 with incarnation.ack_owed := owed } = true := by
          unfold TcpEffect.finPending
          rw [show ({ row5 with incarnation.ack_owed := owed } : conn.Conn B E).incarnation.send.fin =
            .Queued from queued]
        show (_ || TcpEffect.moreOwed _ u) = true
        simp only [TcpEffect.moreOwed, pending, Bool.or_true, Bool.true_or]
      · show (_ || TcpEffect.moreOwed _ u) = true
        simp only [TcpEffect.moreOwed, keepsOwed acked, Bool.or_true, Bool.true_or]

/-- A completed run on a segment the checks keep, without SYN, with `<ACK>`,
whose ACK check answered `Go` from `c2`: no reply and the `Go` tail from
`c2`, with the acceptance of the checks. -/
theorem aogw_go_run {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' c2 : conn.Conn B E)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hm : missingStamp c sg = false)
    (hpass : ChecksPass iR iM eR eM c sg)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hya : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) :
    reply = .None ∧ ∃ r, TcpEffect.OpenChecks iR iM eR eM c sg r ∧
      TcpEffect.GoTail iR iM eR eM c2 sg bytes ce r.acceptable c' := by
  have hunsent := TcpLayerSackEcn.syn_ack_unsent_false_of_ack_go iR iM eR eM c c2 sg sack sack_len hgo
  match (TcpEffect.arrive_open_general_with_effect iR iM eR eM c sg bytes sack sack_len ce
    reply c').mp h with
  | .reset (readRst := readRst) .. => rw [ok_inj ((has_rst sg.flags).symm.trans readRst)] at hr; cases hr
  | .stampMissing (on := on) (missing := noStamp) .. => rw [missing_of on noStamp] at hm; cases hm
  | .unacceptable (checks := checks) (rejected := rejected) .. =>
    rw [checks_accepted checks hpass] at rejected; cases rejected
  | .syn (checks := checks) (syn := syn) .. => rw [checks_syn checks, hsyn] at syn; cases syn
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

#print axioms aogw_ack_with_text
#print axioms aogw_rst
#print axioms aogw_missing
#print axioms aogw_checks
#print axioms aogw_syn_handled
#print axioms aogw_no_ack
end TcpLayerTopDataGeneralOpenBranch

namespace TcpLayerTopDataGeneralGo

section GoTail

open TcpLayerArrive (ok_inj has_cwr)
open TcpLayerTopDataGeneralOpenBranch (pawsRejects missingStamp ChecksPass zeroWindowAllow
  aogw_go_run answer_outside_shape go_owes_shape)

/-- What raises `owes` at the end of the `Go` tail, from the row `c` and its
`unsent()` value `u`: an ACK owed, unsent octets, a FIN queued or sent, a
resend owed, a keep-alive owed, or our SYN not sent. -/
def tailOwes {B E : Type} (c : conn.Conn B E) (u : U64) : Bool :=
  c.ack_owed || decide (u.val > 0) ||
    (match c.send.fin with | .None => false | _ => true) ||
    (match c.resend with | .No => false | _ => true) ||
    (match c.keep_alive_owed with | .Owed => true | .No => false) ||
    decide (c.send.next = c.send.iss)

/-- `tailOwes` is the effect file's `moreOwed`. -/
theorem tail_owes_eq {B E : Type} (c : conn.Conn B E) (u : U64) :
    tailOwes c u = TcpEffect.moreOwed c u := by
  have positive : decide (u.val > 0) = decide (u > 0#u64) := decide_eq_decide.mpr Iff.rfl
  unfold tailOwes TcpEffect.moreOwed TcpEffect.finPending TcpEffect.resendOwed
    TcpEffect.keepAliveOwed
  rw [positive]
  rfl

/-- `ecnCleared` with the CWR read is `tailEcn`. -/
theorem ecn_cleared_eq {B E : Type} (c : conn.Conn B E) (sg : arrive.Seg) {cwr : Bool}
    (readCwr : arrive.has sg.flags arrive.CWR = ok cwr) :
    TcpEffect.ecnCleared c cwr = tailEcn c sg := by
  obtain rfl := ok_inj (readCwr.symm.trans (has_cwr sg.flags))
  unfold TcpEffect.ecnCleared tailEcn ecnB
  simp only [conn.Conn.agreed, conn.Conn.ecn]
  cases c.incarnation.agreed.ecn <;> cases (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr <;> rfl

/-- `ece_owed` set over `tailEcn` is `ece_owed` set over the row's ECN state. -/
theorem tail_ecn_marked {B E : Type} (c : conn.Conn B E) (sg : arrive.Seg) :
    ({ c with incarnation.ecn := { tailEcn c sg with ece_owed := true } } : conn.Conn B E) =
      { c with incarnation.ecn := { c.incarnation.ecn with ece_owed := true } } := by
  unfold tailEcn
  split <;> rfl

/-- The `Go` tail of `arrive_open_general_with` on a segment without `<RST>`
or SYN, with `<ACK>`, past the first checks, whose ACK check answered `Go`
from `c2`: `heard`, then `note_timestamp` when the segment is acceptable and
Timestamps are on, then the ECN steps (`<CWR>` clears `ece_owed`; an IP CE
mark sets it when ECN is on), then `arrive_text`. On an acceptable segment
the run ends with `owes` raised by `tailOwes`, unless the text closed the
row. -/
theorem aogw_go_tail {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' c2 : conn.Conn B E)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hm : missingStamp c sg = false)
    (hpass : ChecksPass iR iM eR eM c sg)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hya : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) :
    ∃ L W isAcc c3 c4 c5 c6,
      arrive.segment_length sg = ok L ∧
      conn.Conn.receive_window iR iM eR eM c = ok W ∧
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc ∧
      alive.Conn.heard iR iM eR eM c2 c2.now = ok c3 ∧
      (isAcc = true → c3.agreed.stamps = .On →
        arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4) ∧
      ((isAcc = true → c3.agreed.stamps = .Off) → c4 = c3) ∧
      (isAcc = true → ce = true → c4.agreed.ecn = .On →
        conn.Conn.refresh_cold_mask iR iM eR eM
          { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } } = ok c5) ∧
      ((ce = true → c4.agreed.ecn = .Off) → c5 = { c4 with incarnation.ecn := tailEcn c4 sg }) ∧
      arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
      (isAcc = true → reply = .None ∧
        (c6.state = .Closed → c' = c6) ∧
        (c6.state ≠ .Closed → ∃ u, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
          c' = { c6 with owes := c6.owes || tailOwes c6 u })) := by
  obtain ⟨rfl, r, checks, tail⟩ :=
    aogw_go_run iR iM eR eM c sg bytes sack sack_len ce reply c' c2 h hr hm hpass hsyn hya hgo
  match tail with
  | .run (row2 := row2) (row3 := row3) (row4 := row4) (row5 := row5) (heard := heard)
      (stamp := stamp) (readCwr := readCwr) (mark := mark) (text := text) (owes := owes) .. =>
  refine ⟨r.length, r.window, r.acceptable, row2, row3, row4, row5, checks.segmentLength,
    checks.receiveWindow, checks.acceptable, heard, fun hA hS => ?_, fun hA => ?_,
    fun hA hce he => ?_, fun hce => ?_, text, fun hA => ?_⟩
  · match stamp with
    | .noted (note := note) .. => exact note
    | .kept (skip := skip) .. =>
      rcases skip with off | off
      · rw [hA] at off; cases off
      · exact nomatch off.symm.trans hS
  · match stamp with
    | .noted (accepted := accepted) (on := on) .. => exact nomatch on.symm.trans (hA accepted)
    | .kept .. => rfl
  · match mark with
    | .marked (refresh := refresh) .. => rw [tail_ecn_marked]; exact refresh
    | .unmarked (skip := skip) .. =>
      rcases skip with off | off | off
      · rw [hce] at off; cases off
      · rw [hA] at off; cases off
      · exact nomatch off.symm.trans he
  · match mark with
    | .marked (ce_ := ce_) (on := on) .. => exact nomatch on.symm.trans (hce ce_)
    | .unmarked .. => rw [ecn_cleared_eq row3 sg readCwr]
  · have accepted : TcpEffect.answerOutside r.acceptable row5 = row5 := by
      unfold TcpEffect.answerOutside; rw [hA]; rfl
    rw [accepted] at owes
    rcases go_owes_shape iR iM eR eM owes with ⟨closed, rfl⟩ | ⟨live, u, unsent, rfl⟩
    · exact ⟨rfl, fun _ => rfl, fun live => absurd closed live⟩
    · exact ⟨rfl, fun closed => absurd closed live, fun _ => ⟨u, unsent, by rw [tail_owes_eq]⟩⟩

/-- `TcpLayerTopCloseArriveClosingGoStep.aogw_go_tail_keep` with the final row exact: for an
acceptable segment or one with the zero-window allowance (RFC 9293 §3.10.7.4, first check:
"special allowance should be made to accept valid ACKs"), unless the text closed the row, no
reply and the final row is the text stage's row but for the ACK owed (an unacceptable segment
owes an ACK) and `owes`; an ACK owed or our FIN queued or sent raises `owes`, and an unacceptable
segment leaves the ACK owed and `owes` raised. -/
theorem aogw_go_tail_shape_full {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' c2 : conn.Conn B E)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hm : missingStamp c sg = false)
    (hpass : ChecksPass iR iM eR eM c sg)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hya : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) :
    ∃ L W isAcc c3 c4 c5 c6,
      arrive.segment_length sg = ok L ∧
      conn.Conn.receive_window iR iM eR eM c = ok W ∧
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc ∧
      alive.Conn.heard iR iM eR eM c2 c2.now = ok c3 ∧
      (isAcc = true → c3.agreed.stamps = .On →
        arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4) ∧
      ((isAcc = true → c3.agreed.stamps = .Off) → c4 = c3) ∧
      (isAcc = true → ce = true → c4.agreed.ecn = .On →
        conn.Conn.refresh_cold_mask iR iM eR eM
          { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } } = ok c5) ∧
      ((isAcc = true → ce = true → c4.agreed.ecn = .Off) →
        c5 = { c4 with incarnation.ecn := tailEcn c4 sg }) ∧
      arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
      (c6.state ≠ .Closed → reply = .None ∧
        c' = { c6 with incarnation.ack_owed := c'.incarnation.ack_owed, owes := c'.owes } ∧
        (c6.incarnation.ack_owed = true →
          c'.incarnation.ack_owed = true ∧ c'.owes = true) ∧
        (c6.send.fin ≠ .None → c'.owes = true) ∧
        (isAcc = false → c'.incarnation.ack_owed = true ∧ c'.owes = true) ∧
        ((c6.owes = true ∨
            c6.send.next.val - c6.send.una.val < c6.send_buffer.len.val) → c'.owes = true)) ∧
      (c6.state = .Closed → reply = .None ∧ c' = c6) := by
  obtain ⟨rfl, r, checks, tail⟩ :=
    aogw_go_run iR iM eR eM c sg bytes sack sack_len ce reply c' c2 h hr hm hpass hsyn hya hgo
  match tail with
  | .run (row2 := row2) (row3 := row3) (row4 := row4) (row5 := row5) (heard := heard)
      (stamp := stamp) (readCwr := readCwr) (mark := mark) (text := text) (owes := owes) .. =>
  obtain ⟨owed, answered, keepsOwed, outsideOwed⟩ := answer_outside_shape r.acceptable row5
  rw [answered] at owes
  refine ⟨r.length, r.window, r.acceptable, row2, row3, row4, row5, checks.segmentLength,
    checks.receiveWindow, checks.acceptable, heard, fun hA hS => ?_, fun hA => ?_,
    fun hA hce he => ?_, fun hce => ?_, text, fun live => ?_, fun closed => ?_⟩
  · match stamp with
    | .noted (note := note) .. => exact note
    | .kept (skip := skip) .. =>
      rcases skip with off | off
      · rw [hA] at off; cases off
      · exact nomatch off.symm.trans hS
  · match stamp with
    | .noted (accepted := accepted) (on := on) .. => exact nomatch on.symm.trans (hA accepted)
    | .kept .. => rfl
  · match mark with
    | .marked (refresh := refresh) .. => rw [tail_ecn_marked]; exact refresh
    | .unmarked (skip := skip) .. =>
      rcases skip with off | off | off
      · rw [hce] at off; cases off
      · rw [hA] at off; cases off
      · exact nomatch off.symm.trans he
  · match mark with
    | .marked (ce_ := ce_) (accepted := accepted) (on := on) .. =>
      exact nomatch on.symm.trans (hce accepted ce_)
    | .unmarked .. => rw [ecn_cleared_eq row3 sg readCwr]
  · rcases go_owes_shape iR iM eR eM owes with ⟨closed, _⟩ | ⟨_, u, unsent, rfl⟩
    · exact absurd closed live
    have more (raised : owed = true ∨ u > 0#u64 ∨
        TcpEffect.finPending { row5 with incarnation.ack_owed := owed } = true) :
        ((row5.owes || TcpEffect.moreOwed { row5 with incarnation.ack_owed := owed } u) = true) := by
      unfold TcpEffect.moreOwed
      rcases raised with raised | raised | raised <;> simp [raised]
    refine ⟨rfl, rfl, fun acked => ⟨keepsOwed acked, more (Or.inl (keepsOwed acked))⟩,
      fun pending => more (Or.inr (Or.inr ?_)), fun outside => ?_, fun owing => ?_⟩
    · unfold TcpEffect.finPending
      cases hf : row5.incarnation.send.fin
      · exact absurd hf pending
      · rfl
      · rfl
    · have raised := outsideOwed outside live
      exact ⟨raised, more (Or.inl raised)⟩
    · rcases owing with owes | waiting
      · show (row5.owes || _) = true
        rw [owes, Bool.true_or]
      · obtain ⟨u', unsent', size⟩ := TcpLayerTopDataFast.conn_unsent_spec iR iM eR eM
          { row5 with incarnation.ack_owed := owed }
        obtain rfl := ok_inj (unsent'.symm.trans unsent)
        refine more (Or.inr (Or.inl ?_))
        change (0#u64).val < u'.val
        have zero : (0#u64).val = 0 := rfl
        change row5.incarnation.send.next.val - row5.incarnation.send.una.val <
          row5.send_buffer.len.val at waiting
        simp only at size
        omega
  · rcases go_owes_shape iR iM eR eM owes with ⟨_, rfl⟩ | ⟨live, _⟩
    · refine ⟨rfl, ?_⟩
      have owedEq : owed = row5.incarnation.ack_owed := by
        cases hA : r.acceptable
        · rw [TcpEffect.answerOutside, hA] at answered
          simp only [Bool.false_eq_true, ↓reduceIte] at answered
          have state : row5.incarnation.state = .Closed := closed
          rw [state] at answered
          exact (congrArg (fun x : conn.Conn B E => x.incarnation.ack_owed) answered).symm
        · rw [TcpEffect.answerOutside, hA] at answered
          simp only [↓reduceIte] at answered
          exact (congrArg (fun x : conn.Conn B E => x.incarnation.ack_owed) answered).symm
      rw [owedEq]
    · exact absurd closed live

#print axioms aogw_go_tail_shape_full

end GoTail

#print axioms aogw_go_tail

end TcpLayerTopDataGeneralGo
