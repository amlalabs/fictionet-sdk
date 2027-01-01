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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.ArriveOpenGeneralWith
import TcpLayer.Effect.Arrive.AckBeforeSynAck
import TcpLayer.Effect.Conn.InvalidAckPaced

/-! # `arrive_open_general_with` before this end's SYN,ACK has gone (`TcpLayerTopHandshakeSynRecvUnsentRun`)

A SYN-RECEIVED row whose SYN,ACK has not gone yet (SND.MAX = SND.UNA = ISS,
`syn_ack_unsent`) answers a segment as if no SYN of its own existed (RFC 9293
section 3.10.7.4, read with SND.UNA = SND.NXT = 0): Timestamps are not in
force, so neither the missing-TSopt drop nor PAWS runs, and the fifth check
judges SEG.ACK against SND.NXT = 0 (`ack_before_syn_ack`).

`unsent_run` reads a completed run of `arrive_open_general_with` on such a
row, branch by branch in the Rust's order (`UnsentRun`):

* `rst`: an `<RST>`, `arrive_reset` (the second check);
* `outside`: not acceptable and no zero-window allowance: an ACK is owed. A
  SYN,ACK here is not marked as crossing this end's SYN: the mark needs
  ISS < SEG.ACK <= SND.MAX, and SND.MAX = ISS;
* `syn`: a `<SYN>` past the first check, `arrive_open_syn` (the fourth check);
* `noAck`: no `<ACK>`: dropped, the row as it was;
* `ack`: an `<ACK>`: `ack_before_syn_ack`, which answers SEG.ACK = 0 with
  `<SEQ=0><CTL=RST>` and owes an ACK for any other (`ack_before_syn_ack_eq`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopHandshakeSynRecvUnsentRun

open TcpLayerArrive (ok_inj bind_ok_inv has_rst has_syn has_ack has_urg)
open TcpLayerTopDataGeneralOpenBranch (zeroWindowAllow checks_rst checks_syn checks_ack checks_go
  checks_outside)

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The SYN,ACK has not gone: `syn_ack_unsent` holds. -/
theorem syn_ack_unsent_true (c : conn.Conn B E) (hsr : c.incarnation.state = .SynReceived)
    (hmax : c.incarnation.send.max = c.incarnation.send.iss)
    (huna : c.incarnation.send.una = c.incarnation.send.iss) :
    user.Conn.syn_ack_unsent iR iM eR eM c = ok true := by
  rw [TcpLayerArrive.syn_ack_unsent_spec iR iM eR eM c, hsr]
  simp [hmax, huna]

/-- The fifth check before the SYN,ACK has gone: SEG.ACK = 0 is answered with
`<SEQ=0><CTL=RST>`, the row as it was; any other SEG.ACK owes an ACK. -/
theorem ack_before_syn_ack_eq (c : conn.Conn B E) (ack : U32) :
    arrive.Conn.ack_before_syn_ack iR iM eR eM c ack =
      if ack = 0#u32 then ok (.Reset 0#u32, c)
      else ok (.None, { c with incarnation.ack_owed := true, owes := true }) := by
  by_cases hz : ack = 0#u32
  · simp [hz, TcpEffect.ack_before_syn_ack_zero_eq]
  · simp [hz, TcpEffect.ack_before_syn_ack_nonzero_eq]

/-- How a run of `arrive_open_general_with` on a SYN-RECEIVED row whose
SYN,ACK has not gone ended (see the module comment). The values the first
check uses are named by their own results: `L` (`segment_length`), `W`
(`receive_window`), `isAcc` (`acceptable`), `ls` (SEG.SEQ lifted near
RCV.NXT). -/
inductive UnsentRun (c c' : conn.Conn B E) (sg : arrive.Seg) (reply : arrive.Reply) : Prop where
  | rst
      (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = true)
      (hreply : reply = .None)
      (hrow : arrive.Conn.arrive_reset iR iM eR eM c sg.seq = ok c')
  | passiveRetry (reads : TcpEffect.OpenReads)
      (checks : TcpEffect.OpenChecks iR iM eR eM c sg reads)
      (retry : arrive.Conn.retry_passive_syn iR iM eR eM c sg reads.lifted reads.pawsHit true =
        ok (some .None, c'))
      (hreply : reply = .None)
  | outside (L W : U64) (isAcc : Bool) (ls : U64)
      (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
      (hL : arrive.segment_length sg = ok L)
      (hW : conn.Conn.receive_window iR iM eR eM c = ok W)
      (hacc : arrive.acceptable c.recv.next W sg.seq L = ok isAcc)
      (hls : seq.lift_seq c.recv.next sg.seq = ok ls)
      (hna : isAcc = false) (hnz : zeroWindowAllow c sg W ls = false)
      (declined : arrive.Conn.retry_passive_syn iR iM eR eM c sg ls false true = ok (none, c))
      (hreply : reply = .None)
      (hrow : c' = TcpEffect.oowAckRow c
        (if (TcpProtoSpec.Flags.ofNat sg.flags.val).syn then 0#u64 else L))
  | syn (L W : U64) (isAcc : Bool) (ls : U64)
      (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
      (hL : arrive.segment_length sg = ok L)
      (hW : conn.Conn.receive_window iR iM eR eM c = ok W)
      (hacc : arrive.acceptable c.recv.next W sg.seq L = ok isAcc)
      (hls : seq.lift_seq c.recv.next sg.seq = ok ls)
      (hgo : isAcc = true ∨ zeroWindowAllow c sg W ls = true)
      (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = true)
      (ends : ¬ (ls.val < c.recv.next.val ∧ TcpLayerReturnsToListen.returnsToListen c = true))
      (declined : arrive.Conn.retry_passive_syn iR iM eR eM c sg ls false true = ok (none, c))
      (hreply : reply = .None)
      (hrow : arrive.Conn.arrive_open_syn iR iM eR eM c sg = ok c')
  | noAck (L W : U64) (isAcc : Bool) (ls : U64)
      (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
      (hL : arrive.segment_length sg = ok L)
      (hW : conn.Conn.receive_window iR iM eR eM c = ok W)
      (hacc : arrive.acceptable c.recv.next W sg.seq L = ok isAcc)
      (hls : seq.lift_seq c.recv.next sg.seq = ok ls)
      (hgo : isAcc = true ∨ zeroWindowAllow c sg W ls = true)
      (goesOn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false ∨
        ls.val < c.recv.next.val ∧ TcpLayerReturnsToListen.returnsToListen c = true)
      (hack : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = false)
      (declined : arrive.Conn.retry_passive_syn iR iM eR eM c sg ls false true = ok (none, c))
      (hreply : reply = .None)
      (hrow : c' = c)
  | ack (L W : U64) (isAcc : Bool) (ls : U64)
      (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
      (hL : arrive.segment_length sg = ok L)
      (hW : conn.Conn.receive_window iR iM eR eM c = ok W)
      (hacc : arrive.acceptable c.recv.next W sg.seq L = ok isAcc)
      (hls : seq.lift_seq c.recv.next sg.seq = ok ls)
      (hgo : isAcc = true ∨ zeroWindowAllow c sg W ls = true)
      (goesOn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false ∨
        ls.val < c.recv.next.val ∧ TcpLayerReturnsToListen.returnsToListen c = true)
      (hack : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
      (hrun : arrive.Conn.ack_before_syn_ack iR iM eR eM c sg.ack = ok (reply, c'))

/-- A completed run of `arrive_open_general_with` on a SYN-RECEIVED row whose
SYN,ACK has not gone is one of the `UnsentRun` branches. -/
theorem unsent_run (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' : conn.Conn B E)
    (hsr : c.incarnation.state = .SynReceived)
    (hmax : c.incarnation.send.max = c.incarnation.send.iss)
    (huna : c.incarnation.send.una = c.incarnation.send.iss)
    (hiss : c.incarnation.send.iss.val < 2 ^ 62)
    (hnext : c.incarnation.recv.next.val < 2 ^ 62)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c')) :
    UnsentRun iR iM eR eM c c' sg reply := by
  have hunsent := syn_ack_unsent_true iR iM eR eM c hsr hmax huna
  have past {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r)
      (goesOn : r.synEnds c = false) : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false ∨
        r.lifted.val < c.recv.next.val ∧ TcpLayerReturnsToListen.returnsToListen c = true := by
    cases syn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn
    · exact Or.inl rfl
    · obtain ⟨old, _, back⟩ :=
        (TcpEffect.OpenReads.synEnds_false_iff ((checks_syn checks).trans syn)).mp goesOn
      exact Or.inr ⟨old, back⟩
  have sentNot {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r)
      (sent : r.unsent = false) : False := by
    rw [ok_inj (checks.synAckUnsent.symm.trans hunsent)] at sent; cases sent
  match (TcpEffect.arrive_open_general_with_effect iR iM eR eM c sg bytes sack sack_len ce
    reply c').mp h with
  | .reset (readRst := readRst) (reset := reset) .. =>
    exact .rst (ok_inj ((has_rst sg.flags).symm.trans readRst)) rfl reset
  | .passiveRetry (r := r) (checks := checks) (retry := retry) .. =>
    have unsent := ok_inj (checks.synAckUnsent.symm.trans hunsent)
    rw [unsent] at retry
    have quiet := TcpEffect.retry_passive_syn_unsent_reply iR iM eR eM retry
    subst quiet
    exact .passiveRetry r checks retry rfl
  | .unacceptable (r := r) (paced := paced) (row0 := row0) (row1 := row1) (checks := checks)
      (rejected := rejected) (retry := retry) (pacing := pacing) (answer := answer) (after := after) .. =>
    let pl : U64 := if (TcpProtoSpec.Flags.ofNat sg.flags.val).syn then 0#u64 else r.length
    have hplEq : r.pacedLength c.incarnation.state = pl := by
      unfold TcpEffect.OpenReads.pacedLength
      rw [hsr, checks_syn checks, show TcpEffect.synPaced .SynReceived = true from rfl, Bool.and_true]
    rw [hplEq, TcpEffect.invalid_ack_paced_eq] at pacing
    obtain ⟨hp, hr0⟩ := Prod.mk.inj (ok_inj pacing)
    have hrow1Eq : row1 = TcpEffect.oowAckRow c pl := by
      rw [answer, ← hp, ← hr0]; rfl
    rw [hrow1Eq] at after
    have unsent : r.unsent = true := ok_inj (checks.synAckUnsent.symm.trans hunsent)
    have miss : r.pawsHit = false := by
      simp only [TcpEffect.OpenReads.pawsHit, unsent, Bool.not_true, Bool.and_false]
    obtain ⟨hna, hnz⟩ := checks_outside checks rejected miss
    rw [miss, unsent] at retry
    have hr := checks_rst checks
    let challenge : conn.Conn B E := TcpEffect.oowAckRow c pl
    have hchFrame := TcpEffect.oowAckRow_frame c pl
    -- A segment PAWS did not judge goes to `time_wait_again`, which keeps a row outside
    -- TIME-WAIT.
    have quiet {out : conn.Conn B E} (crossed : conn.Conn B E)
        (state : crossed.incarnation.state = .SynReceived)
        (bounded : crossed.incarnation.recv.next.val < 2 ^ 62)
        (timeWait : arrive.Conn.time_wait_again iR iM eR eM crossed sg.flags sg.seq sg.text =
          ok out) : out = crossed := by
      obtain ⟨-, kept⟩ := TcpLayerArrive.time_wait_again_eq iR iM eR eM crossed out sg.flags
        sg.seq sg.text bounded timeWait
      exact kept (fun hh => by
        have hs : crossed.incarnation.state = .TimeWait := hh.1
        rw [state] at hs
        cases hs)
    match after with
    | .paws (hit := hit) .. => rw [miss] at hit; cases hit
    | .crossing (crossed := crossed) (timeWait := timeWait) .. =>
      -- No crossing mark: it needs ISS < SEG.ACK <= SND.MAX, and SND.MAX = ISS.
      obtain ⟨out, run, guard⟩ := TcpLayerArrive.crossing_arrived_run iR iM eR eM challenge sg
        (by dsimp only [challenge]; rw [hchFrame]; exact hiss)
      obtain rfl := ok_inj (run.symm.trans crossed)
      have unmarked : out = challenge := by
        rcases guard with same | ⟨_, _, _, ack, _, low, high, _⟩
        · exact same
        · have hl : c.incarnation.send.iss.val < ack.val := by dsimp only [challenge] at low; rw [hchFrame] at low; exact low
          have hh : ack.val ≤ c.incarnation.send.max.val := by dsimp only [challenge] at high; rw [hchFrame] at high; exact high
          rw [hmax] at hh
          omega
      subst unmarked
      exact .outside _ _ _ _ hr checks.segmentLength checks.receiveWindow checks.acceptable
        checks.liftSeq hna hnz retry rfl (quiet challenge (by dsimp only [challenge]; rw [hchFrame]; exact hsr)
          (by dsimp only [challenge]; rw [hchFrame]; exact hnext) timeWait)
    | .outside (timeWait := timeWait) .. =>
      exact .outside _ _ _ _ hr checks.segmentLength checks.receiveWindow checks.acceptable
        checks.liftSeq hna hnz retry rfl (quiet challenge (by dsimp only [challenge]; rw [hchFrame]; exact hsr)
          (by dsimp only [challenge]; rw [hchFrame]; exact hnext) timeWait)
  | .syn (r := r) (checks := checks) (accepted := accepted) (syn := syn) (retry := retry)
      (openSyn := openSyn) .. =>
    have unsent : r.unsent = true := ok_inj (checks.synAckUnsent.symm.trans hunsent)
    have miss : r.pawsHit = false := by
      simp only [TcpEffect.OpenReads.pawsHit, unsent, Bool.not_true, Bool.and_false]
    rw [miss, unsent] at retry
    have hr := checks_rst checks
    have hsyn := checks_syn checks
    have isSyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = true := by
      rw [← hsyn]
      by_contra noSyn
      rw [TcpEffect.OpenReads.synEnds_of_no_syn c (Bool.eq_false_iff.mpr noSyn)] at syn
      cases syn
    exact .syn _ _ _ _ hr checks.segmentLength checks.receiveWindow checks.acceptable
      checks.liftSeq (checks_go checks accepted) isSyn (fun old =>
        absurd syn (Bool.eq_false_iff.mp ((TcpEffect.OpenReads.synEnds_false_iff (hsyn.trans isSyn)).mpr
          ⟨old.1, hsr, old.2⟩))) retry rfl openSyn
  | .noAck (r := r) (checks := checks) (accepted := accepted) (goesOn := goesOn) (retry := retry)
      (noAck := noAck) .. =>
    have unsent : r.unsent = true := ok_inj (checks.synAckUnsent.symm.trans hunsent)
    have miss : r.pawsHit = false := by
      simp only [TcpEffect.OpenReads.pawsHit, unsent, Bool.not_true, Bool.and_false]
    rw [miss, unsent] at retry
    have hr := checks_rst checks
    have hack := checks_ack checks
    exact .noAck _ _ _ _ hr checks.segmentLength checks.receiveWindow checks.acceptable
      checks.liftSeq (checks_go checks accepted) (past checks goesOn) (hack.symm.trans noAck) retry rfl rfl
  | .beforeSynAck (checks := checks) (accepted := accepted) (goesOn := goesOn) (ack := ack)
      (answer := answer) .. =>
    have hr := checks_rst checks
    have hack := checks_ack checks
    exact .ack _ _ _ _ hr checks.segmentLength checks.receiveWindow checks.acceptable
      checks.liftSeq (checks_go checks accepted) (past checks goesOn) (hack.symm.trans ack) answer
  | .stopped (checks := checks) (sent := sent) .. => exact (sentNot checks sent).elim
  | .go (checks := checks) (sent := sent) .. => exact (sentNot checks sent).elim

#print axioms syn_ack_unsent_true
#print axioms ack_before_syn_ack_eq
#print axioms unsent_run

end TcpLayerTopHandshakeSynRecvUnsentRun
