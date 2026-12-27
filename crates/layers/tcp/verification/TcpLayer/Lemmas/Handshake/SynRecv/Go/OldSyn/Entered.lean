import TcpLayer.Effect.Arrive.ArriveOpenGeneralWith.Run
import TcpLayer.Effect.Arrive.SynAckEcn
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Handshake.SynRecv.Go.OldSyn.Defs
import TcpLayer.Lemmas.Timers.UserTimeoutMask

/-! # The row that enters the text stage

Between the ACK check's row `c2` and the text stage the row is heard, its timestamp noted, its ECN
marks taken (`pre_text_shape_any`), and an old SYN,ACK settles ECN (RFC 3168 section 6.1.1: without
the ECN setup pair ECN goes off). `entered_shape` states what the last step leaves of `c2`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerArrive (ok_inj)
open TcpLayerTopInv (ColdMaskSound)
open TcpLayerTopDataGeneralGo (tailEcn ecnB IdleClauses)

set_option autoImplicit false

namespace TcpLayerOldSyn

/-- The segment has SYN without the ECN setup pair of a SYN,ACK: ECN goes off. -/
def ecnEnds (sg : arrive.Seg) : Bool :=
  (TcpProtoSpec.Flags.ofNat sg.flags.val).syn &&
    !((TcpProtoSpec.Flags.ofNat sg.flags.val).ece && !(TcpProtoSpec.Flags.ofNat sg.flags.val).cwr)

/-- What the segment leaves of the agreement: ECN off when `ecnEnds`. -/
def agreedAfter (sg : arrive.Seg) (agreed : conn.Agreed) : conn.Agreed :=
  if ecnEnds sg then { agreed with ecn := .Off } else agreed

theorem ecnEnds_of_no_syn {sg : arrive.Seg}
    (noSyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false) : ecnEnds sg = false := by
  simp only [ecnEnds, noSyn, Bool.false_and]

theorem agreedAfter_of_no_syn {sg : arrive.Seg}
    (noSyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false) (agreed : conn.Agreed) :
    agreedAfter sg agreed = agreed := by
  simp only [agreedAfter, ecnEnds_of_no_syn noSyn, Bool.false_eq_true, ↓reduceIte]

/-- Only the ECN setting may change. -/
theorem agreedAfter_ecn (sg : arrive.Seg) (agreed : conn.Agreed) :
    agreedAfter sg agreed = { agreed with ecn := (agreedAfter sg agreed).ecn } := by
  unfold agreedAfter; split <;> rfl

theorem agreedAfter_on {sg : arrive.Seg} {agreed : conn.Agreed}
    (on : (agreedAfter sg agreed).ecn = .On) : ecnEnds sg = false ∧ agreedAfter sg agreed = agreed := by
  unfold agreedAfter at on ⊢
  cases ends : ecnEnds sg
  · exact ⟨rfl, rfl⟩
  · rw [ends] at on; cases on

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The ECN setting of an old SYN,ACK changes the agreement, the ECE owed and the cold mask. -/
theorem settled_shape {p c5 : conn.Conn B E} {sg : arrive.Seg}
    (synAck : TcpEffect.GoSynAckEcn iR iM eR eM p sg (TcpProtoSpec.Flags.ofNat sg.flags.val).syn c5) :
    c5 = { p with incarnation := { p.incarnation with
        agreed := agreedAfter sg p.agreed
        ecn := { p.incarnation.ecn with ece_owed := !ecnEnds sg && p.incarnation.ecn.ece_owed }
        cold_mask := c5.incarnation.cold_mask } } ∧
      (ColdMaskSound p → ColdMaskSound c5) ∧
      (c5.cold_mask.val &&& conn.COLD_DEFERRED.val) = (p.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  cases syn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn <;> rw [syn] at synAck
  case true =>
    obtain ⟨_, settle, refresh⟩ := synAck
    obtain ⟨ece, cwr, readEce, readCwr, rfl⟩ := (TcpEffect.syn_ack_ecn_effect iR iM eR eM _ _ _).mp settle
    rw [TcpLayerArrive.has_cwr] at readCwr
    rw [TcpLayerHas.has_bit _ _ 6 (by simp [arrive.ECE_eq])] at readEce
    obtain rfl := ok_inj readCwr
    have readEce : (TcpProtoSpec.Flags.ofNat sg.flags.val).ece = ece := ok_inj readEce
    subst readEce
    obtain ⟨mask, eq, deferred, sound⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec
      iR iM eR eM (TcpEffect.ecnOffIf (!((TcpProtoSpec.Flags.ofNat sg.flags.val).ece &&
        !(TcpProtoSpec.Flags.ofNat sg.flags.val).cwr)) p)
    rw [refresh] at eq
    obtain rfl := ok_inj eq
    refine ⟨?_, fun _ => sound, deferred⟩
    unfold agreedAfter ecnEnds TcpEffect.ecnOffIf
    rw [syn]
    cases (TcpProtoSpec.Flags.ofNat sg.flags.val).ece <;>
      cases (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr <;> rfl
  case false =>
    obtain rfl : c5 = p := synAck
    refine ⟨?_, id, rfl⟩
    unfold agreedAfter
    rw [ecnEnds_of_no_syn syn]
    rfl

/-- **The row that enters the text stage**, `pre_text_shape_any` through the ECN setting of an old
SYN,ACK: the ACK check's row `c2` but for the keep-alive and idle bookkeeping, the timestamp
recorded, the ECN setting (`agreedAfter`), the ECE owed and the cold mask. -/
theorem entered_shape {c2 c3 c4 p c5 : conn.Conn B E} {sg : arrive.Seg} {ce isAcc : Bool}
    (hnext : c2.recv.next.val < seq.LIMIT.val)
    (hc3 : alive.Conn.heard iR iM eR eM c2 c2.now = ok c3)
    (hc4a : isAcc = true → c3.agreed.stamps = .On →
      arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4)
    (hc4b : (isAcc = true → c3.agreed.stamps = .Off) → c4 = c3)
    (hc5a : isAcc = true → ce = true → c4.agreed.ecn = .On →
      conn.Conn.refresh_cold_mask iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } } = ok p)
    (hc5b : (isAcc = true → ce = true → c4.agreed.ecn = .Off) →
      p = { c4 with incarnation.ecn := tailEcn c4 sg })
    (synAck : TcpEffect.GoSynAckEcn iR iM eR eM p sg (TcpProtoSpec.Flags.ofNat sg.flags.val).syn c5) :
    c5 = { c2 with
      incarnation := { c2.incarnation with
        agreed := agreedAfter sg c2.agreed
        keep_alive_owed := c5.incarnation.keep_alive_owed
        probes_unanswered := c5.incarnation.probes_unanswered
        last_heard := c5.incarnation.last_heard
        idle_timeout_from := c5.incarnation.idle_timeout_from
        keep_alive_from := c5.incarnation.keep_alive_from
        last_keep_alive := c5.incarnation.last_keep_alive
        timers := c5.incarnation.timers
        keep_alive_at := c5.incarnation.keep_alive_at
        user_timeout_at := c5.incarnation.user_timeout_at
        ts_recent := c5.incarnation.ts_recent
        recv_cold := c5.incarnation.recv_cold
        ecn := c5.incarnation.ecn
        cold_mask := c5.incarnation.cold_mask } } ∧
    c5.recv_cold = { c2.recv_cold with ts_recent_at := c5.recv_cold.ts_recent_at } ∧
    c5.ecn = { c2.ecn with ece_owed := c5.ecn.ece_owed } ∧
    c5.timers.retransmit = c2.timers.retransmit ∧
    c5.timers.ack = c2.timers.ack ∧
    c5.timers.time_wait = c2.timers.time_wait ∧
    c5.timers.persist = c2.timers.persist ∧
    (c5.timers.wake.val = min c5.timers.retransmit.val
      (min c5.timers.ack.val (min c5.timers.time_wait.val
        (min c5.timers.persist.val c5.timers.idle.val))) ∨
     c5.timers = c2.timers) ∧
    (ColdMaskSound c2 → ColdMaskSound c5) ∧
    (c5.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    (c2.idle = .Off → c5.timers = c2.timers ∧ c5.keep_alive_at = c2.keep_alive_at ∧
      c5.user_timeout_at = c2.user_timeout_at ∧ c5.keep_alive_owed = c2.keep_alive_owed ∧
      c5.keep_alive_from = c2.keep_alive_from ∧ c5.last_heard = c2.last_heard ∧
      c5.probes_unanswered = c2.probes_unanswered) ∧
    (c2.idle = .On →
      (c2.keep_alive_ms = seq.FAR ∨
        (1 ≤ c2.keep_alive_ms.val ∧ c2.keep_alive_ms.val ≤ seq.FAR.val / 4)) →
      (c2.user_timeout_ms = seq.FAR ∨
        (1 ≤ c2.user_timeout_ms.val ∧ c2.user_timeout_ms.val ≤ seq.FAR.val / 4)) →
      ¬ (c2.keep_alive_ms = seq.FAR ∧ c2.user_timeout_ms = seq.FAR) →
      c2.send.iss.val ≤ c2.send.una.val → c2.retrans.retry_since.val ≤ c2.now.val →
      c5.keep_alive_owed = .No ∧ c5.keep_alive_from = c2.now ∧ c5.last_heard = c2.now ∧
      IdleClauses c5) ∧
    c5.ecn.ece_owed = (!ecnEnds sg &&
      (if (isAcc && ce && ecnB c2.agreed.ecn) = true then true else (tailEcn c2 sg).ece_owed)) := by
  obtain ⟨shape, cold, ecn, retransmit, ack, timeWait, persist, wake, sound, deferred, idleOff,
    idleOn, owed⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any hnext hc3 hc4a hc4b hc5a hc5b
  obtain ⟨settled, soundAfter, deferredAfter⟩ := settled_shape synAck
  have agreed : p.incarnation.agreed = c2.incarnation.agreed := by rw [shape]
  have same : c5.timers = p.timers ∧ c5.recv_cold = p.recv_cold ∧
      c5.keep_alive_at = p.keep_alive_at ∧ c5.user_timeout_at = p.user_timeout_at ∧
      c5.keep_alive_owed = p.keep_alive_owed ∧ c5.keep_alive_from = p.keep_alive_from ∧
      c5.last_heard = p.last_heard ∧ c5.probes_unanswered = p.probes_unanswered ∧
      c5.ecn = { p.ecn with ece_owed := !ecnEnds sg && p.ecn.ece_owed } := by
    rw [settled]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨timers, recvCold, keepAt, userAt, keepOwed, keepFrom, heard, probes, ecnAfter⟩ := same
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => soundAfter (sound h),
    deferredAfter.trans deferred, fun off => ?_, fun on keep user some iss since => ?_, ?_⟩
  · calc c5 = _ := settled
      _ = _ := by
        rw [show p.agreed = c2.agreed from agreed]
        conv_rhs => rw [settled]
        conv_lhs => rw [shape]
  · rw [recvCold]; exact cold
  · rw [ecnAfter, ecn]
  · rw [timers]; exact retransmit
  · rw [timers]; exact ack
  · rw [timers]; exact timeWait
  · rw [timers]; exact persist
  · rw [timers]; exact wake
  · rw [timers, keepAt, userAt, keepOwed, keepFrom, heard, probes]; exact idleOff off
  · obtain ⟨owed', from', heard', clauses⟩ := idleOn on keep user some iss since
    refine ⟨keepOwed.trans owed', keepFrom.trans from', heard.trans heard', ?_⟩
    rw [settled]
    exact { clauses with
      ut_exact := clauses.ut_exact.trans (TcpLayerTopInv.userTimeoutDeadline_mask p deferredAfter).symm }
  · rw [ecnAfter]
    show (!ecnEnds sg && p.ecn.ece_owed) = _
    rw [owed]

#print axioms entered_shape

end TcpLayerOldSyn
