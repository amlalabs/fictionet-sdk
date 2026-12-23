import TcpLayer.Lemmas.Data.General.OpenBranch.Branches

/-! # The `Go` tail of `arrive_open_general_with`, step by step -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerTopDataGeneralGo

section GoTail

open TcpLayerArrive (ok_inj has_cwr)
open TcpLayerTopDataGeneralOpenBranch (pawsRejects ChecksPass zeroWindowAllow
  aogw_go_run_passed passed_of_no_syn go_owes_shape go_syn_ack_kept)
open TcpLayerReplyPaced (replyPaced replyStamp answer_outside_shape)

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

/-- The `Go` tail of `arrive_open_general_with` on a segment without `<RST>`, with `<ACK>`, past
the first four checks (`passed`), whose ACK check answered `Go` from `c2`: `heard`, then
`note_timestamp` when the segment is acceptable and Timestamps are on, then the ECN steps (`<CWR>`
clears `ece_owed`; an IP CE mark sets it when ECN is on), then for an old SYN,ACK its ECN setting
(`GoSynAckEcn`), then `arrive_text` from the row `e` these leave. For an acceptable segment or one
with the zero-window allowance (RFC 9293 §3.10.7.4, first check: "special allowance should be made
to accept valid ACKs"), unless the text closed the row, no reply and the final row is the text
stage's row but for the ACK owed, the time of the last paced reply (`replyStamp`) and `owes`; an
ACK owed or our FIN queued or sent raises `owes`, and an unacceptable segment leaves the ACK owed
and `owes` raised unless its reply is paced (`replyPaced`). An acceptable segment ends with `owes`
raised by `tailOwes`. -/
theorem go_tail_rows {B E : Type}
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
    ∃ L W isAcc c3 c4 c5 e c6,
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
      TcpEffect.GoSynAckEcn iR iM eR eM c5 sg (TcpProtoSpec.Flags.ofNat sg.flags.val).syn e ∧
      arrive.Conn.arrive_text iR iM eR eM e sg bytes = ok c6 ∧
      (c6.state ≠ .Closed → reply = .None ∧
        c' = { c6 with
          incarnation.ack_owed := c'.incarnation.ack_owed
          incarnation.recv_cold.invalid_ack_at := replyStamp isAcc L c6
          owes := c'.owes } ∧
        (c6.incarnation.ack_owed = true →
          c'.incarnation.ack_owed = true ∧ c'.owes = true) ∧
        (c6.send.fin ≠ .None → c'.owes = true) ∧
        (isAcc = false → replyPaced isAcc L c6 = false →
          c'.incarnation.ack_owed = true ∧ c'.owes = true) ∧
        ((c6.owes = true ∨
            c6.send.next.val - c6.send.una.val < c6.send_buffer.len.val) → c'.owes = true)) ∧
      (c6.state = .Closed → reply = .None ∧ c' = c6) ∧
      (isAcc = true → c6.state ≠ .Closed → ∃ u, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
        c' = { c6 with owes := c6.owes || tailOwes c6 u }) := by
  obtain ⟨rfl, r, checks, tail⟩ :=
    aogw_go_run_passed iR iM eR eM c sg bytes sack sack_len ce reply c' c2 h hr passed hya hgo
  match tail with
  | .run (row2 := row2) (row3 := row3) (row4 := row4) (entered := entered) (row5 := row5) (heard := heard)
      (stamp := stamp) (readCwr := readCwr) (mark := mark) (readSyn := readSyn)
      (synAck := synAck) (text := text) (owes := owes) .. =>
  obtain rfl := ok_inj (readSyn.symm.trans (TcpLayerArrive.has_syn sg.flags))
  have acceptedOwes := owes
  obtain ⟨owed, at_, answered, keepsOwed, stamped, outsideOwed, closedKept⟩ :=
    answer_outside_shape r.acceptable r.length row5
  rw [answered] at owes
  refine ⟨r.length, r.window, r.acceptable, row2, row3, row4, entered, row5, checks.segmentLength,
    checks.receiveWindow, checks.acceptable, heard, fun hA hS => ?_, fun hA => ?_,
    fun hA hce he => ?_, fun hce => ?_, synAck, text, fun live => ?_, fun closed => ?_,
    fun hA live => ?_⟩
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
    obtain rfl := stamped live
    let answeredRow : conn.Conn B E := { row5 with
      incarnation.ack_owed := owed
      incarnation.recv_cold.invalid_ack_at := replyStamp r.acceptable r.length row5 }
    have more (raised : owed = true ∨ u > 0#u64 ∨
        TcpEffect.finPending answeredRow = true) :
        ((row5.owes || TcpEffect.moreOwed answeredRow u) = true) := by
      unfold TcpEffect.moreOwed
      have owedRead : answeredRow.incarnation.ack_owed = owed := rfl
      rcases raised with raised | raised | raised <;> simp [owedRead, raised]
    refine ⟨rfl, rfl, fun acked => ⟨keepsOwed acked, more (Or.inl (keepsOwed acked))⟩,
      fun pending => more (Or.inr (Or.inr ?_)), fun outside unpaced => ?_, fun owing => ?_⟩
    · unfold TcpEffect.finPending
      cases hf : row5.incarnation.send.fin
      · exact absurd hf pending
      · rfl
      · rfl
    · have raised := outsideOwed outside unpaced live
      exact ⟨raised, more (Or.inl raised)⟩
    · rcases owing with owes | waiting
      · show (row5.owes || _) = true
        rw [owes, Bool.true_or]
      · obtain ⟨u', unsent', size⟩ := TcpLayerTopDataFast.conn_unsent_spec iR iM eR eM
          answeredRow
        obtain rfl := ok_inj (unsent'.symm.trans unsent)
        refine more (Or.inr (Or.inl ?_))
        change (0#u64).val < u'.val
        have zero : (0#u64).val = 0 := rfl
        change row5.incarnation.send.next.val - row5.incarnation.send.una.val <
          row5.send_buffer.len.val at waiting
        change u'.val = row5.send_buffer.len.val -
          (row5.incarnation.send.next.val - row5.incarnation.send.una.val) at size
        omega
  · rcases go_owes_shape iR iM eR eM owes with ⟨_, rfl⟩ | ⟨live, _⟩
    · obtain ⟨rfl, rfl⟩ := closedKept closed
      exact ⟨rfl, rfl⟩
    · exact absurd closed live
  · have accepted : TcpEffect.answerOutside r.acceptable r.length row5 = row5 := by
      rw [hA]; rfl
    rw [accepted] at acceptedOwes
    rcases go_owes_shape iR iM eR eM acceptedOwes with ⟨closed, _⟩ | ⟨_, u, unsent, same⟩
    · exact absurd closed live
    · exact ⟨u, unsent, by rw [same, tail_owes_eq]⟩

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
  obtain ⟨L, W, isAcc, c3, c4, c5, e, c6, length, window, acceptable, heard, noted, unnoted,
      marked, unmarked, synAck, text, live, closed, accepted⟩ :=
    go_tail_rows iR iM eR eM c sg bytes sack sack_len ce reply c' c2 h hr
      (passed_of_no_syn hpass hsyn) hya hgo
  obtain rfl := go_syn_ack_kept iR iM eR eM rfl hsyn synAck
  refine ⟨L, W, isAcc, c3, c4, _, c6, length, window, acceptable, heard, noted, unnoted, marked,
    fun off => unmarked fun _ => off, text, fun hA => ⟨?_, fun shut => (closed shut).2, accepted hA⟩⟩
  by_cases shut : c6.state = .Closed
  · exact (closed shut).1
  · exact (live shut).1

/-- `TcpLayerTopCloseArriveClosingGoStep.aogw_go_tail_keep` with the final row exact: for an
acceptable segment or one with the zero-window allowance (RFC 9293 §3.10.7.4, first check:
"special allowance should be made to accept valid ACKs"), unless the text closed the row, no
reply and the final row is the text stage's row but for the ACK owed, the time of the last paced
reply (`replyStamp`) and `owes`; an ACK owed or our FIN queued or sent raises `owes`, and an
unacceptable segment leaves the ACK owed and `owes` raised unless its reply is paced
(`replyPaced`). -/
theorem aogw_go_tail_shape_full {B E : Type}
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
        c' = { c6 with
          incarnation.ack_owed := c'.incarnation.ack_owed
          incarnation.recv_cold.invalid_ack_at := replyStamp isAcc L c6
          owes := c'.owes } ∧
        (c6.incarnation.ack_owed = true →
          c'.incarnation.ack_owed = true ∧ c'.owes = true) ∧
        (c6.send.fin ≠ .None → c'.owes = true) ∧
        (isAcc = false → replyPaced isAcc L c6 = false →
          c'.incarnation.ack_owed = true ∧ c'.owes = true) ∧
        ((c6.owes = true ∨
            c6.send.next.val - c6.send.una.val < c6.send_buffer.len.val) → c'.owes = true)) ∧
      (c6.state = .Closed → reply = .None ∧ c' = c6) := by
  obtain ⟨L, W, isAcc, c3, c4, c5, e, c6, length, window, acceptable, heard, noted, unnoted,
      marked, unmarked, synAck, text, live, closed, accepted⟩ :=
    go_tail_rows iR iM eR eM c sg bytes sack sack_len ce reply c' c2 h hr
      (passed_of_no_syn hpass hsyn) hya hgo
  obtain rfl := go_syn_ack_kept iR iM eR eM rfl hsyn synAck
  exact ⟨L, W, isAcc, c3, c4, _, c6, length, window, acceptable, heard, noted, unnoted, marked,
    unmarked, text, live, closed⟩

#print axioms aogw_go_tail_shape_full

end GoTail

#print axioms aogw_go_tail

end TcpLayerTopDataGeneralGo
