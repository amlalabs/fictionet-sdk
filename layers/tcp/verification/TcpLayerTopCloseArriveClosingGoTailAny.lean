import TcpLayerTopCloseArriveClosingGoTail

/-! # The receive tail of a CLOSING or LAST-ACK arrival, any segment past the ACK check (`TcpLayerTopCloseArriveClosingGoTailAny`)

RFC 9293 section 3.10.7.4. `TcpLayerTopCloseArriveClosingGoTail.close_tail_keep` reads the
receive tail of an acceptable segment without a FIN on a row the ACK left in TIME-WAIT. This
module reads the two other cases from the same translated steps:

* a segment outside the window with the zero-window allowance (first check: "If the RCV.WND is
  zero, no segments will be acceptable, but special allowance should be made to accept valid
  ACKs, URGs, and RSTs"): `note_timestamp` and the CE mark are skipped and the row owes an ACK;
* a FIN on a row the ACK just moved to TIME-WAIT (eighth check, TIME-WAIT STATE: "Remain in the
  TIME-WAIT state. Restart the 2 MSL time-wait timeout."): `arrive_fin` re-enters TIME-WAIT at
  the row's clock.

* `aogw_go_tail_shape`: `TcpLayerTopCloseArriveClosingGoStep.aogw_go_tail_keep` with the final
  row exact (the text stage's row but for the ACK owed and `owes`).
* `pre_text_shape_any`: `TcpLayerTopCloseArriveClosingGoTail.pre_text_shape` for any receive test
  result.
* `arrive_text_closing_any`: `TcpLayerTopCloseArriveClosingGoTail.arrive_text_closing` with a FIN
  on a TIME-WAIT row.
* `close_tail_any`: the final row's clock, RTT, retransmission, reopen, send, agreed and idle
  fields and its timers, for every case.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralGo (tailEcn ecnB tailOwes IdleClauses IdleView heard_on_clauses)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingGoTailAny

open TcpLayerArrive (ok_inj bind_ok_inv has_rst has_syn has_ack has_urg has_cwr paws_rejects_eq)
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

private theorem stamps_match_eq {B E : Type} (c : conn.Conn B E) (s : conn.Stamps) (b : Bool)
    (h : (match c.agreed.stamps with
          | conn.Stamps.Off => (ok (conn.Stamps.Off, false) : Result (conn.Stamps × Bool))
          | conn.Stamps.On => ok (conn.Stamps.On, true)) = ok (s, b)) :
    s = c.agreed.stamps ∧ b = (match c.agreed.stamps with | .On => true | .Off => false) := by
  cases hst : c.agreed.stamps <;> simp only [hst] at h <;>
    (have e := Prod.mk.inj (ok_inj h); exact ⟨e.1.symm, by simp [e.2]⟩)

private theorem ecn_match_eq {B E : Type} (c : conn.Conn B E) (e : conn.Ecn) (b : Bool)
    (h : (match c.agreed.ecn with
          | conn.Ecn.Off => (ok (conn.Ecn.Off, false) : Result (conn.Ecn × Bool))
          | conn.Ecn.On => ok (conn.Ecn.On, true)) = ok (e, b)) :
    e = c.agreed.ecn ∧ (b = true ↔ c.agreed.ecn = .On) := by
  cases hst : c.agreed.ecn <;> simp only [hst] at h <;>
    (have e' := Prod.mk.inj (ok_inj h); refine ⟨e'.1.symm, ?_⟩; rw [← e'.2]; simp)

private theorem step_match_eq (step : arrive.Step) (b : Bool)
    (h : (match step with
          | arrive.Step.Go => (ok true : Result Bool)
          | arrive.Step.Drop => ok false
          | arrive.Step.Reset _ => ok false) = ok b) :
    (b = true ↔ step = .Go) := by
  cases step <;> simp only at h <;> rw [← ok_inj h] <;> simp

private theorem ite_t {α : Type} {p : Bool} {a b : α} (h : p = true) :
    (if p = true then a else b) = a := by rw [h]; rfl

private theorem ite_f {α : Type} {p : Bool} {a b : α} (h : p = false) :
    (if p = true then a else b) = b := by rw [h]; rfl

private theorem cond_false_of (P acc syn ack urg w0 e1 e2 : Bool)
    (hp : P = false)
    (hgo : acc = true ∨ ((w0 && !syn) && ((e1 && (ack || urg)) || (e2 && ack))) = true) :
    (P || (decide (¬ acc = true) && decide (¬
      ((w0 && decide (¬ syn = true)) && ((e1 && (ack || urg)) || (e2 && ack))) = true))) = false := by
  subst hp
  revert hgo
  cases acc <;> cases syn <;> cases ack <;> cases urg <;> cases w0 <;> cases e1 <;> cases e2 <;>
    decide

private theorem ecn_bool_eq {e : conn.Ecn} {b : Bool} (h : b = true ↔ e = .On) : b = ecnB e := by
  cases b <;> cases e
  · rfl
  · exact absurd rfl (fun hh => Bool.false_ne_true (h.mpr hh))
  · exact absurd (h.mp rfl) (fun hh => by cases hh)
  · rfl

private theorem state_match_eq {B E : Type} (c : conn.Conn B E) (s : conn.State) (b : Bool)
    (h : (match c.state with
          | conn.State.Closed => (ok (conn.State.Closed, true) : Result (conn.State × Bool))
          | conn.State.Listen => ok (conn.State.Listen, false)
          | conn.State.SynSent => ok (conn.State.SynSent, false)
          | conn.State.SynReceived => ok (conn.State.SynReceived, false)
          | conn.State.Established => ok (conn.State.Established, false)
          | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
          | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
          | conn.State.CloseWait => ok (conn.State.CloseWait, false)
          | conn.State.Closing => ok (conn.State.Closing, false)
          | conn.State.LastAck => ok (conn.State.LastAck, false)
          | conn.State.TimeWait => ok (conn.State.TimeWait, false)) = ok (s, b)) :
    s = c.state ∧ (b = true ↔ c.state = .Closed) := by
  cases hst : c.state <;> simp only [hst] at h <;>
    (have e := Prod.mk.inj (ok_inj h); rw [← e.1, ← e.2]; simp)

private theorem fin_match_eq {B E : Type} (c : conn.Conn B E) (f : conn.Fin) (b : Bool)
    (h : (match c.send.fin with
          | conn.Fin.None => (ok (conn.Fin.None, true) : Result (conn.Fin × Bool))
          | conn.Fin.Queued => ok (conn.Fin.Queued, false)
          | conn.Fin.Sent _ => ok (c.send.fin, false)) = ok (f, b)) :
    f = c.send.fin ∧ b = (match c.send.fin with | .None => true | _ => false) := by
  cases hst : c.send.fin <;> simp only [hst] at h <;>
    (have e := Prod.mk.inj (ok_inj h); rw [← e.1, ← e.2]; simp)

private theorem resend_match_eq {B E : Type} (c : conn.Conn B E) (r : conn.Resend) (b : Bool)
    (h : (match c.resend with
          | conn.Resend.No => (ok (conn.Resend.No, true) : Result (conn.Resend × Bool))
          | conn.Resend.First => ok (conn.Resend.First, false)
          | conn.Resend.Lost => ok (conn.Resend.Lost, false)) = ok (r, b)) :
    r = c.resend ∧ b = (match c.resend with | .No => true | _ => false) := by
  cases hst : c.resend <;> simp only [hst] at h <;>
    (have e := Prod.mk.inj (ok_inj h); rw [← e.1, ← e.2]; exact ⟨rfl, rfl⟩)

private theorem ka_match_eq {B E : Type} (c : conn.Conn B E) (k : conn.KeepAlive) (b : Bool)
    (h : (match c.keep_alive_owed with
          | conn.KeepAlive.No => (ok (conn.KeepAlive.No, false) : Result (conn.KeepAlive × Bool))
          | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)) = ok (k, b)) :
    k = c.keep_alive_owed ∧ b = (match c.keep_alive_owed with | .Owed => true | .No => false) := by
  cases hst : c.keep_alive_owed <;> simp only [hst] at h <;>
    (have e := Prod.mk.inj (ok_inj h); rw [← e.1, ← e.2]; exact ⟨rfl, rfl⟩)

/-- `TcpLayerTopCloseArriveClosingGoStep.aogw_go_tail_keep` with the final row exact: for an
acceptable segment or one with the zero-window allowance (RFC 9293 §3.10.7.4, first check:
"special allowance should be made to accept valid ACKs"), unless the text closed the row, no
reply and the final row is the text stage's row but for the ACK owed (an unacceptable segment
owes an ACK) and `owes`; an ACK owed or our FIN queued or sent raises `owes`, and an unacceptable
segment leaves the ACK owed and `owes` raised. -/
theorem aogw_go_tail_shape {B E : Type}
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
            c6.send.next.val - c6.send.una.val < c6.send_buffer.len.val) → c'.owes = true)) := by
  have hunsent := TcpLayerSackEcn.syn_ack_unsent_false_of_ack_go iR iM eR eM c c2 sg sack sack_len hgo
  unfold arrive.Conn.arrive_open_general_with at h
  rw [has_rst, bind_ok, ite_f hr, hunsent] at h
  simp only [bind_ok, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true] at h
  obtain ⟨⟨s_st, b_st⟩, hsb, h⟩ := bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := stamps_match_eq c s_st b_st hsb
  simp only [uncurry_apply_pair] at h
  rw [ite_f (show ((match c.agreed.stamps with | .On => true | .Off => false) &&
      core.option.Option.is_none sg.stamps) = false from hm)] at h
  obtain ⟨L, hL, h⟩ := bind_ok_inv h
  obtain ⟨P, hP, h⟩ := bind_ok_inv h
  have hPv : P = pawsRejects c sg := by
    rw [paws_rejects_eq] at hP; exact (ok_inj hP).symm
  obtain ⟨W, hW, h⟩ := bind_ok_inv h
  obtain ⟨isAcc, hacc, h⟩ := bind_ok_inv h
  obtain ⟨ls, hls, h⟩ := bind_ok_inv h
  obtain ⟨b3, hb3, h⟩ := bind_ok_inv h
  obtain ⟨b4, hb4, h⟩ := bind_ok_inv h
  obtain ⟨b5, hb5, h⟩ := bind_ok_inv h
  obtain ⟨sat, hsat, h⟩ := bind_ok_inv h
  rw [has_syn] at hb3
  rw [has_ack] at hb4
  rw [has_urg] at hb5
  obtain rfl := ok_inj hb3
  obtain rfl := ok_inj hb4
  obtain rfl := ok_inj hb5
  have hsat' : sat = core.num.U64.saturating_add c.recv.next 1#u64 := by
    simp only [lift] at hsat; exact (ok_inj hsat).symm
  subst hsat' hPv
  have hW' : conn.Conn.receive_window iR iM eR eM c = ok W := hW
  have hcond := cond_false_of _ _ _ _ _ _ _ _ hpass.1 (hpass.2 L W isAcc ls hL hW' hacc hls)
  rw [ite_f hcond, ite_f hsyn, ite_t hya] at h
  simp only [↓reduceIte] at h
  obtain ⟨⟨step, c2'⟩, hstep, h⟩ := bind_ok_inv h
  rw [hgo] at hstep
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (ok_inj hstep)
  subst hs1 hs2
  simp only [uncurry_apply_pair] at h
  obtain ⟨b6, hb6, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj hb6
  try rw [ite_t (rfl : true = true)] at h
  obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
  obtain ⟨c4, hc4, h⟩ := bind_ok_inv h
  obtain ⟨⟨e0, b7⟩, he0, h⟩ := bind_ok_inv h
  obtain ⟨rfl, hb7⟩ := ecn_match_eq c4 e0 b7 he0
  simp only [uncurry_apply_pair] at h
  obtain ⟨b8, hb8, h⟩ := bind_ok_inv h
  rw [has_cwr] at hb8
  obtain rfl := ok_inj hb8
  obtain ⟨es, hes, h⟩ := bind_ok_inv h
  obtain ⟨b9, hb9, h⟩ := bind_ok_inv h
  obtain ⟨c5, hc5, h⟩ := bind_ok_inv h
  obtain ⟨c6, hc6, h⟩ := bind_ok_inv h
  obtain ⟨c7, hc7, hrest⟩ := bind_ok_inv h
  have hb7' : b7 = ecnB c4.agreed.ecn := ecn_bool_eq hb7
  have hb9' : b9 = ecnB c4.agreed.ecn := by
    cases hx : c4.agreed.ecn <;> simp only [hx] at hb9 <;> exact (ok_inj hb9).symm
  have hes' : es = tailEcn c4 sg := by
    rw [hb7'] at hes
    unfold tailEcn
    cases hc : (ecnB c4.agreed.ecn && (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr)
    · rw [ite_f hc] at hes; exact (ok_inj hes).symm
    · rw [ite_t hc] at hes; exact (ok_inj hes).symm
  subst hes'
  refine ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW', hacc, hc3, fun hA hS => ?_, fun hA => ?_,
    fun hA hce he => ?_, fun hce => ?_, hc6, fun hncl6 => ?_⟩
  · rw [ite_t hA] at hc4
    obtain ⟨⟨s1, b10⟩, hsb, hc4⟩ := bind_ok_inv hc4
    obtain ⟨rfl, rfl⟩ := stamps_match_eq c3 s1 b10 hsb
    simp only [uncurry_apply_pair] at hc4
    change (if (match c3.agreed.stamps with | .On => true | .Off => false) = true then
      arrive.Conn.note_timestamp iR iM eR eM c3 sg else ok c3) = ok c4 at hc4
    rw [hS] at hc4
    exact hc4
  · cases hI : isAcc
    · rw [hI] at hc4; exact (ok_inj hc4).symm
    · have hS := hA hI
      rw [ite_t hI] at hc4
      obtain ⟨⟨s1, b10⟩, hsb, hc4⟩ := bind_ok_inv hc4
      obtain ⟨rfl, rfl⟩ := stamps_match_eq c3 s1 b10 hsb
      simp only [uncurry_apply_pair] at hc4
      change (if (match c3.agreed.stamps with | .On => true | .Off => false) = true then
        arrive.Conn.note_timestamp iR iM eR eM c3 sg else ok c3) = ok c4 at hc4
      rw [hS] at hc4
      exact (ok_inj hc4).symm
  · rw [hb9', ite_t (show (ce && isAcc && ecnB c4.agreed.ecn) = true by
      rw [hce, hA, he]; rfl)] at hc5
    exact hc5
  · have hoff : (ce && isAcc && ecnB c4.agreed.ecn) = false := by
      cases hce' : ce
      · rfl
      · cases hI : isAcc
        · rfl
        · rw [hce hI hce']
          rfl
    rw [hb9', ite_f hoff] at hc5
    exact (ok_inj hc5).symm
  · -- `self7`: an unacceptable segment owes an ACK; the row is otherwise kept.
    have k7 : ∃ ao : Bool, c7 = { c6 with incarnation.ack_owed := ao } ∧
        (c6.incarnation.ack_owed = true → ao = true) ∧ (isAcc = false → ao = true) := by
      cases hA : isAcc
      · rw [ite_f hA] at hc7
        obtain ⟨⟨s1, b10⟩, hs1, hc7⟩ := bind_ok_inv hc7
        obtain ⟨rfl, hb10⟩ := state_match_eq c6 s1 b10 hs1
        try simp only [uncurry_apply_pair] at hc7
        obtain ⟨b11, hb11, hc7⟩ := bind_ok_inv hc7
        obtain rfl := ok_inj hc7
        -- `b11` is the kept `ack_owed` on a CLOSED row and `true` otherwise; the row is not CLOSED.
        cases b10
        · rw [ite_f rfl] at hb11
          have hb : b11 = true := (ok_inj hb11).symm
          exact ⟨b11, rfl, fun _ => hb, fun _ => hb⟩
        · exact absurd (hb10.mp rfl) hncl6
      · rw [ite_t hA] at hc7
        obtain rfl := ok_inj hc7
        exact ⟨c6.incarnation.ack_owed, rfl, fun h => h, fun h => by cases h⟩
    obtain ⟨ao, hk7, hao7, hout7⟩ := k7
    obtain ⟨⟨s1, b10⟩, hs1, h⟩ := bind_ok_inv hrest
    try simp only [uncurry_apply_pair] at h
    obtain ⟨rfl, hb10⟩ := state_match_eq c7 s1 b10 hs1
    have hncl7 : c7.state ≠ .Closed := by rw [hk7]; exact hncl6
    cases hb : b10
    · rw [hb] at hb10 h
      try rw [ite_f (rfl : false = false)] at h
      obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
      obtain ⟨⟨f, b11⟩, hf, h⟩ := bind_ok_inv h
      try simp only [uncurry_apply_pair] at h
      obtain ⟨⟨r, b12⟩, hrr, h⟩ := bind_ok_inv h
      try simp only [uncurry_apply_pair] at h
      obtain ⟨⟨ka, b13⟩, hka, h⟩ := bind_ok_inv h
      try simp only [uncurry_apply_pair] at h
      obtain ⟨rfl, hb11v⟩ := fin_match_eq c7 f b11 hf
      obtain ⟨rfl, -⟩ := resend_match_eq c7 r b12 hrr
      obtain ⟨rfl, -⟩ := ka_match_eq c7 ka b13 hka
      split at h
      · obtain ⟨hr1, hr2⟩ := Prod.mk.inj (ok_inj h)
        refine ⟨hr1.symm, ?_, fun hao => ⟨?_, ?_⟩, fun _ => ?_, fun hI => ⟨?_, ?_⟩, fun _ => ?_⟩
        · rw [← hr2, hk7]
        · rw [← hr2, hk7]; exact hao7 hao
        · rw [← hr2]
        · rw [← hr2]
        · rw [← hr2, hk7]; exact hout7 hI
        · rw [← hr2]
        · rw [← hr2]
      · rename_i hcond
        obtain ⟨hr1, hr2⟩ := Prod.mk.inj (ok_inj h)
        refine ⟨hr1.symm, ?_, fun hao => absurd ?_ hcond, fun hf6 => absurd ?_ hcond,
          fun hI => absurd ?_ hcond, fun hq => ?_⟩
        · rw [← hr2, hk7]
        · rw [hk7]; simp [hao7 hao]
        · -- our FIN queued or sent raises `owes`
          have hf7 : c7.send.fin ≠ .None := by rw [hk7]; exact hf6
          have hb : b11 = false := by
            rw [hb11v]
            cases hx : c7.send.fin with
            | None => exact absurd hx hf7
            | Queued => rfl
            | Sent _ => rfl
          simp [hb]
        · -- a segment outside the window owes an ACK
          rw [hk7]; simp [hout7 hI]
        · -- `owes` already raised stays raised; text not yet sent raises it
          rcases hq with ho | hu
          · rw [← hr2, hk7]; exact ho
          · exfalso
            apply hcond
            obtain ⟨u', hu', huv⟩ := TcpLayerTopDataFast.conn_unsent_spec iR iM eR eM
              { c7 with incarnation := { c7.incarnation with state := c7.state } }
            rw [hi1] at hu'
            have hiu : i1 = u' := ok_inj hu'
            rw [← hiu, hk7] at huv
            dsimp only at huv
            change c6.incarnation.send.next.val - c6.incarnation.send.una.val <
              c6.send_buffer.len.val at hu
            have h0 : (0#u64).val = 0 := rfl
            have hpos : i1 > 0#u64 := by
              show (0#u64).val < i1.val
              omega
            simp [hpos]
    · exact absurd (hb10.mp hb) hncl7

#print axioms aogw_go_tail_shape

section Tail

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

private theorem u64_max_eq : UScalar.max UScalarTy.U64 = 2 ^ 64 - 1 := by
  rw [UScalar.max_def]; simp [UScalarTy.numBits]

private theorem add_ok {ty : UScalarTy} (x y : UScalar ty) (h : x.val + y.val ≤ UScalar.max ty) :
    ∃ z : UScalar ty, x + y = ok z ∧ z.val = x.val + y.val :=
  ok_of_spec (UScalar.add_spec (x := x) (y := y) h)

private theorem bool_cases {b : Bool} {P : Prop} (h0 : b = false → P) (h1 : b = true → P) : P := by
  cases b
  · exact h0 rfl
  · exact h1 rfl

private theorem tailEcn_shape (c : conn.Conn B E) (sg : arrive.Seg) :
    tailEcn c sg = { c.ecn with ece_owed := (tailEcn c sg).ece_owed } := by
  unfold tailEcn
  cases (TcpLayerTopDataGeneralGo.ecnB c.agreed.ecn && (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr) <;> rfl

private theorem ecn_self {x y : conn.EcnState} {b : Bool} (h : x = { y with ece_owed := b }) :
    x = { y with ece_owed := x.ece_owed } := by
  subst h; rfl

private theorem recvCold_self {x y : conn.RecvCold} {t : U64} (h : x = { y with ts_recent_at := t }) :
    x = { y with ts_recent_at := x.ts_recent_at } := by
  subst h; rfl

/-- `TcpLayerTopCloseArriveClosingGoTail.arrive_text_closing` with a FIN on a TIME-WAIT row
too (RFC 9293 section 3.10.7.4, eighth check, TIME-WAIT STATE: "Remain in the TIME-WAIT
state. Restart the 2 MSL time-wait timeout."): `arrive_fin` re-enters TIME-WAIT at the row's
clock and owes an ACK. `arrive_text` on a CLOSING, LAST-ACK or TIME-WAIT row after the peer's FIN
(RFC 9293 section 3.10.7.4, seventh check: "Ignore the segment text"), the
segment without a FIN when the row is in TIME-WAIT: the row as it was, or,
with a FIN (a duplicate of the peer's, eighth check: "Remain in the CLOSING
state", "Remain in the LAST-ACK state"), the row owing an ACK. -/
theorem arrive_text_closing_any (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck ∨
      c.state = .TimeWait)
    (hfin : c.recv.fin = true)
    (bounded : c.recv.next.val < seq.LIMIT.val) :
    ∃ final, arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final ∧
      (final = c ∨ final = { c with incarnation.ack_owed := true } ∨
        (c.state = .TimeWait ∧ ∃ tm : conn.Timers,
          final = { c with
            incarnation.state := .TimeWait, changed := true, incarnation.ack_owed := true,
            incarnation.timers := tm,
            incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
            incarnation.tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
          tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
          tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
          tm.wake = tm.time_wait)) := by
  have stateRead : (match c.state with
      | .Closed => ok (conn.State.Closed, false) | .Listen => ok (conn.State.Listen, false)
      | .SynSent => ok (conn.State.SynSent, false) | .SynReceived => ok (conn.State.SynReceived, false)
      | .Established => ok (conn.State.Established, true) | .FinWait1 => ok (conn.State.FinWait1, true)
      | .FinWait2 => ok (conn.State.FinWait2, true) | .CloseWait => ok (conn.State.CloseWait, false)
      | .Closing => ok (conn.State.Closing, false) | .LastAck => ok (conn.State.LastAck, false)
      | .TimeWait => ok (conn.State.TimeWait, false)) = ok (c.state, false) := by
    rcases hst with h | h | h | h <;> rw [h]
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨position, lifted, positionValue⟩ := ok_of_spec
    (lift_seq_spec c.recv.next seg.seq (by rw [limit] at bounded; omega))
  have positionBound : position.val ≤ c.recv.next.val + 2 ^ 31 := by
    rw [positionValue]
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    split <;> omega
  have synBound : (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8)).val ≤ 1 := by
    cases ((seg.flags &&& arrive.SYN) != 0#u8) <;> decide
  obtain ⟨textPosition, added, _⟩ := add_ok position
    (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8))
    (by rw [u64_max_eq]; rw [limit] at bounded; omega)
  have pending : ∃ next : conn.Conn B E,
      (if (seg.flags &&& arrive.FIN) != 0#u8 then
        if c.recv.fin || (c.recv.next < c.recv.edge) then arrive.Conn.arrive_fin iR iM eR eM c
        else ok { c with incarnation.ack_owed := true }
       else ok c) = ok next ∧ (next = c ∨ next = { c with incarnation.ack_owed := true } ∨
        (c.state = .TimeWait ∧ ∃ tm : conn.Timers,
          next = { c with
            incarnation.state := .TimeWait, changed := true, incarnation.ack_owed := true,
            incarnation.timers := tm,
            incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
            incarnation.tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
          tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
          tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
          tm.wake = tm.time_wait)) := by
    obtain ⟨c', hrun, hdup, -⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM c bounded
    by_cases fin : (seg.flags &&& arrive.FIN) != 0#u8
    · by_cases htw : c.incarnation.state = .TimeWait
      · exact ⟨c', by simp only [fin, hfin, Bool.true_or, ↓reduceIte, hrun],
          Or.inr (Or.inr ⟨htw, (hdup hfin).1 htw⟩)⟩
      · exact ⟨c', by simp only [fin, hfin, Bool.true_or, ↓reduceIte, hrun],
          Or.inr (Or.inl ((hdup hfin).2 htw))⟩
    · exact ⟨c, by simp only [fin, Bool.false_eq_true, ↓reduceIte], Or.inl rfl⟩
  obtain ⟨next, pendingRun, hform⟩ := pending
  have execute : arrive.Conn.arrive_text iR iM eR eM c seg bytes =
      (if next.recv.next >= seq.LIMIT then arrive.Conn.reset iR iM eR eM next else ok next) := by
    unfold arrive.Conn.arrive_text
    refine (congrArg (fun result => Std.bind result _)
      (?_ : _ = ok (c.state, false))).trans ?_
    · exact stateRead
    simp only [bind_ok, uncurry_apply_pair, lifted, TcpLayerTopCloseArriveSpec.arrive_has_spec, lift,
      added, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have unchanged : ({ c with incarnation.state := c.incarnation.state } : conn.Conn B E) = c := by
      cases c; rfl
    simp only [unchanged, bind_ok, Bool.and_true, pendingRun]
  have hnext : next.recv.next = c.recv.next := by
    rcases hform with h | h | ⟨-, tm, h, -⟩ <;> subst h <;> rfl
  have hnr : ¬ (next.recv.next >= seq.LIMIT) := by
    rw [hnext]; intro h
    have : seq.LIMIT.val ≤ c.recv.next.val := h
    omega
  exact ⟨next, by rw [execute]; simp only [hnr, ↓reduceIte], hform⟩

#print axioms arrive_text_closing_any

/-- The pre-text steps of the `Go` tail (`TcpLayerTopDataGeneralGo.aogw_go_tail`
on an acceptable segment): `heard` on the ACK check's row `c2`, then
`note_timestamp` when Timestamps are on, then the ECN steps (RFC 3168: <CWR>
clears the ECN-Echo debt, an IP CE mark sets it). The row `c5` they leave is
`c2` but for the keep-alive and idle bookkeeping, the timestamp recorded, the
ECN-Echo debt and the cold mask; its retransmission, delayed-ACK, TIME-WAIT and
persist timers are `c2`'s and its wake time is exact or its timers are
`c2`'s; the cold mask stays sound with `c2`'s deferred bit; with idle off the
idle timer, its deadlines and the keep-alive state are `c2`'s, with idle on
the idle-timer clauses hold (`heard_on_clauses`). -/
theorem pre_text_shape_any {c2 c3 c4 c5 : conn.Conn B E} {sg : arrive.Seg} {ce isAcc : Bool}
    (hnext : c2.recv.next.val < seq.LIMIT.val)
    (hc3 : alive.Conn.heard iR iM eR eM c2 c2.now = ok c3)
    (hc4a : isAcc = true → c3.agreed.stamps = .On →
      arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4)
    (hc4b : (isAcc = true → c3.agreed.stamps = .Off) → c4 = c3)
    (hc5a : isAcc = true → ce = true → c4.agreed.ecn = .On →
      conn.Conn.refresh_cold_mask iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } } = ok c5)
    (hc5b : (isAcc = true → ce = true → c4.agreed.ecn = .Off) →
      c5 = { c4 with incarnation.ecn := tailEcn c4 sg }) :
    c5 = { c2 with
      incarnation := { c2.incarnation with
        keep_alive_owed := c5.incarnation.keep_alive_owed
        probes_unanswered := c5.incarnation.probes_unanswered
        last_heard := c5.incarnation.last_heard
        keep_alive_from := c5.incarnation.keep_alive_from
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
      c2.send.iss.val ≤ c2.send.una.val → c2.outstanding_since.val ≤ c2.now.val →
      c5.keep_alive_owed = .No ∧ c5.keep_alive_from = c2.now ∧ c5.last_heard = c2.now ∧
      IdleClauses c5) ∧
    c5.ecn.ece_owed =
      (if (isAcc && ce && ecnB c2.agreed.ecn) = true then true else (tailEcn c2 sg).ece_owed) := by
  -- `heard`.
  obtain ⟨c3', hc3', hc3eq, h3rt, h3ack, h3tw, h3per, h3wake⟩ :=
    TcpLayerTopDataArriveAck.alive_heard_wake_spec iR iM eR eM c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have heard_off : c2.idle = .Off → c3 = c2 := by
    intro hoff
    have h := hc3
    unfold alive.Conn.heard at h
    rw [TcpLayerTopDataArriveAck.alive_idle_on_spec, bind_ok] at h
    simp only [hoff, Bool.false_eq_true, ↓reduceIte] at h
    exact (TcpLayerArrive.ok_inj h).symm
  obtain ⟨ka3, pu3, lh3, kf3, tm3, kat3, uat3, hc3e⟩ : ∃ ka3 pu3 lh3 kf3 tm3 kat3 uat3,
      c3 = { c2 with
        incarnation.keep_alive_owed := ka3
        incarnation.probes_unanswered := pu3
        incarnation.last_heard := lh3
        incarnation.keep_alive_from := kf3
        incarnation.timers := tm3
        incarnation.keep_alive_at := kat3
        incarnation.user_timeout_at := uat3 } :=
    ⟨_, _, _, _, _, _, _, hc3eq⟩
  -- `note_timestamp`: the row, or the row with the timestamp it records.
  have h4 : c4 = c3 ∨ ∃ (v : U32) (t : U64),
      c4 = { c3 with
        incarnation.ts_recent := v
        incarnation.recv_cold := { c3.incarnation.recv_cold with ts_recent_at := t } } := by
    by_cases hA : isAcc = true
    · cases hs : c3.agreed.stamps
      · exact Or.inl (hc4b (fun _ => hs))
      · have hnext3 : c3.recv.next.val < seq.LIMIT.val := by
          rw [hc3eq]; exact hnext
        obtain ⟨c4', hc4', hform⟩ :=
          TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
            (eM := eM) c3 sg hnext3
        rw [hc4a hA hs] at hc4'
        obtain rfl := TcpLayerArrive.ok_inj hc4'
        revert hform
        cases sg.stamps with
        | none => intro hform; exact Or.inl hform
        | some q0 =>
          rcases q0 with ⟨v, e⟩
          rintro ⟨pos, -, hform⟩
          rw [hform]
          split
          · exact Or.inr ⟨_, _, rfl⟩
          · exact Or.inl rfl
    · exact Or.inl (hc4b (fun h => absurd h hA))
  -- The ECN steps: the ECN-Echo debt, and the cold mask with it.
  have h5 : (∃ e : conn.EcnState, c5 = { c4 with incarnation.ecn := e }) ∨
      ∃ (e : conn.EcnState) (cm : U8), c5 = { c4 with incarnation.ecn := e, incarnation.cold_mask := cm } ∧
        (cm.val &&& conn.COLD_DEFERRED.val) = (c4.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    by_cases hce : isAcc = true ∧ ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨mask, hm5, hdef, -⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hce.1 hce.2.1 hce.2.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      exact Or.inr ⟨_, mask, rfl, hdef⟩
    · have hoff : isAcc = true → ce = true → c4.agreed.ecn = .Off := by
        intro hA hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hA, hc, he⟩ hce
      exact Or.inl ⟨_, hc5b hoff⟩
  have h5sound : ColdMaskSound c4 → ColdMaskSound c5 := by
    intro h4mask
    by_cases hce : isAcc = true ∧ ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨mask, hm5, -, hmask⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hce.1 hce.2.1 hce.2.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      exact hmask
    · have hoff : isAcc = true → ce = true → c4.agreed.ecn = .Off := by
        intro hA hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hA, hc, he⟩ hce
      rw [hc5b hoff]
      unfold tailEcn
      split
      · exact TcpLayerTopCloseArriveSyncSpec.cold_mask_clear_ece h4mask
      · exact h4mask
  have h5def : (c5.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c4.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rcases h5 with ⟨e, h⟩ | ⟨e, cm, h, hd⟩
    · rw [h]
    · rw [h]; exact hd
  have h5ecn : ∃ b : Bool, c5.ecn = { c4.ecn with ece_owed := b } := by
    by_cases hce : isAcc = true ∧ ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨mask, hm5, -, -⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hce.1 hce.2.1 hce.2.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      exact ⟨true, congrArg (fun z : conn.EcnState => { z with ece_owed := true })
        (tailEcn_shape c4 sg)⟩
    · have hoff : isAcc = true → ce = true → c4.agreed.ecn = .Off := by
        intro hA hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hA, hc, he⟩ hce
      rw [hc5b hoff]
      exact ⟨(tailEcn c4 sg).ece_owed, tailEcn_shape c4 sg⟩
  have hcold4 : ∃ t : U64, c4.recv_cold = { c2.recv_cold with ts_recent_at := t } := by
    rcases h4 with h | ⟨v, t, h⟩
    · exact ⟨c2.recv_cold.ts_recent_at, by rw [h, hc3e]⟩
    · exact ⟨t, by rw [h, hc3e]⟩
  have hcold5 : c5.recv_cold = c4.recv_cold := by
    rcases h5 with ⟨e, h⟩ | ⟨e, cm, h, -⟩ <;> rw [h]
  have hecn4 : c4.ecn = c2.ecn := by
    rcases h4 with h | ⟨v, t, h⟩ <;> rw [h] <;> rw [hc3e]
  have htm5 : c5.timers = c3.timers := by
    rcases h5 with ⟨e, h⟩ | ⟨e, cm, h, -⟩ <;> rw [h] <;>
      rcases h4 with h' | ⟨v, t, h'⟩ <;> rw [h']
  have hdef4 : (c4.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rcases h4 with h | ⟨v, t, h⟩ <;> rw [h] <;> rw [hc3e]
  have v35 : IdleView c3 c5 := by
    rcases h5 with ⟨e, h⟩ | ⟨e, cm, h, -⟩ <;> rw [h] <;>
      rcases h4 with h' | ⟨v, t, h'⟩ <;> rw [h'] <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases h5 with ⟨e, h'⟩ | ⟨e, cm, h', -⟩ <;> rw [h'] <;>
      rcases h4 with h'' | ⟨v, t, h''⟩ <;> rw [h''] <;> rw [hc3e]
  · obtain ⟨t, ht⟩ := hcold4
    exact recvCold_self (hcold5.trans ht)
  · obtain ⟨b, hb⟩ := h5ecn
    have e : c5.ecn = { c2.ecn with ece_owed := b } := by rw [hb, hecn4]
    exact ecn_self e
  · rw [htm5]; exact h3rt
  · rw [htm5]; exact h3ack
  · rw [htm5]; exact h3tw
  · rw [htm5]; exact h3per
  · rw [htm5]
    rcases h3wake with h | h
    · exact Or.inl h
    · exact Or.inr h
  · intro h2mask
    have h3mask : ColdMaskSound c3 := by rw [hc3eq]; exact h2mask
    have h4mask : ColdMaskSound c4 := by
      rcases h4 with h | ⟨v, t, h⟩ <;> rw [h] <;> exact h3mask
    exact h5sound h4mask
  · rw [h5def, hdef4]
  · intro hoff
    have e3 := heard_off hoff
    rw [← e3]
    exact ⟨htm5, v35.keep_alive_at, v35.user_timeout_at, v35.keep_alive_owed,
      v35.keep_alive_from, v35.last_heard, v35.probes_unanswered⟩
  · intro hon hka hut hnb hiss hos
    obtain ⟨k1, k2, k3, hcl⟩ := heard_on_clauses (iR := iR) (iM := iM) (eR := eR) (eM := eM)
      (c2 := c2) (c3 := c3) hka hut hon hnb hiss hos hc3
    exact ⟨v35.keep_alive_owed.trans k1, v35.keep_alive_from.trans k2, v35.last_heard.trans k3,
      hcl.congr v35⟩
  · -- the ECN-Echo debt: set by a CE mark on an acceptable segment with ECN on, else `<CWR>`'s step
    have hagr4 : c4.agreed = c2.agreed := by
      rcases h4 with h | ⟨v, t, h⟩ <;> rw [h] <;> rw [hc3e]
    by_cases hce : isAcc = true ∧ ce = true ∧ c4.agreed.ecn = .On
    · have hb : (isAcc && ce && ecnB c2.agreed.ecn) = true := by
        rw [← hagr4, hce.1, hce.2.1, hce.2.2]; rfl
      simp only [hb, ↓reduceIte]
      obtain ⟨mask, hm5, -, -⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hce.1 hce.2.1 hce.2.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      rfl
    · have hoff : isAcc = true → ce = true → c4.agreed.ecn = .Off := by
        intro hA hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hA, hc, he⟩ hce
      have hb : (isAcc && ce && ecnB c2.agreed.ecn) = false := by
        cases hA : isAcc
        · rfl
        · cases hc : ce
          · rfl
          · rw [← hagr4, hoff hA hc]; rfl
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [hc5b hoff]
      show (tailEcn c4 sg).ece_owed = (tailEcn c2 sg).ece_owed
      unfold tailEcn
      rw [hagr4, hecn4]

#print axioms pre_text_shape_any

/-- **The checks before the ACK check pass on a CLOSING or LAST-ACK row** for a segment the
receive test accepts or one outside the window with the zero-window allowance (RFC 9293
section 3.10.7.4, first check: "special allowance should be made to accept valid ACKs"): the
segment has its TSopt, PAWS keeps it, and `arrive_open_general_with` goes on to the ACK
check. -/
theorem close_checks_any (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    {sg : arrive.Seg} {s : Segment} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hverd : rxVerd c s = .accept ∨
      (rxVerd c s = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((s.header.seq = rxRcvNxt c ∧ (s.header.flags.ack = true ∨ s.header.flags.urg = true)) ∨
         (s.header.seq = rxRcvNxt c + 1 ∧ s.header.flags.ack = true)))) :
    rxMissing c s = false ∧ rxPawsRej c s = false ∧ missingStamp c sg = false ∧
      ChecksPass iR iM eR eM c sg := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
    exact this
  have hv : rxVerd c s = .accept ∨ rxVerd c s = .outsideWindow := by
    rcases hverd with h0 | h0
    · exact Or.inl h0
    · exact Or.inr h0.1
  have hmiss : rxMissing c s = false := by
    cases h0 : rxMissing c s
    · rfl
    · rcases hv with hv | hv <;> simp [rxVerd, h0] at hv
  have hrej : rxPawsRej c s = false := by
    cases h0 : rxPawsRej c s
    · rfl
    · rcases hv with hv | hv <;> simp [rxVerd, hmiss, h0] at hv
  have hm' : missingStamp c sg = false := by rw [missingStamp_eq c hseg hrst]; exact hmiss
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  refine ⟨hmiss, hrej, hm', ⟨hp', fun L W isAcc ls hL hW hacc hls => ?_⟩⟩
  obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
  rw [hW] at hW'
  obtain rfl := TcpLayerArrive.ok_inj hW'
  rcases hverd with h0 | ⟨-, hw0, hseq⟩
  · have hin : rxInWin c s = true := by
      cases h1 : rxInWin c s
      · simp [rxVerd, hmiss, hrej, h1] at h0
      · rfl
    left
    rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
    exact hin
  · right
    exact (zeroWindowAllow_iff c hseg env.next_lo hB2 W ls hWv hls).mpr ⟨hw0, hsyn, hseq⟩

#print axioms close_checks_any


/-- **The receive tail of a CLOSING or LAST-ACK arrival past the ACK check, any segment the
ACK check takes** (RFC 9293 section 3.10.7.4). `TcpLayerTopCloseArriveClosingGoTail.close_tail_keep`
for an acceptable segment or one with the zero-window allowance (first check: "special
allowance should be made to accept valid ACKs"), with or without a FIN. The final row `c'`
keeps `c2`'s state, clock, RTT estimator, retransmission state, outstanding time, reopen state,
send side, agreed options and idle settings, and `heard`'s keep-alive bookkeeping. Its timers
are `c2`'s (but for the delayed-ACK and idle timers and the wake time, which is exact or the
timers as they were), or, for a FIN on a row in TIME-WAIT (eighth check: "Restart the 2 MSL
time-wait timeout"), TIME-WAIT re-entered at the row's clock: every timer off but the 2 MSL
timer, at `min (now + 2 MSL) FAR`. Off that re-entry the delayed-ACK timer is `c2`'s. The cold
mask stays sound with `c2`'s deferred bit, an ACK owed stays owed, our FIN queued or sent
raises `owes`, and a segment outside the window leaves an ACK owed and raises `owes`. -/
theorem close_tail_any (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hrfin : c.recv.fin = true)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : rxVerd c s = .accept ∨
      (rxVerd c s = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((s.header.seq = rxRcvNxt c ∧ (s.header.flags.ack = true ∨ s.header.flags.urg = true)) ∨
         (s.header.seq = rxRcvNxt c + 1 ∧ s.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c')) :
    reply = .None ∧
    (c2.state = .CloseWait ∨ c2.state = .Closing ∨ c2.state = .LastAck ∨ c2.state = .TimeWait) ∧
    c'.state = c2.state ∧ c'.now = c2.now ∧ c'.rtt = c2.rtt ∧ c'.retrans = c2.retrans ∧
    c'.outstanding_since = c2.outstanding_since ∧ c'.reopen = c2.reopen ∧ c'.send = c2.send ∧
    c'.agreed = c2.agreed ∧ c'.idle = c2.idle ∧ c'.keep_alive_ms = c2.keep_alive_ms ∧
    c'.user_timeout_ms = c2.user_timeout_ms ∧
    (c2.idle = .Off → c'.keep_alive_owed = c2.keep_alive_owed ∧
      c'.keep_alive_from = c2.keep_alive_from ∧ c'.last_heard = c2.last_heard) ∧
    (c2.idle = .On →
      (c2.keep_alive_ms = seq.FAR ∨
        (1 ≤ c2.keep_alive_ms.val ∧ c2.keep_alive_ms.val ≤ seq.FAR.val / 4)) →
      (c2.user_timeout_ms = seq.FAR ∨
        (1 ≤ c2.user_timeout_ms.val ∧ c2.user_timeout_ms.val ≤ seq.FAR.val / 4)) →
      ¬ (c2.keep_alive_ms = seq.FAR ∧ c2.user_timeout_ms = seq.FAR) →
      c2.send.iss.val ≤ c2.send.una.val → c2.outstanding_since.val ≤ c2.now.val →
      c'.keep_alive_owed = .No ∧ c'.keep_alive_from = c2.now ∧ c'.last_heard = c2.now) ∧
    ((c'.timers.retransmit = c2.timers.retransmit ∧ c'.timers.ack = c2.timers.ack ∧
      c'.timers.time_wait = c2.timers.time_wait ∧ c'.timers.persist = c2.timers.persist ∧
      (c'.timers.wake.val = min c'.timers.retransmit.val
        (min c'.timers.ack.val (min c'.timers.time_wait.val
          (min c'.timers.persist.val c'.timers.idle.val))) ∨
       c'.timers = c2.timers) ∧
      c'.incarnation.tw_at_far = c2.incarnation.tw_at_far ∧
      (c2.idle = .Off → c'.timers = c2.timers ∧ c'.keep_alive_at = c2.keep_alive_at ∧
        c'.user_timeout_at = c2.user_timeout_at) ∧
      (c2.idle = .On →
        (c2.keep_alive_ms = seq.FAR ∨
          (1 ≤ c2.keep_alive_ms.val ∧ c2.keep_alive_ms.val ≤ seq.FAR.val / 4)) →
        (c2.user_timeout_ms = seq.FAR ∨
          (1 ≤ c2.user_timeout_ms.val ∧ c2.user_timeout_ms.val ≤ seq.FAR.val / 4)) →
        ¬ (c2.keep_alive_ms = seq.FAR ∧ c2.user_timeout_ms = seq.FAR) →
        c2.send.iss.val ≤ c2.send.una.val → c2.outstanding_since.val ≤ c2.now.val →
        IdleClauses c')) ∨
     (c2.state = .TimeWait ∧
      c'.timers.retransmit = seq.FAR ∧ c'.timers.ack = seq.FAR ∧ c'.timers.persist = seq.FAR ∧
      c'.timers.idle = seq.FAR ∧
      c'.timers.time_wait.val = min (c2.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      c'.timers.wake = c'.timers.time_wait ∧
      c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
      c'.incarnation.tw_at_far = decide (c2.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val))) ∧
    (c2.recv = c.recv ∧
     c' = { c2 with
      incarnation := { c2.incarnation with
        keep_alive_owed := c'.incarnation.keep_alive_owed
        probes_unanswered := c'.incarnation.probes_unanswered
        last_heard := c'.incarnation.last_heard
        keep_alive_from := c'.incarnation.keep_alive_from
        timers := c'.incarnation.timers
        keep_alive_at := c'.incarnation.keep_alive_at
        user_timeout_at := c'.incarnation.user_timeout_at
        ts_recent := c'.incarnation.ts_recent
        recv_cold := c'.incarnation.recv_cold
        ecn := c'.incarnation.ecn
        cold_mask := c'.incarnation.cold_mask
        ack_owed := c'.incarnation.ack_owed
        state := c'.incarnation.state
        tw_at_far := c'.incarnation.tw_at_far }
      owes := c'.owes
      changed := c'.changed } ∧
     c'.recv_cold = { c2.recv_cold with ts_recent_at := c'.recv_cold.ts_recent_at } ∧
     c'.ecn = { c2.ecn with ece_owed := c'.ecn.ece_owed } ∧
     c'.ecn.ece_owed =
      (if (rxInWin c s && ce && ecnB c2.agreed.ecn) = true then true
       else (tailEcn c2 sg).ece_owed) ∧
     ColdMaskSound c' ∧
     (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
     (c2.ack_owed = true → c'.ack_owed = true) ∧
     (c2.send.fin ≠ .None → c'.owes = true) ∧
     (rxInWin c s = false → c'.ack_owed = true) ∧
     (c2.ack_owed = true → c'.owes = true) ∧ (c2.owes = true → c'.owes = true) ∧
     (c2.send.next.val - c2.send.una.val < c2.send_buffer.len.val → c'.owes = true) ∧
     (rxInWin c s = false → c'.owes = true)) := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
    exact this
  have hfl : s.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  obtain ⟨-, -, hm', hpass⟩ := close_checks_any lwB lwE env hseg hrst hsyn hverd
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    aogw_go_tail_shape iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hm' hpass hsyn'
      hack' hgo
  -- The ACK check: CLOSE-WAIT, CLOSING or LAST-ACK kept, or CLOSING to TIME-WAIT; the receive
  -- side kept.
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have hstate6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases hst with h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  obtain ⟨ack, step', c2', hstep', -, hout, hin2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len hstate6 env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  have h2mask : ColdMaskSound c2 := (hin2 hrange).1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hrecv2, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, hfa⟩ := hin2 hrange
  have hst2 : c2.state = .CloseWait ∨ c2.state = .Closing ∨ c2.state = .LastAck ∨
      c2.state = .TimeWait := by
    refine bool_cases (b := match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) (fun h => ?_) (fun h => ?_)
    · obtain ⟨-, hs, -⟩ := hfa.1 h
      rw [hs]
      rcases hst with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl h'))
    · rcases hst with h' | h' | h'
      · obtain ⟨-, hs, -⟩ := (hfa.2 h).2.2.2 (by rw [h']; intro h0; cases h0)
          (by rw [h']; intro h0; cases h0) (by rw [h']; intro h0; cases h0)
        exact Or.inl (hs.trans h')
      · obtain ⟨-, hs, -⟩ := (hfa.2 h).2.1 h'
        exact Or.inr (Or.inr (Or.inr hs))
      · obtain ⟨hdrop, -⟩ := (hfa.2 h).2.2.1 h'
        cases hdrop
  -- `heard`, the Timestamps step and the ECN steps.
  obtain ⟨hc5s, hcold5, hecn5, h5rt, h5ack, h5tw, h5per, h5wake, h5sound, h5def, h5off, h5on,
    h5ece⟩ :=
    pre_text_shape_any (iR := iR) (iM := iM) (eR := eR) (eM := eM) (c2 := c2)
      (by rw [hrecv2]; exact env.next_lim) hc3 hc4a hc4b hc5a hc5b
  have k52 : c5.state = c2.state ∧ c5.now = c2.now ∧ c5.rtt = c2.rtt ∧
      c5.retrans = c2.retrans ∧ c5.outstanding_since = c2.outstanding_since ∧
      c5.reopen = c2.reopen ∧ c5.send = c2.send ∧ c5.agreed = c2.agreed ∧ c5.idle = c2.idle ∧
      c5.keep_alive_ms = c2.keep_alive_ms ∧ c5.user_timeout_ms = c2.user_timeout_ms ∧
      c5.incarnation.tw_at_far = c2.incarnation.tw_at_far ∧ c5.recv = c2.recv := by
    rw [hc5s]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- The text stage takes no text.
  obtain ⟨final, hrun6, h6⟩ := arrive_text_closing_any (iR := iR) (iM := iM) (eR := eR) (eM := eM)
    c5 sg bytes (by rw [k52.1]; exact hst2) (by rw [k52.2.2.2.2.2.2.2.2.2.2.2.2, hrecv2]; exact hrfin)
    (by rw [k52.2.2.2.2.2.2.2.2.2.2.2.2, hrecv2]; exact env.next_lim)
  rw [hc6] at hrun6
  obtain rfl := ok_inj hrun6
  have k65 : c6.state = c5.state ∧ c6.now = c5.now ∧ c6.rtt = c5.rtt ∧
      c6.retrans = c5.retrans ∧ c6.outstanding_since = c5.outstanding_since ∧
      c6.reopen = c5.reopen ∧ c6.send = c5.send ∧ c6.agreed = c5.agreed ∧ c6.idle = c5.idle ∧
      c6.keep_alive_ms = c5.keep_alive_ms ∧ c6.user_timeout_ms = c5.user_timeout_ms ∧
      c6.keep_alive_owed = c5.keep_alive_owed ∧ c6.keep_alive_from = c5.keep_alive_from ∧
      c6.last_heard = c5.last_heard ∧ c6.probes_unanswered = c5.probes_unanswered := by
    rcases h6 with h | h | ⟨htw, tm, h, -⟩ <;> rw [h]
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨htw.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hnc6 : c6.state ≠ .Closed := by
    rw [k65.1, k52.1]; rcases hst2 with h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  obtain ⟨hreply, hc', hao6, hfin6, hout6, howes6⟩ := htail hnc6
  have kc : c'.state = c6.state ∧ c'.now = c6.now ∧ c'.rtt = c6.rtt ∧ c'.retrans = c6.retrans ∧
      c'.outstanding_since = c6.outstanding_since ∧ c'.reopen = c6.reopen ∧ c'.send = c6.send ∧
      c'.agreed = c6.agreed ∧ c'.idle = c6.idle ∧ c'.keep_alive_ms = c6.keep_alive_ms ∧
      c'.user_timeout_ms = c6.user_timeout_ms ∧ c'.keep_alive_owed = c6.keep_alive_owed ∧
      c'.keep_alive_from = c6.keep_alive_from ∧ c'.last_heard = c6.last_heard ∧
      c'.timers = c6.timers ∧ c'.keep_alive_at = c6.keep_alive_at ∧
      c'.user_timeout_at = c6.user_timeout_at ∧
      c'.incarnation.tw_at_far = c6.incarnation.tw_at_far := by
    rw [hc']
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨hreply, hst2, kc.1.trans (k65.1.trans k52.1), kc.2.1.trans (k65.2.1.trans k52.2.1),
    kc.2.2.1.trans (k65.2.2.1.trans k52.2.2.1),
    kc.2.2.2.1.trans (k65.2.2.2.1.trans k52.2.2.2.1),
    kc.2.2.2.2.1.trans (k65.2.2.2.2.1.trans k52.2.2.2.2.1),
    kc.2.2.2.2.2.1.trans (k65.2.2.2.2.2.1.trans k52.2.2.2.2.2.1),
    kc.2.2.2.2.2.2.1.trans (k65.2.2.2.2.2.2.1.trans k52.2.2.2.2.2.2.1),
    kc.2.2.2.2.2.2.2.1.trans (k65.2.2.2.2.2.2.2.1.trans k52.2.2.2.2.2.2.2.1),
    kc.2.2.2.2.2.2.2.2.1.trans (k65.2.2.2.2.2.2.2.2.1.trans k52.2.2.2.2.2.2.2.2.1),
    kc.2.2.2.2.2.2.2.2.2.1.trans (k65.2.2.2.2.2.2.2.2.2.1.trans k52.2.2.2.2.2.2.2.2.2.1),
    kc.2.2.2.2.2.2.2.2.2.2.1.trans (k65.2.2.2.2.2.2.2.2.2.2.1.trans k52.2.2.2.2.2.2.2.2.2.2.1),
    fun hoff => ?_, fun hon hka hut hnb hiss hos => ?_, ?_, hrecv2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨-, -, -, t4, t5, t6, -⟩ := h5off hoff
    exact ⟨kc.2.2.2.2.2.2.2.2.2.2.2.1.trans (k65.2.2.2.2.2.2.2.2.2.2.2.1.trans t4),
      kc.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (k65.2.2.2.2.2.2.2.2.2.2.2.2.1.trans t5),
      kc.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (k65.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans t6)⟩
  · obtain ⟨k1, k2, k3, -⟩ := h5on hon hka hut hnb hiss hos
    exact ⟨kc.2.2.2.2.2.2.2.2.2.2.2.1.trans (k65.2.2.2.2.2.2.2.2.2.2.2.1.trans k1),
      kc.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (k65.2.2.2.2.2.2.2.2.2.2.2.2.1.trans k2),
      kc.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (k65.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans k3)⟩
  · have ktm := kc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have kka := kc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have kut := kc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ktwf := kc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rcases h6 with h | h | ⟨htw, tm, h, hrtF, hackF, hpF, hiF, htwv, hwk⟩
    · have e : c'.timers = c5.timers := ktm.trans (by rw [h])
      have v : IdleView c5 c' := by
        rw [hc', h]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl⟩
      refine Or.inl ⟨by rw [e]; exact h5rt, by rw [e]; exact h5ack, by rw [e]; exact h5tw,
        by rw [e]; exact h5per,
        by rw [e]; exact h5wake, by rw [ktwf, h]; exact k52.2.2.2.2.2.2.2.2.2.2.2.1,
        fun hoff => ?_, fun hon hka hut hnb hiss hos => ?_⟩
      · obtain ⟨t1, t2, t3, -⟩ := h5off hoff
        exact ⟨e.trans t1, v.keep_alive_at.trans t2, v.user_timeout_at.trans t3⟩
      · exact (h5on hon hka hut hnb hiss hos).2.2.2.congr v
    · have e : c'.timers = c5.timers := ktm.trans (by rw [h])
      have v : IdleView c5 c' := by
        rw [hc', h]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl⟩
      refine Or.inl ⟨by rw [e]; exact h5rt, by rw [e]; exact h5ack, by rw [e]; exact h5tw,
        by rw [e]; exact h5per,
        by rw [e]; exact h5wake, by rw [ktwf, h]; exact k52.2.2.2.2.2.2.2.2.2.2.2.1,
        fun hoff => ?_, fun hon hka hut hnb hiss hos => ?_⟩
      · obtain ⟨t1, t2, t3, -⟩ := h5off hoff
        exact ⟨e.trans t1, v.keep_alive_at.trans t2, v.user_timeout_at.trans t3⟩
      · exact (h5on hon hka hut hnb hiss hos).2.2.2.congr v
    · have e : c'.timers = tm := ktm.trans (by rw [h])
      have n5 : c5.now = c2.now := k52.2.1
      refine Or.inr ⟨k52.1.symm.trans htw, by rw [e]; exact hrtF, by rw [e]; exact hackF,
        by rw [e]; exact hpF, by rw [e]; exact hiF, by rw [e, ← n5]; exact htwv, by rw [e]; exact hwk,
        by rw [kka, h], by rw [kut, h], by rw [ktwf, h, n5]⟩
  · rw [hc']
    rcases h6 with h | h | ⟨-, tm, h, -⟩ <;> rw [h] <;> rw [hc5s]
  · have e : c'.recv_cold = c5.recv_cold := by
      rw [hc']
      rcases h6 with h | h | ⟨-, tm, h, -⟩ <;> rw [h]
    rw [e]
    exact hcold5
  · have e : c'.ecn = c5.ecn := by
      rw [hc']
      rcases h6 with h | h | ⟨-, tm, h, -⟩ <;> rw [h]
    rw [e]
    exact hecn5
  · -- the ECN-Echo debt: an IP CE mark counts only on a segment the receive test accepts
    have hAcc : isAcc = rxInWin c s := by
      obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
      rw [hW] at hW'
      obtain rfl := TcpLayerArrive.ok_inj hW'
      exact acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc
    have e : c'.ecn = c5.ecn := by
      rw [hc']
      rcases h6 with h | h | ⟨-, tm, h, -⟩ <;> rw [h]
    rw [e, h5ece, hAcc]
  · -- the cold mask: sound, with `c2`'s deferred bit (the TIME-WAIT re-entry keeps the state)
    have hsound5 := h5sound h2mask
    have hsound6 : ColdMaskSound c6 := by
      rcases h6 with h | h | ⟨htw, tm, h, -⟩
      · rw [h]; exact hsound5
      · rw [h]; exact ⟨fun hc => hsound5.1 hc, hsound5.2⟩
      · rw [h, show (conn.State.TimeWait) = c5.incarnation.state from htw.symm]
        exact ⟨fun hc => hsound5.1 hc, hsound5.2⟩
    rw [hc']
    exact ⟨fun hc => hsound6.1 hc, hsound6.2⟩
  · have e : c'.cold_mask = c5.cold_mask := by
      rw [hc']
      rcases h6 with h | h | ⟨-, tm, h, -⟩ <;> rw [h]
    rw [e]
    exact h5def
  · -- an ACK owed stays owed
    intro hak
    refine (hao6 ?_).1
    rcases h6 with h | h | ⟨-, tm, h, -⟩ <;> rw [h]
    rw [hc5s]
    exact hak
  · -- our FIN queued or sent raises `owes`
    intro hf
    refine hfin6 ?_
    have e : c6.send = c2.send := by
      rcases h6 with h | h | ⟨-, tm, h, -⟩ <;> rw [h] <;> rw [hc5s]
    rw [e]
    exact hf
  · -- a segment outside the window owes an ACK (RFC 9293 section 3.10.7.4, first check:
    -- "send an acknowledgment in reply")
    intro hout
    have hAcc : isAcc = rxInWin c s := by
      obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
      rw [hW] at hW'
      obtain rfl := TcpLayerArrive.ok_inj hW'
      exact acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc
    exact (hout6 (hAcc.trans hout)).1
  · -- an ACK owed raises `owes`
    intro hak
    refine (hao6 ?_).2
    rcases h6 with h | h | ⟨-, tm, h, -⟩ <;> rw [h]
    rw [hc5s]
    exact hak
  · -- `owes` raised stays raised
    intro ho
    refine howes6 (Or.inl ?_)
    have e : c6.owes = c2.owes := by
      rcases h6 with h | h | ⟨-, tm, h, -⟩ <;> rw [h] <;> rw [hc5s]
    rw [e]
    exact ho
  · -- text not yet sent raises `owes`
    intro hu
    refine howes6 (Or.inr ?_)
    have e1 : c6.send = c2.send := by
      rcases h6 with h | h | ⟨-, tm, h, -⟩ <;> rw [h] <;> rw [hc5s]
    have e2 : c6.send_buffer = c2.send_buffer := by
      rcases h6 with h | h | ⟨-, tm, h, -⟩ <;> rw [h] <;> rw [hc5s]
    rw [e1, e2]
    exact hu
  · -- a segment outside the window raises `owes` with its ACK
    intro hout
    have hAcc : isAcc = rxInWin c s := by
      obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
      rw [hW] at hW'
      obtain rfl := TcpLayerArrive.ok_inj hW'
      exact acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc
    exact (hout6 (hAcc.trans hout)).2

#print axioms close_tail_any

end Tail

section CloseWait

/-- **A CLOSE-WAIT row has not sent its FIN**: the row took the peer's FIN
(`rcv_sync`), and its log is neither CLOSING nor LAST-ACK nor TIME-WAIT
(`state_sync`). An active close with the peer's FIN taken is CLOSING or
TIME-WAIT, so there is none, and LAST-ACK false then leaves no FIN of ours in
the log; a sent FIN would be in it (`fin_sent_iff`). -/
theorem closeWait_fin_not_sent {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (hmatch0 : RowMatchesInc lwB lwE l nm c inc) (hcw : c.state = .CloseWait)
    (hrfin : c.recv.fin = true) :
    ∀ at' : U64, c.send.fin ≠ .Sent at' := by
  intro at' hsf
  have hft : HasFourTuple c.state := by rw [hcw]; trivial
  obtain ⟨_, _, _, _, _, hpf, -⟩ := hmatch0.rcv_sync hft (by rw [hcw]; intro h; cases h)
  have hpf1 : (peerFinSeq inc.agreed inc.proto).isSome = true := hpf.trans hrfin
  have hof1 : ourFinSeq inc.proto = some (UInt32.ofNat at'.val) :=
    (hmatch0.fin_sent_iff hft).1 at' hsf
  obtain ⟨htw0, hcl0, hla0, hofa0⟩ := hmatch0.state_sync hft
  rw [hcw] at htw0 hcl0 hla0 hofa0
  cases hac : activeClose inc.agreed inc.proto with
  | true => unfold closing at hcl0; simp [hac, hpf1, hofa0] at hcl0
  | false => unfold lastAck at hla0; simp [hac, hof1, hpf1] at hla0

#print axioms closeWait_fin_not_sent

/-- `closeWait_fin_not_sent` in the form the close-go lemmas take. -/
theorem closeWait_fin_of_match {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (hmatch0 : RowMatchesInc lwB lwE l nm c inc) (hrfin : c.recv.fin = true) :
    c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at' :=
  fun hcw => closeWait_fin_not_sent hmatch0 hcw hrfin

#print axioms closeWait_fin_of_match

end CloseWait

end TcpLayerTopCloseArriveClosingGoTailAny
