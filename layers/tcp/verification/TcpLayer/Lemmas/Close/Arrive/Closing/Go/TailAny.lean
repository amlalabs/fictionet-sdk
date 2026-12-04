import TcpLayer.Step.Close.Arrive.ClosingGoTail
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

* `TcpLayerTopDataGeneralGo.aogw_go_tail_shape` (in `TcpLayerTopDataGeneralOpenBranch`, below
  the ESTABLISHED slice that also reads it): the final row exact.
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
open TcpLayerTopDataGeneralGo (tailEcn ecnB tailOwes IdleClauses IdleView heard_on_clauses aogw_go_tail_shape)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingGoTailAny

open TcpLayerArrive (ok_inj bind_ok_inv has_rst has_syn has_ack has_urg has_cwr paws_rejects_eq)
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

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
        rfl, rfl, rfl⟩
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


private structure ClosingReceiveFields {B E : Type} (before after : conn.Conn B E) : Prop where
  state : after.state = before.state
  now : after.now = before.now
  rtt : after.rtt = before.rtt
  retrans : after.retrans = before.retrans
  outstanding_since : after.outstanding_since = before.outstanding_since
  reopen : after.reopen = before.reopen
  send : after.send = before.send
  agreed : after.agreed = before.agreed
  idle : after.idle = before.idle
  keep_alive_ms : after.keep_alive_ms = before.keep_alive_ms
  user_timeout_ms : after.user_timeout_ms = before.user_timeout_ms

private theorem ClosingReceiveFields.trans {B E : Type} {before middle after : conn.Conn B E}
    (later : ClosingReceiveFields middle after) (earlier : ClosingReceiveFields before middle) :
    ClosingReceiveFields before after where
  state := later.state.trans earlier.state
  now := later.now.trans earlier.now
  rtt := later.rtt.trans earlier.rtt
  retrans := later.retrans.trans earlier.retrans
  outstanding_since := later.outstanding_since.trans earlier.outstanding_since
  reopen := later.reopen.trans earlier.reopen
  send := later.send.trans earlier.send
  agreed := later.agreed.trans earlier.agreed
  idle := later.idle.trans earlier.idle
  keep_alive_ms := later.keep_alive_ms.trans earlier.keep_alive_ms
  user_timeout_ms := later.user_timeout_ms.trans earlier.user_timeout_ms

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
  have heardKept : ClosingReceiveFields c2 c5 ∧
      c5.incarnation.tw_at_far = c2.incarnation.tw_at_far ∧
      c5.recv = c2.recv := by
    rw [hc5s]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨k52, keep52TwAtFar, keep52Recv⟩ := heardKept
  -- The text stage takes no text.
  obtain ⟨final, hrun6, h6⟩ := arrive_text_closing_any (iR := iR) (iM := iM) (eR := eR) (eM := eM)
    c5 sg bytes (by rw [k52.state]; exact hst2) (by rw [keep52Recv, hrecv2]; exact hrfin)
    (by rw [keep52Recv, hrecv2]; exact env.next_lim)
  rw [hc6] at hrun6
  obtain rfl := ok_inj hrun6
  have textKept : ClosingReceiveFields c5 c6 ∧
      c6.keep_alive_owed = c5.keep_alive_owed ∧
      c6.keep_alive_from = c5.keep_alive_from ∧
      c6.last_heard = c5.last_heard ∧
      c6.probes_unanswered = c5.probes_unanswered := by
    rcases h6 with h | h | ⟨htw, tm, h, -⟩ <;> rw [h]
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
    · exact ⟨⟨htw.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨k65, keep65AliveOwed, keep65AliveFrom, keep65LastHeard, _⟩ := textKept
  have hnc6 : c6.state ≠ .Closed := by
    rw [k65.state, k52.state]; rcases hst2 with h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  obtain ⟨hreply, hc', hao6, hfin6, hout6, howes6⟩ := htail hnc6
  have tailKept : ClosingReceiveFields c6 c' ∧
      c'.keep_alive_owed = c6.keep_alive_owed ∧
      c'.keep_alive_from = c6.keep_alive_from ∧
      c'.last_heard = c6.last_heard ∧
      c'.timers = c6.timers ∧
      c'.keep_alive_at = c6.keep_alive_at ∧
      c'.user_timeout_at = c6.user_timeout_at ∧
      c'.incarnation.tw_at_far = c6.incarnation.tw_at_far := by
    rw [hc']
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨kc, keepTailAliveOwed, keepTailAliveFrom, keepTailLastHeard, keepTailTimers,
    keepTailAliveAt, keepTailTimeoutAt, keepTailTwAtFar⟩ := tailKept
  have kept := kc.trans (k65.trans k52)
  refine ⟨hreply, hst2, kept.state, kept.now, kept.rtt, kept.retrans, kept.outstanding_since,
    kept.reopen, kept.send, kept.agreed, kept.idle, kept.keep_alive_ms, kept.user_timeout_ms,
    fun hoff => ?_, fun hon hka hut hnb hiss hos => ?_, ?_, hrecv2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨-, -, -, t4, t5, t6, -⟩ := h5off hoff
    exact ⟨keepTailAliveOwed.trans (keep65AliveOwed.trans t4),
      keepTailAliveFrom.trans (keep65AliveFrom.trans t5),
      keepTailLastHeard.trans (keep65LastHeard.trans t6)⟩
  · obtain ⟨k1, k2, k3, -⟩ := h5on hon hka hut hnb hiss hos
    exact ⟨keepTailAliveOwed.trans (keep65AliveOwed.trans k1),
      keepTailAliveFrom.trans (keep65AliveFrom.trans k2),
      keepTailLastHeard.trans (keep65LastHeard.trans k3)⟩
  · have ktm := keepTailTimers
    have kka := keepTailAliveAt
    have kut := keepTailTimeoutAt
    have ktwf := keepTailTwAtFar
    rcases h6 with h | h | ⟨htw, tm, h, hrtF, hackF, hpF, hiF, htwv, hwk⟩
    · have e : c'.timers = c5.timers := ktm.trans (by rw [h])
      have v : IdleView c5 c' := by
        rw [hc', h]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl⟩
      refine Or.inl ⟨by rw [e]; exact h5rt, by rw [e]; exact h5ack, by rw [e]; exact h5tw,
        by rw [e]; exact h5per,
        by rw [e]; exact h5wake, by rw [ktwf, h]; exact keep52TwAtFar,
        fun hoff => ?_, fun hon hka hut hnb hiss hos => ?_⟩
      · obtain ⟨t1, t2, t3, -⟩ := h5off hoff
        exact ⟨e.trans t1, v.keep_alive_at.trans t2, v.user_timeout_at.trans t3⟩
      · exact (h5on hon hka hut hnb hiss hos).2.2.2.congr v
    · have e : c'.timers = c5.timers := ktm.trans (by rw [h])
      have v : IdleView c5 c' := by
        rw [hc', h]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl⟩
      refine Or.inl ⟨by rw [e]; exact h5rt, by rw [e]; exact h5ack, by rw [e]; exact h5tw,
        by rw [e]; exact h5per,
        by rw [e]; exact h5wake, by rw [ktwf, h]; exact keep52TwAtFar,
        fun hoff => ?_, fun hon hka hut hnb hiss hos => ?_⟩
      · obtain ⟨t1, t2, t3, -⟩ := h5off hoff
        exact ⟨e.trans t1, v.keep_alive_at.trans t2, v.user_timeout_at.trans t3⟩
      · exact (h5on hon hka hut hnb hiss hos).2.2.2.congr v
    · have e : c'.timers = tm := ktm.trans (by rw [h])
      have n5 : c5.now = c2.now := k52.now
      refine Or.inr ⟨k52.state.symm.trans htw, by rw [e]; exact hrtF, by rw [e]; exact hackF,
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
