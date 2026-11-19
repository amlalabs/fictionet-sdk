import DnsEngineRust.ServerAction
import DnsEngineRust.Answer

/-! # The server side of a decoded query (step 4, `qr = false`): the write

`serve_query_spec`: `server::Dns::serve_query` on a related state and a
query that fits (`MessageFits`, QR clear) is a `Receive` step of the spec:
the decision is `specAct` (`server_action_spec`), and its write is the one
each `specAct_*` lemma names. `Drop` changes nothing (`notForServer`,
`serverOversize`, `busyUdpDrop`); `Respond` queues the reply with that
RCODE and no data on the reply route (`error`, `busy`); `Keep` holds the
question under the next handle (`question`, `keep_question_spec`). The
driver reserved room before taking the message (`ServerRoom`), so the
output queue and the held-question table have a free row. The handle
counter is a machine limit (owner decision 1): `next_handle + 1 < 2^64`,
needed only when the decision is `keep` (the one write that takes a
handle). With `serve_query_refused` (the `keep` decision at `u64::MAX`)
the two theorems cover every query that fits. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace DnsEngineRust

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

/-- The decoded message behind a query that fits is the one it fits. -/
theorem msgOf_of_fits {R : Usize} {m : message.Message B R} {dm : Dns.Message} {n : Nat}
    (hm : MessageFits ob m dm n) : msgOf m.octets = dm := by
  obtain ⟨bytes, hb, -, -, hd, -⟩ := hm
  unfold msgOf
  rw [bytesOf_eq hb, hd]

/-- A query with no immediate error has one question (`immediateError`'s
last clause). -/
theorem immediateError_none_one {m : Dns.Message} (h : DnsEngine.immediateError m = none) :
    m.question.length = 1 := by
  by_contra hne
  unfold DnsEngine.immediateError at h
  split_ifs at h
  simp_all

/-- A decision other than `drop` is for a listener. -/
theorem specAct_listening {s : DnsEngine.State} {r : DnsEngine.Route} {dm : Dns.Message}
    {size : Nat} {full : Bool} (ha : specAct cfg s r dm size full ≠ .drop) :
    DnsEngine.listening cfg s r = true := by
  by_contra hl
  apply ha
  simp [specAct, hl]

/-- A query kept has no immediate error. -/
theorem specAct_keep_none {s : DnsEngine.State} {r : DnsEngine.Route} {dm : Dns.Message}
    {size : Nat} {full : Bool} (ha : specAct cfg s r dm size full = .keep) :
    DnsEngine.immediateError dm = none := by
  cases he : DnsEngine.immediateError dm with
  | none => rfl
  | some c =>
    unfold specAct at ha
    rw [he] at ha
    split_ifs at ha

/-- `server::Dns::keep_question`: the spec's `keepQuestion`. The new row is
the query under handle `nextHandle`, with the (empty) zone snapshot and
the deadline `now + serverHold`. -/
theorem keep_question_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (reply : Route) (b : B) (dm : Dns.Message) (hdm : msgOf b = dm)
    (hone : dm.question.length = 1) (room : s.asked.length < Q.val)
    (hhandle : st.next_handle.val + 1 < 2^64) :
    ∃ st', server.Dns.keep_question st reply b = ok st' ∧
      Rel cfg st' (DnsEngine.keepQuestion cfg s (routeView reply) dm) := by
  obtain ⟨ys, hy, hask⟩ := h.asked
  have hys := h.asked_length ys hy
  have hne : ¬ st.next_handle = core.num.U64.MAX := by
    intro e
    have := congrArg UScalar.val e
    have hmax : core.num.U64.MAX.val = 2^64 - 1 := by unfold core.num.U64.MAX; rfl
    rw [hmax] at this
    omega
  have hc := h.clock
  have hh := h.hold
  obtain ⟨dl, hdl, hdlv⟩ := u64_add st.now st.config.server_hold_ms (by
    unfold clockLimit at hc hh; scalar_tac)
  obtain ⟨r, q', hpush, hres⟩ := QueueProofs.push_spec st.asked ys hy
    ({ handle := st.next_handle, route := reply, query := b, deadline := dl } : Asked B)
  rcases hres with ⟨_, _, hq⟩ | ⟨full, _, _⟩
  swap
  · omega
  obtain ⟨nh, hnh, hnhv⟩ := u64_add st.next_handle 1#u64 (by simp only [U64.max]; scalar_tac)
  have hrow : askedView ({ handle := st.next_handle, route := reply, query := b, deadline := dl } :
      Asked B) = ⟨s.nextHandle, routeView reply, dm, s.zones, s.now + cfg.serverHold⟩ := by
    simp only [askedView, hdm, h.zones, h.nextHandle, h.now, hdlv, h.agrees.serverHold]
  refine ⟨{ st with asked := q', next_handle := nh }, ?_, ?_⟩
  · simp [server.Dns.keep_question, hne, hdl, hpush, hnh]
  · refine { h with
      asked := ⟨_, hq, ?_⟩
      askedOne := ?_
      askedHandles := ?_
      askedBelow := ?_
      nextHandle := ?_ }
    · show s.asked ++ [_] = _
      rw [hask, List.map_append, List.map_singleton, hrow]
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact h.askedOne a ha
      · rw [List.mem_singleton.mp ha]; exact hone
    · show ((s.asked ++ [(⟨s.nextHandle, routeView reply, dm, s.zones, s.now + cfg.serverHold⟩ :
        DnsEngine.Asked)]).map (fun a : DnsEngine.Asked => a.handle)).Nodup
      rw [List.map_append, List.nodup_append]
      refine ⟨h.askedHandles, by simp, ?_⟩
      intro x hx y hy
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      have := h.askedBelow a ha
      rw [hy]; omega
    · intro a ha
      show a.handle < s.nextHandle + 1
      rcases List.mem_append.mp ha with ha | ha
      · have := h.askedBelow a ha; omega
      · rw [List.mem_singleton.mp ha]; simp
    · show s.nextHandle + 1 = nh.val
      rw [hnhv, h.nextHandle]
      rfl

/-- Past the handle counter's machine limit the engine keeps nothing and
changes nothing (the fail-closed side of owner decision 1;
`keep_question_spec` needs `next_handle + 1 < 2^64`). -/
theorem keep_question_refused (st : Dns B L S A C Q P X) (reply : Route) (b : B)
    (hmax : st.next_handle = core.num.U64.MAX) :
    server.Dns.keep_question st reply b = ok st := by
  simp [server.Dns.keep_question, hmax]

/-- `server::Dns::serve_query`: the `qr = false` side of `Receive`. -/
theorem serve_query_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (route : Route) {R : Usize} {m : message.Message B R} {dm : Dns.Message} {n : Nat}
    (hm : MessageFits ob m dm n) (hqr : dm.header.qr = false) (size : Usize)
    (room : DnsEngine.ServerRoom cfg s)
    (hhandle : specAct cfg s (routeView route) dm size.val
      (decide (cfg.maxPending ≤ s.asked.length)) = .keep → st.next_handle.val + 1 < 2^64) :
    ∃ st' s', server.Dns.serve_query ob st route m size = ok st' ∧
      DnsEngine.Receive cfg (routeView route) dm size.val s s' ∧ Rel cfg st' s' := by
  obtain ⟨ys, hy, hask⟩ := h.asked
  have hys := h.asked_length ys hy
  obtain ⟨k, hlen, hk⟩ := QueueProofs.len_spec st.asked ys hy
  have hcast := cast_u64 k
  have hheld := cast_u64_u32 st.config.held_max
  let full : Bool := decide (UScalar.cast .U64 k >= UScalar.cast .U64 st.config.held_max)
  have hfull : full = true ↔ cfg.maxPending ≤ s.asked.length := by
    simp only [full, decide_eq_true_eq, ge_iff_le]
    rw [UScalar.le_equiv, hcast, hheld, h.agrees.maxPending, hk, hys]
  have hfull' : full = decide (cfg.maxPending ≤ s.asked.length) := by
    cases hf : full <;> simp_all
  obtain ⟨a, ha, hav⟩ := server_action_spec h route hm size full
  have hdm := msgOf_of_fits hm
  have hret := room.2
  have hQ := h.capQ
  have hrun : server.Dns.serve_query ob st route m size =
      server.Dns.write_action st route a m.octets := by
    simp only [server.Dns.serve_query]
    rw [show fictionet_core.queue.Queue.impl.len st.asked = ok k from hlen]
    simp [lift, full] at ha ⊢
    simp [ha]
  rw [hrun]
  cases a with
  | Drop =>
    refine ⟨st, s, by simp [server.Dns.write_action], ?_, h⟩
    exact specAct_drop hqr (fun hf => hfull.mp hf) (by rw [← hav]; rfl)
  | Respond c =>
    have hact : specAct cfg s (routeView route) dm size.val full = .respond c.val := by
      rw [← hav]; rfl
    have hl := specAct_listening (s := s) (by rw [hact]; simp)
    obtain ⟨reply, hrr, hroute⟩ := reply_route_spec h route hl
    have roomQ : ∀ xs, QueueProofs.Holds st.output xs → xs.length < Q.val := by
      intro xs hx
      have := retained_eq h xs hx
      unfold DnsEngine.CreditRoom at hret
      omega
    obtain ⟨q', henq, hrel⟩ := enqueue_spec h (.Respond reply (.Query m.octets c)) trivial roomQ
    have hout : outView cfg st.lookups.rows (.Respond reply (.Query m.octets c)) =
        DnsEngine.serverOutput cfg (routeView reply) dm ⟨false, c.val, [], []⟩ [] := by
      simp [outView, respondView, hdm]
    rw [hout] at hrel
    exact ⟨_, _, by simp [server.Dns.write_action, hrr, henq], specAct_respond hqr hfull hroute hact,
      hrel⟩
  | Keep =>
    have hact : specAct cfg s (routeView route) dm size.val full = .keep := by
      rw [← hav]; rfl
    have hl := specAct_listening (s := s) (by rw [hact]; simp)
    obtain ⟨reply, hrr, hroute⟩ := reply_route_spec h route hl
    have roomA : s.asked.length < Q.val := by
      have := retained_eq h
      obtain ⟨xs, hx, -⟩ := h.output
      have := retained_eq h xs hx
      unfold DnsEngine.CreditRoom at hret
      omega
    obtain ⟨st', hkeep, hrel⟩ := keep_question_spec h reply m.octets dm hdm
      (immediateError_none_one (specAct_keep_none hact)) roomA (hhandle (by rw [← hfull']; exact hact))
    exact ⟨st', _, by simp [server.Dns.write_action, hrr, hkeep], specAct_keep hqr hfull hroute hact,
      hrel⟩

/-- The other side of `serve_query_spec`'s handle premise: at the handle
counter's machine limit (owner decision 1), a query the spec holds
(`specAct` is `keep`, so `Receive.question` applies on the reply route)
is dropped by the engine with no reply and no change. Stated through
`serve_query` itself, its decision and its reply route, at the level the
query step uses; `message_refused` lifts it to `Dns.step` once
`Input::Message` lands. Its `InputFits` clause takes the same conditional
form, for `qr = false` only: a query the spec would hold needs
`nextHandle + 1 < 2^64`; replies never take a handle. `refused_witness`
(`HeldRun.lean`) shows the three premises hold together. -/
theorem serve_query_refused {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (route : Route) {R : Usize} {m : message.Message B R} {dm : Dns.Message} {n : Nat}
    (hm : MessageFits ob m dm n) (hqr : dm.header.qr = false) (size : Usize)
    (hmax : st.next_handle = core.num.U64.MAX)
    (hkeep : specAct cfg s (routeView route) dm size.val
      (decide (cfg.maxPending ≤ s.asked.length)) = .keep) :
    server.Dns.serve_query ob st route m size = ok st ∧
      ∃ reply, DnsEngine.ServerRoute cfg (routeView route) (routeView reply) ∧
        DnsEngine.Receive cfg (routeView route) dm size.val s
          (DnsEngine.keepQuestion cfg s (routeView reply) dm) := by
  obtain ⟨ys, hy, hask⟩ := h.asked
  have hys := h.asked_length ys hy
  obtain ⟨k, hlen, hk⟩ := QueueProofs.len_spec st.asked ys hy
  have hcast := cast_u64 k
  have hheld := cast_u64_u32 st.config.held_max
  let full : Bool := decide (UScalar.cast .U64 k >= UScalar.cast .U64 st.config.held_max)
  have hfull : full = true ↔ cfg.maxPending ≤ s.asked.length := by
    simp only [full, decide_eq_true_eq, ge_iff_le]
    rw [UScalar.le_equiv, hcast, hheld, h.agrees.maxPending, hk, hys]
  have hfull' : full = decide (cfg.maxPending ≤ s.asked.length) := by
    cases hf : full <;> simp_all
  obtain ⟨a, ha, hav⟩ := server_action_spec h route hm size full
  have hact : specAct cfg s (routeView route) dm size.val full = .keep := by
    rw [hfull']; exact hkeep
  have hrun : server.Dns.serve_query ob st route m size =
      server.Dns.write_action st route a m.octets := by
    simp only [server.Dns.serve_query]
    rw [show fictionet_core.queue.Queue.impl.len st.asked = ok k from hlen]
    simp [lift, full] at ha ⊢
    simp [ha]
  have hak : a = .Keep := by
    cases a <;> simp_all [actView]
  have hl := specAct_listening (s := s) (by rw [hact]; simp)
  obtain ⟨reply, hrr, hroute⟩ := reply_route_spec h route hl
  refine ⟨?_, reply, hroute, specAct_keep hqr hfull hroute hact⟩
  rw [hrun, hak]
  simp [server.Dns.write_action, hrr, keep_question_refused st reply m.octets hmax]

/-- The two theorems partition every query that fits: on any related state
with room, `serve_query` is a `Receive` step of the spec, or the handle
counter is at its machine limit, the spec would hold the query, and the
engine changes nothing (`serve_query_refused`). -/
theorem serve_query_cases {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (route : Route) {R : Usize} {m : message.Message B R} {dm : Dns.Message} {n : Nat}
    (hm : MessageFits ob m dm n) (hqr : dm.header.qr = false) (size : Usize)
    (room : DnsEngine.ServerRoom cfg s) :
    (∃ st' s', server.Dns.serve_query ob st route m size = ok st' ∧
      DnsEngine.Receive cfg (routeView route) dm size.val s s' ∧ Rel cfg st' s') ∨
    (st.next_handle = core.num.U64.MAX ∧
      specAct cfg s (routeView route) dm size.val
        (decide (cfg.maxPending ≤ s.asked.length)) = .keep ∧
      server.Dns.serve_query ob st route m size = ok st) := by
  by_cases hmax : st.next_handle = core.num.U64.MAX
  · by_cases hk : specAct cfg s (routeView route) dm size.val
        (decide (cfg.maxPending ≤ s.asked.length)) = .keep
    · exact Or.inr ⟨hmax, hk, (serve_query_refused h route hm hqr size hmax hk).1⟩
    · exact Or.inl (serve_query_spec h route hm hqr size room (fun hk' => absurd hk' hk))
  · refine Or.inl (serve_query_spec h route hm hqr size room (fun _ => ?_))
    have hne : st.next_handle.val ≠ 2^64 - 1 := by
      intro e
      apply hmax
      have hmv : core.num.U64.MAX.val = 2^64 - 1 := by unfold core.num.U64.MAX; rfl
      exact UScalar.eq_of_val_eq (by rw [e, hmv])
    have hb := st.next_handle.hBounds
    simp only [UScalarTy.numBits] at hb
    omega

/-- Changing the handle counter while nothing is held keeps `Rel`. -/
theorem rel_next_handle {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (hnone : s.asked = []) (k : U64) :
    Rel cfg { st with next_handle := k } { s with nextHandle := k.val } :=
  { h with
    askedBelow := by intro a ha; simp [hnone] at ha
    nextHandle := rfl }

end DnsEngineRust

#print axioms DnsEngineRust.msgOf_of_fits
#print axioms DnsEngineRust.immediateError_none_one
#print axioms DnsEngineRust.keep_question_spec
#print axioms DnsEngineRust.serve_query_spec
#print axioms DnsEngineRust.keep_question_refused
#print axioms DnsEngineRust.serve_query_refused
#print axioms DnsEngineRust.serve_query_cases
#print axioms DnsEngineRust.rel_next_handle
