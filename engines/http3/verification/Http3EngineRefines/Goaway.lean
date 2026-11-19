import Http3EngineRefines.CancelRequest

/-! # GOAWAY sent, peer streams after it, and graceful closure

Both sides of `prepare_live` for `sendGoaway` (`CoreStep.goaway`,
`CanGoaway`, `sendGoaway`; RFC 9114 sections 5.2 and 7.2.6), `peerOpen`
(RFC 9114 sections 5.2, 6.1 and 6.2; RFC 9000 sections 2.1 and 4.6) and
`gracefulClose` (RFC 9114 sections 5.2 and 8).

A server's GOAWAY rejects every request row at or above its bound, in the
spec's order (`goawayStep`, the step of `sendGoaway`'s fold over
`streamIds`), as `cancelRequest` rejects one (`rejected`). The Rust engine
sums the charge of those rejections in `prepare` (`rejection_cost`) and
makes them in `commit` (`reject_from`); both loops are proved against the
fold over the rows in order, `fold_charges` giving the charge of any
suffix. A request stream the peer opens at or above a GOAWAY already sent
is added and rejected at once. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-! ## The spec's fold -/

/-- One step of a server's `sendGoaway` fold over `streamIds`. -/
noncomputable def goawayStep (c : Http3Engine.Config) (bound : Nat) (next : Http3Engine.Connection) (id : Nat) :
    Http3Engine.Connection :=
  match next.streams id with
  | some r => if r.kind = .request ∧ bound ≤ id ∧ r.processed = false then
      Http3Engine.cancelStream c next id .requestRejected true else next
  | none => next

theorem sendGoaway_server (server : c.role = .server) (a : Http3Engine.Connection) (bound : Nat) :
    Http3Engine.sendGoaway c a bound = a.streamIds.foldl (goawayStep c bound)
      (Http3Engine.emitControl { a with sentGoaway := some bound } (.goaway bound)) := by
  unfold Http3Engine.sendGoaway
  simp only [server, reduceCtorEq, ↓reduceIte]
  rfl

/-- A client's GOAWAY cancels no push: every push it remembers is
cancelled already (`rejectPush`). -/
theorem sendGoaway_client (client : c.role = .client) (a : Http3Engine.Connection) (bound : Nat)
    (q : ∀ id p, a.pushes id = some p → p.cancelled = true) :
    Http3Engine.sendGoaway c a bound =
      Http3Engine.emitControl { a with sentGoaway := some bound } (.goaway bound) := by
  unfold Http3Engine.sendGoaway
  simp only [client, ↓reduceIte]
  have keep : ∀ x f, (Http3Engine.emitControl x f).pushes = x.pushes := by
    intro x f; unfold Http3Engine.emitControl; split <;> rfl
  exact fold_rejectPush_from (c := c)
    (Http3Engine.emitControl { a with sentGoaway := some bound } (.goaway bound))
    (fun id p hp => q id p (by rw [keep] at hp; exact hp)) bound a.pushIds

/-- What a server's rejection of an entry adds: to the mandatory charge its
RESET_STREAM, STOP_SENDING and owed Stream Cancellation, to the
notifications its notice; nothing for a row the GOAWAY leaves. -/
def rowCost (dr : Bool) (bound : Nat) (p : U64 × fictionet_engine_http3.Row) : Nat × Nat :=
  if kind p.2.kind = .request ∧ bound ≤ p.1.val then
    ((if p.2.sending_open then 1 else 0) + (if p.2.receiving_open then 1 else 0) +
      (if dr && !p.2.decoding_abandoned then 1 else 0), if p.2.cancellation_notified then 0 else 1)
  else (0, 0)

theorem goawayStep_row (server : c.role = .server) {w : Nat} {v : fictionet_engine_http3.Row}
    (hs : a.streams w = some (row v)) (bound : Nat) :
    goawayStep c bound a w = if kind v.kind = .request ∧ bound ≤ w then
      rejected a w v (decide (Http3Engine.DecoderRequired c) && !v.decoding_abandoned) else a := by
  unfold goawayStep
  rw [hs]
  by_cases hk : kind v.kind = .request
  · have hkr : (row v).kind = .request := by simpa [row] using hk
    by_cases hb : bound ≤ w
    · have hp : (row v).processed = false := rfl
      simp only [hkr, hb, hp, and_self, ↓reduceIte, hk]
      exact cancel_request_eq server hs hk
    · simp [hb]
  · have hkr : (row v).kind ≠ .request := by simpa [row] using hk
    simp [hkr, hk]

theorem rejected_streams_other (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (ab : Bool) {q : Nat} (hq : q ≠ w) : (rejected a w v ab).streams q = a.streams q := by
  unfold rejected rejected4 rejected3 rejected2
  split_ifs <;> simp [Http3Engine.emit, Http3Engine.putStream, oweFeedback, hq]

theorem rejected_streamIds (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (ab : Bool) (hw : w ∈ a.streamIds) : (rejected a w v ab).streamIds = a.streamIds := by
  unfold rejected rejected4 rejected3 rejected2
  split_ifs <;> simp [Http3Engine.emit, Http3Engine.putStream, oweFeedback, hw]

/-- The charges of a rejection. -/
theorem rejected_charges (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (ab : Bool) :
    Output.applicationCharge (rejected a w v ab).lower = Output.applicationCharge a.lower ∧
    Output.mandatoryCharge (rejected a w v ab).lower + Output.deferred (rejected a w v ab) =
      Output.mandatoryCharge a.lower + Output.deferred a +
        ((if v.sending_open then 1 else 0) + (if v.receiving_open then 1 else 0) + (if ab then 1 else 0)) ∧
    ((rejected a w v ab).upper.map Output.upper).sum =
      (a.upper.map Output.upper).sum + (if v.cancellation_notified then 0 else 1) ∧
    (rejected a w v ab).qpack.outstanding = a.qpack.outstanding ∧
    (rejected a w v ab).closed = a.closed := by
  obtain ⟨hl, hu, hd, ho, hc⟩ := rejected_parts a w v ab
  obtain ⟨cA, cM⟩ := reject_charges a.lower w v
  refine ⟨by rw [hl, cA], by rw [hl, hd, cM]; omega, ?_, ho, hc⟩
  rw [hu]
  cases v.cancellation_notified <;> simp [Output.upper]

/-- The charge of the fold over the entries `ps`, each the row of its
identity in `a`, in the order given. -/
theorem fold_charges (server : c.role = .server) (bound : Nat) :
    ∀ (ps : Entries) (a : Http3Engine.Connection), (ps.map (·.1.val)).Nodup →
      (∀ p ∈ ps, a.streams p.1.val = some (row p.2)) →
      Output.applicationCharge ((ps.map (·.1.val)).foldl (goawayStep c bound) a).lower =
        Output.applicationCharge a.lower ∧
      Output.mandatoryCharge ((ps.map (·.1.val)).foldl (goawayStep c bound) a).lower +
          Output.deferred ((ps.map (·.1.val)).foldl (goawayStep c bound) a) =
        Output.mandatoryCharge a.lower + Output.deferred a +
          (ps.map fun p => (rowCost (decide (Http3Engine.DecoderRequired c)) bound p).1).sum ∧
      (((ps.map (·.1.val)).foldl (goawayStep c bound) a).upper.map Output.upper).sum =
        (a.upper.map Output.upper).sum +
          (ps.map fun p => (rowCost (decide (Http3Engine.DecoderRequired c)) bound p).2).sum ∧
      ((ps.map (·.1.val)).foldl (goawayStep c bound) a).qpack.outstanding = a.qpack.outstanding ∧
      ((ps.map (·.1.val)).foldl (goawayStep c bound) a).closed = a.closed := by
  intro ps
  induction ps with
  | nil => intro a _ _; simp
  | cons p rest ih =>
    intro a hnd hrows
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hp, hnd⟩ := hnd
    have hs := hrows p List.mem_cons_self
    simp only [List.map_cons, List.foldl_cons, List.sum_cons]
    rw [goawayStep_row server hs bound]
    unfold rowCost
    by_cases hc : kind p.2.kind = .request ∧ bound ≤ p.1.val
    · simp only [hc, and_self, ↓reduceIte]
      set ab := decide (Http3Engine.DecoderRequired c) && !p.2.decoding_abandoned
      have rows' : ∀ q ∈ rest, (rejected a p.1.val p.2 ab).streams q.1.val = some (row q.2) := by
        intro q hq
        have hne : q.1.val ≠ p.1.val := fun e => hp (by rw [← e]; exact List.mem_map_of_mem hq)
        rw [rejected_streams_other a p.1.val p.2 ab hne]
        exact hrows q (List.mem_cons_of_mem _ hq)
      obtain ⟨i1, i2, i3, i4, i5⟩ := ih (rejected a p.1.val p.2 ab) hnd rows'
      obtain ⟨j1, j2, j3, j4, j5⟩ := rejected_charges a p.1.val p.2 ab
      unfold rowCost at i2 i3
      refine ⟨by rw [i1, j1], by rw [i2, j2]; omega, by rw [i3, j3]; omega, by rw [i4, j4],
        by rw [i5, j5]⟩
    · simp only [hc, ↓reduceIte, Nat.zero_add]
      have := ih a hnd fun q hq => hrows q (List.mem_cons_of_mem _ hq)
      unfold rowCost at this
      exact this

/-- The items of a rejection: no application command, one notification
unless one was sent. -/
theorem rejected_items (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row) (ab : Bool) :
    Output.applicationItems (rejected a w v ab).lower = Output.applicationItems a.lower ∧
    (rejected a w v ab).upper.length = a.upper.length + (if v.cancellation_notified then 0 else 1) := by
  obtain ⟨hl, hu, _, _, _⟩ := rejected_parts a w v ab
  refine ⟨by rw [hl, reject_items], ?_⟩
  rw [hu]
  cases v.cancellation_notified <;> simp

/-- The items of the fold: no application command, and as many
notifications as the rows' notice counts. -/
theorem fold_items (server : c.role = .server) (bound : Nat) :
    ∀ (ps : Entries) (a : Http3Engine.Connection), (ps.map (·.1.val)).Nodup →
      (∀ p ∈ ps, a.streams p.1.val = some (row p.2)) →
      Output.applicationItems ((ps.map (·.1.val)).foldl (goawayStep c bound) a).lower =
        Output.applicationItems a.lower ∧
      ((ps.map (·.1.val)).foldl (goawayStep c bound) a).upper.length =
        a.upper.length + (ps.map fun p => (rowCost (decide (Http3Engine.DecoderRequired c)) bound p).2).sum := by
  intro ps
  induction ps with
  | nil => intro a _ _; simp
  | cons p rest ih =>
    intro a hnd hrows
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hp, hnd⟩ := hnd
    have hs := hrows p List.mem_cons_self
    simp only [List.map_cons, List.foldl_cons, List.sum_cons]
    rw [goawayStep_row server hs bound]
    unfold rowCost
    by_cases hc : kind p.2.kind = .request ∧ bound ≤ p.1.val
    · simp only [hc, and_self, ↓reduceIte]
      set ab := decide (Http3Engine.DecoderRequired c) && !p.2.decoding_abandoned
      have rows' : ∀ q ∈ rest, (rejected a p.1.val p.2 ab).streams q.1.val = some (row q.2) := by
        intro q hq
        have hne : q.1.val ≠ p.1.val := fun e => hp (by rw [← e]; exact List.mem_map_of_mem hq)
        rw [rejected_streams_other a p.1.val p.2 ab hne]
        exact hrows q (List.mem_cons_of_mem _ hq)
      obtain ⟨i1, i2⟩ := ih (rejected a p.1.val p.2 ab) hnd rows'
      obtain ⟨j1, j2⟩ := rejected_items a p.1.val p.2 ab
      unfold rowCost at i2
      exact ⟨by rw [i1, j1], by rw [i2, j2]; omega⟩
    · simp only [hc, ↓reduceIte, Nat.zero_add]
      have := ih a hnd fun q hq => hrows q (List.mem_cons_of_mem _ hq)
      unfold rowCost at this
      exact this

/-! ## The Rust helpers -/

theorem rejection_plan_spec (v : fictionet_engine_http3.Row) (dr : Bool) :
    fictionet_engine_http3.rejection_plan v dr =
      ok ⟨v.sending_open, v.receiving_open, dr && !v.decoding_abandoned, !v.cancellation_notified⟩ := by
  obtain ⟨k, l, ro, so, ss, par, ra, cn, da⟩ := v
  unfold fictionet_engine_http3.rejection_plan
  cases da <;> cases cn <;> cases dr <;> rfl

theorem rejection_spec (v : fictionet_engine_http3.Row) (dr : Bool) :
    fictionet_engine_http3.rejection v dr = ok (rejectRow v (dr && !v.decoding_abandoned),
      ⟨v.sending_open, v.receiving_open, dr && !v.decoding_abandoned, !v.cancellation_notified⟩) := by
  unfold fictionet_engine_http3.rejection
  rw [rejection_plan_spec, bind_ok]
  rfl

/-- The mandatory charge of a rejection plan. -/
theorem plan_mandatory_spec (p : fictionet_engine_http3.Rejection) :
    ∃ z : U64, fictionet_engine_http3.plan_mandatory p = ok z ∧
      z.val = (if p.reset then 1 else 0) + (if p.stop then 1 else 0) + (if p.abandon then 1 else 0) := by
  have b1 : ∀ x : Bool, (if x then (1#u64 : U64) else 0#u64).val = if x then 1 else 0 := by
    intro x; cases x <;> rfl
  have le1 : ∀ x : Bool, (if x then 1 else 0 : Nat) ≤ 1 := by intro x; cases x <;> simp
  have l1 := le1 p.reset
  have l2 := le1 p.stop
  have l3 := le1 p.abandon
  obtain ⟨i3, hi3, hi3v⟩ := u64_add (if p.reset then 1#u64 else 0#u64) (if p.stop then 1#u64 else 0#u64)
    (by simp only [b1]; omega)
  simp only [b1] at hi3v
  obtain ⟨i5, hi5, hi5v⟩ := u64_add i3 (if p.abandon then 1#u64 else 0#u64) (by simp only [b1]; omega)
  simp only [b1] at hi5v
  refine ⟨i5, ?_, by rw [hi5v, hi3v]⟩
  unfold fictionet_engine_http3.plan_mandatory
  simp only [one_if_spec, bind_ok, hi3, hi5]

theorem goaway_excludes_spec (h : Core c s a) (w : U64) :
    Http3.goaway_excludes s w = ok (decide (∃ n, a.sentGoaway = some n ∧ n ≤ w.val)) := by
  unfold Http3.goaway_excludes
  rw [h.sentGoaway]
  cases s.sent_goaway <;> simp [u64_le]

/-- Whether an entry is a request row. -/
def isReq (p : U64 × fictionet_engine_http3.Row) : Bool := decide (kind p.2.kind = .request)

theorem rowCost_le (dr : Bool) (bound : Nat) (p : U64 × fictionet_engine_http3.Row) :
    (rowCost dr bound p).1 ≤ 3 * (if isReq p then 1 else 0) ∧
      (rowCost dr bound p).2 ≤ (if isReq p then 1 else 0) := by
  unfold rowCost isReq
  by_cases hk : kind p.2.kind = .request
  · by_cases hb : bound ≤ p.1.val
    · simp only [hk, hb, and_self, ↓reduceIte, decide_true]
      cases p.2.sending_open <;> cases p.2.receiving_open <;> cases dr && !p.2.decoding_abandoned <;>
        cases p.2.cancellation_notified <;> simp
    · have : ¬ (kind p.2.kind = .request ∧ bound ≤ p.1.val) := fun e => hb e.2
      simp only [this, ↓reduceIte]
      simp
  · have : ¬ (kind p.2.kind = .request ∧ bound ≤ p.1.val) := fun e => hk e.1
    simp only [this, ↓reduceIte]
    simp

theorem countP_drop_succ (rs : Entries) (k : Nat) (hk : k < rs.length) :
    (rs.drop k).countP isReq = (if isReq rs[k] then 1 else 0) + (rs.drop (k + 1)).countP isReq := by
  rw [List.drop_eq_getElem_cons hk, List.countP_cons, Nat.add_comm]

/-- `rejection_cost`'s loop: the sums of `rowCost` over the entries from
`k` on. -/
theorem rejection_cost_loop_spec (table : fictionet_engine_http3.rows.Rows fictionet_engine_http3.Row ROWS)
    (rs : Entries) (hr : Http3Rows.Holds table rs) (bound : U64) (dr : Bool) (count : Usize)
    (hcount : count.val = rs.length) :
    ∀ (n : Nat) (m u : U64) (k : Usize), rs.length - k.val = n → k.val ≤ rs.length →
      m.val + 3 * (rs.drop k.val).countP isReq < 2 ^ 64 → u.val + (rs.drop k.val).countP isReq < 2 ^ 64 →
      ∃ m' u' : U64, fictionet_engine_http3.rejection_cost_loop table bound dr m u k count = ok (m', u') ∧
        m'.val = m.val + ((rs.drop k.val).map fun p => (rowCost dr bound.val p).1).sum ∧
        u'.val = u.val + ((rs.drop k.val).map fun p => (rowCost dr bound.val p).2).sum := by
  intro n
  induction n with
  | zero =>
    intro m u k hn hk _ _
    unfold fictionet_engine_http3.rejection_cost_loop
    have : ¬ k < count := fun e => by have := (UScalar.lt_equiv _ _).mp e; omega
    simp only [this, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨m, u, rfl, by simp, by simp⟩
  | succ n ih =>
    intro m u k hn hk hm hu
    unfold fictionet_engine_http3.rejection_cost_loop
    have hlt : k < count := (UScalar.lt_equiv _ _).mpr (by omega)
    have hkl : k.val < rs.length := by omega
    have hcnt := countP_drop_succ rs k.val hkl
    obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have hk1v' : k1.val = k.val + 1 := by rw [hk1v]; rfl
    simp only [hlt, ↓reduceIte, Http3Rows.get_spec _ table rs hr k hkl, Http3Rows.id_spec _ table rs hr k hkl,
      bind_ok, is_request_spec]
    rw [List.drop_eq_getElem_cons hkl]
    simp only [List.map_cons, List.sum_cons]
    set p := rs[k.val]
    have hdrop : rs.drop (k.val + 1) = rs.drop k1.val := by rw [hk1v']
    by_cases hc : kind p.2.kind = .request ∧ bound.val ≤ p.1.val
    · have hb : (decide (kind p.2.kind = .request) && decide (bound ≤ p.1)) = true := by
        simp [hc.1, u64_le, hc.2]
      have hreq : isReq p = true := by simp [isReq, hc.1]
      rw [hreq] at hcnt
      have b1 : ∀ x : Bool, (if x then (1#u64 : U64) else 0#u64).val = if x then 1 else 0 := by
        intro x; cases x <;> rfl
      have le1 : ∀ x : Bool, (if x then 1 else 0 : Nat) ≤ 1 := by intro x; cases x <;> simp
      have l1 := le1 p.2.sending_open
      have l2 := le1 p.2.receiving_open
      have l3 := le1 (dr && !p.2.decoding_abandoned)
      have l4 := le1 (!p.2.cancellation_notified)
      obtain ⟨i5, hi5, hi5v⟩ := plan_mandatory_spec
        ⟨p.2.sending_open, p.2.receiving_open, dr && !p.2.decoding_abandoned, !p.2.cancellation_notified⟩
      simp only at hi5v
      simp only [hb, ↓reduceIte, rejection_plan_spec, bind_ok, hi5, one_if_spec]
      rw [hcnt] at hm hu
      simp only [↓reduceIte] at hm hu
      obtain ⟨m3, hm3, hm3v⟩ := u64_add m i5 (by omega)
      obtain ⟨u2, hu2, hu2v⟩ := u64_add u (if !p.2.cancellation_notified then 1#u64 else 0#u64) (by
        simp only [b1]; omega)
      simp only [b1] at hu2v
      rw [hm3, bind_ok, hu2, bind_ok]
      simp only [bind_ok, hk1, hdrop]
      have hm3' : m3.val = m.val + (rowCost dr bound.val p).1 := by
        rw [hm3v, hi5v]; unfold rowCost; simp only [hc, and_self, ↓reduceIte]
      have hu2' : u2.val = u.val + (rowCost dr bound.val p).2 := by
        rw [hu2v]; unfold rowCost; simp only [hc, and_self, ↓reduceIte]
        cases p.2.cancellation_notified <;> simp
      have hle := rowCost_le dr bound.val p
      rw [hreq] at hle
      simp only [↓reduceIte] at hle
      obtain ⟨m', u', hl, hm', hu'⟩ := ih m3 u2 k1 (by omega) (by omega)
        (by rw [hm3', ← hdrop]; omega)
        (by rw [hu2', ← hdrop]; omega)
      refine ⟨m', u', hl, ?_, ?_⟩
      · rw [hm', hm3']; omega
      · rw [hu', hu2']; omega
    · have hb : (decide (kind p.2.kind = .request) && decide (bound ≤ p.1)) = false := by
        rw [Bool.eq_false_iff]; intro e
        simp only [Bool.and_eq_true, decide_eq_true_eq, u64_le] at e
        exact hc e
      have h0 : rowCost dr bound.val p = (0, 0) := by unfold rowCost; simp only [hc, ↓reduceIte]
      simp only [hb, Bool.false_eq_true, ↓reduceIte, bind_ok, hk1, hdrop, h0, Nat.zero_add]
      have hle : 0 ≤ (if isReq p then 1 else 0) := Nat.zero_le _
      exact ih m u k1 (by omega) (by omega) (by rw [← hdrop]; omega) (by rw [← hdrop]; omega)

theorem sum_rowCost_le (dr : Bool) (bound : Nat) (ps : Entries) :
    (ps.map fun p => (rowCost dr bound p).1).sum ≤ 3 * ps.countP isReq ∧
      (ps.map fun p => (rowCost dr bound p).2).sum ≤ ps.countP isReq := by
  induction ps with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨l1, l2⟩ := rowCost_le dr bound p
    obtain ⟨i1, i2⟩ := ih
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    by_cases hq : isReq p = true
    · simp only [hq, ↓reduceIte] at l1 l2 ⊢; omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte] at l1 l2 ⊢; omega

/-! ## Facts of related states -/

/-- Every entry is the row of its identity. -/
theorem rows_of {rs : Entries} (hnd : (rs.map (·.1.val)).Nodup) (hst : ∀ id, a.streams id = lookup rs id) :
    ∀ p ∈ rs, a.streams p.1.val = some (row p.2) := by
  intro p hp
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
  rw [hst]; exact lookup_at rs hnd k hk

/-- No row of a related state is processed. -/
theorem processed_false (h : Core c s a) : ∀ id r, a.streams id = some r → r.processed = false := by
  intro id r hs
  obtain ⟨rs, _, _, _, hst⟩ := h.rowsHeld
  rw [hst] at hs
  obtain ⟨v, rfl, _⟩ := lookup_some hs
  rfl

/-- The request rows are within the peer's bidirectional stream credit. -/
theorem req_count_le (h : Core c s a) {rs : Entries} (hnd : (rs.map (·.1.val)).Nodup)
    (hids : a.streamIds = rs.map (·.1.val)) (hst : ∀ id, a.streams id = lookup rs id) :
    rs.countP isReq ≤ c.maxBidirectional := by
  have hb := h.peerBound.1
  unfold Http3Engine.peerRowCount at hb
  rw [hids, List.countP_map] at hb
  refine le_trans (List.countP_mono_left fun p hp hq => ?_) hb
  have hs := rows_of hnd hst p hp
  have hk : (row p.2).kind = .request := by simpa [isReq, row] using hq
  obtain ⟨hm, hloc, _⟩ := h.requestsOpen _ _ hs hk
  simp [hloc]
  omega

/-- A state the fold's result bounds is bounded: the fold only adds. -/
theorem bounded_of_fold (server : c.role = .server) (bound : Nat) (cap : Output.Capacity)
    (ps : Entries) (a' : Http3Engine.Connection) (hnd : (ps.map (·.1.val)).Nodup)
    (hrows : ∀ p ∈ ps, a'.streams p.1.val = some (row p.2))
    (b : Output.Bounded cap ((ps.map (·.1.val)).foldl (goawayStep c bound) a')) : Output.Bounded cap a' := by
  obtain ⟨i1, i2, i3, i4, _⟩ := fold_charges server bound ps a' hnd hrows
  obtain ⟨k1, k2⟩ := fold_items server bound ps a' hnd hrows
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b
  refine ⟨by rw [← i1]; exact b1, by omega, by omega, by rw [← i4]; exact b4, by rw [← k1]; exact b5,
    by omega⟩

theorem drop_nodup (rs : Entries) (hnd : (rs.map (·.1.val)).Nodup) (k : Nat) (hk : k < rs.length) :
    rs[k].1.val ∉ (rs.drop (k + 1)).map (·.1.val) ∧ ((rs.drop (k + 1)).map (·.1.val)).Nodup := by
  have hs : ((rs.drop k).map (·.1.val)).Nodup :=
    List.Nodup.sublist ((List.drop_sublist k rs).map _) hnd
  rw [List.drop_eq_getElem_cons hk, List.map_cons, List.nodup_cons] at hs
  exact hs

/-! ## `commit`: the rejections -/

/-- `reject_from`'s loop against the fold over the rows from `k` on. -/
theorem reject_from_loop_spec (server : c.role = .server) (bound : U64) (ids : List Nat) (count : Usize)
    (hcount : count.val = ids.length) :
    ∀ (n : Nat) (s : Engine ROWS LOWER UPPER) (a : Http3Engine.Connection) (k : Usize),
      ids.length - k.val = n → k.val ≤ ids.length → Core c s a → a.streamIds = ids →
      Output.Bounded (capacity s.config) ((ids.drop k.val).foldl (goawayStep c bound.val) a) →
      ∃ s', Http3.reject_from_loop s bound k count = ok s' ∧ s'.config = s.config ∧
        Core c s' ((ids.drop k.val).foldl (goawayStep c bound.val) a) := by
  intro n
  induction n with
  | zero =>
    intro s a k hn hk h _ _
    unfold Http3.reject_from_loop
    have : ¬ k < count := fun e => by have := (UScalar.lt_equiv _ _).mp e; omega
    simp only [this, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨s, rfl, rfl, h⟩
  | succ n ih =>
    intro s a k hn hk h hids fit
    have hlt : k < count := (UScalar.lt_equiv _ _).mpr (by omega)
    obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize)
      (by clear * - hlt; scalar_tac))
    obtain ⟨rs, hrs, hnd, hids', hst⟩ := h.rowsHeld
    have hmap : ids = rs.map (·.1.val) := hids.symm.trans hids'
    have hlen : rs.length = ids.length := by rw [hmap, List.length_map]
    have hkl : k.val < rs.length := by omega
    unfold Http3.reject_from_loop
    have hk1v' : k1.val = k.val + 1 := by rw [hk1v]; rfl
    simp only [hlt, ↓reduceIte, Http3Rows.get_spec _ s.rows rs hrs k hkl,
      Http3Rows.id_spec _ s.rows rs hrs k hkl, bind_ok, is_request_spec]
    have hdrop : ids.drop k.val = rs[k.val].1.val :: ids.drop k1.val := by
      rw [hmap, ← List.map_drop, List.drop_eq_getElem_cons hkl, List.map_cons, List.map_drop, hk1v']
    have hdrop1 : ids.drop k1.val = (rs.drop k1.val).map (·.1.val) := by rw [hmap, List.map_drop]
    rw [hdrop, List.foldl_cons] at fit ⊢
    have hs : a.streams rs[k.val].1.val = some (row rs[k.val].2) := by
      rw [hst]; exact lookup_at rs hnd k.val hkl
    rw [goawayStep_row server hs] at fit ⊢
    obtain ⟨hnot, hnd1⟩ := drop_nodup rs hnd k.val hkl
    rw [← hk1v'] at hnot hnd1
    by_cases hc : kind rs[k.val].2.kind = .request ∧ bound.val ≤ rs[k.val].1.val
    · have hb : (decide (kind rs[k.val].2.kind = .request) && decide (bound ≤ rs[k.val].1)) = true := by
        simp [hc.1, u64_le, hc.2]
      have hab' : (s.config.decoder_required && !rs[k.val].2.decoding_abandoned) =
          (decide (Http3Engine.DecoderRequired c) && !rs[k.val].2.decoding_abandoned) := by
        rw [h.config.decoder]
      simp only [hb, ↓reduceIte, rejection_spec, bind_ok, hab']
      simp only [hc, and_self, ↓reduceIte] at fit ⊢
      set ab := decide (Http3Engine.DecoderRequired c) && !rs[k.val].2.decoding_abandoned with hab
      have rows1 : ∀ p ∈ rs.drop k1.val,
          (rejected a rs[k.val].1.val rs[k.val].2 ab).streams p.1.val = some (row p.2) := by
        intro p hp
        have hne : p.1.val ≠ rs[k.val].1.val := fun e => hnot (by rw [← e]; exact List.mem_map_of_mem hp)
        rw [rejected_streams_other _ _ _ _ hne]
        exact rows_of hnd hst p (List.mem_of_mem_drop hp)
      have fit1 := bounded_of_fold server bound.val _ (rs.drop k1.val) _ hnd1 rows1 (by rw [← hdrop1]; exact fit)
      obtain ⟨s1, hs1, hc1, h1⟩ := reject_commit h rs hrs hnd hids' hst k hkl hc.1 ab fit1
      have hw : rs[k.val].1.val ∈ a.streamIds := by
        rw [hids']; exact List.mem_map_of_mem (List.getElem_mem hkl)
      obtain ⟨s', hs', hc', h'⟩ := ih s1 _ k1 (by omega) (by omega) h1
        (by rw [rejected_streamIds _ _ _ _ hw, hids]) (by rw [hc1]; exact fit)
      refine ⟨s', ?_, by rw [hc', hc1], h'⟩
      show (do
        let self1 ← Http3.reject s k rs[k.val].1 (rejectRow rs[k.val].2 ab)
          ⟨rs[k.val].2.sending_open, rs[k.val].2.receiving_open, ab, !rs[k.val].2.cancellation_notified⟩
        let at1 ← k + 1#usize
        Http3.reject_from_loop self1 bound at1 count) = ok s'
      rw [hs1, bind_ok, hk1, bind_ok]; exact hs'
    · have hb : (decide (kind rs[k.val].2.kind = .request) && decide (bound ≤ rs[k.val].1)) = false := by
        rw [Bool.eq_false_iff]; intro e
        simp only [Bool.and_eq_true, decide_eq_true_eq, u64_le] at e
        exact hc e
      simp only [hb, Bool.false_eq_true, ↓reduceIte, bind_ok, hk1]
      simp only [hc, ↓reduceIte] at fit ⊢
      exact ih s a k1 (by omega) (by omega) h hids fit

/-! ## `sendGoaway` -/

/-- `CanGoaway` on a related state with the control stream open: the bound
is a variable-length integer, a server's is a client-initiated
bidirectional stream ID, and it does not exceed a GOAWAY already sent. No
row is processed and the floor is zero, so the rest holds. -/
theorem canGoaway_iff (h : Core c s a) (open_ : a.localControl ≠ none) (bound : Nat) :
    Http3Engine.CanGoaway c a bound ↔ Http3Engine.VarInt bound ∧ (c.role = .server → bound % 4 = 0) ∧
      ∀ old, a.sentGoaway = some old → bound ≤ old := by
  unfold Http3Engine.CanGoaway
  constructor
  · rintro ⟨_, hv, hm, ho, _, _⟩; exact ⟨hv, hm, ho⟩
  · rintro ⟨hv, hm, ho⟩
    refine ⟨open_, hv, hm, ho, fun _ id r hs _ hp => ?_, by rw [h.unfilled.goawayFloor]; omega⟩
    rw [processed_false h id r hs] at hp; cases hp

/-- The state after the GOAWAY frame is queued. -/
theorem goaway_command (h : Core c s a) (ctl bound : U64) (hctl : s.local_control = some ctl)
    (fit : Output.Bounded (capacity s.config)
      (Http3Engine.emitControl { a with sentGoaway := some bound.val } (.goaway bound.val))) :
    ∃ s1, Http3.command { s with sent_goaway := some bound } (.Goaway ctl bound) = ok s1 ∧
      s1.config = s.config ∧
      Core c s1 (Http3Engine.emitControl { a with sentGoaway := some bound.val } (.goaway bound.val)) := by
  have hl : a.localControl = some ctl.val := by rw [h.localControl, hctl]; rfl
  have e : Http3Engine.emitControl { a with sentGoaway := some bound.val } (.goaway bound.val) =
      Http3Engine.emit { a with sentGoaway := some bound.val } [lower c (.Goaway ctl bound)] [] := by
    simp [Http3Engine.emitControl, hl, lower]
  rw [e] at fit ⊢
  have h1 : Core c { s with sent_goaway := some bound } { a with sentGoaway := some bound.val } :=
    { h with sentGoaway := rfl, unfilled := by unfilled_of h.unfilled }
  exact command_core h1 _ ⟨fit.1, fit.2.1, fit.2.2.2.2.1⟩ (fun _ => rfl)

/-- The GOAWAY frame is mandatory and notifies nothing. -/
theorem goaway_items (a : Http3Engine.Connection) (ctl bound : Nat) (hl : a.localControl = some ctl) :
    let n := Http3Engine.emitControl { a with sentGoaway := some bound } (.goaway bound)
    Output.applicationItems n.lower = Output.applicationItems a.lower ∧ n.upper.length = a.upper.length := by
  intro n
  have e : n = Http3Engine.emit { a with sentGoaway := some bound } [.frame ctl (.goaway bound)] [] := by
    simp only [n, Http3Engine.emitControl, hl]
  rw [e]
  simp only [Http3Engine.emit, List.append_nil, items_snoc]
  simp [Output.Mandatory]

theorem goaway_charges (a : Http3Engine.Connection) (ctl bound : Nat) (hl : a.localControl = some ctl) :
    let n := Http3Engine.emitControl { a with sentGoaway := some bound } (.goaway bound)
    Output.applicationCharge n.lower = Output.applicationCharge a.lower ∧
    Output.mandatoryCharge n.lower + Output.deferred n = Output.mandatoryCharge a.lower + Output.deferred a + 2 ∧
    (n.upper.map Output.upper).sum = (a.upper.map Output.upper).sum ∧
    n.qpack = a.qpack ∧ n.deferredControl = a.deferredControl ∧ n.closed = a.closed ∧
    n.streams = a.streams ∧ n.streamIds = a.streamIds := by
  intro n
  have e : n = Http3Engine.emit { a with sentGoaway := some bound } [.frame ctl (.goaway bound)] [] := by
    simp only [n, Http3Engine.emitControl, hl]
  have hd : Output.deferred n = Output.deferred a := by rw [e, deferred_emit]; rfl
  rw [hd]
  rw [e]
  simp only [Http3Engine.emit, List.append_nil]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [app_snoc]; simp [Output.Mandatory]
  · rw [man_snoc]
    simp [Output.Mandatory, Output.lower, Output.frame]
    omega
  all_goals trivial

theorem live_send_goaway (h : Rel c s a) (closed : a.closed = false) (bound : U64)
    (ready : Http3Engine.InputReady c a (.sendGoaway bound.val)) :
    ∃ o, Http3.prepare_live s (.SendGoaway bound) = ok o ∧ Prepared c s a (.sendGoaway bound.val) o ∧
      ∀ p, o = some p → PreparedTo c s a (.sendGoaway bound.val) p (Http3Engine.sendGoaway c a bound.val) := by
  simp only [Http3.prepare_live, Http3.prepare_send_goaway]
  cases hctl : s.local_control with
  | none =>
    refine ⟨none, rfl, none_of (fun a' hc => ?_) (by simp) (by simp), fun _ e => by cases e⟩
    cases hc with
    | goaway _ valid => exact valid.1 (by rw [h.localControl, hctl]; rfl)
  | some ctl =>
  have hl : a.localControl = some ctl.val := by rw [h.localControl, hctl]; rfl
  have iff := canGoaway_iff h.toCore (by rw [hl]; simp) bound.val
  simp only [is_server_spec h.toCore, bind_ok, core.num.U64.is_multiple_of, UScalar.is_multiple_of]
  -- the decision, whichever GOAWAY was sent before
  have decide_ : ∀ grows : Bool, (grows = true ↔ ∃ old, a.sentGoaway = some old ∧ old < bound.val) →
      ∃ o, (if (decide (bound > fictionet_engine_http3.VARINT_MAX) ||
            (decide (c.role = .server) && decide ¬(bound.val % 4 == 0) = true)) || grows then ok none
          else if decide (c.role = .server) = true then do
            let (mandatory1, upper) ← fictionet_engine_http3.rejection_cost s.rows bound s.config.decoder_required
            let i ← s.charge.mandatory + 2#u64
            let i1 ← i + mandatory1
            let i2 ← s.charge.upper + upper
            let i3 ← s.charge.upper_items + upper
            ok (some (fictionet_engine_http3.Transition.Goaway ctl bound,
              { s.charge with mandatory := i1, upper := i2, upper_items := i3 }))
          else do
            let c ← Http3.plus_mandatory s 2#u64
            ok (some (fictionet_engine_http3.Transition.Goaway ctl bound, c))) = ok o ∧
        Prepared c s a (.sendGoaway bound.val) o ∧
        ∀ p, o = some p → PreparedTo c s a (.sendGoaway bound.val) p (Http3Engine.sendGoaway c a bound.val) := by
    intro grows hg
    by_cases valid : Http3Engine.CanGoaway c a bound.val
    · obtain ⟨hv, hm, ho⟩ := iff.mp valid
      have hgrow : grows = false := by
        rw [Bool.eq_false_iff]; intro e
        obtain ⟨old, hold, hlt⟩ := hg.mp e
        have := ho old hold; omega
      have hbad : ((decide (bound > fictionet_engine_http3.VARINT_MAX) ||
          (decide (c.role = .server) && decide ¬(bound.val % 4 == 0) = true)) || grows) = false := by
        rw [hgrow]
        have h1 : ¬ bound > fictionet_engine_http3.VARINT_MAX := fun e => by
          have := (varint_le bound).mpr hv
          exact absurd this (by simpa using e)
        by_cases server : c.role = .server
        · simp [h1, server, hm server]
        · simp [h1, server]
      rw [hbad]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have cstep := Http3Engine.CoreStep.goaway (c := c) a bound.val valid
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := goaway_charges a ctl.val bound.val hl
      obtain ⟨gi1, gi2⟩ := goaway_items a ctl.val bound.val hl
      by_cases server : c.role = .server
      · -- A server rejects the request rows at or above the bound.
        have hsv : decide (c.role = .server) = true := by simp [server]
        simp only [hsv, ↓reduceIte]
        obtain ⟨rs, hrs, hnd, hids, hst⟩ := h.rowsHeld
        have hcnt := req_count_le h.toCore hnd hids hst
        have hmb := h.small.maxBidirectional
        rw [← h.config.maxBidirectional] at hmb
        obtain ⟨sm, su⟩ := sum_rowCost_le s.config.decoder_required bound.val rs
        obtain ⟨m', u', hloop, hm', hu'⟩ := rejection_cost_loop_spec s.rows rs hrs bound
          s.config.decoder_required s.rows.live hrs.1.1 rs.length 0#u64 0#u64 0#usize (by simp) (by simp)
          (by simp; omega) (by simp; omega)
        simp only [List.drop_zero, Nat.zero_add, show (0#usize : Usize).val = 0 from rfl,
          show (0#u64 : U64).val = 0 from rfl] at hm' hu'
        have hcost : fictionet_engine_http3.rejection_cost s.rows bound s.config.decoder_required =
            ok (m', u') := by
          unfold fictionet_engine_http3.rejection_cost; rw [Http3Rows.len_spec, bind_ok]; exact hloop
        obtain ⟨_, hbm, hbu⟩ := bounded_lt h
        obtain ⟨i, hi, hiv⟩ := u64_add s.charge.mandatory 2#u64 (by simp; omega)
        obtain ⟨i1, hi1, hi1v⟩ := u64_add i m' (by rw [hiv, hm']; simp; omega)
        obtain ⟨i2, hi2, hi2v⟩ := u64_add s.charge.upper u' (by rw [hu']; omega)
        have hbi := (items_lt h).2
        obtain ⟨i3, hi3, hi3v⟩ := u64_add s.charge.upper_items u' (by rw [hu']; omega)
        -- the spec's successor and its charge
        rw [sendGoaway_server server] at cstep
        set next := Http3Engine.emitControl { a with sentGoaway := some bound.val } (.goaway bound.val)
          with hnext
        have e : a.streamIds.foldl (goawayStep c bound.val) next =
            (rs.map (·.1.val)).foldl (goawayStep c bound.val) next :=
          congrArg (fun L => List.foldl (goawayStep c bound.val) next L) hids
        have rowsN : ∀ p ∈ rs, next.streams p.1.val = some (row p.2) := by
          intro p hp; rw [g7]; exact rows_of hnd hst p hp
        obtain ⟨f1, f2, f3, f4, f5⟩ := fold_charges server bound.val rs _ hnd rowsN
        obtain ⟨k1, k2⟩ := fold_items server bound.val rs _ hnd rowsN
        rw [← h.config.decoder] at k2
        rw [← e] at k1 k2
        rw [← h.config.decoder] at f2 f3
        rw [← e] at f1 f2 f3 f4 f5
        suffices pt : PreparedTo c s a (.sendGoaway bound.val)
            (.Goaway ctl bound, { s.charge with mandatory := i1, upper := i2, upper_items := i3 })
            (a.streamIds.foldl (goawayStep c bound.val) next) from
          ⟨some (.Goaway ctl bound, { s.charge with mandatory := i1, upper := i2, upper_items := i3 }),
            by
              simp only [hcost, bind_ok, hi]
              show (do
                let i1 ← i + m'
                let i2 ← s.charge.upper + u'
                let i3 ← s.charge.upper_items + u'
                ok (some (fictionet_engine_http3.Transition.Goaway ctl bound,
                  { s.charge with mandatory := i1, upper := i2, upper_items := i3 }))) = _
              simp only [hi1, hi2, hi3, bind_ok, bind_tc_ok],
            pt.prepared, fun q hq => by cases hq; rw [sendGoaway_server server]; exact pt⟩
        refine some_to h closed ready cstep
          (Or.inl (by rw [f5, g6]; exact closed)) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ fun b => ?_
        · rw [f1, g1]; exact h.application
        · simp only
          rw [f2, g2, hi1v, hiv, hm', h.mandatory]; simp
        · simp only
          rw [f3, g3, hi2v, hu', h.upperCharge]
        · rw [f4, g4, h.unfilled.qpack]; simp [Http3Engine.outstandingStorage]
        · rw [k1, gi1]; exact h.applicationItems
        · simp only
          rw [k2, gi2, hi3v, hu', h.upperItems]
        · obtain ⟨s1, hs1, hc1, h1⟩ := goaway_command h.toCore ctl bound hctl
            (bounded_of_fold server bound.val _ rs _ hnd rowsN (by rw [← e]; exact b))
          obtain ⟨rs1, hrs1, _, hids1, _⟩ := h1.rowsHeld
          have hlen1 : s1.rows.live.val = (a.streamIds).length := by
            rw [hrs1.1.1, ← g8, hids1, List.length_map]
          obtain ⟨s', hs', hc', h'⟩ := reject_from_loop_spec server bound a.streamIds s1.rows.live hlen1
            _ s1 next 0#usize rfl (by simp) h1 g8 (by rw [hc1]; simpa using b)
          refine ⟨s', ?_, by rw [hc', hc1], by simpa using h'⟩
          simp only [Http3.commit, hs1, bind_ok, is_server_spec h1, hsv, ↓reduceIte,
            Http3.reject_from, Http3Rows.len_spec]
          exact hs'
      · -- A client keeps no push IDs: the GOAWAY frame alone.
        have hsv : decide (c.role = .server) = false := by simp [server]
        have client : c.role = .client := by
          cases hr : c.role
          · rfl
          · exact absurd hr server
        simp only [hsv, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨ch, hch, hA, hM, hU⟩ := plus_mandatory_spec h 2#u64 (by simp)
        rw [sendGoaway_client client a bound.val (pushes_quiet h.toCore)] at cstep
        suffices pt : PreparedTo c s a (.sendGoaway bound.val) (.Goaway ctl bound, ch)
            (Http3Engine.emitControl { a with sentGoaway := some bound.val } (.goaway bound.val)) from
          ⟨some (.Goaway ctl bound, ch), by rw [hch, bind_ok], pt.prepared, fun q hq => by
            cases hq; rw [sendGoaway_client client a bound.val (pushes_quiet h.toCore)]; exact pt⟩
        refine some_to h closed ready cstep
          (Or.inl (by rw [g6]; exact closed)) ⟨?_, ?_, ?_, quiet_of h.toCore g5 g4, ?_, ?_⟩ fun b => ?_
        · rw [g1, hA.1]; exact h.application
        · rw [g2, hM, h.mandatory]; simp
        · rw [g3, hU.1]; exact h.upperCharge
        · rw [gi1, hA.2]; exact h.applicationItems
        · rw [gi2, hU.2]; exact h.upperItems
        · obtain ⟨s1, hs1, hc1, h1⟩ := goaway_command h.toCore ctl bound hctl b
          refine ⟨s1, ?_, hc1, h1⟩
          simp only [Http3.commit, hs1, bind_ok, is_server_spec h1, hsv, Bool.false_eq_true, ↓reduceIte]
    · refine ⟨none, ?_, none_of (fun a' hc => ?_) (by simp) (by simp), fun _ e => by cases e⟩
      · have hbad : ((decide (bound > fictionet_engine_http3.VARINT_MAX) ||
            (decide (c.role = .server) && decide ¬(bound.val % 4 == 0) = true)) || grows) = true := by
          by_contra hn
          apply valid
          rw [iff]
          simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
            not_lt] at hn
          obtain ⟨⟨h1, h2⟩, h3⟩ := hn
          refine ⟨(varint_le bound).mp h1, fun server => ?_, fun old hold => ?_⟩
          · rcases h2 with h2 | h2
            · exact absurd server h2
            · simpa using h2
          · by_contra hlt
            have := hg.mpr ⟨old, hold, by omega⟩
            rw [h3] at this; cases this
        rw [hbad]; rfl
      · cases hc with
        | goaway _ v => exact valid v
  cases hg : s.sent_goaway with
  | none =>
    have ha : a.sentGoaway = none := by rw [h.sentGoaway, hg]; rfl
    have hs0 : { s with sent_goaway := none } = s := by rw [← hg]
    simp only [bind_ok, hs0]
    exact decide_ false (by simp [ha])
  | some old =>
    have ha : a.sentGoaway = some old.val := by rw [h.sentGoaway, hg]; rfl
    have hs0 : { s with sent_goaway := some old } = s := by rw [← hg]
    simp only [bind_ok, hs0]
    exact decide_ (decide (old < bound)) (by simp [ha, u64_lt])

/-! ## A peer request stream after GOAWAY -/

/-- A new request row (`peerOpen`). -/
def engineRequestRow : fictionet_engine_http3.Row := ⟨.Request, false, true, true, false, false, false, false, false, .Empty, .Initial⟩

theorem engineRequestRow_row : row engineRequestRow = ({ kind := .request, isLocal := false } : Http3Engine.Stream) := rfl

/-- `commit` of `PeerRejected`: the row is added and rejected, as
`cancelRequest` rejects one. -/
theorem peer_rejected_commit (h : Core c s a) (w : U64) (server : c.role = .server)
    (hpeer : Http3Engine.localStreamId c w.val = false) (habs : a.streams w.val = none)
    (credit : Http3Engine.PeerOpenCredit c a w.val) (hd : w.val % 4 < 2)
    (fit : Output.Bounded (capacity s.config) (rejected (Http3Engine.putStream a w.val (row engineRequestRow)) w.val
      engineRequestRow (decide (Http3Engine.DecoderRequired c)))) :
    ∃ s', Http3.commit s (.PeerRejected w) = ok s' ∧ s'.config = s.config ∧
      Core c s' (rejected (Http3Engine.putStream a w.val (row engineRequestRow)) w.val engineRequestRow
        (decide (Http3Engine.DecoderRequired c))) := by
  obtain ⟨rs, _, _, hids, hst⟩ := h.rowsHeld
  have hwa : w.val ∉ a.streamIds := by
    rw [hids, ← lookup_none_iff, ← hst]; exact habs
  obtain ⟨s1, hs1, hc1, _, h1⟩ := peer_row_core h w hpeer habs credit (fun _ => server)
  have hdt : decide (w.val % 4 < 2) = true := by simp [hd]
  rw [hdt] at hs1 h1
  have hrow : peerRow true = row engineRequestRow := by simp [peerRow, engineRequestRow_row]
  rw [hrow] at h1
  set a1 := Http3Engine.putStream a w.val (row engineRequestRow) with ha1
  obtain ⟨rs1, hrs1, hnd1, hids1, hst1⟩ := h1.rowsHeld
  have hids1' : rs1.map (·.1.val) = a.streamIds ++ [w.val] := by
    rw [← hids1]; simp [a1, Http3Engine.putStream, hwa]
  have hlen : rs1.length = a.streamIds.length + 1 := by
    rw [← List.length_map (f := fun x : U64 × fictionet_engine_http3.Row => x.1.val), hids1']; simp
  have hL : rs1.length - 1 < rs1.length := by omega
  have hid : rs1[rs1.length - 1].1.val = w.val := by
    have := congrArg (fun l => l[rs1.length - 1]?) hids1'
    simp only [List.getElem?_map, List.getElem?_eq_getElem hL, Option.map_some] at this
    rw [List.getElem?_append_right (by omega)] at this
    simpa [hlen] using this
  have hv : rs1[rs1.length - 1].2 = engineRequestRow := by
    have e1 : a1.streams w.val = some (row engineRequestRow) := by simp [a1, Http3Engine.putStream]
    have e2 := lookup_at rs1 hnd1 (rs1.length - 1) hL
    rw [hid, ← hst1, e1] at e2
    exact (row_inj (Option.some.inj e2)).symm
  have hp : rs1[rs1.length - 1] = (w, engineRequestRow) := Prod.ext (UScalar.eq_of_val_eq hid) hv
  have hreq : kind rs1[rs1.length - 1].2.kind = .request := by rw [hv]; rfl
  obtain ⟨at_, hat, hatv, _⟩ := ok_of_spec (Usize.sub_spec (x := s1.rows.live) (y := 1#usize)
    (by rw [hrs1.1.1]; simp; omega))
  have hatv' : at_.val = rs1.length - 1 := by rw [hatv, hrs1.1.1]; rfl
  have hk : at_.val < rs1.length := by omega
  have hdr : s1.config.decoder_required = decide (Http3Engine.DecoderRequired c) := by
    rw [hc1]; exact h.config.decoder
  have hab : (decide (Http3Engine.DecoderRequired c) && !engineRequestRow.decoding_abandoned) =
      decide (Http3Engine.DecoderRequired c) := by simp [engineRequestRow]
  have hpk : rs1[at_.val] = (w, engineRequestRow) := by simp only [hatv']; exact hp
  have hreqk : kind rs1[at_.val].2.kind = .request := by rw [hpk]; rfl
  obtain ⟨s2, hs2, hc2, h2⟩ := reject_commit h1 rs1 hrs1 hnd1 hids1 hst1 at_ hk hreqk
    (decide (Http3Engine.DecoderRequired c)) (by rw [hc1, hpk]; exact fit)
  rw [hpk] at hs2 h2
  refine ⟨s2, ?_, by rw [hc2, hc1], h2⟩
  simp only [Http3.commit, hs1, bind_ok, Http3Rows.len_spec, hat, Http3Rows.get_spec _ s1.rows rs1 hrs1 at_ hk,
    hpk, rejection_spec, hdr, hab]
  exact hs2

theorem live_peer_open (h : Rel c s a) (closed : a.closed = false) (w : U64)
    (ready : Http3Engine.InputReady c a (.peerOpen w.val)) :
    ∃ o, Http3.prepare_live s (.PeerOpen w) = ok o ∧ Prepared c s a (.peerOpen w.val) o ∧
      ∀ p, o = some p → PreparedTo c s a (.peerOpen w.val) p (Http3Engine.peerOpen c a w.val) := by
  obtain ⟨p, hp, hpv⟩ := peer_parity_spec h.toCore
  obtain ⟨m4, hm4, hm4v⟩ := u64_rem4 w
  obtain ⟨m2, hm2, hm2v⟩ := u64_rem2 w
  have hlt2 : (m4 < 2#u64) ↔ w.val % 4 < 2 := by rw [u64_lt, hm4v]; simp
  simp only [Http3.prepare_live, Http3.prepare_peer_open, hp, absent_spec h.toCore, hm4, hm2,
    peer_credit_spec h.toCore, bind_ok]
  have hcredit : (Http3Engine.peerRowCount c a (decide (m4 < 2#u64)) <
      if m4 < 2#u64 then c.maxBidirectional else c.maxUnidirectional) ↔
      Http3Engine.PeerOpenCredit c a w.val := by
    unfold Http3Engine.PeerOpenCredit
    by_cases hd : w.val % 4 < 2 <;> simp [hlt2, hd]
  have hpar : (m2 = p) ↔ w.val % 2 = if c.role = .client then 1 else 0 := by
    rw [u64_eq, hm2v, hpv]
  have hfresh : Http3Engine.ProviderNoRetainedAlias a w.val := by
    intro push prev hpush; obtain ⟨v, rfl⟩ := pushes_row h.toCore hpush; simp [pushRow]
  by_cases hgo : Http3Engine.VarInt w.val ∧ (w.val % 2 = if c.role = .client then 1 else 0) ∧
      a.streams w.val = none ∧ Http3Engine.PeerOpenCredit c a w.val
  · obtain ⟨hvar, hparity, habs, credit⟩ := hgo
    have hcond : (decide (w ≤ fictionet_engine_http3.VARINT_MAX) && decide (m2 = p) &&
        decide (a.streams w.val = none) &&
        decide (Http3Engine.peerRowCount c a (decide (m4 < 2#u64)) <
          if decide (m4 < 2#u64) = true then c.maxBidirectional else c.maxUnidirectional)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨(varint_le w).mpr hvar, hpar.mpr hparity⟩, habs⟩, hcredit.mpr credit⟩
    rw [hcond]
    simp only [↓reduceIte]
    have cstep := Http3Engine.CoreStep.peerOpen (c := c) a w.val ⟨hvar, hparity⟩ ⟨habs, hfresh⟩ credit
    have hpeer : Http3Engine.localStreamId c w.val = false := by
      unfold Http3Engine.localStreamId
      rw [hparity]
      cases c.role <;> simp
    have hfirst : ¬ (a.streams w.val ≠ none ∨ ¬ Http3Engine.VarInt w.val ∨
        w.val % 2 = if c.role = .client then 0 else 1) := by
      rw [hparity]; cases c.role <;> simp [habs, hvar]
    by_cases h1 : m4 = 1#u64
    · have h1v : w.val % 4 = 1 := by rw [← hm4v, h1]; rfl
      have e : Http3Engine.peerOpen c a w.val = Http3Engine.connectionError a (error .StreamCreation) := by
        unfold Http3Engine.peerOpen
        simp only [hfirst, ↓reduceIte, h1v]
        rfl
      rw [e] at cstep
      obtain ⟨q, hq, hpre⟩ := error_to h closed ready .StreamCreation cstep
      exact ⟨some q, by simp [h1, hq], hpre.prepared, fun q' hq' => by cases hq'; rw [e]; exact hpre⟩
    · have h1v : w.val % 4 ≠ 1 := by intro e; apply h1; rw [u64_eq, hm4v, e]; rfl
      have server : w.val % 4 < 2 → c.role = .server := by
        intro hd
        have h0 : w.val % 4 = 0 := by omega
        have h20 : w.val % 2 = 0 := by omega
        rw [h20] at hparity
        cases hr : c.role
        · rw [hr] at hparity; simp at hparity
        · rfl
      simp only [h1, ↓reduceIte, goaway_excludes_spec h.toCore w, bind_ok]
      by_cases hx : w.val % 4 < 2 ∧ ∃ n, a.sentGoaway = some n ∧ n ≤ w.val
      · -- RFC 9114 section 5.2: a request at or above a GOAWAY sent is rejected.
        obtain ⟨hd, hgo'⟩ := hx
        have h0 : w.val % 4 = 0 := by omega
        have srv := server hd
        have hxb : (decide (m4 < 2#u64) && decide (∃ n, a.sentGoaway = some n ∧ n ≤ w.val)) = true := by
          simp [hlt2, hd, hgo']
        simp only [hxb, ↓reduceIte, one_if_spec, bind_ok]
        set a1 := Http3Engine.putStream a w.val (row engineRequestRow) with ha1
        set ab := decide (Http3Engine.DecoderRequired c) with hab
        have hs1 : a1.streams w.val = some (row engineRequestRow) := by simp [a1, Http3Engine.putStream]
        have e : Http3Engine.peerOpen c a w.val = rejected a1 w.val engineRequestRow ab := by
          have ce := cancel_request_eq srv hs1 (rfl : kind engineRequestRow.kind = .request)
          have hab' : (decide (Http3Engine.DecoderRequired c) && !engineRequestRow.decoding_abandoned) = ab := by
            simp [ab, engineRequestRow]
          rw [hab'] at ce
          rw [← ce]
          unfold Http3Engine.peerOpen
          simp only [hfirst, ↓reduceIte, h1v, h0, hgo', engineRequestRow_row, a1]
          simp
        rw [e] at cstep
        obtain ⟨_, hbm, hbu⟩ := bounded_lt h
        have hdr : s.config.decoder_required = ab := h.config.decoder
        rw [hdr]
        obtain ⟨i2, hi2, hi2v⟩ := u64_add s.charge.mandatory 2#u64 (by simp; omega)
        obtain ⟨i3, hi3, hi3v⟩ := u64_add i2 (if ab then 1#u64 else 0#u64)
          (by rw [hi2v]; cases ab <;> simp <;> omega)
        obtain ⟨i4, hi4, hi4v⟩ := u64_add s.charge.upper 1#u64 (by simp; omega)
        have hbi := (items_lt h).2
        obtain ⟨i5, hi5, hi5v⟩ := u64_add s.charge.upper_items 1#u64 (by simp; omega)
        obtain ⟨s1, _, hc1, hch1, h1c⟩ := peer_row_core h.toCore w hpeer habs credit server
        have hdt : decide (w.val % 4 < 2) = true := by simp [hd]
        have hrow : peerRow true = row engineRequestRow := by simp [peerRow, engineRequestRow_row]
        rw [hdt, hrow] at h1c
        have chg := rejected_charge h1c (w := w.val) (v := engineRequestRow) (abandon := ab)
          { s.charge with mandatory := i3, upper := i4, upper_items := i5 } (by rw [hch1]; exact ⟨rfl, rfl⟩)
          (by rw [hch1, hi3v, hi2v]; cases ab <;> simp [engineRequestRow])
          ⟨by rw [hch1, hi4v]; simp [engineRequestRow], by rw [hch1, hi5v]; simp [engineRequestRow]⟩
        have pt := some_to h closed ready cstep
          (Or.inl (by rw [(rejected_parts _ _ _ _).2.2.2.2]; simpa [a1, Http3Engine.putStream] using closed))
          chg fun b => peer_rejected_commit h.toCore w srv hpeer habs credit hd b
        exact ⟨_, by simp only [hi2, hi3, hi4, hi5, bind_ok], pt.prepared, fun q hq => by cases hq; rw [e]; exact pt⟩
      · have hxb : (decide (m4 < 2#u64) && decide (∃ n, a.sentGoaway = some n ∧ n ≤ w.val)) = false := by
          rw [Bool.eq_false_iff]; intro e'
          simp only [Bool.and_eq_true, decide_eq_true_eq] at e'
          exact hx ⟨hlt2.mp e'.1, e'.2⟩
        simp only [hxb, Bool.false_eq_true, ↓reduceIte]
        have e : Http3Engine.peerOpen c a w.val =
            Http3Engine.putStream a w.val (peerRow (decide (w.val % 4 < 2))) := by
          unfold Http3Engine.peerOpen
          simp only [hfirst, ↓reduceIte, h1v]
          by_cases h0 : w.val % 4 = 0
          · have hd : w.val % 4 < 2 := by omega
            have hgoaway : ¬ ∃ n, a.sentGoaway = some n ∧ n ≤ w.val := fun hg => hx ⟨hd, hg⟩
            simp [h0, hgoaway, peerRow, hd]
          · have hd : ¬ w.val % 4 < 2 := by omega
            simp [h0, peerRow, hd]
        rw [e] at cstep
        obtain ⟨s', hs', hc, hch, hr⟩ := peer_row_core h.toCore w hpeer habs credit server
        have hb : decide (m4 < 2#u64) = decide (w.val % 4 < 2) := by simp [hlt2]
        have pt := some_to (t := .PeerRow w (decide (w.val % 4 < 2))) (ch := s.charge) h closed ready cstep
          (Or.inl closed) (charge_same h.toCore rfl rfl rfl rfl)
          fun _ => ⟨s', by simp only [Http3.commit]; exact hs', hc, hr⟩
        refine ⟨some (.PeerRow w (decide (m4 < 2#u64)), s.charge), rfl, ?_, fun q hq => ?_⟩
        · rw [hb]; exact pt.prepared
        · cases hq; rw [hb, e]; exact pt
  · have hcond : (decide (w ≤ fictionet_engine_http3.VARINT_MAX) && decide (m2 = p) &&
        decide (a.streams w.val = none) &&
        decide (Http3Engine.peerRowCount c a (decide (m4 < 2#u64)) <
          if decide (m4 < 2#u64) = true then c.maxBidirectional else c.maxUnidirectional)) = false := by
      rw [Bool.eq_false_iff]; intro hc; apply hgo
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨(varint_le w).mp hc.1.1.1, hpar.mp hc.1.1.2, hc.1.2, hcredit.mp hc.2⟩
    rw [hcond]
    refine ⟨none, rfl, none_of (fun a' hc => ?_) (by simp) (by simp), fun _ e => by cases e⟩
    cases hc with
    | peerOpen _ provider fresh credit => exact hgo ⟨provider.1, provider.2, fresh.1, credit⟩

/-! ## Graceful closure -/

theorem live_graceful (h : Rel c s a) (closed : a.closed = false)
    (ready : Http3Engine.InputReady c a .gracefulClose) :
    ∃ o, Http3.prepare_live s .GracefulClose = ok o ∧ Prepared c s a .gracefulClose o ∧
      ∀ p, o = some p → PreparedTo c s a .gracefulClose p (Http3Engine.connectionError a .noError) := by
  simp only [Http3.prepare_live, Http3.prepare_graceful, holds_some_spec, bind_ok]
  have hsent : (s.sent_goaway.isSome = true) ↔ a.sentGoaway ≠ none := by
    rw [h.sentGoaway]; cases s.sent_goaway <;> simp
  by_cases hg : s.sent_goaway.isSome = true
  swap
  · simp only [hg, Bool.not_false, ↓reduceIte]
    refine ⟨none, by simp [hg], none_of (fun a' hc => ?_) (by simp) (by simp), fun _ e => by cases e⟩
    cases hc with
    | gracefulClose sent _ => exact hg (hsent.mpr sent)
  simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨b, hb, hbi⟩ := open_request_spec h.toCore false
  rw [hb, bind_ok]
  cases b
  swap
  · simp only [↓reduceIte]
    refine ⟨none, rfl, none_of (fun a' hc => ?_) (by simp) (by simp), fun _ e => by cases e⟩
    cases hc with
    | gracefulClose _ drained => exact (drained_iff h.toCore).mp drained (hbi.mp rfl)
  simp only [Bool.false_eq_true, ↓reduceIte]
  have drained : Http3Engine.Drained a :=
    (drained_iff h.toCore).mpr fun hx => by have := hbi.mpr hx; cases this
  obtain ⟨p, hp, hpre⟩ := error_to h closed ready .NoError
    (.gracefulClose a (hsent.mp hg) drained)
  exact ⟨some p, by simp only [hp, bind_ok], hpre.prepared, fun q hq => by cases hq; exact hpre⟩

#print axioms live_send_goaway
#print axioms live_peer_open
#print axioms live_graceful

end Http3EngineRefines
