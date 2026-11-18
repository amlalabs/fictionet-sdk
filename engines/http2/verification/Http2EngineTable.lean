import Http2EngineView

/-! # The translated stream table and sweep

Theorems about the translated `streams::Streams::remove` and
`Http2::sweep` (engines/http2/src), for every input: removing a row erases
it from the stored rows, and the sweep keeps exactly the rows whose records
are not retirable, in order.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView

namespace Http2EngineTable

theorem index_ok {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize]
  have : v[i.val]? = some v.val[i.val] := by
    simp [List.getElem?_eq_getElem h]
  rw [this]

theorem index_mut_ok {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i =
      ok (v.val[i.val], alloc.vec.Vec.set v i) := by
  simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize]
  have : v[i.val]? = some v.val[i.val] := by
    simp [List.getElem?_eq_getElem h]
  rw [this]
  simp

theorem usize_add (a b : Usize) (h : a.val + b.val ≤ UScalar.max UScalarTy.Usize) :
    ∃ c : Usize, a + b = ok c ∧ c.val = a.val + b.val := by
  have := UScalar.add_spec (x := a) (y := b) h
  cases e : a + b <;> simp_all

theorem usize_sub (a b : Usize) (h : b.val ≤ a.val) :
    ∃ c : Usize, a - b = ok c ∧ c.val = a.val - b.val := by
  have := UScalar.sub_spec (x := a) (y := b) h
  cases e : a - b <;> simp_all

theorem remove_loop_spec (t : Table) :
    ∀ (n : Nat) (f : Usize), t.count.val - f.val = n → 1 ≤ f.val → f.val ≤ t.count.val →
      t.count.val ≤ t.rows.val.length →
      ∃ rows : alloc.vec.Vec Row, fictionet_engine_http2.streams.Streams.remove_loop t f =
          ok (rows, t.count) ∧ rows.val.length = t.rows.val.length ∧
        rows.val.take (t.count.val - 1) =
          t.rows.val.take (f.val - 1) ++ (t.rows.val.take t.count.val).drop f.val := by
  intro n
  induction n generalizing t with
  | zero =>
    intro f hn h1 hf hc
    rw [fictionet_engine_http2.streams.Streams.remove_loop]
    have hlt : ¬ f < t.count := by
      intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [hlt, ↓reduceIte]
    refine ⟨t.rows, rfl, rfl, ?_⟩
    have hfc : f.val = t.count.val := by omega
    rw [hfc]
    simp
  | succ n ih =>
    intro f hn h1 hf hc
    rw [fictionet_engine_http2.streams.Streams.remove_loop]
    have hlt : f < t.count := (UScalar.lt_equiv _ _).mpr (by omega)
    have hidx : f.val < t.rows.val.length := by omega
    obtain ⟨i, hi, hiv⟩ := usize_sub f 1#usize (by simp; omega)
    obtain ⟨f1, hf1, hf1v⟩ := usize_add f 1#usize (by
      have := t.rows.property; simp; scalar_tac)
    replace hiv : i.val = f.val - 1 := by rw [hiv]; rfl
    replace hf1v : f1.val = f.val + 1 := by rw [hf1v]; rfl
    have hiidx : i.val < t.rows.val.length := by omega
    simp only [hlt, ↓reduceIte, index_ok _ _ hidx, bind_ok, hi, index_mut_ok _ _ hiidx, hf1]
    let t' : Table := { t with rows := alloc.vec.Vec.set t.rows i t.rows.val[f.val] }
    have hlen : t'.rows.val.length = t.rows.val.length := by
      simp [t', alloc.vec.Vec.set_val_eq]
    obtain ⟨rows, hrun, hrl, hrv⟩ := ih t' f1 (by simp [t']; omega) (by omega)
      (by simp [t']; omega) (by rw [hlen]; exact hc)
    refine ⟨rows, hrun, by rw [hrl, hlen], ?_⟩
    rw [hrv]
    simp only [t', alloc.vec.Vec.set_val_eq, hf1v, Nat.add_sub_cancel]
    have hset : (t.rows.val.set i.val t.rows.val[f.val]).take f.val =
        t.rows.val.take (f.val - 1) ++ [t.rows.val[f.val]] := by
      rw [hiv]
      apply List.ext_getElem
      · simp; omega
      · intro j hj1 hj2
        simp only [List.getElem_take, List.getElem_set]
        by_cases hj : j < f.val - 1
        · rw [List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_take]
          split <;> first | omega | rfl
        · have hj' : j = f.val - 1 := by simp at hj1; omega
          subst hj'
          rw [List.getElem_append_right (by simp)]
          simp
    rw [hset]
    have htake : (List.take t.count.val (t.rows.val.set i.val t.rows.val[f.val])).drop (f.val + 1) =
        (List.take t.count.val t.rows.val).drop (f.val + 1) := by
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        simp only [List.getElem_drop, List.getElem_take, List.getElem_set]
        split <;> first | omega | rfl
    rw [htake, List.append_assoc]
    congr 1
    have hd : (List.take t.count.val t.rows.val).drop f.val =
        t.rows.val[f.val] :: (List.take t.count.val t.rows.val).drop (f.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]
      simp
    rw [hd]
    rfl

theorem remove_spec (t : Table) (pos : Usize) (hat : pos.val < t.count.val)
    (hc : t.count.val ≤ t.rows.val.length) :
    ∃ t', fictionet_engine_http2.streams.Streams.remove t pos = ok t' ∧
      t'.rows.val.length = t.rows.val.length ∧ t'.count.val = t.count.val - 1 ∧
      stored t' = (stored t).eraseIdx pos.val := by
  rw [fictionet_engine_http2.streams.Streams.remove]
  obtain ⟨f, hf, hfv⟩ := usize_add pos 1#usize (by
    have := t.rows.property; simp; scalar_tac)
  replace hfv : f.val = pos.val + 1 := by rw [hfv]; rfl
  obtain ⟨rows, hrun, hrl, hrv⟩ := remove_loop_spec t _ f rfl (by omega) (by omega) hc
  obtain ⟨c, hcs, hcv⟩ := usize_sub t.count 1#usize (by simp; omega)
  replace hcv : c.val = t.count.val - 1 := by rw [hcv]; rfl
  refine ⟨{ rows := rows, count := c }, by simp [hf, hrun, hcs], hrl, hcv, ?_⟩
  simp only [stored, hcv, hrv, hfv, Nat.add_sub_cancel]
  rw [List.eraseIdx_eq_take_drop_succ, List.take_take, Nat.min_eq_left (by omega)]

/-- The rows the sweep loop keeps: those whose records are not retirable.
`q r` is whether row `r` is retirable; it does not depend on the table. -/
theorem sweep_loop_spec (x : Conn B) (q : Row → Bool)
    (hq : ∀ (s : Table) (r : Row),
      fictionet_engine_http2.Http2.retirable { x with streams := s } r.id r.stream = ok (q r)) :
    ∀ (n : Nat) (t : Table) (pos : Usize), t.count.val - pos.val = n → pos.val ≤ t.count.val →
      t.count.val ≤ t.rows.val.length →
      ∃ t', fictionet_engine_http2.Http2.sweep_loop x.now x.send_window x.recv_window x.owed
          x.queued_bytes x.content_bytes x.role x.failure x.transport_closed x.preface_received
          x.preface_drained x.block x.local_high x.remote_high x.goaway_sent x.goaway_received
          x.first_goaway_at x.peer x.local x.unacked x.waiting x.settings_acked x.rtt
          x.settings_delay x.reserved_limit x.settings_limit x.pings x.ping_order x.ping_count
          x.ping_closed t x.wire x.events x.limits x.authorities pos = ok t' ∧
        t'.rows.val.length = t.rows.val.length ∧ t'.count.val ≤ t'.rows.val.length ∧
        stored t' = (stored t).take pos.val ++ ((stored t).drop pos.val).filter (fun r => !q r) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t pos hn hat hc
  rw [fictionet_engine_http2.Http2.sweep_loop]
  simp only [fictionet_engine_http2.streams.Streams.impl.count, bind_ok]
  by_cases hlt : pos < t.count
  · have hltv : pos.val < t.count.val := (UScalar.lt_equiv _ _).mp hlt
    have hidx : pos.val < t.rows.val.length := by omega
    simp only [hlt, ↓reduceIte, fictionet_engine_http2.streams.Streams.row, index_ok _ _ hidx,
      bind_ok]
    have hr := hq t t.rows.val[pos.val]
    rw [hr]
    have hrow : (stored t).drop pos.val = t.rows.val[pos.val] :: (stored t).drop (pos.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [stored]; omega)]
      simp [stored]
    cases hqr : q t.rows.val[pos.val]
    · simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨a1, ha1, ha1v⟩ := usize_add pos 1#usize (by
        have := t.rows.property; simp; scalar_tac)
      replace ha1v : a1.val = pos.val + 1 := by rw [ha1v]; rfl
      simp only [ha1, bind_ok]
      obtain ⟨t', hrun, hl, hc', hs⟩ := ih (t.count.val - a1.val) (by omega) t a1 rfl (by omega) hc
      refine ⟨t', hrun, hl, hc', ?_⟩
      rw [hs, ha1v, hrow, List.filter_cons, hqr]
      simp only [Bool.not_false, ↓reduceIte]
      rw [List.take_succ_eq_append_getElem (by simp [stored]; omega), List.append_assoc]
      simp [stored, List.getElem_take]
    · simp only [bind_ok, ↓reduceIte]
      obtain ⟨t1, hrm, hl1, hc1, hs1⟩ := remove_spec t pos hltv hc
      simp only [hrm, bind_ok]
      obtain ⟨t', hrun, hl, hc', hs⟩ := ih (t1.count.val - pos.val) (by omega) t1 pos rfl
        (by omega) (by omega)
      refine ⟨t', hrun, by rw [hl, hl1], hc', ?_⟩
      rw [hs, hs1, hrow, List.filter_cons, hqr]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [List.eraseIdx_eq_take_drop_succ, List.take_append_of_le_length (by simp [stored]; omega),
        List.take_take, Nat.min_self, List.drop_append_of_le_length (by simp [stored]; omega)]
      simp
  · have hge : t.count.val ≤ pos.val := by
      have := (UScalar.lt_equiv pos t.count).not.mp hlt; omega
    simp only [hlt, ↓reduceIte]
    refine ⟨t, rfl, rfl, hc, ?_⟩
    have : (stored t).drop pos.val = [] := List.drop_eq_nil_of_le (by simp [stored]; omega)
    rw [this, List.filter_nil, List.append_nil, List.take_of_length_le (by simp [stored]; omega)]

end Http2EngineTable
