import Http3EngineRefines.Rows

/-! # The engine's helper functions

One theorem per translated helper, for every input: the queue pushes, the
row operations through the engine's `find`, `row`, `set_row` and `add_row`,
the queue scan behind `dispatched` and `discard_taken`, and the small
decision functions. Then the fact that connection closure adds no
notification for any state related to the engine (`closeNotifications_rel`). -/

open Aeneas Aeneas.Std Result
open TableProofs (keyOf valueOf hit Distinct putValue ok_of_spec)
open fictionet_engine_http3 (Http3)

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize}

/-! ## Queues -/

theorem notify_ok (s : Engine ROWS LOWER UPPER) (ys : List fictionet_engine_http3.Upper)
    (h : QueueProofs.Holds s.upper ys) (room : ys.length < UPPER.val) (u : fictionet_engine_http3.Upper) :
    ∃ q, Http3.notify s u = ok { s with upper := q } ∧ QueueProofs.Holds q (ys ++ [u]) := by
  obtain ⟨r, q, hp, hcase⟩ := QueueProofs.push_spec s.upper ys h u
  rcases hcase with ⟨_, _, hq⟩ | ⟨hfull, _⟩
  · exact ⟨q, by simp [Http3.notify, hp], hq⟩
  · omega

theorem command_ok (s : Engine ROWS LOWER UPPER) (xs : List fictionet_engine_http3.Lower)
    (h : Http3DequeProofs.Holds s.lower xs) (room : xs.length < LOWER.val) (o : fictionet_engine_http3.Lower) :
    ∃ d, Http3.command s o = ok { s with lower := d } ∧ Http3DequeProofs.Holds d (xs ++ [o]) := by
  obtain ⟨r, d, hp, hcase⟩ := Http3DequeProofs.push_back_spec s.lower xs h o
  rcases hcase with ⟨_, _, hd⟩ | ⟨hfull, _⟩
  · exact ⟨d, by simp [Http3.command, hp], hd⟩
  · omega

theorem command_first_ok (s : Engine ROWS LOWER UPPER) (xs : List fictionet_engine_http3.Lower)
    (h : Http3DequeProofs.Holds s.lower xs) (room : xs.length < LOWER.val) (o : fictionet_engine_http3.Lower) :
    ∃ d, Http3.command_first s o = ok { s with lower := d } ∧ Http3DequeProofs.Holds d (o :: xs) := by
  obtain ⟨r, d, hp, hcase⟩ := Http3DequeProofs.push_front_spec s.lower xs h o
  rcases hcase with ⟨_, _, hd⟩ | ⟨hfull, _⟩
  · exact ⟨d, by simp [Http3.command_first, hp], hd⟩
  · omega

/-! ## Small decisions -/

theorem error_code_spec (e : fictionet_engine_http3.Error) :
    ∃ n : U64, fictionet_engine_http3.Error.code e = ok n ∧ n.val = (error e).code := by
  cases e <;> simp [fictionet_engine_http3.Error.code, error, Http3Engine.Error.code,
    Http3Spec.H3Error.code]

theorem holds_some_spec (o : Option U64) :
    fictionet_engine_http3.holds_some o = ok o.isSome := by
  cases o <;> rfl

theorem holds_any_request_spec (o : Option fictionet_engine_http3.OpenRequest) :
    fictionet_engine_http3.holds_any_request o = ok o.isSome := by
  cases o <;> rfl

theorem holds_stream_spec (o : Option U64) (w : U64) :
    fictionet_engine_http3.holds_stream o w = ok (decide (o.map (·.val) = some w.val)) := by
  cases o with
  | none => rfl
  | some v =>
    simp only [fictionet_engine_http3.holds_stream, Option.map_some, Option.some.injEq, ok.injEq]
    exact decide_eq_decide.mpr ⟨fun e => by rw [e], fun e => UScalar.eq_of_val_eq e⟩

theorem direction_inj {d d' : fictionet_engine_http3.Direction} (h : direction d = direction d') :
    d = d' := by
  cases d <;> cases d' <;> first | rfl | cases h

theorem request_inj {r r' : fictionet_engine_http3.OpenRequest} (h : request r = request r') :
    r = r' := by
  obtain ⟨e, t, d⟩ := r
  obtain ⟨e', t', d'⟩ := r'
  simp only [request, Http3Stream.OpenRequest.mk.injEq] at h
  obtain ⟨he, ht, hd⟩ := h
  rw [UScalar.eq_of_val_eq he, UScalar.eq_of_val_eq ht, direction_inj hd]

theorem same_request_spec (r r' : fictionet_engine_http3.OpenRequest) :
    fictionet_engine_http3.same_request r r' = ok (decide (request r = request r')) := by
  obtain ⟨e, t, d⟩ := r
  obtain ⟨e', t', d'⟩ := r'
  have he : (e = e') ↔ e.val = e'.val := ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩
  have ht : (t = t') ↔ t.val = t'.val := ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩
  cases d <;> cases d' <;>
    simp [fictionet_engine_http3.same_request, request, direction, he, ht]

theorem holds_request_spec (o : Option fictionet_engine_http3.OpenRequest)
    (r : fictionet_engine_http3.OpenRequest) :
    fictionet_engine_http3.holds_request o r = ok (decide (o.map request = some (request r))) := by
  cases o with
  | none => rfl
  | some v => simp [fictionet_engine_http3.holds_request, same_request_spec]

/-! ## The queue scan -/

/-- Whether a queued command is the spec command `target` stands for. -/
def namesSpec (c : Http3Engine.Config) (out : fictionet_engine_http3.Lower)
    (target : fictionet_engine_http3.Lower) : Bool :=
  match target with
  | .RequestOpen _ | .DiscardEarly _ _ => decide (lower c out = lower c target)
  | _ => false

theorem names_spec (c : Http3Engine.Config) (o : Option fictionet_engine_http3.Lower)
    (target : fictionet_engine_http3.Lower) :
    fictionet_engine_http3.names o target = ok (match o with
      | some out => namesSpec c out target
      | none => false) := by
  have hv : ∀ x y : U64, (x = y) ↔ x.val = y.val :=
    fun x y => ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩
  cases target <;> cases o <;>
    simp [fictionet_engine_http3.names, fictionet_engine_http3.names_request,
      fictionet_engine_http3.names_discard, namesSpec]
  all_goals
    rename_i out
    cases out <;> simp [lower, same_request_spec, hv]

theorem queued_spec {N : Usize} (d : fictionet_engine_http3.deque.Deque fictionet_engine_http3.Lower N)
    (xs : List fictionet_engine_http3.Lower) (h : Http3DequeProofs.Holds d xs) (k : Usize) :
    fictionet_engine_http3.queued d k = ok xs[k.val]? := by
  unfold fictionet_engine_http3.queued
  rw [Http3DequeProofs.get_spec d xs h k]
  simp only [bind_ok]
  cases xs[k.val]? <;> rfl

theorem unqueued_loop_spec (c : Http3Engine.Config) {N : Usize}
    (d : fictionet_engine_http3.deque.Deque fictionet_engine_http3.Lower N)
    (xs : List fictionet_engine_http3.Lower) (h : Http3DequeProofs.Holds d xs)
    (target : fictionet_engine_http3.Lower) (count : Usize) (hc : count.val = xs.length) :
    ∀ n (k : Usize), k.val + n = count.val →
      fictionet_engine_http3.unqueued_loop d target k count =
        ok ((xs.drop k.val).all fun x => !namesSpec c x target) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    unfold fictionet_engine_http3.unqueued_loop
    have : ¬ k < count := by intro h'; have := (UScalar.lt_equiv _ _).mp h'; omega
    simp only [this, ↓reduceIte, ok.injEq]
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ n ih =>
    intro k hk
    unfold fictionet_engine_http3.unqueued_loop
    have hlt : k < count := (UScalar.lt_equiv _ _).mpr (by omega)
    have hkl : k.val < xs.length := by omega
    simp only [hlt, ↓reduceIte, queued_spec d xs h k, bind_ok, names_spec c,
      List.getElem?_eq_getElem hkl]
    rw [List.drop_eq_getElem_cons hkl, List.all_cons]
    by_cases hn : namesSpec c xs[k.val] target = true
    · simp [hn]
    · simp only [hn, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
      obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      simp only [hk1, bind_ok]
      have hk1v' : k1.val = k.val + 1 := by rw [hk1v]; rfl
      rw [ih k1 (by omega), hk1v']

theorem unqueued_spec (c : Http3Engine.Config) {N : Usize}
    (d : fictionet_engine_http3.deque.Deque fictionet_engine_http3.Lower N)
    (xs : List fictionet_engine_http3.Lower) (h : Http3DequeProofs.Holds d xs)
    (target : fictionet_engine_http3.Lower) :
    fictionet_engine_http3.unqueued d target = ok (xs.all fun x => !namesSpec c x target) := by
  unfold fictionet_engine_http3.unqueued
  obtain ⟨n, hn, hnv⟩ := Http3DequeProofs.len_spec d xs h
  simp only [hn, bind_ok]
  rw [unqueued_loop_spec c d xs h target n hnv n 0#usize (by simp)]
  rfl

/-- A queued request names the spec request exactly. -/
theorem request_not_queued (c : Http3Engine.Config) (xs : List fictionet_engine_http3.Lower)
    (r : fictionet_engine_http3.OpenRequest) :
    (xs.all fun x => !namesSpec c x (.RequestOpen r)) = true ↔
      Http3Engine.Lower.requestOpen (request r) ∉ xs.map (lower c) := by
  simp only [List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, namesSpec,
    decide_eq_false_iff_not, List.mem_map, not_exists, not_and]
  constructor
  · intro h x hx e
    exact h x hx e
  · intro h x hx e
    exact h x hx e

theorem discard_not_queued (c : Http3Engine.Config) (xs : List fictionet_engine_http3.Lower)
    (old new : U64) :
    (xs.all fun x => !namesSpec c x (.DiscardEarly old new)) = true ↔
      Http3Engine.Lower.discardEarly old.val new.val ∉ xs.map (lower c) := by
  simp only [List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, namesSpec,
    decide_eq_false_iff_not, List.mem_map, not_exists, not_and]
  constructor
  · intro h x hx e
    exact h x hx e
  · intro h x hx e
    exact h x hx e

/-! ## Rows through the engine -/

theorem find_ok (s : Engine ROWS LOWER UPPER) (w : U64) :
    ∃ r, Http3.find s w = ok r ∧
      r.map (·.val) = s.rows.rows.val.findIdx? (hit (fun k => decide (k.val = w.val))) := by
  have hp : TableProofs.Pure fictionet_engine_http3.Id.Insts.Fictionet_coreTableMatchesU64 w
      (fun k => decide (k = w)) := fun k => rfl
  obtain ⟨r, hr, hv⟩ := TableProofs.find_spec _ s.rows w _ hp
  refine ⟨r, hr, ?_⟩
  rw [hv]
  congr 2
  funext k
  exact decide_eq_decide.mpr ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩

theorem row_spec (s : Engine ROWS LOWER UPPER) (w : U64) :
    Http3.row s w = ok (lookup s.rows.rows.val w.val) := by
  obtain ⟨r, hr, hv⟩ := find_ok s w
  unfold Http3.row
  simp only [hr, bind_ok]
  cases r with
  | none =>
    simp only [Option.map_none] at hv
    simp [lookup, ← hv]
  | some i =>
    simp only [Option.map_some] at hv
    simp only [TableProofs.get_spec, bind_ok, lookup, ← hv]
    cases (s.rows.rows.val[i.val]?).bind valueOf <;> rfl

/-- Finding a key held gives its row's index. -/
theorem find_some (s : Engine ROWS LOWER UPPER) (hd : Distinct s.rows.rows.val) (w : U64)
    (v : fictionet_engine_http3.Row) (hl : lookup s.rows.rows.val w.val = some v) :
    ∃ i : Usize, Http3.find s w = ok (some i) ∧ ∃ hi : i.val < s.rows.rows.val.length,
      s.rows.rows.val[i.val] = some (w, v) := by
  obtain ⟨j, hj, k, he, hk⟩ := (lookup_some_iff hd w.val v).mp hl
  have hkw : k = w := UScalar.eq_of_val_eq hk
  subst hkw
  obtain ⟨r, hr, hv⟩ := find_ok s k
  have hfind : s.rows.rows.val.findIdx? (hit (fun k' => decide (k'.val = k.val))) = some j := by
    have hp : (fun k' : U64 => decide (k'.val = k.val)) = (fun k' => decide (k' = k)) := by
      funext k'
      exact decide_eq_decide.mpr ⟨fun h => UScalar.eq_of_val_eq h, fun h => by rw [h]⟩
    rw [hp]
    exact TableProofs.find_distinct _ hd k j hj (by rw [he]; rfl)
  rw [hfind] at hv
  cases r with
  | none => cases hv
  | some i =>
    simp only [Option.map_some, Option.some.injEq] at hv
    subst hv
    exact ⟨i, hr, hj, he⟩

/-- Finding a key not held gives nothing. -/
theorem find_none (s : Engine ROWS LOWER UPPER) (hd : Distinct s.rows.rows.val) (w : U64)
    (hl : lookup s.rows.rows.val w.val = none) : Http3.find s w = ok none := by
  obtain ⟨r, hr, hv⟩ := find_ok s w
  have hfind : s.rows.rows.val.findIdx? (hit (fun k' => decide (k'.val = w.val))) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro o ho
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem ho
    rw [TableProofs.hit_eq]
    cases o with
    | none => rfl
    | some e =>
      obtain ⟨k, u⟩ := e
      have := (lookup_none_iff hd w.val).mp hl i hi k u he
      simpa [keyOf] using this
  rw [hfind] at hv
  cases r with
  | none => exact hr
  | some i => cases hv

/-- No row holds the key. -/
theorem absent_spec (s : Engine ROWS LOWER UPPER) (hd : Distinct s.rows.rows.val) (w : U64) :
    Http3.absent s w = ok (lookup s.rows.rows.val w.val).isNone := by
  unfold Http3.absent
  cases hl : lookup s.rows.rows.val w.val with
  | none => rw [find_none s hd w hl]; simp
  | some v =>
    obtain ⟨i, hi, _⟩ := find_some s hd w v hl
    rw [hi]; simp

/-- Writing a held row's value. -/
theorem set_row_ok (s : Engine ROWS LOWER UPPER) (hd : Distinct s.rows.rows.val) (w : U64)
    (old : fictionet_engine_http3.Row) (hl : lookup s.rows.rows.val w.val = some old)
    (v : fictionet_engine_http3.Row) :
    ∃ t, Http3.set_row s w v = ok { s with rows := t } ∧ Distinct t.rows.val ∧
      (∀ id, lookup t.rows.val id = if id = w.val then some v else lookup s.rows.rows.val id) ∧
      keysOf t.rows.val = keysOf s.rows.rows.val := by
  obtain ⟨i, hfind, hi, he⟩ := find_some s hd w old hl
  obtain ⟨back, hget, hback⟩ := TableProofs.get_mut_spec s.rows i
  unfold Http3.set_row
  simp only [hfind, bind_ok, hget, List.getElem?_eq_getElem hi, he, Option.bind_some, valueOf]
  refine ⟨back (some v), rfl, ?_, ?_, ?_⟩
  · rw [hback]; exact TableProofs.distinct_modify _ hd _ _
  · intro id; rw [hback]; exact lookup_modify hd i.val hi w old he v id
  · rw [hback]; exact keysOf_modify _ _

theorem has_vacancy_spec (s : Engine ROWS LOWER UPPER) :
    Http3.has_vacancy s = ok (s.rows.rows.val.findIdx? Option.isNone).isSome := by
  obtain ⟨r, hr, hv⟩ := TableProofs.vacant_spec s.rows
  unfold Http3.has_vacancy
  simp only [hr, bind_ok]
  cases r with
  | none => simp at hv; simp [← hv]
  | some i => simp at hv; simp [← hv]

/-- Adding a row for a key not held, with a vacant row. -/
theorem add_row_ok (s : Engine ROWS LOWER UPPER) (hd : Distinct s.rows.rows.val) (w : U64)
    (hl : lookup s.rows.rows.val w.val = none)
    (hvac : (s.rows.rows.val.findIdx? Option.isNone).isSome = true)
    (v : fictionet_engine_http3.Row) :
    ∃ t, Http3.add_row s w v = ok { s with rows := t } ∧ Distinct t.rows.val ∧
      (∀ id, lookup t.rows.val id = if id = w.val then some v else lookup s.rows.rows.val id) ∧
      (keysOf t.rows.val).Perm (keysOf s.rows.rows.val ++ [w.val]) := by
  obtain ⟨r, t, hins, hcase⟩ := TableProofs.insert_spec s.rows w v
  unfold Http3.add_row
  simp only [hins, bind_ok]
  cases hj : s.rows.rows.val.findIdx? Option.isNone with
  | none => rw [hj] at hvac; cases hvac
  | some j =>
    rw [hj] at hcase
    obtain ⟨_, _, _, ht⟩ := hcase
    rw [List.findIdx?_eq_some_iff_getElem] at hj
    obtain ⟨hjl, hjv, _⟩ := hj
    have hvacant : s.rows.rows.val[j] = none := by simpa using hjv
    refine ⟨t, rfl, ?_, ?_, ?_⟩
    · rw [ht]; exact distinct_insert' hd w hl v j
    · intro id; rw [ht]; exact lookup_insert hd j hjl hvacant w hl v id
    · rw [ht]; exact keysOf_insert j hjl hvacant w v

/-! ## Closure notifications -/

theorem emit_nil (a : Http3Engine.Connection) : Http3Engine.emit a [] [] = a := by
  simp [Http3Engine.emit, Http3Engine.acceptedFloor]

/-- A spec state whose rows are engine rows, with no client request row,
gets no closure notification. -/
theorem closeNotifications_quiet (c : Http3Engine.Config) (before after : Http3Engine.Connection)
    (rows : ∀ id r, after.streams id = some r → r.tunnel = false)
    (requests : ∀ id r, after.streams id = some r → r.kind = .request → c.role = .server) :
    Http3Engine.closeNotifications c before after = after := by
  have fixed : ∀ (F : Http3Engine.Connection → Nat → Http3Engine.Connection),
      (∀ id, F after id = after) → ∀ ids : List Nat, ids.foldl F after = after := by
    intro F hF ids
    induction ids with
    | nil => rfl
    | cons id rest ih => rw [List.foldl_cons, hF id, ih]
  unfold Http3Engine.closeNotifications
  split
  · apply fixed
    intro id
    dsimp only
    cases hs : after.streams id with
    | none => rfl
    | some r =>
      have ht := rows id r hs
      have hq : ¬ (c.role = .client ∧ r.kind = .request ∧ r.receiving.complete = false ∧
          r.cancellationNotified = false) := by
        rintro ⟨hc, hk, _⟩
        have := requests id r hs hk
        rw [hc] at this
        cases this
      simp only [ht, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      simp only [hq, ↓reduceIte]
      exact emit_nil after
  · rfl

theorem closeNotifications_rel {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
    {after : Http3Engine.Connection} (h : Rel c s after) (before : Http3Engine.Connection) :
    Http3Engine.closeNotifications c before after = after := by
  apply closeNotifications_quiet c before after
  · intro id r hs
    rw [h.streams id] at hs
    cases hl : lookup s.rows.rows.val id with
    | none => rw [hl] at hs; cases hs
    | some v => rw [hl] at hs; simp at hs; rw [← hs]; rfl
  · exact h.clientRequests

end Http3EngineRefines
