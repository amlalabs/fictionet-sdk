import Http3EngineRefines.Clock

/-! # Reading the engine's slots, queues and rows

The pure helpers the transitions read: optional slots, open requests, the
queued-command search, and a row looked up by stream identity. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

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

theorem queued_spec {N : Usize} (d : fictionet_core.deque.Deque fictionet_engine_http3.Lower N)
    (xs : List fictionet_engine_http3.Lower) (h : DequeProofs.Holds d xs) (k : Usize) :
    fictionet_engine_http3.queued d k = ok xs[k.val]? := by
  unfold fictionet_engine_http3.queued
  rw [DequeProofs.get_spec d xs h k]
  simp only [bind_ok]
  cases xs[k.val]? <;> rfl

theorem unqueued_loop_spec (c : Http3Engine.Config) {N : Usize}
    (d : fictionet_core.deque.Deque fictionet_engine_http3.Lower N)
    (xs : List fictionet_engine_http3.Lower) (h : DequeProofs.Holds d xs)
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
    (d : fictionet_core.deque.Deque fictionet_engine_http3.Lower N)
    (xs : List fictionet_engine_http3.Lower) (h : DequeProofs.Holds d xs)
    (target : fictionet_engine_http3.Lower) :
    fictionet_engine_http3.unqueued d target = ok (xs.all fun x => !namesSpec c x target) := by
  unfold fictionet_engine_http3.unqueued
  obtain ⟨n, hn, hnv⟩ := DequeProofs.len_spec d xs h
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

/-- The row an identity names, found by position. -/
theorem find_row (h : Core c s a) (w : U64) :
    ∃ rs o, Http3Rows.Holds s.rows rs ∧ a.streamIds = rs.map (·.1.val) ∧
      (rs.map (·.1.val)).Nodup ∧ (∀ id, a.streams id = lookup rs id) ∧
      fictionet_engine_http3.rows.Rows.find fictionet_engine_http3.Row.Insts.CoreMarkerCopy s.rows w = ok o ∧
      match o with
      | none => a.streams w.val = none ∧ w.val ∉ a.streamIds
      | some at_ => ∃ hk : at_.val < rs.length, rs[at_.val].1 = w ∧
          a.streams w.val = some (row rs[at_.val].2) := by
  obtain ⟨rs, hrs, hnd, hids, hst⟩ := h.rowsHeld
  obtain ⟨o, ho, hov⟩ := Http3Rows.find_spec _ s.rows rs hrs w
  refine ⟨rs, o, hrs, hids, hnd, hst, ho, ?_⟩
  have hp : (fun p : U64 × fictionet_engine_http3.Row => p.1 == w) =
      (fun p => p.1.val == w.val) := by
    funext p; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact u64_eq _ _
  rw [hp] at hov
  cases o with
  | none =>
    simp only [Option.map_none] at hov
    have hn := (List.findIdx?_eq_none_iff).mp hov.symm
    refine ⟨?_, ?_⟩
    · rw [hst, lookup, List.find?_eq_none.mpr (fun p hp => by simpa using hn p hp)]; rfl
    · rw [hids, List.mem_map]
      rintro ⟨p, hp, hpw⟩
      have := hn p hp
      simp [hpw] at this
  | some k =>
    simp only [Option.map_some] at hov
    obtain ⟨hk, hkp, hbefore⟩ := (List.findIdx?_eq_some_iff_getElem).mp hov.symm
    have hw : rs[k.val].1 = w := by rw [u64_eq]; simpa using hkp
    refine ⟨hk, hw, ?_⟩
    rw [hst, lookup]
    have hf : rs.find? (fun p => p.1.val == w.val) = some rs[k.val] := by
      rw [List.find?_eq_some_iff_getElem]
      exact ⟨by simpa using hkp, k.val, hk, rfl, fun j hj => by simpa using hbefore j hj⟩
    rw [hf]; rfl

theorem absent_spec (h : Core c s a) (w : U64) :
    Http3.absent s w = ok (decide (a.streams w.val = none)) := by
  obtain ⟨rs, o, _, _, _, _, ho, hm⟩ := find_row h w
  unfold Http3.absent
  rw [ho, bind_ok]
  cases o with
  | none => simp [hm.1]
  | some k =>
    obtain ⟨_, _, hs⟩ := hm
    simp [hs]

end Http3EngineRefines
