module
public import RoutesAddress
import all RoutesAddress
@[expose] public section

/-! # The route table

One theorem per translated function of `RouteTable` in
`engines/ip/src/routes.rs` (`new`, `insert`, `erase`, `longer`, `lookup`), each for
every input, and `table_obligations`: the translated table meets the spec's
`RouteObligations` at capacity `N` (RFC 4632 5.1 longest match; the fixed
table policy).

`Holds t l` says the table `t` holds exactly the routes `l`, in order, each
with a valid prefix: its first `count` rows are `l`. `rowsOf t` reads those
rows as spec routes; it is the observation `RouteOperations.rows`.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core
open RoutesBasic RoutesAddress

namespace RoutesTable

export Library (take_set_succ)

variable {T : Type} {N : Usize}

/-! ## Arrays -/

theorem rows_length (t : fictionet_engine_ip.routes.RouteTable T N) : t.rows.val.length = N.val := t.rows.property

theorem index_eq {α : Type} (a : Std.Array α N) (i : Usize) (h : i.val < a.val.length) :
    Array.index_usize a i = ok a.val[i.val] :=
  eq_ok_of_spec (Array.index_usize_spec a i (by simpa using h))

theorem update_eq {α : Type} (a : Std.Array α N) (i : Usize) (x : α) (h : i.val < a.val.length) :
    Array.update a i x = ok (a.set i x) :=
  eq_ok_of_spec (Array.update_spec a i x (by simpa using h))

/-! ## What a table holds -/

/-- The first `count` rows of a table. -/
def held (t : fictionet_engine_ip.routes.RouteTable T N) : List (Option (fictionet_engine_ip.routes.Route T)) :=
  t.rows.val.take t.count.val

/-- The table holds exactly the routes `l`, in order, each with a valid prefix. -/
def Holds (t : fictionet_engine_ip.routes.RouteTable T N) (l : List (fictionet_engine_ip.routes.Route T)) : Prop :=
  t.count.val ≤ N.val ∧ held t = l.map some ∧ ∀ r ∈ l, RouteValid r

/-- The routes of a table as the spec reads them. -/
def rowsOf (t : fictionet_engine_ip.routes.RouteTable T N) : List (AddressesRoutes.Route T) :=
  ((held t).filterMap id).map specRoute

theorem filterMap_some {α : Type} (l : List α) : (l.map some).filterMap id = l := by
  induction l with
  | nil => rfl
  | cons x xs _ => simp

theorem rowsOf_holds (t : fictionet_engine_ip.routes.RouteTable T N) (l : List (fictionet_engine_ip.routes.Route T)) (h : Holds t l) :
    rowsOf t = l.map specRoute := by
  simp only [rowsOf, h.2.1, filterMap_some]

theorem count_holds (t : fictionet_engine_ip.routes.RouteTable T N) (l : List (fictionet_engine_ip.routes.Route T)) (h : Holds t l) :
    t.count.val = l.length := by
  have e := congrArg List.length h.2.1
  have := h.1
  simp only [held, List.length_take, rows_length, List.length_map] at e
  omega

/-! ## Pure longest match -/

/-- One step of the scan: keep `best` unless `r` covers `a` with a longer prefix. -/
def step (a : fictionet_core.addresses.Address) (best : Option (fictionet_engine_ip.routes.Route T)) (r : fictionet_engine_ip.routes.Route T) :
    Option (fictionet_engine_ip.routes.Route T) :=
  if AddressesRoutes.contains (specPrefix r.prefix) (specAddr a) then
    match best with
    | none => some r
    | some k => if k.prefix.length.val < r.prefix.length.val then some r else best
  else best

/-- The route a scan of `l` keeps for `a`. -/
def pick (l : List (fictionet_engine_ip.routes.Route T)) (a : fictionet_core.addresses.Address) : Option (fictionet_engine_ip.routes.Route T) :=
  l.foldl (step a) none

/-- What a scan of the prefix `p` of the rows has found so far. -/
def Found (a : fictionet_core.addresses.Address) (p : List (fictionet_engine_ip.routes.Route T)) : Option (fictionet_engine_ip.routes.Route T) → Prop
  | none => ∀ r ∈ p, AddressesRoutes.contains (specPrefix r.prefix) (specAddr a) = false
  | some r => r ∈ p ∧ AddressesRoutes.contains (specPrefix r.prefix) (specAddr a) = true ∧
      ∀ o ∈ p, AddressesRoutes.contains (specPrefix o.prefix) (specAddr a) = true →
        o.prefix.length.val ≤ r.prefix.length.val

theorem found_step (a : fictionet_core.addresses.Address) (p : List (fictionet_engine_ip.routes.Route T)) (best : Option (fictionet_engine_ip.routes.Route T))
    (x : fictionet_engine_ip.routes.Route T) (h : Found a p best) : Found a (p ++ [x]) (step a best x) := by
  unfold step
  by_cases hc : AddressesRoutes.contains (specPrefix x.prefix) (specAddr a) = true
  · simp only [hc, ↓reduceIte]
    cases best with
    | none =>
      refine ⟨by simp, hc, ?_⟩
      intro o ho hco
      rcases List.mem_append.mp ho with ho | ho
      · have := h o ho; rw [this] at hco; cases hco
      · simp at ho; subst ho; exact le_refl _
    | some k =>
      obtain ⟨hk, hkc, hmax⟩ := h
      by_cases hl : k.prefix.length.val < x.prefix.length.val
      · simp only [hl, ↓reduceIte]
        refine ⟨by simp, hc, ?_⟩
        intro o ho hco
        rcases List.mem_append.mp ho with ho | ho
        · exact le_trans (hmax o ho hco) (le_of_lt hl)
        · simp at ho; subst ho; exact le_refl _
      · simp only [hl, ↓reduceIte]
        refine ⟨List.mem_append_left _ hk, hkc, ?_⟩
        intro o ho hco
        rcases List.mem_append.mp ho with ho | ho
        · exact hmax o ho hco
        · simp at ho; subst ho; omega
  · have hf : AddressesRoutes.contains (specPrefix x.prefix) (specAddr a) = false := by simpa using hc
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    cases best with
    | none =>
      intro o ho
      rcases List.mem_append.mp ho with ho | ho
      · exact h o ho
      · simp at ho; subst ho; exact hf
    | some k =>
      obtain ⟨hk, hkc, hmax⟩ := h
      refine ⟨List.mem_append_left _ hk, hkc, ?_⟩
      intro o ho hco
      rcases List.mem_append.mp ho with ho | ho
      · exact hmax o ho hco
      · simp at ho; subst ho; rw [hf] at hco; cases hco

theorem found_pick (a : fictionet_core.addresses.Address) (l : List (fictionet_engine_ip.routes.Route T)) : Found a l (pick l a) := by
  unfold pick
  induction l using List.reverseRecOn with
  | nil => intro r hr; cases hr
  | append_singleton p x ih =>
    rw [List.foldl_append]
    exact found_step a p _ x ih

/-- The scan's result is a longest match in the spec's sense (RFC 4632 5.1). -/
theorem pick_longest (a : fictionet_core.addresses.Address) (l : List (fictionet_engine_ip.routes.Route T)) (hv : ∀ r ∈ l, RouteValid r) :
    AddressesRoutes.LongestMatch (l.map specRoute) (specAddr a) ((pick l a).map specRoute) := by
  have hf := found_pick a l
  cases hp : pick l a with
  | none =>
    rw [hp] at hf
    intro r hr
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hr
    exact hf o ho
  | some r =>
    rw [hp] at hf
    obtain ⟨hr, hrc, hmax⟩ := hf
    refine ⟨List.mem_map_of_mem hr, hrc, ?_⟩
    intro other hother hoc
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hother
    show (specPrefix o.prefix).length.val ≤ (specPrefix r.prefix).length.val
    rw [specPrefix_length _ (hv o ho), specPrefix_length _ (hv r hr)]
    exact hmax o ho hoc

/-! ## One theorem per translated function -/

theorem new_closure_spec (copy : core.marker.Copy T)
    (c : fictionet_engine_ip.routes.RouteTable.new.closure T N) (i : Usize) :
    fictionet_engine_ip.routes.RouteTable.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionRoute.call_mut
      copy c i = ok (none, c) := rfl

theorem new_closure_once_spec (copy : core.marker.Copy T)
    (c : fictionet_engine_ip.routes.RouteTable.new.closure T N) (i : Usize) :
    fictionet_engine_ip.routes.RouteTable.new.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionRoute.call_once
      copy c i = ok none := by
  unfold fictionet_engine_ip.routes.RouteTable.new.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionRoute.call_once
  simp only [new_closure_spec, bind_ok]
  rfl

theorem new_spec (copy : core.marker.Copy T) :
    ∃ t, fictionet_engine_ip.routes.RouteTable.new N copy = ok t ∧ t.count = 0#usize := by
  unfold fictionet_engine_ip.routes.RouteTable.new
  have hs := core.array.from_fn.spec N
    (fictionet_engine_ip.routes.RouteTable.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionRoute N copy) ()
    (fun _ _ => True) (fun _ (_ : Option (fictionet_engine_ip.routes.Route T)) => True) trivial
    (fun i g _ _ => by
      simp only [new_closure_spec, spec_ok]; trivial)
  obtain ⟨a, ha, _⟩ := ok_of_spec hs
  exact ⟨{ rows := a, count := 0#usize }, by simp [ha], rfl⟩

theorem new_holds (copy : core.marker.Copy T) :
    ∃ t, fictionet_engine_ip.routes.RouteTable.new N copy = ok t ∧ Holds t [] := by
  obtain ⟨t, ht, hc⟩ := new_spec (N := N) copy
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · rw [hc]; exact Nat.zero_le _
  · simp [held, hc]
  · intro r hr; cases hr

theorem insert_spec (copy : core.marker.Copy T) (t : fictionet_engine_ip.routes.RouteTable T N) (l : List (fictionet_engine_ip.routes.Route T))
    (h : Holds t l) (r : fictionet_engine_ip.routes.Route T) (hr : RouteValid r) :
    ∃ b t', fictionet_engine_ip.routes.RouteTable.insert copy t r = ok (b, t') ∧
      (if l.length < N.val then b = true ∧ Holds t' (l ++ [r]) else b = false ∧ t' = t) := by
  have hcount := count_holds t l h
  unfold fictionet_engine_ip.routes.RouteTable.insert
  by_cases hfull : t.count ≥ N
  · have : ¬ l.length < N.val := by scalar_tac
    refine ⟨false, t, by simp [hfull], ?_⟩
    simp [this]
  · have hlt : t.count.val < N.val := by scalar_tac
    have hl : l.length < N.val := by omega
    have hlen : t.count.val < t.rows.val.length := by rw [rows_length]; exact hlt
    have hadd : t.count.val + 1 ≤ Usize.max := by scalar_tac
    obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (Usize.add_spec (x := t.count) (y := 1#usize)
      (by simpa using hadd))
    refine ⟨true, { rows := t.rows.set t.count (some r), count := c1 }, ?_, ?_⟩
    · simp only [hfull, ↓reduceIte, update_eq t.rows t.count (some r) hlen, bind_ok, hc1]
    · simp only [hl, ↓reduceIte, true_and]
      have hc1' : c1.val = t.count.val + 1 := by simpa using hc1v
      refine ⟨show c1.val ≤ N.val by omega, ?_, ?_⟩
      · simp only [held, Array.set_val_eq, hc1']
        rw [take_set_succ _ _ _ hlen]
        have := h.2.1
        simp only [held] at this
        rw [this]; simp
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact h.2.2 x hx
        · simp at hx; subst hx; exact hr

/-- Row `i` of a held list is route `l[i]`. -/
theorem held_get (t : fictionet_engine_ip.routes.RouteTable T N) (l : List (fictionet_engine_ip.routes.Route T)) (h : Holds t l)
    (i : Nat) (hi : i < l.length) :
    ∃ hr : i < t.rows.val.length, t.rows.val[i] = some l[i] := by
  have hc := count_holds t l h
  have hlen : i < t.rows.val.length := by rw [rows_length]; have := h.1; omega
  refine ⟨hlen, ?_⟩
  have e := congrArg (fun x => x[i]?) h.2.1
  have hic : i < t.count.val := by omega
  simp only [held, List.getElem?_take, List.getElem?_map, hic, ↓reduceIte,
    List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hi] at e
  simpa using e

theorem longer_none (copy : core.marker.Copy T) (best : Option (fictionet_engine_ip.routes.Route T)) (a : fictionet_core.addresses.Address) :
    fictionet_engine_ip.routes.longer copy best none a = ok best := rfl

theorem longer_spec (copy : core.marker.Copy T) (best : Option (fictionet_engine_ip.routes.Route T)) (r : fictionet_engine_ip.routes.Route T)
    (hr : RouteValid r) (a : fictionet_core.addresses.Address) :
    fictionet_engine_ip.routes.longer copy best (some r) a = ok (step a best r) := by
  have hc := contains_spec _ hr a
  unfold step
  cases hcv : AddressesRoutes.contains (specPrefix r.prefix) (specAddr a)
  · simp [fictionet_engine_ip.routes.longer, hc, hcv]
  · cases best with
    | none => simp [fictionet_engine_ip.routes.longer, hc, hcv]
    | some k =>
      by_cases hl : k.prefix.length.val < r.prefix.length.val
      · simp [fictionet_engine_ip.routes.longer, fictionet_core.addresses.Prefix.impl.length, hc, hcv, hl]
      · simp [fictionet_engine_ip.routes.longer, fictionet_core.addresses.Prefix.impl.length, hc, hcv, hl]

theorem lookup_loop_spec (copy : core.marker.Copy T) (t : fictionet_engine_ip.routes.RouteTable T N)
    (l : List (fictionet_engine_ip.routes.Route T)) (h : Holds t l) (a : fictionet_core.addresses.Address) :
    ∀ (k : Nat) (at' : Usize) (best : Option (fictionet_engine_ip.routes.Route T)),
      l.length - at'.val = k → at'.val ≤ l.length → best = pick (l.take at'.val) a →
      fictionet_engine_ip.routes.RouteTable.lookup_loop copy t a best at' = ok (pick l a) := by
  have hc := count_holds t l h
  intro k
  induction k with
  | zero =>
    intro at' best hk hle hb
    have he : at'.val = l.length := by omega
    unfold fictionet_engine_ip.routes.RouteTable.lookup_loop
    have hn : ¬ at' < t.count := by scalar_tac
    simp only [hn, ↓reduceIte]
    rw [hb, he, List.take_length]
  | succ k ih =>
    intro at' best hk hle hb
    have hlt : at'.val < l.length := by omega
    have hcl : at' < t.count := by scalar_tac
    obtain ⟨hr, hget⟩ := held_get t l h at'.val hlt
    have hadd : at'.val + 1 ≤ Usize.max := by scalar_tac
    obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (Usize.add_spec (x := at') (y := 1#usize)
      (by simpa using hadd))
    have ha1' : a1.val = at'.val + 1 := by simpa using ha1v
    have next : fictionet_engine_ip.routes.RouteTable.lookup_loop copy t a best at' =
        fictionet_engine_ip.routes.RouteTable.lookup_loop copy t a (step a best l[at'.val]) a1 := by
      conv_lhs => unfold fictionet_engine_ip.routes.RouteTable.lookup_loop
      simp [hcl, index_eq t.rows at' hr, hget,
        longer_spec copy best _ (h.2.2 _ (List.getElem_mem hlt)), ha1]
    rw [next]
    exact ih a1 (step a best l[at'.val]) (by omega) (by omega) (by
      rw [ha1', hb, List.take_add_one, List.getElem?_eq_getElem hlt]
      simp only [pick, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil])

theorem lookup_spec (copy : core.marker.Copy T) (t : fictionet_engine_ip.routes.RouteTable T N)
    (l : List (fictionet_engine_ip.routes.Route T)) (h : Holds t l) (a : fictionet_core.addresses.Address) :
    fictionet_engine_ip.routes.RouteTable.lookup copy t a = ok (pick l a) := by
  unfold fictionet_engine_ip.routes.RouteTable.lookup
  exact lookup_loop_spec copy t l h a _ 0#usize none rfl (Nat.zero_le _) rfl

/-! ### Erase -/

/-- The rows without row `i`, as `eraseRow` takes them. -/
def dropAt {α : Type} (l : List α) (i : Nat) : List α := l.take i ++ l.drop (i + 1)

theorem dropAt_map (l : List (fictionet_engine_ip.routes.Route T)) (i : Nat) :
    (dropAt l i).map specRoute = AddressesRoutes.eraseRow (l.map specRoute) i := by
  simp [dropAt, AddressesRoutes.eraseRow, List.map_take, List.map_drop]

/-- Where row `i` of the erase loop's rows comes from in the original rows. -/
def src (at' upto i : Nat) : Nat := if i < at' then i else if i < upto then i + 1 else i

/-- The erase loop's rows: row `i` holds original row `src at' upto i`. -/
def Shifted (l : List (fictionet_engine_ip.routes.Route T)) (at' upto : Nat) (a : List (Option (fictionet_engine_ip.routes.Route T))) : Prop :=
  ∀ i, i < l.length → a[i]? = some l[src at' upto i]?

theorem erase_loop_spec (t : fictionet_engine_ip.routes.RouteTable T N) (l : List (fictionet_engine_ip.routes.Route T)) (h : Holds t l)
    (at' : Nat) :
    ∀ (k : Nat) (a : Std.Array (Option (fictionet_engine_ip.routes.Route T)) N) (upto : Usize),
      l.length - upto.val = k → at' ≤ upto.val → upto.val < l.length →
      Shifted l at' upto.val a.val →
      ∃ a' last, fictionet_engine_ip.routes.RouteTable.erase_loop a t.count upto = ok (a', last) ∧
        last.val = l.length - 1 ∧ Shifted l at' (l.length - 1) a'.val := by
  have hc := count_holds t l h
  have hN := h.1
  intro k
  induction k with
  | zero => intro a upto hk _ hlt _; omega
  | succ k ih =>
    intro a upto hk hat hlt hs
    have hadd : upto.val + 1 ≤ Usize.max := by scalar_tac
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := upto) (y := 1#usize)
      (by simpa using hadd))
    have hi1' : i1.val = upto.val + 1 := by simpa using hi1v
    by_cases hmore : upto.val + 1 < l.length
    · have hcl' : i1.val < t.count.val := by omega
      have halen : a.val.length = N.val := a.property
      have hi1a : i1.val < a.val.length := by rw [halen]; omega
      have hto : upto.val < a.val.length := by rw [halen]; omega
      have hget : a.val[i1.val] = some l[upto.val + 1] := by
        have e := hs (upto.val + 1) hmore
        rw [← hi1', List.getElem?_eq_getElem hi1a] at e
        have : src at' upto.val i1.val = upto.val + 1 := by unfold src; split_ifs <;> omega
        rw [this, List.getElem?_eq_getElem (by omega)] at e
        simpa [hi1'] using e
      have next : fictionet_engine_ip.routes.RouteTable.erase_loop a t.count upto =
          fictionet_engine_ip.routes.RouteTable.erase_loop (a.set upto a.val[i1.val]) t.count i1 := by
        conv_lhs => unfold fictionet_engine_ip.routes.RouteTable.erase_loop
        simp [hi1, hcl', index_eq a i1 hi1a, update_eq a upto _ hto]
      rw [next]
      have hs' : Shifted l at' i1.val (a.set upto a.val[i1.val]).val := by
        intro i hi
        rw [Array.set_val_eq, List.getElem?_set]
        by_cases hit : upto.val = i
        · subst hit
          have : src at' (upto.val + 1) upto.val = upto.val + 1 := by
            unfold src; split_ifs <;> omega
          have hget2 : a.val[upto.val + 1]'(by omega) = some l[upto.val + 1] := by
            simpa [hi1'] using hget
          simp only [↓reduceIte, hto, hi1', this, List.getElem?_eq_getElem hmore, hget2]
        · have : src at' upto.val i = src at' (upto.val + 1) i := by
            unfold src; split_ifs <;> omega
          simp only [hit, ↓reduceIte, hs i hi, hi1', this]
      obtain ⟨a', last, he, hlast, hsh⟩ := ih (a.set upto a.val[i1.val]) i1 (by omega) (by omega)
        (by omega) hs'
      exact ⟨a', last, he, hlast, hsh⟩
    · have hn' : ¬ i1.val < t.count.val := by omega
      refine ⟨a, upto, ?_, by omega, ?_⟩
      · unfold fictionet_engine_ip.routes.RouteTable.erase_loop
        simp [hi1, hn']
      · have : upto.val = l.length - 1 := by omega
        rw [← this]; exact hs

theorem dropAt_getElem? {α : Type} (l : List α) (at' i : Nat) :
    (dropAt l at')[i]? = if i < at' then l[i]? else l[i + 1]? := by
  unfold dropAt
  rw [List.getElem?_append]
  by_cases hi : i < at'
  · by_cases hl : i < l.length
    · simp [hi, show i < min at' l.length by omega]
    · simp [hi, List.getElem?_drop, show ¬ i < min at' l.length by omega,
        List.getElem?_eq_none (show l.length ≤ i by omega)]
      omega
  · by_cases hl : at' ≤ l.length
    · simp [hi, show ¬ i < min at' l.length by omega, List.getElem?_drop]
      congr 1; omega
    · simp [hi, show ¬ i < min at' l.length by omega, List.getElem?_drop]
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem erase_spec (copy : core.marker.Copy T) (t : fictionet_engine_ip.routes.RouteTable T N)
    (l : List (fictionet_engine_ip.routes.Route T)) (h : Holds t l) (at' : Usize) :
    ∃ t', fictionet_engine_ip.routes.RouteTable.erase copy t at' = ok t' ∧ Holds t' (dropAt l at'.val) := by
  have hc := count_holds t l h
  have hN := h.1
  unfold fictionet_engine_ip.routes.RouteTable.erase
  by_cases hout : at' ≥ t.count
  · refine ⟨t, by simp [hout], ?_⟩
    have : dropAt l at'.val = l := by
      unfold dropAt
      rw [List.take_of_length_le (by scalar_tac), List.drop_of_length_le (by scalar_tac)]
      simp
    rw [this]; exact h
  · have hlt : at'.val < l.length := by scalar_tac
    have hs0 : Shifted l at'.val at'.val t.rows.val := by
      intro i hi
      obtain ⟨hr, hget⟩ := held_get t l h i hi
      have : src at'.val at'.val i = i := by unfold src; split_ifs <;> omega
      rw [this, List.getElem?_eq_getElem hr, hget, List.getElem?_eq_getElem hi]
    obtain ⟨a', last, he, hlast, hsh⟩ :=
      erase_loop_spec t l h at'.val _ t.rows at' rfl (le_refl _) hlt hs0
    have halen : a'.val.length = N.val := a'.property
    have hto : last.val < a'.val.length := by rw [halen]; omega
    refine ⟨{ rows := a'.set last none, count := last }, ?_, ?_, ?_, ?_⟩
    · simp [hout, he, update_eq a' last none hto]
    · show last.val ≤ N.val; omega
    · apply List.ext_getElem?
      intro i
      simp only [held, Array.set_val_eq, List.getElem?_take, List.getElem?_map, dropAt_getElem?]
      by_cases hi : i < last.val
      · have hne : last.val ≠ i := by omega
        simp only [hi, ↓reduceIte, List.getElem?_set_ne hne, hsh i (by omega)]
        unfold src
        by_cases hia : i < at'.val
        · simp only [hia, ↓reduceIte, List.getElem?_eq_getElem (show i < l.length by omega),
            Option.map_some]
        · simp only [hia, ↓reduceIte, show i < l.length - 1 by omega,
            List.getElem?_eq_getElem (show i + 1 < l.length by omega), Option.map_some]
      · simp only [hi, ↓reduceIte]
        by_cases hia : i < at'.val
        · omega
        · simp only [hia, ↓reduceIte, List.getElem?_eq_none (show l.length ≤ i + 1 by omega),
            Option.map_none]
    · intro r hr
      apply h.2.2
      unfold dropAt at hr
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_of_mem_take hr
      · exact List.mem_of_mem_drop hr

/-! ## The route obligations

The spec's `RouteOperations` act on a state that holds a table: the table
itself, or a router (`RoutesRouter`). `Lens S T N` says how a state shows its
table (`get`), takes a new one (`put`, the field update a Rust `&mut`
method makes) and is made around a new table (`init`). The operations call
the translated table functions on that table. Spec routes and indices are
given to them as they are; an index past `usize` is read as the largest
one, past every row, which `erase` leaves alone. -/

/-- How a state holds a route table. -/
structure Lens (S T : Type) (N : Usize) where
  get : S → fictionet_engine_ip.routes.RouteTable T N
  put : S → fictionet_engine_ip.routes.RouteTable T N → S
  init : fictionet_engine_ip.routes.RouteTable T N → S
  get_put : ∀ s t, get (put s t) = t
  get_init : ∀ t, get (init t) = t

/-- The table on its own. -/
def tableLens (T : Type) (N : Usize) : Lens (fictionet_engine_ip.routes.RouteTable T N) T N where
  get t := t
  put _ t := t
  init t := t
  get_put _ _ := rfl
  get_init _ := rfl

variable {S : Type}

/-- The spec's route operations on the table a state holds. -/
noncomputable def opsOn (L : Lens S T N) : AddressesRoutes.RouteOperations S T where
  create := toExcept (do
    let t ← fictionet_engine_ip.routes.RouteTable.new N (copy T)
    ok (L.init t))
  rows s := rowsOf (L.get s)
  lookup s a := toExcept (do
    let r ← fictionet_engine_ip.routes.RouteTable.lookup (copy T) (L.get s) (codeAddr a)
    ok (r.map specRoute))
  insert s r := toExcept (do
    let (b, t) ← fictionet_engine_ip.routes.RouteTable.insert (copy T) (L.get s) (codeRoute r)
    ok (b, L.put s t))
  erase s i := toExcept (do
    let t ← fictionet_engine_ip.routes.RouteTable.erase (copy T) (L.get s) (usizeOf i)
    ok (L.put s t))

/-- Every state the spec's operations reach holds a table of valid fictionet_engine_ip.routes. -/
theorem reachable_holds (L : Lens S T N) (s : S)
    (hs : AddressesRoutes.Reachable (opsOn L) s) : ∃ l, Holds (L.get s) l := by
  induction hs with
  | create s hc =>
    obtain ⟨t, ht, hh⟩ := new_holds (N := N) (copy T)
    simp only [opsOn, ht, bind_ok, toExcept_ok] at hc
    rw [← Except.ok.inj hc, L.get_init]
    exact ⟨[], hh⟩
  | insert s row success next _ hins ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨b, t', he, hr⟩ := insert_spec (copy T) (L.get s) l hl (codeRoute row)
      (codeRoute_valid row)
    simp only [opsOn, he, bind_ok] at hins
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj hins)
    rw [L.get_put]
    split at hr
    · exact ⟨_, hr.2⟩
    · rw [hr.2]; exact ⟨l, hl⟩
  | erase s index next _ her ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨t', he, hh⟩ := erase_spec (copy T) (L.get s) l hl (usizeOf index)
    simp only [opsOn, he, bind_ok, toExcept_ok] at her
    rw [← Except.ok.inj her, L.get_put]
    exact ⟨_, hh⟩

/-- The translated lookup on a table holding `l`: a longest match (RFC 4632 5.1). -/
theorem ops_lookup (L : Lens S T N) (s : S) (l : List (fictionet_engine_ip.routes.Route T)) (hl : Holds (L.get s) l)
    (destination : AddressesRoutes.Address) :
    (opsOn L).lookup s destination = .ok ((pick l (codeAddr destination)).map specRoute) ∧
      AddressesRoutes.LongestMatch ((opsOn L).rows s) destination
        ((pick l (codeAddr destination)).map specRoute) := by
  refine ⟨by simp [opsOn, lookup_spec (copy T) (L.get s) l hl], ?_⟩
  show AddressesRoutes.LongestMatch (rowsOf (L.get s)) destination _
  rw [rowsOf_holds _ l hl]
  have := pick_longest (codeAddr destination) l hl.2.2
  rwa [specAddr_codeAddr] at this

/-- The translated route table meets the spec's route obligations at
capacity `N`, whatever state holds it: it starts empty, never holds more
than `N` routes, looks up a longest match (RFC 4632 5.1), appends or refuses
unchanged, and erases by index keeping the order of the rest. -/
theorem obligations_on (L : Lens S T N) : AddressesRoutes.RouteObligations N.val (opsOn L) where
  initialized := by
    obtain ⟨t, ht, hh⟩ := new_holds (N := N) (copy T)
    refine ⟨L.init t, by simp [opsOn, ht], ?_⟩
    show rowsOf (L.get (L.init t)) = []
    rw [L.get_init, rowsOf_holds t [] hh]; rfl
  bounded := by
    intro s hs
    obtain ⟨l, hl⟩ := reachable_holds L s hs
    show (rowsOf (L.get s)).length ≤ N.val
    rw [rowsOf_holds _ l hl, List.length_map, ← count_holds _ l hl]
    exact hl.1
  lookup := by
    intro s hs destination
    obtain ⟨l, hl⟩ := reachable_holds L s hs
    exact ⟨_, ops_lookup L s l hl destination⟩
  insert := by
    intro s hs row
    obtain ⟨l, hl⟩ := reachable_holds L s hs
    obtain ⟨b, t', he, hr⟩ := insert_spec (copy T) (L.get s) l hl (codeRoute row)
      (codeRoute_valid row)
    refine ⟨b, L.put s t', by simp [opsOn, he], ?_⟩
    show AddressesRoutes.InsertResult N.val (rowsOf (L.get s)) row b (rowsOf (L.get (L.put s t')))
    unfold AddressesRoutes.InsertResult
    rw [L.get_put, rowsOf_holds _ l hl, List.length_map]
    split at hr
    · rename_i hlt
      simp only [hlt, ↓reduceIte, rowsOf_holds t' _ hr.2, List.map_append, List.map_cons,
        List.map_nil, specRoute_codeRoute]
      exact ⟨hr.1, trivial⟩
    · rename_i hlt
      simp only [hlt, ↓reduceIte, hr.2, rowsOf_holds _ l hl]
      exact ⟨hr.1, trivial⟩
  erase := by
    intro s hs index
    obtain ⟨l, hl⟩ := reachable_holds L s hs
    obtain ⟨t', he, hh⟩ := erase_spec (copy T) (L.get s) l hl (usizeOf index)
    refine ⟨L.put s t', by simp [opsOn, he], ?_⟩
    show rowsOf (L.get (L.put s t')) = AddressesRoutes.eraseRow (rowsOf (L.get s)) index
    rw [L.get_put, rowsOf_holds t' _ hh, rowsOf_holds _ l hl, dropAt_map, usizeOf_val]
    have hc := count_holds _ l hl
    have hN := hl.1
    by_cases hi : index ≤ Usize.max
    · rw [Nat.min_eq_left hi]
    · have hmax : N.val ≤ Usize.max := by scalar_tac
      have hge : (l.map specRoute).length ≤ min index Usize.max := by simp; omega
      have hge2 : (l.map specRoute).length ≤ index := by simp; omega
      unfold AddressesRoutes.eraseRow
      rw [List.take_of_length_le hge, List.drop_of_length_le (by omega),
        List.take_of_length_le hge2, List.drop_of_length_le (by omega)]

/-- The route table on its own meets `RouteObligations` at capacity `N`. -/
theorem table_obligations : AddressesRoutes.RouteObligations N.val (opsOn (tableLens T N)) :=
  obligations_on (tableLens T N)

end RoutesTable
