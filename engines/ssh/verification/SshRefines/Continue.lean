import SshRefines.Auth

/-! # The methods that can continue (RFC 4252 sections 4, 5.1)

`SshSpec.canContinue` lists, without repeats and in plan order, the methods
some plan still requires: each plan less the completed methods as a
multiset (`SshSpec.remaining`), joined, deduplicated. The Rust
`can_continue` walks each plan once and keeps an occurrence of a method
once the plan has already shown as many of that method as were completed
(`kept`). It adds each kept method to a three-slot `Methods` list unless it
is listed (`addAll`).

- `remaining_kept`: a plan less a multiset of completed methods is the plan
  with each name's first occurrences, as many as were completed, left out.
- `eraseDups_addAll`: `List.eraseDups` is adding each element unless it is
  already listed.
- `has_spec`, `add_spec`: `Methods::has` and `Methods::add` over the listed
  names; the three slots never run out, since a list without repeats of
  three methods holds every method.
- `can_continue_spec`: `can_continue` is `SshSpec.canContinue` of the view,
  given that the plans fit in memory (`PlansFit`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open View

variable {B N M A W : Type}

/-! ## The plan walk on names -/

/-- A plan's names, each name's first `d x` occurrences left out. -/
def kept : List Ssh.Bytes → (Ssh.Bytes → Nat) → List Ssh.Bytes
  | [], _ => []
  | x :: r, d => (if d x = 0 then [x] else []) ++ kept r (Function.update d x (d x - 1))

theorem kept_zero (p : List Ssh.Bytes) : kept p (fun _ => 0) = p := by
  induction p with
  | nil => rfl
  | cons x r ih =>
    have same : Function.update (fun _ : Ssh.Bytes => 0) x (0 - 1) = fun _ => 0 := by
      funext y
      by_cases h : y = x <;> simp [Function.update, h]
    simp only [kept, ↓reduceIte, same, ih]
    rfl

theorem kept_erase (p : List Ssh.Bytes) (a : Ssh.Bytes) :
    ∀ d, kept (p.erase a) d = kept p (Function.update d a (d a + 1)) := by
  induction p with
  | nil => intro d; rfl
  | cons x r ih =>
    intro d
    by_cases h : x = a
    · subst h
      rw [List.erase_cons_head]
      simp only [kept, Function.update_self, Nat.add_one_ne_zero, ↓reduceIte, List.nil_append,
        Nat.add_sub_cancel, Function.update_idem, Function.update_eq_self]
    · have tail : (x :: r).erase a = x :: r.erase a := by
        rw [List.erase_cons_tail]
        simpa using h
      rw [tail]
      have dx : Function.update d a (d a + 1) x = d x := Function.update_of_ne h _ _
      simp only [kept, dx]
      congr 1
      rw [ih]
      have da : Function.update d x (d x - 1) a = d a := Function.update_of_ne (Ne.symm h) _ _
      rw [da, Function.update_comm (Ne.symm h)]

/-- RFC 4252 section 5.1: a plan less the completed methods, as a multiset,
is the plan with each name's first occurrences left out, as many as were
completed. -/
theorem remaining_kept (p c : List Ssh.Bytes) :
    SshSpec.remaining p c = kept p (fun x => c.count x) := by
  induction c generalizing p with
  | nil =>
    have zero : (fun x : Ssh.Bytes => ([] : List Ssh.Bytes).count x) = fun _ => 0 := by
      funext x; simp
    rw [zero, kept_zero]
    rfl
  | cons a c ih =>
    have step : SshSpec.remaining p (a :: c) = SshSpec.remaining (p.erase a) c := rfl
    rw [step, ih, kept_erase]
    congr 1
    funext x
    by_cases h : x = a
    · subst h; simp
    · simp [Function.update_of_ne h, Ne.symm h]

theorem mem_kept {x : Ssh.Bytes} : ∀ {p : List Ssh.Bytes} {d}, x ∈ kept p d → x ∈ p
  | [], _, h => by simp [kept] at h
  | y :: r, d, h => by
    simp only [kept, List.mem_append] at h
    rcases h with h | h
    · split at h
      · simp at h; simp [h]
      · simp at h
    · exact List.mem_cons_of_mem _ (mem_kept h)

/-- Each name added unless it is listed already. -/
def addAll (acc : List Ssh.Bytes) : List Ssh.Bytes → List Ssh.Bytes
  | [] => acc
  | x :: r => addAll (if x ∈ acc then acc else acc ++ [x]) r

theorem addAll_append (acc xs ys : List Ssh.Bytes) :
    addAll acc (xs ++ ys) = addAll (addAll acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x r ih => exact ih _

theorem addAll_loop (xs acc : List Ssh.Bytes) :
    addAll acc xs = List.eraseDupsBy.loop (· == ·) xs acc.reverse := by
  induction xs generalizing acc with
  | nil => simp [addAll, List.eraseDupsBy.loop]
  | cons x r ih =>
    rw [List.eraseDupsBy.loop]
    by_cases hx : x ∈ acc
    · have any : acc.reverse.any (fun b => x == b) = true := by
        rw [List.any_eq_true]
        exact ⟨x, List.mem_reverse.mpr hx, by simp⟩
      simp only [addAll, hx, ↓reduceIte]
      rw [any, ih]
    · have any : acc.reverse.any (fun b => x == b) = false := by
        rw [Bool.eq_false_iff]
        intro e
        obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp e
        have : x = y := by simpa using hxy
        subst this
        exact hx (List.mem_reverse.mp hy)
      simp only [addAll, hx, ↓reduceIte]
      rw [any, ih]
      simp

/-- `List.eraseDups` keeps first occurrences: each name added unless it is
listed already. -/
theorem eraseDups_addAll (xs : List Ssh.Bytes) : xs.eraseDups = addAll [] xs := by
  rw [addAll_loop]
  rfl

/-! ## `Methods` -/

/-- The place of a method among `[Publickey, Password, Hostbased]`. -/
def place : types.Method → Nat
  | .Publickey => 0
  | .Password => 1
  | .Hostbased => 2

theorem index_spec (k : types.Method) : ∃ u : Usize, auth.index k = ok u ∧ u.val = place k := by
  cases k <;> exact ⟨_, rfl, rfl⟩

theorem place_lt (k : types.Method) : place k < 3 := by cases k <;> decide

theorem place_inj {a b : types.Method} (h : place a = place b) : a = b := by
  cases a <;> cases b <;> simp_all [place]


instance : DecidableEq types.Method := fun a b =>
  decidable_of_iff (place a = place b) ⟨place_inj, fun h => h ▸ rfl⟩

/-- A `Methods` value lists at most three methods, none twice. -/
def MethodsWf (ms : types.Methods) : Prop :=
  ms.len.val ≤ 3 ∧ (ms.names.val.take ms.len.val).Nodup

theorem names_length (ms : types.Methods) : ms.names.val.length = 3 := ms.names.property

theorem has_loop_spec (ms : types.Methods) (wf : ms.len.val ≤ 3) (k : types.Method) :
    ∀ (n : Nat) (pos : Usize), ms.len.val - pos.val = n → pos.val ≤ ms.len.val →
      auth.Methods.has_loop ms k pos =
        ok (decide (k ∈ (ms.names.val.take ms.len.val).drop pos.val)) := by
  intro n
  induction n with
  | zero =>
    intro pos hn hp
    rw [auth.Methods.has_loop]
    have stop : ¬ pos < ms.len := by scalar_tac
    simp only [stop, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]
    simp
  | succ n ih =>
    intro pos hn hp
    rw [auth.Methods.has_loop]
    have hlt : pos < ms.len := by scalar_tac
    have h3 : pos < 3#usize := by scalar_tac
    have len3 := names_length ms
    have hpx : pos.val < ms.names.val.length := by omega
    have get : Array.index_usize ms.names pos = ok ms.names.val[pos.val] := by
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Array.index_usize_spec ms.names pos hpx)
      rw [hx, hxv]
    have split : (ms.names.val.take ms.len.val).drop pos.val =
        ms.names.val[pos.val] :: (ms.names.val.take ms.len.val).drop (pos.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]
      simp
    obtain ⟨r, hr, hriff⟩ := method_eq_spec ms.names.val[pos.val] k
    simp only [hlt, h3, ↓reduceIte, get, bind_ok, hr]
    cases r with
    | true =>
      have same := hriff.mp rfl
      rw [split]
      simp [same]
    | false =>
      have other : ms.names.val[pos.val] ≠ k := fun e => by simpa using hriff.mpr e
      obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize)
        (by scalar_tac))
      have one : (1#usize).val = 1 := rfl
      rw [one] at hp1v
      simp only [Bool.false_eq_true, ↓reduceIte, hp1, bind_ok]
      rw [ih p1 (by omega) (by omega), split, hp1v]
      simp [Ne.symm other]

/-- `Methods::has`: whether the method's name is listed. -/
theorem has_spec (ms : types.Methods) (wf : ms.len.val ≤ 3) (k : types.Method) :
    auth.Methods.has ms k = ok (decide (method k ∈ methods ms)) := by
  unfold auth.Methods.has
  rw [has_loop_spec ms wf k _ 0#usize rfl (by simp)]
  simp only [methods]
  congr 1
  apply decide_eq_decide.mpr
  show _ ↔ _
  constructor
  · intro h; exact List.mem_map.mpr ⟨k, h, rfl⟩
  · intro h
    obtain ⟨j, hj, e⟩ := List.mem_map.mp h
    rw [method_inj.mp e] at hj
    exact hj

/-- Three methods, none twice, are every method. -/
theorem all_three (l : List types.Method) (len : l.length = 3) (nd : l.Nodup)
    (k : types.Method) : k ∈ l := by
  match l, len with
  | [a, b, c], _ =>
    cases a <;> cases b <;> cases c <;> cases k <;> simp_all

/-- `Methods::add` lists a method's name after the others unless it is
listed already. -/
theorem add_spec (ms : types.Methods) (wf : MethodsWf ms) (k : types.Method) :
    ∃ ms', auth.Methods.add ms k = ok ms' ∧ MethodsWf ms' ∧
      methods ms' = if method k ∈ methods ms then methods ms else methods ms ++ [method k] := by
  unfold auth.Methods.add
  rw [has_spec ms wf.1 k]
  by_cases inn : method k ∈ methods ms
  · simp only [inn, decide_true, bind_ok, ↓reduceIte]
    exact ⟨ms, rfl, wf, rfl⟩
  · simp only [inn, decide_false, bind_ok, Bool.false_eq_true, ↓reduceIte]
    have len3 := names_length ms
    have notIn : k ∉ ms.names.val.take ms.len.val := fun h =>
      inn (List.mem_map.mpr ⟨k, h, rfl⟩)
    by_cases room : ms.len < 3#usize
    · have hlt : ms.len.val < 3 := by scalar_tac
      obtain ⟨a, ha, hav⟩ := ok_of_spec (Array.update_spec ms.names ms.len k (by show ms.len.val < ms.names.val.length; omega))
      obtain ⟨l1, hl1, hl1v⟩ := ok_of_spec (Usize.add_spec (x := ms.len) (y := 1#usize)
        (by scalar_tac))
      have one : (1#usize).val = 1 := rfl
      rw [one] at hl1v
      simp only [room, ↓reduceIte, ha, bind_ok, hl1]
      have take : a.val.take l1.val = ms.names.val.take ms.len.val ++ [k] := by
        rw [hav, hl1v, Array.set_val_eq, List.take_add_one, List.take_set_of_le (le_refl _),
          List.getElem?_set_self (by omega)]
        rfl
      refine ⟨_, rfl, ⟨show l1.val ≤ 3 by omega, ?_⟩, ?_⟩
      · show (a.val.take l1.val).Nodup
        rw [take, List.nodup_append]
        refine ⟨wf.2, List.nodup_singleton k, fun x hx y hy e => notIn ?_⟩
        rw [List.mem_singleton] at hy
        rw [← hy, ← e]
        exact hx
      · simp only [methods]
        rw [take, List.map_append]
        rfl
    · exfalso
      have h3 : ms.len.val = 3 := by have := wf.1; scalar_tac
      have whole : ms.names.val.take ms.len.val = ms.names.val := by
        rw [h3]; exact List.take_of_length_le (by omega)
      rw [whole] at notIn
      have nd := wf.2
      rw [whole] at nd
      exact notIn (all_three _ len3 nd k)

/-! ## `can_continue` -/

/-- The count a three-slot array holds for a method. -/
def at3 (a : Array Usize 3#usize) (k : types.Method) : Nat :=
  ((a.val[place k]?).map (·.val)).getD 0

theorem at3_get (a : Array Usize 3#usize) (k : types.Method) (h : place k < a.val.length) :
    at3 a k = (a.val[place k]'h).val := by
  simp [at3, List.getElem?_eq_getElem h]

theorem array_length (a : Array Usize 3#usize) : a.val.length = 3 := a.property

theorem inner_spec (done : Array Usize 3#usize) (plan : alloc.vec.Vec types.Method) :
    ∀ (n : Nat) (out : types.Methods) (seen : Array Usize 3#usize) (i : Usize)
      (d : Ssh.Bytes → Nat),
      plan.val.length - i.val = n → i.val ≤ plan.val.length → MethodsWf out →
      (∀ k, at3 seen k ≤ i.val) → (∀ k, d (method k) = at3 done k - at3 seen k) →
      ∃ out', auth.Ssh.can_continue_loop0_loop0 done out plan seen i = ok out' ∧
        MethodsWf out' ∧
        methods out' = addAll (methods out) (kept ((plan.val.drop i.val).map method) d) := by
  intro n
  induction n with
  | zero =>
    intro out seen i d hn hi wf _ _
    rw [auth.Ssh.can_continue_loop0_loop0]
    have stop : ¬ i < alloc.vec.Vec.len plan := by
      have := alloc.vec.Vec.len_val plan
      scalar_tac
    simp only [stop, ↓reduceIte]
    refine ⟨out, rfl, wf, ?_⟩
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ n ih =>
    intro out seen i d hn hi wf seenLe need
    rw [auth.Ssh.can_continue_loop0_loop0]
    have hix : i.val < plan.val.length := by omega
    have go : i < alloc.vec.Vec.len plan := by
      have := alloc.vec.Vec.len_val plan
      scalar_tac
    have plen := plan.property
    have get : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice types.Method) plan i =
        ok plan.val[i.val] := by
      rw [alloc.vec.Vec.index_slice_index]
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (alloc.vec.Vec.index_usize_spec plan i hix)
      rw [hx]; exact congrArg ok hxv
    set mm := plan.val[i.val] with hmm
    obtain ⟨u, hu, huv⟩ := index_spec mm
    have hpl := place_lt mm
    have sl := array_length seen
    have dl := array_length done
    have gs : Array.index_usize seen u = ok (seen.val[place mm]'(by omega)) := by
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Array.index_usize_spec seen u (by
        show u.val < seen.val.length; omega))
      rw [hx, hxv]
      congr 1
      simp only [huv]
    have gd : Array.index_usize done u = ok (done.val[place mm]'(by omega)) := by
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Array.index_usize_spec done u (by
        show u.val < done.val.length; omega))
      rw [hx, hxv]
      congr 1
      simp only [huv]
    have es : at3 seen mm = (seen.val[place mm]'(by omega)).val := at3_get seen mm (by omega)
    have ed : at3 done mm = (done.val[place mm]'(by omega)).val := at3_get done mm (by omega)
    have bound := seenLe mm
    obtain ⟨s1, hs1, hs1v⟩ := ok_of_spec (Usize.add_spec
      (x := seen.val[place mm]'(by omega)) (y := 1#usize) (by scalar_tac))
    have one : (1#usize).val = 1 := rfl
    rw [one] at hs1v
    obtain ⟨a, ha, hav⟩ := ok_of_spec (Array.update_spec seen u s1 (by
      show u.val < seen.val.length; omega))
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
      (by scalar_tac))
    rw [one] at hi1v
    have split : (plan.val.drop i.val).map method =
        method mm :: (plan.val.drop (i.val + 1)).map method := by
      rw [List.drop_eq_getElem_cons hix]
      rfl
    -- The new counts.
    have aGet : ∀ k, at3 a k = if k = mm then at3 seen k + 1 else at3 seen k := by
      intro k
      have hk := place_lt k
      rw [at3_get a k (by rw [array_length]; exact hk), at3_get seen k (by omega)]
      simp only [hav, Array.set_val_eq]
      by_cases e : k = mm
      · subst e
        simp only [huv, List.getElem_set_self, ↓reduceIte]
        rw [hs1v]
      · have ne : u.val ≠ place k := by
          rw [huv]; exact fun h => e (place_inj h.symm)
        simp only [e, ↓reduceIte]
        rw [List.getElem_set_ne ne]
    have seenLe' : ∀ k, at3 a k ≤ i1.val := by
      intro k
      rw [aGet k, hi1v]
      split
      · have := seenLe k; omega
      · have := seenLe k; omega
    have need' : ∀ k, Function.update d (method mm) (d (method mm) - 1) (method k) =
        at3 done k - at3 a k := by
      intro k
      rw [aGet k]
      by_cases e : k = mm
      · subst e
        simp only [Function.update_self, ↓reduceIte, need mm]
        omega
      · have ne : method k ≠ method mm := fun h => e (method_inj.mp h)
        simp only [Function.update_of_ne ne, e, ↓reduceIte, need k]
    simp only [go, ↓reduceIte, get, bind_ok, hu, gs, gd]
    by_cases ge : seen.val[place mm]'(by omega) ≥ done.val[place mm]'(by omega)
    · obtain ⟨o1, ho1, wf1, ho1v⟩ := add_spec out wf mm
      simp only [ge, ↓reduceIte, ho1, bind_ok, hs1, ha, hi1]
      obtain ⟨out', h, wf', v⟩ := ih o1 a i1 _ (by omega) (by omega) wf1 seenLe' need'
      refine ⟨out', h, wf', ?_⟩
      have zero : d (method mm) = 0 := by rw [need mm, es, ed]; scalar_tac
      rw [v, ho1v, split, hi1v]
      simp only [kept, zero, ↓reduceIte, List.singleton_append, addAll]
    · simp only [ge, ↓reduceIte, bind_ok, hs1, ha, hi1]
      obtain ⟨out', h, wf', v⟩ := ih out a i1 _ (by omega) (by omega) wf seenLe' need'
      refine ⟨out', h, wf', ?_⟩
      have pos : d (method mm) ≠ 0 := by rw [need mm, es, ed]; scalar_tac
      rw [v, split, hi1v]
      simp only [kept]
      simp only [pos, ↓reduceIte, List.nil_append]

theorem outer_spec (plans : Slice (alloc.vec.Vec types.Method)) (done : Array Usize 3#usize)
    (d : Ssh.Bytes → Nat) (need : ∀ k, d (method k) = at3 done k) :
    ∀ (n : Nat) (out : types.Methods) (pos : Usize),
      plans.val.length - pos.val = n → pos.val ≤ plans.val.length → MethodsWf out →
      ∃ out', auth.Ssh.can_continue_loop0 plans done out pos = ok out' ∧ MethodsWf out' ∧
        methods out' = addAll (methods out)
          ((plans.val.drop pos.val).map fun p => kept (p.val.map method) d).flatten := by
  intro n
  induction n with
  | zero =>
    intro out pos hn hp wf
    rw [auth.Ssh.can_continue_loop0]
    have stop : ¬ pos < Slice.len plans := by
      have : (Slice.len plans).val = plans.val.length := Slice.len_val plans
      scalar_tac
    simp only [stop, ↓reduceIte]
    refine ⟨out, rfl, wf, ?_⟩
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ n ih =>
    intro out pos hn hp wf
    rw [auth.Ssh.can_continue_loop0]
    have hpx : pos.val < plans.val.length := by omega
    have go : pos < Slice.len plans := by
      have : (Slice.len plans).val = plans.val.length := Slice.len_val plans
      scalar_tac
    have len := plans.property
    have get : Slice.index_usize plans pos = ok plans.val[pos.val] := by
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec plans pos (by scalar_tac))
      rw [hx]
      congr 1
    have zeros : ∀ k, at3 (Array.repeat 3#usize 0#usize) k = 0 := by
      intro k
      have := place_lt k
      simp only [at3, Array.repeat_val]
      rw [List.getElem?_replicate]
      simp only [show place k < (3#usize).val from this, ↓reduceIte]
      rfl
    obtain ⟨o1, h1, wf1, v1⟩ := inner_spec done plans.val[pos.val] _ out
      (Array.repeat 3#usize 0#usize) 0#usize d rfl (by simp) wf (fun k => by rw [zeros k]; simp)
      (fun k => by rw [zeros k, need k]; rfl)
    obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize)
      (by scalar_tac))
    have one : (1#usize).val = 1 := rfl
    rw [one] at hp1v
    simp only [go, ↓reduceIte, get, bind_ok, h1, hp1]
    obtain ⟨out', h, wf', v⟩ := ih o1 p1 (by omega) (by omega) wf1
    refine ⟨out', h, wf', ?_⟩
    rw [v, v1, hp1v, List.drop_eq_getElem_cons hpx, List.map_cons, List.flatten_cons,
      addAll_append]
    rfl

theorem name_not_none (k : types.Method) : method k ≠ SshSpec.«name» "none" := by
  cases k <;> decide

/-- RFC 4252 sections 4, 5.1: `can_continue` is `SshSpec.canContinue` of
the view: the methods some plan still requires, each once, in plan order. -/
theorem can_continue_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (laws : Laws bi wi ai m c s.world)
    (fits : PlansFit c (m.bytes s.auth.user) (m.bytes s.auth.service)) :
    ∃ ms, auth.Ssh.can_continue bi wi ai s = ok ms ∧ MethodsWf ms ∧
      methods ms = SshSpec.canContinue c (authentication m s.auth) := by
  obtain ⟨ps, hps, hpsv⟩ := laws.plans s.auth.user s.auth.service fits.1 fits.2
  obtain ⟨d0, hd0, hd0v⟩ := count_spec (alloc.vec.Vec.deref s.auth.completed) .Publickey
  obtain ⟨d1, hd1, hd1v⟩ := count_spec (alloc.vec.Vec.deref s.auth.completed) .Password
  obtain ⟨d2, hd2, hd2v⟩ := count_spec (alloc.vec.Vec.deref s.auth.completed) .Hostbased
  rw [deref_val] at hd0v hd1v hd2v
  set done := Array.make 3#usize [d0, d1, d2] with hdone
  let d : Ssh.Bytes → Nat := fun x => (s.auth.completed.val.map method).count x
  have need : ∀ k, d (method k) = at3 done k := by
    intro k
    cases k <;> simp [d, at3, place, hdone, Array.make_val, hd0v, hd1v, hd2v]
  have empty : auth.Methods.empty = ok ⟨Array.repeat 3#usize .Publickey, 0#usize⟩ := rfl
  have wf0 : MethodsWf ⟨Array.repeat 3#usize .Publickey, 0#usize⟩ := ⟨by simp, by simp⟩
  obtain ⟨out, h, wf, v⟩ := outer_spec ps done d need _ _ 0#usize rfl (by simp) wf0
  refine ⟨out, ?_, wf, ?_⟩
  · unfold auth.Ssh.can_continue
    simp only [hps, bind_ok, hd0, hd1, hd2, empty]
    exact h
  · rw [v]
    simp only [SshSpec.canContinue, authentication, ← hpsv]
    rw [eraseDups_addAll]
    have nil : methods ⟨Array.repeat 3#usize .Publickey, 0#usize⟩ = [] := by simp [methods]
    rw [nil]
    congr 1
    rw [List.map_map]
    have each : ((fun p => SshSpec.remaining p (s.auth.completed.val.map method)) ∘
        fun p : alloc.vec.Vec types.Method => p.val.map method) =
        fun p => kept (p.val.map method) d := by
      funext p
      simp only [Function.comp_apply]
      rw [remaining_kept]
    rw [each, show (0#usize).val = 0 from rfl, List.drop_zero]
    symm
    apply List.filter_eq_self.mpr
    intro x mem
    obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp mem
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hl
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp (mem_kept hx)
    simpa using name_not_none k

end SshRefines

#print axioms SshRefines.has_spec
#print axioms SshRefines.add_spec
#print axioms SshRefines.can_continue_spec
