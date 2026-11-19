import SshRefines.Negotiate

/-! # Authentication plans (RFC 4252 sections 4, 5.1, 5.2)

The counting layer of `src/auth.rs` that `authenticate` and `authResult`
use, against the spec's multiset view of plans (`SshSpec.remaining`).

`count_spec`: `auth::count` counts a method. `remaining_count` and
`remaining_isEmpty`: a plan less the completed methods, taken as multisets,
keeps `count p - count completed` of each name, so it is empty exactly when
every name occurs in the completed list at least as often as in the plan.
`plan_done_spec`: `auth::plan_done` compares the three methods' counts,
which is `SshSpec.remaining` being empty. `auth_complete_spec` and
`method_needed_spec`: `SshSpec.authComplete` and `SshSpec.methodNeeded` of
the view, given that the plans of the user and service fit in memory
(`PlansFit`, owner decision 1). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open View

variable {B N M A W : Type}

/-- Owner decision 1 (machine limits): the configured plans of a user and
service fit in memory (`Laws.plans` answers them). -/
def PlansFit (c : SshSpec.Config) (user service : Ssh.Bytes) : Prop :=
  (c.plans user service).length ≤ Usize.max ∧ ∀ p ∈ c.plans user service, p.length ≤ Usize.max

theorem method_inj {a b : types.Method} : method a = method b ↔ a = b := by
  cases a <;> cases b <;> simp [method] <;> decide

/-- Method equality, as the translation computes it. -/
theorem method_eq_spec (a b : types.Method) :
    ∃ r, types.Method.Insts.CoreCmpPartialEqMethod.eq a b = ok r ∧ (r = true ↔ a = b) := by
  cases a <;> cases b <;>
    simp [types.Method.Insts.CoreCmpPartialEqMethod.eq, types.Method.read_discriminant]

/-- One more method, counted by its name. -/
theorem count_method_cons (a k : types.Method) (l : List types.Method) :
    ((a :: l).map method).count (method k) =
      (l.map method).count (method k) + if method a = method k then 1 else 0 := by
  simp [List.count_cons]

/-- A name that is no method occurs in no list of methods. -/
theorem count_other (l : List types.Method) (x : Ssh.Bytes) (other : ∀ k, method k ≠ x) :
    (l.map method).count x = 0 := by
  rw [List.count_eq_zero]
  intro mem
  obtain ⟨k, _, e⟩ := List.mem_map.mp mem
  exact other k e

theorem count_le_length (l : List types.Method) (k : types.Method) :
    (l.map method).count (method k) ≤ l.length := by
  have := List.count_le_length (a := method k) (l := l.map method)
  simpa using this

theorem count_loop_spec (list : Slice types.Method) (m : types.Method) :
    ∀ (k : Nat) (found pos : Usize), list.val.length - pos.val = k → pos.val ≤ list.val.length →
      found.val ≤ pos.val →
      ∃ v, auth.count_loop list m found pos = ok v ∧
        v.val = found.val + ((list.val.drop pos.val).map method).count (method m) := by
  intro k
  induction k with
  | zero =>
    intro found pos hk hp hf
    rw [auth.count_loop]
    have stop : ¬ pos < Slice.len list := by
      have : (Slice.len list).val = list.val.length := Slice.len_val list
      scalar_tac
    simp only [stop, ↓reduceIte]
    refine ⟨found, rfl, ?_⟩
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ k ih =>
    intro found pos hk hp hf
    rw [auth.count_loop]
    have hpx : pos.val < list.val.length := by omega
    have go : pos < Slice.len list := by
      have : (Slice.len list).val = list.val.length := Slice.len_val list
      scalar_tac
    have len := list.property
    have get : Slice.index_usize list pos = ok list.val[pos.val] := by
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec list pos (by scalar_tac))
      rw [hx]
      congr 1
    obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize)
      (by scalar_tac))
    have one : (1#usize).val = 1 := rfl
    rw [one] at hp1v
    have split : list.val.drop pos.val = list.val[pos.val] :: list.val.drop (pos.val + 1) :=
      List.drop_eq_getElem_cons hpx
    obtain ⟨r, hr, hriff⟩ := method_eq_spec list.val[pos.val] m
    simp only [go, ↓reduceIte, get, bind_ok, hr]
    cases r with
    | true =>
      have same := hriff.mp rfl
      obtain ⟨f1, hf1, hf1v⟩ := ok_of_spec (Usize.add_spec (x := found) (y := 1#usize)
        (by scalar_tac))
      rw [one] at hf1v
      simp only [↓reduceIte, hf1, bind_ok, hp1]
      obtain ⟨v, hv, hvv⟩ := ih f1 p1 (by omega) (by omega) (by omega)
      refine ⟨v, hv, ?_⟩
      rw [hvv, hf1v, split, count_method_cons, hp1v]
      simp only [same, ↓reduceIte]
      omega
    | false =>
      have other : list.val[pos.val] ≠ m := fun e => by simpa using hriff.mpr e
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hp1]
      obtain ⟨v, hv, hvv⟩ := ih found p1 (by omega) (by omega) (by omega)
      refine ⟨v, hv, ?_⟩
      rw [hvv, split, count_method_cons, hp1v]
      have : method list.val[pos.val] ≠ method m := fun e => other (method_inj.mp e)
      simp [this]

/-- `auth::count` is the number of occurrences of the method's name. -/
theorem count_spec (list : Slice types.Method) (m : types.Method) :
    ∃ v, auth.count list m = ok v ∧ v.val = (list.val.map method).count (method m) := by
  obtain ⟨v, hv, hvv⟩ := count_loop_spec list m _ 0#usize 0#usize rfl (by simp) (by simp)
  exact ⟨v, hv, by simpa using hvv⟩

/-- RFC 4252 section 5.1: a plan less the completed methods, as multisets. -/
theorem remaining_count (p c : List Ssh.Bytes) (x : Ssh.Bytes) :
    (SshSpec.remaining p c).count x = p.count x - c.count x := by
  induction c generalizing p with
  | nil => simp [SshSpec.remaining]
  | cons a c ih =>
    have step : SshSpec.remaining p (a :: c) = SshSpec.remaining (p.erase a) c := rfl
    rw [step, ih, List.count_erase, List.count_cons]
    by_cases h : a = x
    · subst h; simp; omega
    · have : (a == x) = false := by simpa using h
      simp [this]

theorem remaining_isEmpty (p c : List Ssh.Bytes) :
    (SshSpec.remaining p c).isEmpty = true ↔ ∀ x, p.count x ≤ c.count x := by
  rw [List.isEmpty_iff]
  constructor
  · intro e x
    have := remaining_count p c x
    rw [e] at this
    simp at this
    omega
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x mem
    have pos := List.count_pos_iff.mpr mem
    rw [remaining_count] at pos
    have := h x
    omega

/-- RFC 4252 section 5.1: `plan_done` is `SshSpec.remaining` being empty. -/
theorem plan_done_spec (plan completed : Slice types.Method) :
    auth.plan_done plan completed =
      ok (SshSpec.remaining (plan.val.map method) (completed.val.map method)).isEmpty := by
  obtain ⟨a1, h1, v1⟩ := count_spec plan .Publickey
  obtain ⟨b1, g1, w1⟩ := count_spec completed .Publickey
  obtain ⟨a2, h2, v2⟩ := count_spec plan .Password
  obtain ⟨b2, g2, w2⟩ := count_spec completed .Password
  obtain ⟨a3, h3, v3⟩ := count_spec plan .Hostbased
  obtain ⟨b3, g3, w3⟩ := count_spec completed .Hostbased
  have iff : (SshSpec.remaining (plan.val.map method) (completed.val.map method)).isEmpty =
      true ↔ ((plan.val.map method).count (method .Publickey) ≤
          (completed.val.map method).count (method .Publickey) ∧
        (plan.val.map method).count (method .Password) ≤
          (completed.val.map method).count (method .Password) ∧
        (plan.val.map method).count (method .Hostbased) ≤
          (completed.val.map method).count (method .Hostbased)) := by
    rw [remaining_isEmpty]
    constructor
    · intro h
      exact ⟨h (method .Publickey), h (method .Password), h (method .Hostbased)⟩
    · rintro ⟨p, w, hb⟩ x
      by_cases hx : ∃ k, method k = x
      · obtain ⟨k, rfl⟩ := hx
        cases k
        · exact p
        · exact w
        · exact hb
      · have other : ∀ k, method k ≠ x := fun k e => hx ⟨k, e⟩
        rw [count_other _ x other]
        exact Nat.zero_le _
  unfold auth.plan_done
  simp only [h1, g1, bind_ok]
  by_cases c1 : a1 > b1
  · simp only [c1, ↓reduceIte]
    congr 1
    symm
    rw [Bool.eq_false_iff]
    intro e
    have := (iff.mp e).1
    scalar_tac
  · simp only [c1, ↓reduceIte, h2, g2, bind_ok]
    by_cases c2 : a2 > b2
    · simp only [c2, ↓reduceIte]
      congr 1
      symm
      rw [Bool.eq_false_iff]
      intro e
      have := (iff.mp e).2.1
      scalar_tac
    · simp only [c2, ↓reduceIte, h3, g3, bind_ok]
      congr 1
      by_cases c3 : a3 ≤ b3
      · simp only [c3, decide_true]
        symm
        exact iff.mpr ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩
      · simp only [c3, decide_false]
        symm
        rw [Bool.eq_false_iff]
        intro e
        have := (iff.mp e).2.2
        scalar_tac

theorem auth_complete_loop_spec (v : alloc.vec.Vec types.Method)
    (plans : Slice (alloc.vec.Vec types.Method)) :
    ∀ (k : Nat) (pos : Usize), plans.val.length - pos.val = k → pos.val ≤ plans.val.length →
      auth.Ssh.auth_complete_loop v plans pos =
        ok (((plans.val.drop pos.val).map (fun p => p.val.map method)).any
          (fun p => (SshSpec.remaining p (v.val.map method)).isEmpty)) := by
  intro k
  induction k with
  | zero =>
    intro pos hk hp
    rw [auth.Ssh.auth_complete_loop]
    have stop : ¬ pos < Slice.len plans := by
      have : (Slice.len plans).val = plans.val.length := Slice.len_val plans
      scalar_tac
    simp only [stop, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ k ih =>
    intro pos hk hp
    rw [auth.Ssh.auth_complete_loop]
    have hpx : pos.val < plans.val.length := by omega
    have go : pos < Slice.len plans := by
      have : (Slice.len plans).val = plans.val.length := Slice.len_val plans
      scalar_tac
    have len := plans.property
    have get : Slice.index_usize plans pos = ok plans.val[pos.val] := by
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec plans pos (by scalar_tac))
      rw [hx]
      congr 1
    have split : plans.val.drop pos.val = plans.val[pos.val] :: plans.val.drop (pos.val + 1) :=
      List.drop_eq_getElem_cons hpx
    have done := plan_done_spec (alloc.vec.Vec.deref plans.val[pos.val])
      (alloc.vec.Vec.deref v)
    rw [deref_val, deref_val] at done
    simp only [go, ↓reduceIte, get, bind_ok, done]
    rw [split, List.map_cons, List.any_cons]
    cases hd : (SshSpec.remaining (plans.val[pos.val].val.map method)
        (v.val.map method)).isEmpty
    · obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize)
        (by scalar_tac))
      have one : (1#usize).val = 1 := rfl
      rw [one] at hp1v
      simp only [Bool.false_eq_true, ↓reduceIte, hp1, bind_ok, Bool.false_or]
      rw [ih p1 (by omega) (by omega), hp1v]
    · simp

/-- RFC 4252 sections 4, 5.2: `auth_complete` is `SshSpec.authComplete` of
the view. -/
theorem auth_complete_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (laws : Laws bi wi ai m c s.world)
    (fits : PlansFit c (m.bytes s.auth.user) (m.bytes s.auth.service)) :
    auth.Ssh.auth_complete bi wi ai s =
      ok (SshSpec.authComplete c (authentication m s.auth)) := by
  obtain ⟨ps, hps, hpsv⟩ := laws.plans s.auth.user s.auth.service fits.1 fits.2
  unfold auth.Ssh.auth_complete
  rw [hps, bind_ok, auth_complete_loop_spec s.auth.completed ps _ 0#usize rfl (by simp)]
  simp only [SshSpec.authComplete, authentication, ← hpsv]
  rfl

theorem method_needed_loop_spec (m' : types.Method) (plans : Slice (alloc.vec.Vec types.Method))
    (done : Usize) :
    ∀ (k : Nat) (pos : Usize), plans.val.length - pos.val = k → pos.val ≤ plans.val.length →
      auth.Ssh.method_needed_loop m' plans done pos =
        ok (((plans.val.drop pos.val).map (fun p => p.val.map method)).any
          (fun p => decide (done.val < p.count (method m')))) := by
  intro k
  induction k with
  | zero =>
    intro pos hk hp
    rw [auth.Ssh.method_needed_loop]
    have stop : ¬ pos < Slice.len plans := by
      have : (Slice.len plans).val = plans.val.length := Slice.len_val plans
      scalar_tac
    simp only [stop, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ k ih =>
    intro pos hk hp
    rw [auth.Ssh.method_needed_loop]
    have hpx : pos.val < plans.val.length := by omega
    have go : pos < Slice.len plans := by
      have : (Slice.len plans).val = plans.val.length := Slice.len_val plans
      scalar_tac
    have len := plans.property
    have get : Slice.index_usize plans pos = ok plans.val[pos.val] := by
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec plans pos (by scalar_tac))
      rw [hx]
      congr 1
    have split : plans.val.drop pos.val = plans.val[pos.val] :: plans.val.drop (pos.val + 1) :=
      List.drop_eq_getElem_cons hpx
    obtain ⟨n, hn, hnv⟩ := count_spec (alloc.vec.Vec.deref plans.val[pos.val]) m'
    rw [deref_val] at hnv
    simp only [go, ↓reduceIte, get, bind_ok, hn]
    rw [split, List.map_cons, List.any_cons]
    by_cases more : n > done
    · have : done.val < (plans.val[pos.val].val.map method).count (method m') := by
        scalar_tac
      simp [more, this]
    · have : ¬ done.val < (plans.val[pos.val].val.map method).count (method m') := by
        scalar_tac
      obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize)
        (by scalar_tac))
      have one : (1#usize).val = 1 := rfl
      rw [one] at hp1v
      simp only [more, ↓reduceIte, hp1, bind_ok, this, decide_false, Bool.false_or]
      rw [ih p1 (by omega) (by omega), hp1v]

/-- RFC 4252 section 5.1: `method_needed` is `SshSpec.methodNeeded` of the
view. -/
theorem method_needed_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (laws : Laws bi wi ai m c s.world)
    (fits : PlansFit c (m.bytes s.auth.user) (m.bytes s.auth.service)) (k : types.Method) :
    auth.Ssh.method_needed bi wi ai s k =
      ok (SshSpec.methodNeeded c (authentication m s.auth) (method k)) := by
  obtain ⟨ps, hps, hpsv⟩ := laws.plans s.auth.user s.auth.service fits.1 fits.2
  obtain ⟨d, hd, hdv⟩ := count_spec (alloc.vec.Vec.deref s.auth.completed) k
  rw [deref_val] at hdv
  unfold auth.Ssh.method_needed
  rw [hps, bind_ok]
  simp only [hd, bind_ok]
  rw [method_needed_loop_spec k ps d _ 0#usize rfl (by simp)]
  simp only [SshSpec.methodNeeded]
  congr 1
  congr 1
  funext p
  rw [hdv]
  show decide (_ < _) = decide (method k ∈ SshSpec.remaining p (s.auth.completed.val.map method))
  rw [decide_eq_decide, ← List.count_pos_iff, remaining_count]
  omega


/-- The negotiated names of both directions' keys fit in memory (they are
names from the two KEXINIT messages; `Laws.negotiated` answers them). -/
def MaterialsFit (s : SshSpec.State) : Prop :=
  (∀ x, s.sendMaterial = some x → NegotiatedFits x.negotiated) ∧
    ∀ x, s.receiveMaterial = some x → NegotiatedFits x.negotiated

/-- RFC 4252 section 8: `password_protected` is `SshSpec.passwordProtected`
of the view. -/
theorem password_protected_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (laws : Laws bi wi ai m c s.world)
    (fits : MaterialsFit (view m c s)) (change : Bool) :
    auth.Ssh.password_protected bi wi ai s change =
      ok (SshSpec.passwordProtected (view m c s) change) := by
  unfold auth.Ssh.password_protected SshSpec.passwordProtected
  cases hs : s.send_material with
  | none => simp [view, hs]
  | some send =>
    cases hr : s.receive_material with
    | none => simp [view, hs, hr]
    | some receive =>
      have fs := fits.1 (m.material send) (by simp [view, hs])
      have fr := fits.2 (m.material receive) (by simp [view, hr])
      obtain ⟨o, ho, hov⟩ := laws.negotiated send fs
      obtain ⟨i, hi, hiv⟩ := laws.negotiated receive fr
      obtain ⟨s0, h0, v0⟩ := laws.asRef o.enc_s2c
      obtain ⟨s1, h1, v1⟩ := laws.asRef i.enc_c2s
      obtain ⟨s2, h2, v2⟩ := laws.asRef o.mac_s2c
      obtain ⟨s3, h3, v3⟩ := laws.asRef i.mac_c2s
      have e0 : m.bytes o.enc_s2c = (m.material send).negotiated.encS2C := by
        rw [← hov]; rfl
      have e1 : m.bytes i.enc_c2s = (m.material receive).negotiated.encC2S := by
        rw [← hiv]; rfl
      have e2 : m.bytes o.mac_s2c = (m.material send).negotiated.macS2C := by
        rw [← hov]; rfl
      have e3 : m.bytes i.mac_c2s = (m.material receive).negotiated.macC2S := by
        rw [← hiv]; rfl
      have w0 : sliceBytes s0 = (m.material send).negotiated.encS2C := by rw [← e0, ← v0]; rfl
      have w1 : sliceBytes s1 = (m.material receive).negotiated.encC2S := by
        rw [← e1, ← v1]; rfl
      have w2 : sliceBytes s2 = (m.material send).negotiated.macS2C := by rw [← e2, ← v2]; rfl
      have w3 : sliceBytes s3 = (m.material receive).negotiated.macC2S := by
        rw [← e3, ← v3]; rfl
      simp only [view, hs, hr, Option.map_some, ho, hi, bind_ok, h0, h1, h2, h3, is_none_spec,
        w0, w1, w2, w3]
      by_cases a : (m.material send).negotiated.encS2C = SshSpec.«name» "none"
      · simp [a]
      · by_cases b : (m.material receive).negotiated.encC2S = SshSpec.«name» "none"
        · simp [a, b]
        · cases change
          · simp [a, b]
          · by_cases d : (m.material send).negotiated.macS2C = SshSpec.«name» "none"
            · simp [a, b, d]
            · by_cases e : (m.material receive).negotiated.macC2S = SshSpec.«name» "none"
              · simp [a, b, d, e]
              · simp [a, b, d, e]

end SshRefines

#print axioms SshRefines.plan_done_spec
#print axioms SshRefines.auth_complete_spec
#print axioms SshRefines.method_needed_spec
#print axioms SshRefines.password_protected_spec
