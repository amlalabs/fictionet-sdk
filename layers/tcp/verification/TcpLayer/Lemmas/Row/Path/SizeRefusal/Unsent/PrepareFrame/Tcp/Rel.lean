import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sim
import StorageLaws
import FictionetLayerTcp.Groups.Prepared

/-! # Two hosts whose row tables differ in one row's path MSS

`RowsPath at_ pm t t'`: the table `t'` reads as `t` in every slot, except
that the row in slot `at_` has its path MSS set to `pm` (`slotRow`). The
host functions of `prepare` read and write their tables only through
`count`, `row` and `row_mut`, so two hosts that differ in that way run
alike: `RelOk R x y` says that whatever `x` answers, `y` answers something
related to it by `R`. `rowMut_rel` is the step for `row_mut`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerSentFrame (setPath)

set_option autoImplicit false

namespace TcpLayerPrepareFrame

/-- The map on the row in slot `j`: its path MSS set at `at_`, kept elsewhere. -/
def slotRow {B E : Type} (at_ : Usize) (pm : U64) (j : Usize) (c : conn.Conn B E) : conn.Conn B E :=
  if j = at_ then setPath pm c else c

theorem slotRow_at {B E : Type} (at_ : Usize) (pm : U64) (c : conn.Conn B E) :
    slotRow at_ pm at_ c = setPath pm c := by
  simp [slotRow]

theorem slotRow_ne {B E : Type} {at_ j : Usize} (pm : U64) (h : j ≠ at_) (c : conn.Conn B E) :
    slotRow at_ pm j c = c := by
  simp [slotRow, h]

/-- Whatever `x` answers, `y` answers something related to it by `R`. -/
def RelOk {α β : Type} (R : α → β → Prop) (x : Result α) (y : Result β) : Prop :=
  ∀ a, x = ok a → ∃ b, y = ok b ∧ R a b

section RelOk

variable {α α' β β' : Type}

theorem ok_inj' {a b : α} (h : (ok a : Result α) = ok b) : a = b := Result.ok_injective h

/-- A bind that answers was bound to an answer. -/
theorem bind_ok_inv' {m : Result α} {f : α → Result β} {r : β}
    (h : Aeneas.Std.bind m f = ok r) : ∃ v, m = ok v ∧ f v = ok r := by
  cases m with
  | ret v => exact ⟨v, rfl, by simpa using h⟩
  | vis e k =>
    have h' : Std.bind (Result.vis e k) f = Result.ok r := h
    rw [bind_vis] at h'
    exact absurd h'.symm ok_not_vis
  | div =>
    have h' : Std.bind Result.div f = Result.ok r := h
    rw [bind_div] at h'
    exact absurd h'.symm ok_not_div

theorem relOk_ok {R : α → β → Prop} {a : α} {b : β} (h : R a b) : RelOk R (ok a) (ok b) := by
  intro a' ha
  obtain rfl := ok_inj' ha
  exact ⟨b, rfl, h⟩

theorem relOk_bind_rel {Q : α → α' → Prop} {R : β → β' → Prop} {x : Result α} {y : Result α'}
    {f : α → Result β} {g : α' → Result β'}
    (hx : RelOk Q x y) (hf : ∀ v v', Q v v' → RelOk R (f v) (g v')) :
    RelOk R (Aeneas.Std.bind x f) (Aeneas.Std.bind y g) := by
  intro r hr
  obtain ⟨v, hv, hr⟩ := bind_ok_inv' hr
  obtain ⟨v', hv', hq⟩ := hx v hv
  obtain ⟨b, hb, hR⟩ := hf v v' hq r hr
  exact ⟨b, by rw [hv', bind_ok]; exact hb, hR⟩

theorem relOk_eq {x : Result α} : RelOk (fun a b => b = a) x x :=
  fun a ha => ⟨a, ha, rfl⟩

theorem relOk_bind_same {R : β → β' → Prop} {x : Result α} {f : α → Result β} {g : α → Result β'}
    (hf : ∀ v, RelOk R (f v) (g v)) :
    RelOk R (Aeneas.Std.bind x f) (Aeneas.Std.bind x g) :=
  relOk_bind_rel relOk_eq (fun v v' h => by subst h; exact hf _)

/-- `relOk_bind_same`, the bound value's equation kept. -/
theorem relOk_bind_same' {R : β → β' → Prop} {x : Result α} {f : α → Result β} {g : α → Result β'}
    (hf : ∀ v, x = ok v → RelOk R (f v) (g v)) :
    RelOk R (Aeneas.Std.bind x f) (Aeneas.Std.bind x g) := by
  intro r hr
  obtain ⟨v, hv, hr⟩ := bind_ok_inv' hr
  obtain ⟨b, hb, hR⟩ := hf v hv r hr
  exact ⟨b, by rw [hv, bind_ok]; exact hb, hR⟩

/-- `relOk_bind_eq`, the bound value's equation kept. -/
theorem relOk_bind_eq' {R : β → β' → Prop} {x y : Result α} {f : α → Result β} {g : α → Result β'}
    (hxy : y = x) (hf : ∀ v, x = ok v → RelOk R (f v) (g v)) :
    RelOk R (Aeneas.Std.bind x f) (Aeneas.Std.bind y g) := by
  subst hxy
  exact relOk_bind_same' hf

theorem relOk_bind_eq {R : β → β' → Prop} {x y : Result α} {f : α → Result β} {g : α → Result β'}
    (hxy : y = x) (hf : ∀ v, RelOk R (f v) (g v)) :
    RelOk R (Aeneas.Std.bind x f) (Aeneas.Std.bind y g) := by
  subst hxy
  exact relOk_bind_same hf

theorem relOk_map {R : β → β' → Prop} {x : Result β} {y : Result β'} {h : β → β'}
    (hy : y = h <$> x) (hR : ∀ v, R v (h v)) : RelOk R x y := by
  intro r hr
  subst hy hr
  exact ⟨h r, TcpLayerSentFrame.map_ok' h r, hR r⟩

theorem relOk_bind_map {R : β → β' → Prop} {x : Result α} {y : Result α'} {h : α → α'}
    {f : α → Result β} {g : α' → Result β'}
    (hy : y = h <$> x) (hf : ∀ v, RelOk R (f v) (g (h v))) :
    RelOk R (Aeneas.Std.bind x f) (Aeneas.Std.bind y g) :=
  relOk_bind_rel (relOk_map (R := fun a b => b = h a) hy (fun _ => rfl))
    (fun v v' e => by subst e; exact hf v)

theorem relOk_ite {R : β → β' → Prop} {c : Prop} [Decidable c] {a b : Result β} {a' b' : Result β'}
    (ha : c → RelOk R a a') (hb : ¬c → RelOk R b b') :
    RelOk R (if c then a else b) (if c then a' else b') := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

theorem relOk_mono {R S : β → β' → Prop} {x : Result β} {y : Result β'}
    (h : RelOk R x y) (hRS : ∀ a b, R a b → S a b) : RelOk S x y := by
  intro r hr
  obtain ⟨b, hb, hR⟩ := h r hr
  exact ⟨b, hb, hRS _ _ hR⟩

end RelOk

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The table `t'` reads as `t`, the row in slot `at_` with its path MSS set
to `pm`. -/
structure RowsPath (at_ : Usize) (pm : U64) (t t' : Rw) : Prop where
  count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t' =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t
  row : ∀ j o, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok o →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' j = ok (o.map (slotRow at_ pm j))

/-- What `row_mut` answers on two such tables: the same slot, the row in
slot `at_` with its path MSS set, and write-backs that keep the relation. -/
def RowMutRel (at_ : Usize) (pm : U64) (j : Usize)
    (p : Option (conn.Conn Bf Rn) × (Option (conn.Conn Bf Rn) → Rw))
    (p' : Option (conn.Conn Bf Rn) × (Option (conn.Conn Bf Rn) → Rw)) : Prop :=
  p'.1 = p.1.map (slotRow at_ pm j) ∧
    (∀ r, p.1 = some r → ∀ x, RowsPath mem at_ pm (p.2 (some x)) (p'.2 (some (slotRow at_ pm j x)))) ∧
    (p.1 = none → RowsPath mem at_ pm (p.2 none) (p'.2 none))

theorem rowMut_rel
    (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {at_ : Usize} {pm : U64} {t t' : Rw} (h : RowsPath mem at_ pm t t') (j : Usize) :
    RelOk (RowMutRel mem at_ pm j)
      (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t j)
      (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t' j) := by
  rintro ⟨o, back⟩ hm
  obtain ⟨o0, back0, hr0, hm0⟩ := lawful.1 t j
  rw [hm] at hm0
  obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj' hm0)
  subst o0 back0
  obtain ⟨o1, back', hr1, hm1⟩ := lawful.1 t' j
  have hr1' := h.row j o hr0
  rw [hr1] at hr1'
  have e3 := ok_inj' hr1'
  subst o1
  refine ⟨(o.map (slotRow at_ pm j), back'), hm1, rfl, ?_, ?_⟩
  · intro r hr x
    subst hr
    obtain ⟨c0, rows0⟩ := lawful.2.1 t j r back hm x
    obtain ⟨c1, rows1⟩ := lawful.2.1 t' j (slotRow at_ pm j r) back' hm1 (slotRow at_ pm j x)
    refine ⟨c1.trans (h.count.trans c0.symm), fun k ok' hk => ?_⟩
    rw [rows1 k]
    rw [rows0 k] at hk
    by_cases hkj : k = j
    · subst hkj
      simp only [eq_self, ↓reduceIte] at hk ⊢
      obtain rfl := ok_inj' hk
      rfl
    · simp only [hkj, ↓reduceIte] at hk ⊢
      exact h.row k ok' hk
  · intro hn
    subst hn
    show RowsPath mem at_ pm (back none) (back' none)
    rw [lawful.2.2.2 t j back hm, lawful.2.2.2 t' j back' hm1]
    exact h

/-- `row_mut` on two such tables, read by cases: no row on both; or the row
on the first and the row with its path MSS set on the second (slot `at_`),
write-backs of a row and the row with its path MSS set keeping the
relation; or the same row on both (any other slot), write-backs of the same
row keeping it. -/
def RowMutCases (at_ : Usize) (pm : U64) (o : Option (conn.Conn Bf Rn)) (back : Option (conn.Conn Bf Rn) → Rw)
    (o' : Option (conn.Conn Bf Rn)) (back' : Option (conn.Conn Bf Rn) → Rw) : Prop :=
  (o = none → o' = none ∧ RowsPath mem at_ pm (back none) (back' none)) ∧
  (∀ r, o = some r →
    (o' = some (setPath pm r) ∧ ∀ x, RowsPath mem at_ pm (back (some x)) (back' (some (setPath pm x)))) ∨
    (o' = some r ∧ ∀ x, RowsPath mem at_ pm (back (some x)) (back' (some x))))

theorem rowMut_cases
    (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {at_ : Usize} {pm : U64} {t t' : Rw} (h : RowsPath mem at_ pm t t') (j : Usize) :
    RelOk (fun p p' => RowMutCases mem at_ pm p.1 p.2 p'.1 p'.2)
      (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t j)
      (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t' j) := by
  refine relOk_mono (rowMut_rel mem lawful h j) ?_
  rintro ⟨o, back⟩ ⟨o', back'⟩ ⟨ho, hs, hn⟩
  dsimp only at ho hs hn ⊢
  subst ho
  refine ⟨fun e => ?_, fun r e => ?_⟩
  · subst e
    exact ⟨rfl, hn rfl⟩
  · subst e
    by_cases hj : j = at_
    · subst hj
      refine Or.inl ⟨by simp [slotRow_at], fun x => ?_⟩
      have := hs r rfl x
      rwa [slotRow_at] at this
    · refine Or.inr ⟨by simp [slotRow_ne pm hj], fun x => ?_⟩
      have := hs r rfl x
      rwa [slotRow_ne pm hj] at this

end TcpLayerPrepareFrame
