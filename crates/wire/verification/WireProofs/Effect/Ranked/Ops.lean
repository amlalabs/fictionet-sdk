module

public import WireProofs.Effect.Ranked.Order
import all FictionetNetwork.Groups.heap_Ranked_clear
import all FictionetNetwork.Groups.heap_Ranked_least
import all FictionetNetwork.Groups.heap_Ranked_place
import all FictionetNetwork.Groups.heap_Ranked_set

@[expose] public section

/-! # Effect lemmas for `Ranked` operations (`least`, `set`, `clear`)

`least_spec` gives an id whose key no other key comes before; `set_spec` and
`clear_spec` change one id's key and preserve `RInv`.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetHeap

namespace NetRanked

/-- `least` gives an id whose key no other key comes before, and nothing
when no id has a key. -/
theorem least_spec (r : Rk) (n : Nat) (h : RInv u128Lt r n) :
    fictionet_network.heap.Ranked.least (asRef _) (asMut _) (asRef _) (asMut _)
      (asRef _) (asMut _) r ⦃ x =>
      (x = none ↔ ∀ j, keyOf r j = none) ∧
      ∀ id k, x = some (id, k) → keyOf r id.val = some k ∧
        ∀ j k', keyOf r j = some k' → u128Lt k' k = false ⦄ := by
  unfold fictionet_network.heap.Ranked.least
  simp only [asRef_ok, bind_ok]
  have hl := h.links
  have hla := hl.le
  split
  · rename_i hz
    have hz' : r.len.val = 0 := by scalar_tac
    rw [spec_ok]
    refine ⟨⟨fun _ j => ?_, fun _ => rfl⟩, fun _ _ e => by cases e⟩
    cases hk : keyOf r j with
    | none => rfl
    | some k =>
      have := hl.keyed j
      rw [hk] at this
      cases hr : rowOf r j with
      | none => rw [hr] at this; cases this
      | some i => have := (hl.bwd j i hr).1; omega
  · rename_i hnz
    have hpos : 0 < r.len.val := by have : r.len.val ≠ 0 := fun e => hnz (by scalar_tac); omega
    have hf0 := (hl.fwd 0 hpos).1
    have hkl := hl.times_len
    step as ⟨id, hid⟩
    have hidv : id.val = ordAt r 0 := by rw [hid, ordAt_eq _ _ (by omega)]
    step as ⟨o1, ho1⟩
    obtain ⟨k, hk⟩ := hl.key hpos
    rw [keyOf_eq _ _ (by omega), hidv, hk] at ho1
    subst ho1
    simp only [spec_ok]
    refine ⟨⟨fun e => (by cases e), fun hall => (by rw [hall] at hk; cases hk)⟩, fun id' k' e => ?_⟩
    cases e
    refine ⟨by rw [hidv]; exact hk, fun j k'' hj => ?_⟩
    have hrow := hl.keyed j
    rw [hj] at hrow
    cases hr : rowOf r j with
    | none => rw [hr] at hrow; cases hrow
    | some i =>
      obtain ⟨hi, hoi⟩ := hl.bwd j i hr
      have hgi : get (ks r) i = some k'' := by rw [get_ks, iteT hi, hoi, hj]
      have hg0 : get (ks r) 0 = some k := by rw [get_ks, iteT hpos, hk]
      exact heap_root u128_order h.heap i hi k'' k hgi hg0

/-- `set` gives `id` the key `key` and leaves every other key. -/
theorem set_spec (r : Rk) (n : Nat) (h : RInv u128Lt r n) (id : Usize) (key : U128)
    (hid : id.val < n) :
    fictionet_network.heap.Ranked.set (asRef _) (asMut _) (asRef _) (asMut _)
      (asRef _) (asMut _) r id key ⦃ r' => RInv u128Lt r' n ∧
      ∀ j, keyOf r' j = if j = id.val then some key else keyOf r j ⦄ := by
  unfold fictionet_network.heap.Ranked.set
  simp only [asMut_ok, bind_ok]
  have hl := h.links
  have hla := hl.le
  have hkl := hl.times_len
  have hrl := hl.rows_len
  have hln := hl.len_le
  step as ⟨times1, htimes1⟩
  subst htimes1
  unfold fictionet_network.heap.Ranked.place
  simp only [asMut_ok, bind_ok]
  step as ⟨o1, ho1⟩
  have hro : o1.map (·.val) = rowOf r id.val := by rw [ho1, rowOf_eq _ _ (by omega)]
  have hkey : ∀ j, ((r.times.set id (some key)).val[j]?).getD none =
      if j = id.val then some key else keyOf r j := by
    intro j; rw [Slice.set_val_eq]; exact keyOf_set r id.val (some key) (by omega) j
  cases o1 with
  | none =>
    have hno : rowOf r id.val = none := by rw [← hro]; rfl
    have hlt := hl.len_lt hid hno
    simp only
    have core : ∀ (order' : Slice Usize), r.len.val + 1 ≤ order'.val.length →
        order'.val.length = n →
        (∀ i, ((order'.val[i]?).map (·.val)).getD 0 = if i = r.len.val then id.val else ordAt r i) →
        ∀ (len1 : Usize), len1.val = r.len.val + 1 →
        (do
          let (at1, r1) ← fictionet_network.heap.Ranked.up (asRef _) (asMut _) (asRef _) (asMut _)
            (asRef _) (asMut _)
            { r with
              order := order'
              len := len1
              rows := r.rows.set id (some r.len)
              times := r.times.set id (some key) } r.len
          fictionet_network.heap.Ranked.down (asRef _) (asMut _) (asRef _) (asMut _)
            (asRef _) (asMut _) r1 at1)
          ⦃ r' => RInv u128Lt r' n ∧
            ∀ j, keyOf r' j = if j = id.val then some key else keyOf r j ⦄ := by
      intro order' hol hcap hord len1 hlen1
      set r1 : Rk :=
        { r with
          order := order'
          len := len1
          rows := r.rows.set id (some r.len)
          times := r.times.set id (some key) } with hr1
      have hk1 : ∀ j, keyOf r1 j = if j = id.val then some key else keyOf r j := hkey
      have ho1' : ∀ i, ordAt r1 i = if i = r.len.val then id.val else ordAt r i := hord
      have hrow1 : ∀ j, rowOf r1 j = if j = id.val then some r.len.val else rowOf r j := by
        intro j
        show (((r.rows.set id (some r.len)).val[j]?).getD none).map (·.val) = _
        rw [Slice.set_val_eq]
        exact rowOf_set r id.val (some r.len) (by omega) j
      have hlinks : Links r1 n :=
        { rows_len := by simp [r1, hrl]
          times_len := by simp [r1, hkl]
          le := by simp [r1]; omega
          cap := hcap
          fwd := fun i hi => by
            have hi' : i < r.len.val + 1 := by rw [← hlen1]; exact hi
            rw [ho1', hrow1]
            by_cases hil : i = r.len.val
            · rw [iteT hil, iteT rfl, hil]; exact ⟨hid, rfl⟩
            · rw [iteF hil]
              have hf := hl.fwd i (by omega)
              have hne : ordAt r i ≠ id.val := by
                intro e; rw [e, hno] at hf; exact absurd hf.2 (by simp)
              rw [iteF hne]; exact hf
          bwd := fun j i e => by
            rw [hrow1] at e
            show i < len1.val ∧ _
            rw [hlen1, ho1']
            by_cases hj : j = id.val
            · rw [iteT hj] at e; cases e; exact ⟨by omega, by rw [iteT rfl, hj]⟩
            · rw [iteF hj] at e
              obtain ⟨hi, hoi⟩ := hl.bwd j i e
              exact ⟨by omega, by rw [iteF (by omega), hoi]⟩
          keyed := fun j => by
            rw [hk1, hrow1]
            by_cases hj : j = id.val
            · rw [iteT hj, iteT hj]; rfl
            · rw [iteF hj, iteF hj]; exact hl.keyed j
          outside := fun j hj => by
            rw [hrow1, iteF (by omega)]; exact hl.outside j hj }
      have hhole : HoleInv u128Lt (ks r1) r1.len.val r.len.val := by
        show HoleInv u128Lt (ks r1) len1.val r.len.val
        rw [hlen1]
        apply hole_of_push h.heap (by rw [ks_length]; show r.len.val + 1 ≤ len1.val; omega) key
        · intro i hi
          rw [get_ks, show r1.len.val = len1.val from rfl, iteT (by omega), ho1', hk1]
          by_cases hil : i = r.len.val
          · rw [iteT hil, iteT hil, iteT rfl]
          · have hf := hl.fwd i (by omega)
            have hne : ordAt r i ≠ id.val := by
              intro e; rw [e, hno] at hf; exact absurd hf.2 (by simp)
            rw [iteF hil, iteF hil, iteF hne, get_ks, iteT (show i < r.len.val by omega)]
        · intro i hi
          rw [get_ks, show r1.len.val = len1.val from rfl, iteF (by omega)]
      apply WP.spec_mono (up_down_spec n r1 r.len hlinks hhole)
      intro z ⟨z1, _, z3⟩
      exact ⟨z1, fun j => (z3 j).trans (hk1 j)⟩
    have hlo' : r.len.val < r.order.val.length := by have := hl.cap; omega
    step as ⟨rows1, hrows1⟩
    step as ⟨order1, horder1⟩
    step as ⟨len1, hlen1⟩
    subst hrows1 horder1
    apply core (r.order.set r.len id) (by simp; omega) (by have := hl.cap; simpa using this)
      (fun i => ?_) len1 hlen1
    rw [Slice.set_val_eq]
    exact ordAt_set r r.len.val id hlo' i
  | some at1 =>
    have hat : rowOf r id.val = some at1.val := by rw [← hro]; rfl
    obtain ⟨hat1, hoat⟩ := hl.bwd id.val at1.val hat
    simp only
    set r1 : Rk := { r with times := r.times.set id (some key) } with hr1
    have hk1 : ∀ j, keyOf r1 j = if j = id.val then some key else keyOf r j := hkey
    have hlinks : Links r1 n :=
      { rows_len := hrl
        times_len := by simp [r1, hkl]
        le := hla
        cap := hl.cap
        fwd := hl.fwd
        bwd := hl.bwd
        keyed := fun j => by
          show (keyOf r1 j).isSome = (rowOf r j).isSome
          rw [hk1]
          by_cases hj : j = id.val
          · rw [iteT hj, hj, hat]; rfl
          · rw [iteF hj]; exact hl.keyed j
        outside := hl.outside }
    have hhole : HoleInv u128Lt (ks r1) r1.len.val at1.val := by
      apply hole_of_change u128_order h.heap (le_refl _) (by rw [ks_length]) hat1 key
      · intro i hi
        rw [get_ks, get_ks, iteT hi, iteT hi]
        show keyOf r1 (ordAt r i) = _
        rw [hk1]
        by_cases hia : i = at1.val
        · rw [iteT hia, iteT (by rw [hia, hoat])]
        · rw [iteF hia, iteF (fun e => hia (hl.inj hi hat1 (by rw [e, hoat])))]
      · intro i hi
        rw [get_ks, iteF (by show ¬ i < r.len.val; omega)]
    simp only [bind_ok]
    apply WP.spec_mono (up_down_spec n r1 at1 hlinks hhole)
    intro z ⟨z1, _, z3⟩
    exact ⟨z1, fun j => (z3 j).trans (hk1 j)⟩

/-- `clear` takes away the key of `id` and leaves every other key. -/
theorem clear_spec (r : Rk) (n : Nat) (h : RInv u128Lt r n) (id : Usize) (hid : id.val < n) :
    fictionet_network.heap.Ranked.clear (asRef _) (asMut _) (asRef _) (asMut _)
      (asRef _) (asMut _) r id ⦃ r' => RInv u128Lt r' n ∧
      ∀ j, keyOf r' j = if j = id.val then none else keyOf r j ⦄ := by
  unfold fictionet_network.heap.Ranked.clear
  simp only [asMut_ok, bind_ok]
  have hl := h.links
  have hla := hl.le
  have hkl := hl.times_len
  have hrl := hl.rows_len
  step as ⟨o1, ho1⟩
  have hro : o1.map (·.val) = rowOf r id.val := by rw [ho1, rowOf_eq _ _ (by omega)]
  cases o1 with
  | none =>
    have hno : rowOf r id.val = none := by rw [← hro]; rfl
    simp only [spec_ok]
    refine ⟨h, fun j => ?_⟩
    by_cases hj : j = id.val
    · rw [iteT hj, hj]
      have := hl.keyed id.val
      rw [hno] at this
      cases hk : keyOf r id.val with
      | none => rfl
      | some k => rw [hk] at this; cases this
    · rw [iteF hj]
  | some at1 =>
    have hat : rowOf r id.val = some at1.val := by rw [← hro]; rfl
    obtain ⟨hat1, hoat⟩ := hl.bwd id.val at1.val hat
    simp only
    step as ⟨_x, back, _hx, hback⟩
    step as ⟨_y, back1, _hy, hback1⟩
    subst hback hback1
    step as ⟨last, hlast⟩
    have hkey : ∀ j, ((r.times.set id none).val[j]?).getD none =
        if j = id.val then none else keyOf r j := by
      intro j; rw [Slice.set_val_eq]; exact keyOf_set r id.val none (by omega) j
    split
    · rename_i heq
      have heq' : at1.val = last.val := by rw [heq]
      simp only [spec_ok]
      set r1 : Rk :=
        { r with
          len := last
          rows := r.rows.set id none
          times := r.times.set id none } with hr1
      have hk1 : ∀ j, keyOf r1 j = if j = id.val then none else keyOf r j := hkey
      have hrow1 : ∀ j, rowOf r1 j = if j = id.val then none else rowOf r j := by
        intro j
        show (((r.rows.set id none).val[j]?).getD none).map (·.val) = _
        rw [Slice.set_val_eq, rowOf_set r id.val none (by omega) j]; rfl
      have hord1 : ∀ i, ordAt r1 i = ordAt r i := fun _ => rfl
      have hks : ∀ i, get (ks r1) i = if i < last.val then get (ks r) i else none := by
        intro i
        rw [get_ks, get_ks, show r1.len = last from rfl, hord1]
        by_cases hi : i < last.val
        · rw [iteT hi, iteT hi, iteT (by omega), hk1]
          have : ordAt r i ≠ id.val := fun e => by
            have := hl.inj (show i < r.len.val by omega) hat1 (by rw [e, hoat]); omega
          rw [iteF this]
        · rw [iteF hi, iteF hi]
      have hlinks : Links r1 n :=
        { rows_len := by simp [r1, hrl]
          times_len := by simp [r1, hkl]
          le := by simp [r1]; omega
          cap := hl.cap
          fwd := fun i hi => by
            have hi' : i < last.val := hi
            rw [hord1, hrow1]
            have hne : ordAt r i ≠ id.val := fun e => by
              have := hl.inj (show i < r.len.val by omega) hat1 (by rw [e, hoat]); omega
            rw [iteF hne]; exact hl.fwd i (by omega)
          bwd := fun j i e => by
            rw [hrow1] at e
            by_cases hj : j = id.val
            · rw [iteT hj] at e; cases e
            · rw [iteF hj] at e
              obtain ⟨hi, hoi⟩ := hl.bwd j i e
              have : i ≠ at1.val := fun e' => hj (by rw [← hoi, e', hoat])
              exact ⟨show i < last.val by omega, by rw [hord1]; exact hoi⟩
          keyed := fun j => by
            rw [hk1, hrow1]
            by_cases hj : j = id.val
            · rw [iteT hj, iteT hj]; simp
            · rw [iteF hj, iteF hj]; exact hl.keyed j
          outside := fun j hj => by
            rw [hrow1]
            split
            · rfl
            · exact hl.outside j hj }
      have hheap : Heap u128Lt (ks r1) r1.len.val :=
        { le := by rw [ks_length]
          full := fun i hi => by
            have hi' : i < last.val := hi
            rw [hks, iteT hi']; exact h.heap.full i (by omega)
          vacant := fun i hi => by
            rw [hks, iteF (by show ¬ i < last.val; exact Nat.not_lt.mpr hi)]
          order := fun i hi hi0 => by
            have := par_lt i hi0
            have hi' : i < last.val := hi
            rw [ge_iff, hks, hks, iteT hi', iteT (by omega)]
            exact h.heap.order i (by omega) hi0 }
      exact ⟨{ links := hlinks, heap := hheap }, hk1⟩
    · rename_i hne
      have hne' : at1.val ≠ last.val := fun e => hne (by scalar_tac)
      step as ⟨moved, hmoved⟩
      have hmv : moved.val = ordAt r last.val := by rw [hmoved, ordAt_eq _ _ (by omega)]
      have hml := hl.fwd last.val (by omega)
      have hml1 := hml.1
      step as ⟨order1, horder1⟩
      step as ⟨rows3, hrows3⟩
      subst horder1 hrows3
      set r1 : Rk :=
        { r with
          order := r.order.set at1 moved
          len := last
          rows := (r.rows.set id none).set moved (some at1)
          times := r.times.set id none } with hr1
      have hk1 : ∀ j, keyOf r1 j = if j = id.val then none else keyOf r j := hkey
      have hmid : moved.val ≠ id.val := fun e => hne' (hl.inj hat1 (by omega) (by rw [hoat, ← hmv, e]))
      have hrow1 : ∀ j, rowOf r1 j = if j = moved.val then some at1.val
          else if j = id.val then none else rowOf r j := by
        intro j
        show ((((r.rows.set id none).set moved (some at1)).val[j]?).getD none).map (·.val) = _
        simp only [Slice.set_val_eq]
        rw [List.getElem?_set, List.getElem?_set]
        by_cases h1 : j = moved.val
        · subst h1; simp [show moved.val < r.rows.val.length by omega]
        · by_cases h2 : j = id.val
          · subst h2; simp [Ne.symm h1, show id.val < r.rows.val.length by omega]; exact h1
          · simp [Ne.symm h1, Ne.symm h2, h1, h2, rowOf]
      have hord1 : ∀ i, ordAt r1 i = if i = at1.val then moved.val else ordAt r i := by
        intro i
        show (((r.order.set at1 moved).val[i]?).map (·.val)).getD 0 = _
        rw [Slice.set_val_eq]; exact ordAt_set r at1.val moved (by omega) i
      have hlinks : Links r1 n :=
        { rows_len := by simp [r1, hrl]
          times_len := by simp [r1, hkl]
          le := by simp [r1]; omega
          cap := by have := hl.cap; simpa [r1] using this
          fwd := fun i hi => by
            have hi' : i < last.val := hi
            rw [hord1, hrow1]
            by_cases hia : i = at1.val
            · rw [iteT hia, iteT rfl, hia]; exact ⟨by omega, rfl⟩
            · rw [iteF hia]
              have h1 : ordAt r i ≠ moved.val := fun e => by
                have := hl.inj (show i < r.len.val by omega) (show last.val < r.len.val by omega)
                  (by rw [e, hmv]); omega
              have h2 : ordAt r i ≠ id.val := fun e => hia (hl.inj (by omega) hat1 (by rw [e, hoat]))
              rw [iteF h1, iteF h2]; exact hl.fwd i (by omega)
          bwd := fun j i e => by
            rw [hrow1] at e
            show i < last.val ∧ _
            by_cases h1 : j = moved.val
            · rw [iteT h1] at e; cases e
              exact ⟨by omega, by rw [hord1, iteT rfl, h1]⟩
            · rw [iteF h1] at e
              by_cases h2 : j = id.val
              · rw [iteT h2] at e; cases e
              · rw [iteF h2] at e
                obtain ⟨hi, hoi⟩ := hl.bwd j i e
                have hil : i ≠ last.val := fun e' => h1 (by rw [← hoi, e', hmv])
                have hia : i ≠ at1.val := fun e' => h2 (by rw [← hoi, e', hoat])
                exact ⟨by omega, by rw [hord1, iteF hia]; exact hoi⟩
          keyed := fun j => by
            rw [hk1, hrow1]
            by_cases h1 : j = moved.val
            · rw [iteT h1, iteF (by rw [h1]; exact hmid), h1, hl.keyed, hmv, hml.2]; rfl
            · rw [iteF h1]
              by_cases h2 : j = id.val
              · rw [iteT h2, iteT h2]; simp
              · rw [iteF h2, iteF h2]; exact hl.keyed j
          outside := fun j hj => by
            rw [hrow1, iteF (by omega)]
            split
            · rfl
            · exact hl.outside j hj }
      obtain ⟨km, hkm⟩ := hl.key (show last.val < r.len.val by omega)
      have hhole : HoleInv u128Lt (ks r1) r1.len.val at1.val := by
        apply hole_of_change u128_order h.heap (show last.val ≤ r.len.val by omega) (by rw [ks_length])
          (by show at1.val < last.val; omega) km
        · intro i hi
          have hi' : i < last.val := hi
          rw [get_ks, show r1.len = last from rfl, iteT hi', hord1, hk1]
          by_cases hia : i = at1.val
          · rw [iteT hia, iteT hia, iteF hmid, hmv, hkm]
          · have h2 : ordAt r i ≠ id.val := fun e => hia (hl.inj (by omega) hat1 (by rw [e, hoat]))
            rw [iteF hia, iteF hia, iteF h2, get_ks, iteT (show i < r.len.val by omega)]
        · intro i hi
          rw [get_ks, iteF (by show ¬ i < last.val; exact Nat.not_lt.mpr hi)]
      apply WP.spec_mono (up_down_spec n r1 at1 hlinks hhole)
      intro z ⟨z1, _, z3⟩
      exact ⟨z1, fun j => (z3 j).trans (hk1 j)⟩

end NetRanked
