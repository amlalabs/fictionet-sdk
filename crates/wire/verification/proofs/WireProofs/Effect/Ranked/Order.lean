module

public import WireProofs.Lemmas.Links
import all FictionetWire.Groups.rank_down_loop_body
import all FictionetWire.Groups.rank_exchange
import all FictionetWire.Groups.rank_place
import all FictionetWire.Groups.rank_sooner
import all FictionetWire.Groups.rank_up_loop_body

@[expose] public section

/-! # Effect lemmas for keeping the ranking in order

`place`, `sooner`, `exchange`, `up` and `down` of `crates/wire/src/rank.rs`.
Each keeps every port's key and the links' bodies (`Kept`), and `up` then
`down` make a heap again of one whose row `at` changed its key.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetHeap

namespace NetRanked

variable {R : Type}

/-- `place` writes one row's port and that port's row. -/
theorem place_spec (links : Slice (LinkOver R)) (port row : Usize) (hp : port.val < links.val.length)
    (hr : row.val < links.val.length) :
    fictionet_wire.rank.place links port row ⦃ r =>
      ranksOf r.val = placed (ranksOf links.val) port row ∧ bodies r.val = bodies links.val ⦄ := by
  unfold fictionet_wire.rank.place
  rw [index_mut_eq links row hr]
  simp only [bind_ok, uncurry_apply_pair]
  rw [index_mut_eq _ port (by simpa using hp)]
  simp only [bind_ok, uncurry_apply_pair, spec_ok, Slice.set_val_eq]
  constructor
  · rw [ranksOf_set _ _ (by simpa using hp) ({ · with row := some row }),
      ranksOf_set _ _ hr ({ · with port := port }), placed]
  · rw [bodies_set _ _ (by simpa using hp), bodies_set _ _ hr]

/-- `sooner` compares the keys of two rows of the heap. -/
theorem sooner_spec (links : Slice (LinkOver R)) (len : Nat) (h : Ranks (ranksOf links.val) len)
    (a b : Usize) (ha : a.val < len) (hb : b.val < len) (x y : U128)
    (hx : get (ks (ranksOf links.val) len) a.val = some x)
    (hy : get (ks (ranksOf links.val) len) b.val = some y) :
    fictionet_wire.rank.sooner links a b ⦃ v => v = u128Lt x y ⦄ := by
  unfold fictionet_wire.rank.sooner
  rw [get_ks, iteT ha] at hx
  rw [get_ks, iteT hb] at hy
  have hle := h.len_le
  have hka := h.lt ha
  have hkb := h.lt hb
  rw [length_ranksOf] at hle hka hkb
  rw [← port_eq _ _ (by omega)] at hx hka
  rw [← port_eq _ _ (by omega)] at hy hkb
  rw [← time_eq _ _ hka] at hx
  rw [← time_eq _ _ hkb] at hy
  step as ⟨l, hl⟩
  subst hl
  step as ⟨l1, hl1⟩
  step as ⟨l2, hl2⟩
  subst hl2
  step as ⟨l3, hl3⟩
  simp [hl1, hl3, hx, hy, u128Lt]

/-- What `exchange`, `up` and `down` keep: the ranks agree, every port has
its key, and the links are otherwise the same. -/
structure Kept (links : Slice (LinkOver R)) (len : Nat) (links' : Slice (LinkOver R)) : Prop where
  ranks : Ranks (ranksOf links'.val) len
  keys : ∀ j, keyOf (ranksOf links'.val) j = keyOf (ranksOf links.val) j
  bodies : bodies links'.val = bodies links.val

theorem Kept.refl {links : Slice (LinkOver R)} {len : Nat} (h : Ranks (ranksOf links.val) len) :
    Kept links len links := { ranks := h, keys := fun _ => rfl, bodies := rfl }

theorem Kept.trans {a b c : Slice (LinkOver R)} {len : Nat} (h : Kept a len b) (h' : Kept b len c) :
    Kept a len c :=
  { ranks := h'.ranks
    keys := fun j => (h'.keys j).trans (h.keys j)
    bodies := h'.bodies.trans h.bodies }

/-- `exchange` swaps two rows of the heap. -/
theorem exchange_spec (links : Slice (LinkOver R)) (len : Nat) (h : Ranks (ranksOf links.val) len)
    (a b : Usize) (ha : a.val < len) (hb : b.val < len) :
    fictionet_wire.rank.exchange links a b ⦃ r => Kept links len r ∧
      ks (ranksOf r.val) len = sw (ks (ranksOf links.val) len) a.val b.val ⦄ := by
  unfold fictionet_wire.rank.exchange
  have hle := h.len_le
  have hfa := h.lt ha
  have hfb := h.lt hb
  rw [length_ranksOf] at hle hfa hfb
  step as ⟨l, hl⟩
  have hf : l.rank.port.val = ordAt (ranksOf links.val) a.val := by rw [hl, port_eq _ _ (by omega)]
  step as ⟨l1, hl1⟩
  have hs : l1.rank.port.val = ordAt (ranksOf links.val) b.val := by
    rw [hl1, port_eq _ _ (by omega)]
  step with place_spec links l1.rank.port a (by omega) (by omega) as ⟨links1, hr1, hb1⟩
  have hlen := bodies_length hb1
  apply WP.spec_mono (place_spec links1 l.rank.port b (by omega) (by omega))
  intro r ⟨hr2, hb2⟩
  obtain ⟨p1, p2, p3⟩ := exchange_post _ len h a b ha hb _ _ hf hs
  rw [hr1] at hr2
  change ranksOf r.val = swapped _ a b _ _ at hr2
  rw [hr2]
  exact ⟨{ ranks := hr2 ▸ p1, keys := hr2 ▸ p2, bodies := hb2.trans hb1 }, p3⟩

theorem up_loop_unfold (links : Slice (LinkOver R)) (at' : Usize) :
    fictionet_wire.rank.up_loop links at' =
      Std.bind (fictionet_wire.rank.up_loop.body links at') (fun x =>
        match x with
        | cont y => fictionet_wire.rank.up_loop y.1 y.2
        | done y => ok y) := by
  unfold fictionet_wire.rank.up_loop
  conv_lhs => rw [loop]
  congr 1
  funext x
  rcases x with ⟨a, b⟩ | y <;> rfl

/-- What the loop of `up` leaves: a heap but for a row whose children may
come out before it. -/
structure UpPost (links : Slice (LinkOver R)) (len : Nat) (at' : Usize) (links' : Slice (LinkOver R)) :
    Prop where
  kept : Kept links len links'
  down_inv : DownInv u128Lt (ks (ranksOf links'.val) len) len at'.val
  at_lt : at'.val < len

theorem up_loop_spec (len : Nat) :
    ∀ (m : Nat) (links : Slice (LinkOver R)) (at' : Usize), at'.val = m →
      Ranks (ranksOf links.val) len → HoleInv u128Lt (ks (ranksOf links.val) len) len at'.val →
      fictionet_wire.rank.up_loop links at' ⦃ x => UpPost links len x.1 x.2 ⦄ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro links at' hm h inv
    have hal := inv.alt
    rw [up_loop_unfold]
    simp only [fictionet_wire.rank.up_loop.body]
    split
    · rename_i hpos
      have hpos' : 0 < at'.val := by scalar_tac
      step as ⟨i, hi⟩
      step as ⟨parent, hparent⟩
      have hpv : parent.val = par at'.val := by rw [hparent, hi]; rfl
      have hplt := par_lt at'.val hpos'
      obtain ⟨x, hx⟩ := some_of_full inv.full hal
      obtain ⟨y, hy⟩ := some_of_full inv.full (show par at'.val < len by omega)
      step with sooner_spec links len h at' parent hal (by omega) x y hx
        (by rw [hpv]; exact hy) as ⟨b, hb⟩
      split
      · step with exchange_spec links len h at' parent hal (by omega) as ⟨links1, hk1, hs1⟩
        have inv' := hole_step u128_order inv hpos' y hy
        rw [← hpv, ← hs1] at inv'
        apply WP.spec_mono (ih parent.val (by omega) links1 parent rfl hk1.ranks inv')
        intro z hz
        exact { kept := hk1.trans hz.kept, down_inv := hz.down_inv, at_lt := hz.at_lt }
      · rename_i hbf
        simp only [bind_ok, spec_ok]
        refine
          { kept := .refl h
            down_inv := hole_done inv (Or.inr fun u v hu hv => ?_)
            at_lt := hal }
        rw [hx] at hu; rw [hy] at hv
        cases hu; cases hv
        rw [← hb]; simpa using hbf
    · simp only [bind_ok, spec_ok]
      exact
        { kept := .refl h
          down_inv := hole_done inv (Or.inl (by scalar_tac))
          at_lt := hal }

theorem down_loop_unfold (links : Slice (LinkOver R)) (len at' : Usize) :
    fictionet_wire.rank.down_loop links len at' =
      Std.bind (fictionet_wire.rank.down_loop.body len links at') (fun x =>
        match x with
        | cont y => fictionet_wire.rank.down_loop y.1 len y.2
        | done y => ok y) := by
  unfold fictionet_wire.rank.down_loop
  conv_lhs => rw [loop]
  congr 1
  funext x
  rcases x with ⟨a, b⟩ | y <;> rfl

theorem down_loop_spec (len : Usize) :
    ∀ (m : Nat) (links : Slice (LinkOver R)) (at' : Usize), len.val - at'.val = m →
      at'.val ≤ len.val → Ranks (ranksOf links.val) len.val →
      DownInv u128Lt (ks (ranksOf links.val) len.val) len.val at'.val →
      fictionet_wire.rank.down_loop links len at' ⦃ r => Kept links len.val r ∧
        Heap u128Lt (ks (ranksOf r.val) len.val) len.val ⦄ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro links at' hm hat h inv
    have hln := h.len_le
    have hmax := links.property
    rw [length_ranksOf] at hln
    rw [down_loop_unfold]
    simp only [fictionet_wire.rank.down_loop.body]
    step as ⟨half, hhalf⟩
    by_cases hc : 2 * at'.val + 1 < len.val
    · rw [iteT (show at' < half by scalar_tac)]
      step as ⟨i, hi⟩
      step as ⟨left, hleft⟩
      step as ⟨i2, hi2⟩
      obtain ⟨xl, hxl⟩ := some_of_full inv.full (show left.val < len.val by omega)
      have hself : ∀ d, Ge u128Lt (ks (ranksOf links.val) len.val) d d := by
        intro d u v hu hv; rw [hu] at hv; cases hv; exact u128_order.irrefl u
      have hchild : (if i2 < len then do
            let b ← fictionet_wire.rank.sooner links i2 left
            if b = true then ok i2 else ok left
          else ok left) ⦃ c => (c.val = left.val ∨ c.val = left.val + 1) ∧ c.val < len.val ∧
            ∀ d, d < len.val → (d = left.val ∨ d = left.val + 1) →
              Ge u128Lt (ks (ranksOf links.val) len.val) d c.val ⦄ := by
        split
        · rename_i hlt
          have hlt' : i2.val < len.val := by scalar_tac
          obtain ⟨xr, hxr⟩ := some_of_full inv.full hlt'
          step with sooner_spec links len.val h i2 left hlt' (by omega) xr xl hxr hxl as ⟨b, hb⟩
          split
          · rename_i hbt
            rw [spec_ok]
            refine ⟨Or.inr (by omega), hlt', fun d hd hd' => ?_⟩
            rcases hd' with rfl | rfl
            · intro u v hu hv
              rw [hxl] at hu; rw [hxr] at hv
              cases hu; cases hv
              exact u128_order.asymm xr xl (by rw [← hb]; exact hbt)
            · rw [show left.val + 1 = i2.val by omega]; exact hself _
          · rename_i hbf
            rw [spec_ok]
            refine ⟨Or.inl rfl, by omega, fun d hd hd' => ?_⟩
            rcases hd' with rfl | rfl
            · exact hself _
            · rw [show left.val + 1 = i2.val by omega]
              intro u v hu hv
              rw [hxr] at hu; rw [hxl] at hv
              cases hu; cases hv
              rw [← hb]; simpa using hbf
        · rename_i hge
          rw [spec_ok]
          refine ⟨Or.inl rfl, by omega, fun d hd hd' => ?_⟩
          rcases hd' with rfl | rfl
          · exact hself _
          · have : len.val ≤ i2.val := by scalar_tac
            omega
      apply WP.spec_bind hchild
      intro child ⟨hch, hchl, hchg⟩
      have hpc : par child.val = at'.val := by
        have := par_of at'.val
        rcases hch with e | e <;> rw [e, hleft, hi] <;> simp [this]
      have hc0 : 0 < child.val := by omega
      obtain ⟨x, hx⟩ := some_of_full inv.full hchl
      obtain ⟨y, hy⟩ := some_of_full inv.full (show at'.val < len.val by omega)
      step with sooner_spec links len.val h child at' hchl (by omega) x y hx hy as ⟨b, hb⟩
      split
      · rename_i hbt
        have hlt : u128Lt x y = true := by rw [← hb]; exact hbt
        step with exchange_spec links len.val h at' child (by omega) hchl as ⟨links1, hk1, hs1⟩
        have inv' := down_step u128_order inv hchl hc0 hpc x y hx hy hlt (by
          intro d hd hd0 hpd
          apply hchg d hd
          have := par_eq d at'.val hpd hd0
          rw [hleft, hi]; omega)
        rw [← hs1] at inv'
        have := par_lt child.val hc0
        apply WP.spec_mono (ih (len.val - child.val) (by omega) links1 child rfl (by omega)
          hk1.ranks inv')
        intro z ⟨z1, z2⟩
        exact ⟨hk1.trans z1, z2⟩
      · rename_i hbf
        have hge : u128Lt x y = false := by rw [← hb]; simpa using hbf
        simp only [bind_ok, spec_ok]
        refine ⟨.refl h, down_done inv ?_⟩
        intro d hd hd0 hpd u v hu hv
        rw [hy] at hv; cases hv
        have hdc := hchg d hd (by have := par_eq d at'.val hpd hd0; rw [hleft, hi]; omega) u x hu hx
        exact u128_order.ntrans u x y hdc hge
    · rw [iteF (show ¬ at' < half by scalar_tac)]
      simp only [bind_ok, spec_ok]
      refine ⟨.refl h, down_done inv fun d hd hd0 hpd => ?_⟩
      have := par_eq d at'.val hpd hd0
      omega

end NetRanked
