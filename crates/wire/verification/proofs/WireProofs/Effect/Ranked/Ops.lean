module

public import WireProofs.Effect.Ranked.Order
public import WireProofs.Lemmas.RankChange
import all FictionetWire.Groups.rank_clear
import all FictionetWire.Groups.rank_least
import all FictionetWire.Groups.rank_set

@[expose] public section

/-! # Effect lemmas for the ranking's calls (`least`, `set`, `clear`)

`least_spec` gives a port whose key no other key comes before; `set_spec` and
`clear_spec` change one port's key, keep the ranking (`RInv`) and leave the
links' bodies alone (`Ranking`).
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetHeap

namespace NetRanked

variable {R : Type}

/-- `least` gives a port whose key no other key comes before, and nothing
when no port has a key. -/
theorem least_spec (links : Slice (LinkOver R)) (len : Usize)
    (h : RInv u128Lt (ranksOf links.val) len.val) :
    fictionet_wire.rank.least links len ⦃ x =>
      (x = none ↔ ∀ j, keyOf (ranksOf links.val) j = none) ∧
      ∀ id k, x = some (id, k) → keyOf (ranksOf links.val) id.val = some k ∧
        ∀ j k', keyOf (ranksOf links.val) j = some k' → u128Lt k' k = false ⦄ := by
  unfold fictionet_wire.rank.least
  have row : ∀ j k, keyOf (ranksOf links.val) j = some k →
      ∃ i, i < len.val ∧ ordAt (ranksOf links.val) i = j := fun j k hj => by
    have := h.ranks.keyed j
    rw [hj] at this
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp this.symm
    exact ⟨i, h.ranks.bwd j i hi⟩
  split
  · rename_i hz
    have hz' : len.val = 0 := by scalar_tac
    rw [spec_ok]
    refine ⟨⟨fun _ j => ?_, fun _ => rfl⟩, fun _ _ e => by cases e⟩
    by_contra hk
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hk
    obtain ⟨i, hi, _⟩ := row j k hk
    omega
  · have hpos : 0 < len.val := by scalar_tac
    have hle := h.ranks.len_le
    have hf0 := h.ranks.lt hpos
    obtain ⟨k, hk⟩ := h.ranks.key hpos
    rw [length_ranksOf] at hle hf0
    rw [← port_eq _ _ (by omega)] at hf0 hk
    step as ⟨l, hl⟩
    subst hl
    step as ⟨l1, hl1⟩
    rw [hl1, time_eq _ _ hf0, hk]
    simp only [spec_ok]
    refine ⟨⟨fun e => (by cases e), fun hall => (by rw [hall] at hk; cases hk)⟩, fun id' k' e => ?_⟩
    cases e
    refine ⟨hk, fun j k'' hj => ?_⟩
    obtain ⟨i, hi, hoi⟩ := row j k'' hj
    exact heap_root u128_order h.heap i hi k'' k (by rw [get_ks, iteT hi, hoi, hj])
      (by rw [get_ks, iteT hpos, ← port_eq _ _ (by omega), hk])

/-- The ranking after the link at `port` got the key `key`: it is one, every
other port has its key, and the links are otherwise the same. -/
structure Ranking (links : Slice (LinkOver R)) (port : Nat) (key : Option U128) (len' : Usize)
    (links' : Slice (LinkOver R)) : Prop where
  rinv : RInv u128Lt (ranksOf links'.val) len'.val
  keys : ∀ j, keyOf (ranksOf links'.val) j = if j = port then key else keyOf (ranksOf links.val) j
  bodies : bodies links'.val = bodies links.val

/-- `up` and `down` from the row whose key changed, over links whose keys and
bodies are already right, make them a ranking. -/
theorem settle_spec {links links1 : Slice (LinkOver R)} {port : Nat} {key : Option U128}
    {len row : Usize} (h : Ranks (ranksOf links1.val) len.val ∧
      HoleInv u128Lt (ks (ranksOf links1.val) len.val) len.val row.val)
    (keys : ∀ j, keyOf (ranksOf links1.val) j =
      if j = port then key else keyOf (ranksOf links.val) j)
    (same : NetRanked.bodies links1.val = NetRanked.bodies links.val) :
    (do
      let (row1, links2) ← fictionet_wire.rank.up links1 row
      let links3 ← fictionet_wire.rank.down links2 len row1
      ok (len, links3)) ⦃ r => Ranking links port key r.1 r.2 ⦄ := by
  apply WP.spec_bind (up_loop_spec len.val _ links1 row rfl h.1 h.2)
  rintro ⟨row1, links2⟩ hu
  apply WP.spec_bind (down_loop_spec len _ links2 row1 rfl (Nat.le_of_lt hu.at_lt) hu.kept.ranks
    hu.down_inv)
  intro links3 ⟨hd, heap⟩
  have kept := hu.kept.trans hd
  exact (spec_ok _).2
    { rinv := { ranks := kept.ranks, heap := heap }
      keys := fun j => (kept.keys j).trans (keys j)
      bodies := kept.bodies.trans same }

/-- `set` gives `port` the key `time` and leaves every other key. -/
theorem set_spec (links : Slice (LinkOver R)) (len port : Usize) (time : U128)
    (h : RInv u128Lt (ranksOf links.val) len.val) (hp : port.val < links.val.length) :
    fictionet_wire.rank.set links len port time ⦃ r =>
      Ranking links port.val (some time) r.1 r.2 ⦄ := by
  unfold fictionet_wire.rank.set
  have hp' : port.val < (ranksOf links.val).length := by rwa [length_ranksOf]
  have hmax := links.property
  rw [index_mut_eq links port hp]
  simp only [bind_ok, uncurry_apply_pair]
  generalize hl1 : Slice.set links port _ = links1
  replace hl1 := congrArg Slice.val hl1
  rw [Slice.set_val_eq] at hl1
  have hr1 : ranksOf links1.val = timed (ranksOf links.val) port.val (some time) := by
    rw [← hl1]; exact ranksOf_set _ _ hp ({ · with time := some time })
  have hb1 : bodies links1.val = bodies links.val := by rw [← hl1, bodies_set _ _ hp]
  have hlen := bodies_length hb1
  step as ⟨l, hl⟩
  have hrow : l.rank.row.map (·.val) = rowOf (ranksOf links.val) port.val := by
    rw [hl, row_eq _ _ (by omega), hr1, rowOf_timed]
  cases hlr : l.rank.row with
  | none =>
    rw [hlr] at hrow
    have hlt := h.ranks.len_lt hp' hrow.symm
    rw [length_ranksOf] at hlt
    step with place_spec links1 port len (by omega) (by omega) as ⟨links2, hr2, hb2⟩
    step as ⟨len1, hlen1⟩
    rw [hr1] at hr2
    exact settle_spec (hr2 ▸ push_post h port len len1 hp' hrow.symm rfl hlen1 time)
      (fun j => by rw [hr2, keyOf_placed, keyOf_timed _ _ _ hp']) (hb2.trans hb1)
  | some row =>
    rw [hlr] at hrow
    simp only [bind_ok]
    exact settle_spec (hr1 ▸ change_post h port.val row.val hrow.symm time)
      (fun j => by rw [hr1, keyOf_timed _ _ _ hp']) hb1

/-- `clear` takes away the key of `port` and leaves every other key. -/
theorem clear_spec (links : Slice (LinkOver R)) (len port : Usize)
    (h : RInv u128Lt (ranksOf links.val) len.val) (hp : port.val < links.val.length) :
    fictionet_wire.rank.clear links len port ⦃ r =>
      Ranking links port.val none r.1 r.2 ⦄ := by
  unfold fictionet_wire.rank.clear
  step as ⟨l, hl⟩
  have hrow : l.rank.row.map (·.val) = rowOf (ranksOf links.val) port.val := by
    rw [hl, row_eq _ _ hp]
  cases hlr : l.rank.row with
  | none =>
    rw [hlr] at hrow
    have hk : keyOf (ranksOf links.val) port.val = none := by
      simpa [← hrow] using h.ranks.keyed port.val
    simp only [spec_ok]
    exact { rinv := h, keys := fun j => by grind, bodies := rfl }
  | some row =>
    rw [hlr] at hrow
    have hrl : row.val < len.val := (h.ranks.bwd _ _ hrow.symm).1
    have hle := h.ranks.len_le
    rw [length_ranksOf] at hle
    simp only
    rw [index_mut_eq links port hp]
    simp only [bind_ok, uncurry_apply_pair]
    rw [index_mut_eq _ port (by simpa using hp)]
    simp only [bind_ok, uncurry_apply_pair, Slice.set_val_eq, List.getElem_set_self]
    generalize hl1 : Slice.set (Slice.set links port _) port _ = links1
    replace hl1 := congrArg Slice.val hl1
    simp only [Slice.set_val_eq, List.set_set] at hl1
    have hr1 : ranksOf links1.val = cleared (ranksOf links.val) port.val := by
      rw [← hl1]; exact ranksOf_set _ _ hp ({ · with row := none, time := none })
    have hb1 : bodies links1.val = bodies links.val := by rw [← hl1, bodies_set _ _ hp]
    have hlen := bodies_length hb1
    step as ⟨last, hlast⟩
    split
    · rename_i heq
      subst heq
      rw [spec_ok]
      exact
        { rinv := hr1 ▸ pop_post h port.val row.val hrow.symm hlast
          keys := fun j => by rw [hr1, keyOf_cleared]
          bodies := hb1 }
    · rename_i hne
      step as ⟨l3, hl3⟩
      have hm : l3.rank.port.val = ordAt (ranksOf links.val) last.val := by
        rw [hl3, port_eq _ _ (by omega), hr1, ordAt_cleared]
      have hml := h.ranks.lt (show last.val < len.val by omega)
      rw [length_ranksOf] at hml
      step with place_spec links1 l3.rank.port row (by omega) (by omega) as ⟨links2, hr2, hb2⟩
      rw [hr1] at hr2
      exact settle_spec (hr2 ▸ fill_post h port.val last.val l3.rank.port row hrow.symm hlast
          (fun e => hne (by scalar_tac)) hm)
        (fun j => by rw [hr2, keyOf_placed, keyOf_cleared]) (hb2.trans hb1)

end NetRanked
