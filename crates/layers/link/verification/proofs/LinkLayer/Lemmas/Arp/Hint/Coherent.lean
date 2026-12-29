import LinkLayer.Effect.New
import LinkLayer.Effect.Constants
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Arp.ForgetFailure
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Keeps
import LinkLayer.Effect.ArpKept

/-! # IPv4 neighbour-hint coherence: the invariant and its start

`NeighbourCacheCoherent` / `LinkCoherent`: the reachable-state invariant
linking `neighbours_used` and `neighbour_hint` to the neighbour slice, which
gives the `hint_ok` premise of `LinkStationSend.wrap_sends`; `StateInv`
implies it, steps that keep the ARP table keep it, and `Link::new`
establishes it (`link_new_coherent`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer

/-! ## Part 2: Minimal reachable-state coherence invariant -/

/-- Minimal reachable-state coherence of `Link.neighbours_used` and
`Link.neighbour_hint` against the neighbour slice `v`:

1. `used_le`: `neighbours_used ≤ v.length`.
2. `tail_empty`: every slot at or beyond `neighbours_used` is `NO_NEIGHBOUR`
   (`kept = Empty ∧ until = 0`).
3. `hint_valid`: whenever `neighbour_hint.until ≠ 0`, `neighbour_hint.at` lies
   below `neighbours_used` and matches a `Resolved` row in `v`. -/
structure NeighbourCacheCoherent
    {M A N O N6 R6 D6 Ow OU : Type}
    (s : Link M A N O N6 R6 D6 Ow OU) (v : Slice Neighbour) : Prop where
  used_le : s.neighbours_used.val ≤ v.length
  tail_empty : ∀ j, s.neighbours_used.val ≤ j → j < v.length →
    ∀ n, v.val[j]? = some n → n.kept = .Empty ∧ n.failed.until = 0#u64
  hint_valid : s.neighbour_hint.until ≠ 0#u64 →
    s.neighbour_hint.at.val < s.neighbours_used.val ∧
    ∃ n, v.val[s.neighbour_hint.at.val]? = some n ∧
      n.kept = .Resolved ∧ n.address = s.neighbour_hint.address ∧
      n.link = s.neighbour_hint.link ∧ n.until = s.neighbour_hint.until

/-- `NeighbourCacheCoherent` specialized to `lm.State`. -/
abbrev LinkCoherent (s : lm.State) : Prop :=
  NeighbourCacheCoherent s s.neighbours.to_slice

/-- `NeighbourCacheCoherent` directly discharges the single added `hint_ok`
premise of `LinkStationSend.wrap_sends`. -/
theorem NeighbourCacheCoherent.hint_ok
    {M A N O N6 R6 D6 Ow OU : Type}
    {s : Link M A N O N6 R6 D6 Ow OU} {v : Slice Neighbour}
    (coh : NeighbourCacheCoherent s v) :
    s.neighbour_hint.until ≠ 0#u64 →
      ∃ n, v.val[s.neighbour_hint.at.val]? = some n ∧ n.kept = .Resolved ∧
        n.address = s.neighbour_hint.address ∧ n.link = s.neighbour_hint.link ∧
        n.until = s.neighbour_hint.until :=
  fun hnz => (coh.hint_valid hnz).2

/-- The end of a hold keeps the hint and the used places. -/
theorem FailureForgotten.coherent {s s₁ : lm.State} {address : U32} (forgotten : FailureForgotten s address s₁)
    (coherent : LinkCoherent s) : LinkCoherent s₁ := by
  have used := forgotten.used_bound ⟨by simpa using coherent.used_le, fun j past inside n at_ =>
    coherent.tail_empty j past (by simpa using inside) n (by simpa [Array.val_to_slice] using at_)⟩
  refine ⟨by simpa using used.1, fun j past inside n at_ => used.2 j past (by simpa using inside) n
    (by simpa [Array.val_to_slice] using at_), fun set_ => ?_⟩
  simpa [Array.val_to_slice] using forgotten.hint (by simpa [Array.val_to_slice] using coherent.hint_valid) set_

/-- `StateInv` implies `LinkCoherent`. -/
theorem LinkCoherent.of_stateInv {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) : LinkCoherent s where
  used_le := by
    simp only [Slice.length, nb_slice_val]
    exact inv.nb_used_bound.1
  tail_empty := fun j hge hlt n hn => by
    simp only [Slice.length, nb_slice_val] at hlt
    simp only [nb_slice_val] at hn
    exact inv.nb_used_bound.2 j hge hlt n hn
  hint_valid := fun hnz => by
    obtain ⟨hlt, n, hget, row⟩ := inv.nb_hint_valid hnz
    exact ⟨hlt, n, by simpa [nb_slice_val] using hget, row⟩

theorem LinkCoherent.of_unchanged {s s' : lm.State}
    (coh : LinkCoherent s) (h : ArpCacheUnchanged s s') : LinkCoherent s' where
  used_le := by rw [h.1, h.2.1]; exact coh.used_le
  tail_empty := by rw [h.1, h.2.1]; exact coh.tail_empty
  hint_valid := by rw [h.1, h.2.1, h.2.2]; exact coh.hint_valid

/-- `LinkCoherent` is kept by a step that keeps the ARP table, its used
prefix and its hint (`LinkRecord.Keeps`). -/
theorem LinkCoherent.of_keeps {cs : List LinkRecord.Part} {s s' : lm.State}
    (coh : LinkCoherent s) (h : LinkRecord.Keeps cs s s')
    (h1 : LinkRecord.Part.neighbours ∉ cs := by decide)
    (h2 : LinkRecord.Part.neighboursUsed ∉ cs := by decide)
    (h3 : LinkRecord.Part.neighbourHint ∉ cs := by decide) : LinkCoherent s' :=
  coh.of_unchanged ⟨h.neighbours h1, h.neighbours_used h2, h.neighbour_hint h3⟩

theorem table_len (s : lm.State) : s.neighbours.to_slice.length = s.neighbours.val.length := by
  simp [Slice.length, nb_slice_val]

theorem slice_getElem_eq_array (s : lm.State) (i : Nat) :
    s.neighbours.to_slice.val[i]? = s.neighbours.val[i]? := by
  simp [nb_slice_val]

/-! ## Part 3: Establishment by `Link::new` -/

/-- A new Link's ARP table holds only empty rows. -/
theorem link_new_rows (config : memory.Config) (arenas : lm.Arenas)
    (medium : Medium) (address : Std.Array U8 6#usize)
    (sources : Sources) (deviceMtu : U32) (s : lm.State)
    (h : Link.new lm.mem config arenas medium address sources deviceMtu = ok (some s)) :
    s.neighbours.val = List.replicate s.neighbours.val.length NO_NEIGHBOUR := by
  match (link_new_effect lm.mem config arenas medium address sources deviceMtu (some s)).mp h with
  | .created (nbFilled := nbFilled) (nbMut := nbMut) (nbFill := nbFill) (fields := fields) .. =>
    rw [mem_nb_mut, ok.injEq, Prod.mk.injEq] at nbMut
    obtain ⟨rfl, rfl⟩ := nbMut
    have hfill : nbFilled.val = List.replicate arenas.neighbours.val.length NO_NEIGHBOUR := by
      obtain ⟨sFilled, hsFilled, -, hmem_f⟩ := LinkStationSend.ok_of_spec
        (core.slice.Slice.fill.spec Neighbour.Insts.CoreCloneClone
          arenas.neighbours.to_slice NO_NEIGHBOUR (nb_clone_eq _))
      rw [hsFilled, ok.injEq] at nbFill
      subst nbFill
      have hlen8 : arenas.neighbours.to_slice.length = arenas.neighbours.val.length := by
        simp [Slice.length, nb_slice_val]
      simpa [hlen8] using hmem_f
    have shown := (arenas.neighbours.back_val nbFilled (by rw [hfill, List.length_replicate])).trans hfill
    rw [fields.neighboursEq, shown, List.length_replicate]

/-- `Link::new` establishes `LinkCoherent` for every constructed link. -/
theorem link_new_coherent (config : memory.Config) (arenas : lm.Arenas)
    (medium : Medium) (address : Std.Array U8 6#usize)
    (sources : Sources) (deviceMtu : U32) (s : lm.State)
    (h : Link.new lm.mem config arenas medium address sources deviceMtu = ok (some s)) :
    LinkCoherent s := by
  match (link_new_effect lm.mem config arenas medium address sources deviceMtu (some s)).mp h with
  | .created (fields := fields) .. =>
    have hnb_val := link_new_rows config arenas medium address sources deviceMtu s h
    refine ⟨?_, ?_, ?_⟩
    · rw [fields.neighboursUsedEq, table_len]; exact Nat.zero_le _
    · intro j _ _ n hn
      rw [slice_getElem_eq_array, hnb_val] at hn
      have hmem := List.mem_of_getElem? hn
      obtain ⟨-, rfl⟩ := List.mem_replicate.mp hmem
      exact ⟨by simp [LinkEffect.no_neighbour_eq], by simp [LinkEffect.no_neighbour_eq]⟩
    · intro hnz
      rw [fields.neighbourHintEq] at hnz
      exact absurd (show NeighbourHint.EMPTY.until = 0#u64 by simp [LinkEffect.empty_hint_eq]) hnz

end LinkLayerArp
