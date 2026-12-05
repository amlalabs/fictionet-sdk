import UdpLayer.Lemmas.Rfc.Notation
import UdpLayer.Lemmas.Rfc.Prepare
import UdpLayer.Lemmas.Sim.New
import UdpLayer.Record.Build.Addresses
import UdpLayer.Record.Build.Queue

/-! # RFC acceptance of the UDP layer: the storage

The slices, the one-row socket table and the host's address arena the
acceptance examples (`LayerUdpAcceptance.lean`) run the layer on, and that
they read back. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

namespace UdpLayerAcceptance

/-- A slice of a list. -/
def sl {T : Type} (l : List T) (h : l.length ≤ 4294967295 := by decide) : Slice T :=
  Slice.from l (by have := h; scalar_tac)

/-- The identity views of a slice. -/
def refS (T : Type) : core.convert.AsRef (Slice T) (Slice T) := ⟨fun x => ok x⟩
def mutS (T : Type) : core.convert.AsMut (Slice T) (Slice T) := ⟨fun x => ok (x, fun y => y)⟩

abbrev Sock := Socket (Slice Meta) (Slice U8)

/-- The identity view of the host's address set. -/
def refAd : core.convert.AsRef memory.Addresses memory.Addresses := ⟨fun x => ok x⟩

/-- A host with no other address. -/
def noAddrs : memory.Addresses :=
  (UdpBuild.addresses (Std.Array.make 4#usize [0#u32, 0#u32, 0#u32, 0#u32]) (Std.Array.make 4#usize [0#u128, 0#u128, 0#u128, 0#u128]))

theorem g4_zero : group4 0#u32 = ok false := by
  obtain ⟨g, hg, hgv⟩ := group4_spec (0#u32)
  have hg' : g = false := by
    cases g
    · rfl
    · exact absurd (hgv.1 rfl) (by decide)
  rw [hg, hg']

theorem g6_zero : group6 0#u128 = ok false := by
  obtain ⟨g, hg, hgv⟩ := group6_spec (0#u128)
  have hg' : g = false := by
    cases g
    · rfl
    · exact absurd (hgv.1 rfl) (by decide)
  rw [hg, hg']

/-- `noAddrs` holds no group address and no IPv4 address. -/
theorem noAddrs_ok (s4 : U32) : ∃ ad, refAd.as_ref noAddrs = ok ad ∧
    (∀ x ∈ ad.v4.val, group4 x = ok false ∧ (s4 = 0#u32 → x = 0#u32)) ∧
    ∀ x ∈ ad.v6.val, group6 x = ok false := by
  refine ⟨noAddrs, rfl, fun x hx => ?_, fun x hx => ?_⟩
  · have : x = 0#u32 := by simpa [noAddrs, Std.Array.make] using hx
    subst this; exact ⟨g4_zero, fun _ => rfl⟩
  · have : x = 0#u128 := by simpa [noAddrs, Std.Array.make] using hx
    subst this; exact g6_zero

theorem any_group_none : any_group noAddrs = ok false := by
  unfold any_group
  obtain ⟨ad, had, h4, h6⟩ := noAddrs_ok 0#u32
  simp only [refAd, Result.ok.injEq] at had; subst had
  exact UdpLayerSim.any_group_loop_false noAddrs (fun x hx => (h4 x hx).1) h6 4 0#usize rfl

/-- One row of sockets, or none. -/
def oneRow : fictionet_core.layer.Rows (Option Sock) Sock where
  count := fun _ => ok 1#usize
  row := fun r i => ok (if i = 0#usize then r else none)
  row_mut := fun r i => ok (if i = 0#usize then r else none, fun o => if i = 0#usize then o else r)

/-- 192.0.2.1 and 198.51.100.2. -/
def src4 : fictionet_core.addresses.Address := .V4 (Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 1#u8])
def dst4 : fictionet_core.addresses.Address :=
  .V4 (Std.Array.make 4#usize [198#u8, 51#u8, 100#u8, 2#u8])

/-- An empty send queue. -/
def emptyTx : Queue (Slice Meta) (Slice U8) := UdpBuild.queue (sl [Meta.EMPTY]) (sl [])

theorem lawfulS (T : Type) : lawful (refS T) (mutS T) :=
  fun x => ⟨x, fun y => y, rfl, rfl, fun _ _ => rfl⟩

theorem oneRow_R (r : Option Sock) :
    ∀ i, ∃ o back, oneRow.row r i = ok o ∧ oneRow.row_mut r i = ok (o, back) :=
  fun _ => ⟨_, _, rfl, rfl⟩

theorem oneRow_some {r : Option Sock} {i : Usize} {s : Sock} (hi : i.val < (1#usize).val)
    (h : oneRow.row r i = ok (some s)) : i = 0#usize ∧ r = some s := by
  have hi0 : i = 0#usize := UScalar.eq_of_val_eq (by simp at hi ⊢; omega)
  subst hi0
  simp [oneRow] at h
  exact ⟨rfl, h⟩

theorem oneRow_law : (rowsLaw oneRow) := by
  refine ⟨fun _ _ => ⟨_, _, rfl, rfl⟩, fun t i s back h s' => ?_⟩
  simp only [oneRow, Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  by_cases hi : i = 0#usize
  · subst hi
    refine ⟨rfl, fun j => ?_⟩
    simp only [oneRow, ↓reduceIte]
    by_cases hj : j = 0#usize
    · simp [hj]
    · simp [hj]
  · simp [hi] at h1

end UdpLayerAcceptance
