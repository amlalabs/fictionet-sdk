import FictionetRouter.Groups.places_CONFIG
import FictionetRouter.Groups.places_empty
import FictionetRouter.Groups.places_Places
import FictionetRouter.Groups.places_Places_Insts_Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32_IS_ROUTER
import FictionetLayerLink.Groups.Medium
import FictionetLayerLink.Groups.nd_Enabled
import FictionetLayerLink.Groups.memory_Config
import FictionetLayerLink.Groups.memory_Layout
import Library

/-! # Effect lemmas for `places`

The router link configuration and empty link arenas always succeed, and the
router arenas fit the layout of `places::CONFIG`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link

set_option autoImplicit false

namespace RouterProofs.Effect.Places

/-- Concrete link configuration for a router port. -/
def routerConfig : memory.Config :=
  { memory.Config.DEFAULT with addresses6 := 8#usize, unreachable_ms := 1#u64 }

/-- Concrete layout matching `places::CONFIG`. -/
def routerLayout : memory.Layout :=
  ⟨4#usize, 8#usize, 8#usize, 8#usize, 2#usize, 8#usize, 8#usize, 16#usize, 32#usize⟩

/-- The `Memory` instance for router ports. -/
abbrev placesMem :=
  places.Places.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32

/-- Link state parameterized by router `Places`. -/
abbrev PLink :=
  Link places.Places (Std.Array U32 4#usize) (Std.Array Neighbour 8#usize)
    (Std.Array nd.Own 8#usize) (Std.Array nd.Neighbour6 8#usize) (Std.Array nd.Router6 2#usize)
    (Std.Array nd.Dest6 8#usize) (Std.Array Owed 8#usize) (Std.Array OwedUp 32#usize)

/-- Neighbor Discovery state parameterized by router `Places`. -/
abbrev PNd :=
  nd.Nd places.Places (Std.Array U32 4#usize) (Std.Array Neighbour 8#usize)
    (Std.Array nd.Own 8#usize) (Std.Array nd.Neighbour6 8#usize) (Std.Array nd.Router6 2#usize)
    (Std.Array nd.Dest6 8#usize) (Std.Array Owed 8#usize) (Std.Array OwedUp 32#usize)

/-- `places::CONFIG` evaluates to `routerConfig`. -/
theorem places_config_ok : places.CONFIG = ok routerConfig := by
  unfold places.CONFIG routerConfig
  have hmul : (2#usize : Usize) * nd.ADDRESSES6 = ok 8#usize := by
    simp only [nd.ADDRESSES6]
    obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec
      (Usize.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
    have h8 : r = 8#usize := UScalar.eq_of_val_eq (by scalar_tac)
    subst h8
    exact hr
  simp only [hmul, Std.bind_ok]

/-- `places::empty` returns empty link arenas for a router port. -/
theorem places_empty_ok :
    ∃ arenas, places.empty = ok arenas := by
  unfold places.empty
    memory.ArenasArraysArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32.arrays
  simp only [Std.bind_ok]
  exact ⟨_, rfl⟩

private theorem router_owed_places : memory.owed_up_places 16#usize 8#usize 8#usize = ok 32#usize := by
  have hplaces : core.num.Usize.saturating_add
      (core.num.Usize.saturating_add 16#usize 8#usize) 8#usize = 32#usize := by
    apply UScalar.eq_of_val_eq
    rw [core.num.Usize.saturating_add_val_eq, core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]
    have hlarge : 32 ≤ Usize.max := by scalar_tac
    change min Usize.max (min Usize.max (16 + 8) + 8) = 32
    omega
  simp only [memory.owed_up_places, lift, Std.bind_ok, hplaces]

/-- `memory::layout` succeeds on `routerConfig`. -/
theorem router_layout_ok : memory.layout routerConfig = ok routerLayout := by
  simp only [memory.layout, routerConfig, memory.Config.DEFAULT, ADDRESSES, NEIGHBOURS,
    nd.NEIGHBOURS6, nd.ROUTERS6, nd.DESTS6, OWED, OWED_UP, memory.at_least_one, memory.at_least_two,
    ↓reduceIte, show (8#usize : Usize) ≠ 0#usize by decide,
    show ¬ (2#usize : Usize) < 2#usize by decide, Std.bind_ok, router_owed_places, routerLayout]

private theorem array_as_ref_ok {α : Type} {n : Usize} (a : Std.Array α n) :
    Array.Insts.CoreConvertAsRefSlice.as_ref a = ok a.to_slice := rfl

/-- Every `Arenas Places` fits `routerLayout`. -/
theorem places_arenas_fit
    (arenas : memory.Arenas places.Places (Std.Array U32 4#usize) (Std.Array Neighbour 8#usize)
      (Std.Array nd.Own 8#usize) (Std.Array nd.Neighbour6 8#usize) (Std.Array nd.Router6 2#usize)
      (Std.Array nd.Dest6 8#usize) (Std.Array Owed 8#usize) (Std.Array OwedUp 32#usize)) :
    memory.Arenas.fit placesMem arenas routerLayout = ok true := by
  have hlen {α : Type} {n : Usize} (a : Std.Array α n) : a.to_slice.len = n := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice, a.property]
  simp only [memory.Arenas.fit, array_as_ref_ok, Std.bind_ok, hlen, routerLayout,
    router_owed_places]
  simp

end RouterProofs.Effect.Places
