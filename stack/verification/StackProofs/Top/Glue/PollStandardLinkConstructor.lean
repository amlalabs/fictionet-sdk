import FictionetStack.Groups.link_layer
import LinkLayer.Inv.State.NewTick.Construction
import FictionetStack.Groups.Stack_new

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState
set_option autoImplicit false

namespace StackGlue.Poll

private def defaultLinkLayout : memory.Layout :=
  ⟨4#usize, 8#usize, 4#usize, 8#usize, 2#usize, 8#usize, 8#usize, 16#usize, 32#usize⟩

private theorem linkOwedPlaces :
    memory.owed_up_places 16#usize 8#usize 8#usize = ok 32#usize := by
  have places : core.num.Usize.saturating_add
      (core.num.Usize.saturating_add 16#usize 8#usize) 8#usize = 32#usize := by
    apply UScalar.eq_of_val_eq
    rw [core.num.Usize.saturating_add_val_eq, core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]
    have large : 32 ≤ Usize.max := by scalar_tac
    change min Usize.max (min Usize.max (16 + 8) + 8) = 32
    rw [Nat.min_eq_right (by omega : 16 + 8 ≤ Usize.max), Nat.min_eq_right (by omega : 16 + 8 + 8 ≤ Usize.max)]
  simp only [memory.owed_up_places, lift, Std.bind_ok, places]

private theorem default_link_layout :
    memory.layout memory.Config.DEFAULT = ok defaultLinkLayout := by
  simp only [memory.layout, memory.Config.DEFAULT, ADDRESSES, NEIGHBOURS, nd.ADDRESSES6, nd.NEIGHBOURS6,
    nd.ROUTERS6, nd.DESTS6, OWED, OWED_UP, memory.at_least_one, memory.at_least_two, ↓reduceIte,
    show (8#usize : Usize) ≠ 0#usize by decide, show ¬ (2#usize : Usize) < 2#usize by decide,
    Std.bind_ok, linkOwedPlaces, defaultLinkLayout]

private theorem default_link_arenas_fit (arenas : ArrayArenas) :
    memory.Arenas.fit Mem arenas defaultLinkLayout = ok true := by
  have length {α : Type} {n : Usize} (a : Std.Array α n) : a.to_slice.len = n := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice, a.property]
  simp only [memory.Arenas.fit, array_as_ref_eq, Std.bind_ok, length, defaultLinkLayout, linkOwedPlaces]
  simp

private theorem default_nd_construction (arenas : ArrayArenas) (sources : Sources) :
    ∃ state, nd.Nd.new Mem sources.nd sources.dad arenas.own arenas.neighbours6 arenas.routers6
      arenas.destinations6 1500#u32 = ok state := by
  obtain ⟨random, into, randOk⟩ := LinkEffect.Nd.into_stream_spec sources.nd
  obtain ⟨reachable, next, sample, _⟩ := LinkEffect.Nd.sample_from_spec random nd.REACHABLE_TIME_MS
    (by simp [nd.REACHABLE_TIME_MS, U32.max, U32.numBits, UScalarTy.numBits]) randOk
  obtain ⟨nonce, dad, _⟩ := LinkEffect.Nd.dad_into_stream_spec sources.dad
  obtain ⟨own, ownFill, _, _⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec nd.Own.Insts.CoreCloneClone arenas.own.to_slice nd.NO_OWN (own_clone_eq _))
  obtain ⟨cache, cacheFill, _, _⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec nd.Neighbour6.Insts.CoreCloneClone arenas.neighbours6.to_slice
      nd.NO_NEIGHBOUR6 (nb6_clone_eq _))
  obtain ⟨routers, routersFill, _, _⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec nd.Router6.Insts.CoreCloneClone arenas.routers6.to_slice
      nd.NO_ROUTER6 (router6_clone_eq _))
  obtain ⟨dests, destsFill, _, _⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec nd.Dest6.Insts.CoreCloneClone arenas.destinations6.to_slice
      nd.NO_DEST6 (dest6_clone_eq _))
  unfold nd.Nd.new
  simp [into, sample, dad, array_as_mut_eq, ownFill, cacheFill, routersFill, destsFill]

/-- At the standard 1500-byte MTU the array-backed link constructor accepts
bare IP and Ethernet with a valid hardware address. -/
theorem standard_link_constructor
    (medium : Medium) (address : Array U8 6#usize) (sources : Sources)
    (valid : LinkEffect.isInvalidEthAddress medium address = false) :
    ∃ link, fictionet_stack.link_layer medium address 1500#u32 sources = ok (some link) := by
  unfold fictionet_stack.link_layer
  unfold memory.ArenasArraysArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32.arrays
  simp only [Std.bind_ok]
  generalize arenasEq : ({
    addresses := Array.repeat 4#usize 0#u32
    broadcasts := Array.repeat 4#usize 0#u32
    neighbours := Array.repeat 8#usize NO_NEIGHBOUR
    own := Array.repeat 4#usize nd.NO_OWN
    neighbours6 := Array.repeat 8#usize nd.NO_NEIGHBOUR6
    routers6 := Array.repeat 2#usize nd.NO_ROUTER6
    destinations6 := Array.repeat 8#usize nd.NO_DEST6
    owed := Array.repeat 8#usize NOTHING_OWED
    owed_up := Array.repeat 32#usize NOTHING_UP } : ArrayArenas) = arenas
  clear arenasEq
  change ∃ link, Link.new Mem memory.Config.DEFAULT arenas medium address
    sources 1500#u32 = ok (some link)
  obtain ⟨nd, madeNd⟩ := default_nd_construction arenas sources
  obtain ⟨neighbours, fillNeighbours, _, _⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec Neighbour.Insts.CoreCloneClone arenas.neighbours.to_slice NO_NEIGHBOUR (nb_clone_eq _))
  obtain ⟨up, fillUp, _, _⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec OwedUp.Insts.CoreCloneClone arenas.owed_up.to_slice NOTHING_UP (up_clone_eq _))
  let link := LinkEffect.newLink arenas medium address 1500#u32 nd (arrayMutBack arenas.neighbours neighbours)
    (arrayMutBack arenas.owed_up up) memory.Config.DEFAULT.addresses memory.Config.DEFAULT.upward_notices
    memory.Config.DEFAULT.unreachable_ms
  refine ⟨link, LinkEffect.link_new_of_run _ _ _ _ _ _ _ _ (.created (layout := defaultLinkLayout)
    (ndState := nd) (nbSlice := arenas.neighbours.to_slice) (nbBack := arrayMutBack arenas.neighbours)
    (nbFilled := neighbours) (upSlice := arenas.owed_up.to_slice) (upBack := arrayMutBack arenas.owed_up)
    (upFilled := up) default_link_layout (default_link_arenas_fit arenas) ?_ ?_ ?_ valid
    madeNd rfl fillNeighbours rfl fillUp ?_)⟩
  · simp [memory.Config.DEFAULT, UNREACHABLE_DEFAULT_MS]
  · decide
  · decide
  · constructor <;> rfl

#print axioms standard_link_constructor

end StackGlue.Poll
