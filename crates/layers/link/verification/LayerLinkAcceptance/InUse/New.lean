import LayerLinkAcceptance.InUse
import LinkLayer.Effect.NdNew
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Lemmas.StationSend
import LinkLayer.Top.Nd.Bridge

/-! # The constructor at the default configuration, and how many IPv4 addresses it has room for -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkInUse

private theorem length_eq {α : Type} {n : Usize} (a : Std.Array α n) : Slice.len a.to_slice = n :=
  UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice])

private theorem default_places : memory.owed_up_places 16#usize 8#usize 8#usize = ok 32#usize := by
  unfold memory.owed_up_places
  simp only [lift, Std.bind_ok, ok.injEq]
  apply UScalar.eq_of_val_eq
  rw [core.num.Usize.saturating_add_val_eq, core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]
  have room : 32 < Usize.max := by scalar_tac
  change min Usize.max (min Usize.max (16 + 8) + 8) = 32
  omega

private theorem default_layout : memory.layout memory.Config.DEFAULT =
    ok ⟨4#usize, 8#usize, 4#usize, 8#usize, 2#usize, 8#usize, 8#usize, 16#usize, 32#usize⟩ := by
  unfold memory.layout memory.at_least_one memory.at_least_two memory.Config.DEFAULT
  simp only [ADDRESSES, NEIGHBOURS, nd.ADDRESSES6, nd.NEIGHBOURS6, nd.ROUTERS6, nd.DESTS6, OWED, OWED_UP,
    show ¬ (8#usize = 0#usize) by decide, show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, Std.bind_ok,
    default_places]

private theorem default_fit (arenas : ArrayArenas) : memory.Arenas.fit Mem arenas
    ⟨4#usize, 8#usize, 4#usize, 8#usize, 2#usize, 8#usize, 8#usize, 16#usize, 32#usize⟩ = ok true := by
  unfold memory.Arenas.fit
  simp only [array_as_ref_eq, Std.bind_ok, length_eq, default_places,
    show ¬ (4#usize < 4#usize) by decide, show ¬ (8#usize < 8#usize) by decide,
    show ¬ (2#usize < 2#usize) by decide, show (32#usize ≥ 32#usize) by decide,
    ↓reduceIte, decide_false, Bool.or_self, Bool.false_eq_true, decide_true, Bool.and_self]

private theorem nd_new_returns (arenas : ArrayArenas) (sources : Sources) (mtu : U32) :
    ∃ state, nd.Nd.new Mem sources.nd sources.dad arenas.own arenas.neighbours6 arenas.routers6
      arenas.destinations6 mtu = ok state := by
  obtain ⟨r0, stream, bounded⟩ := LinkEffect.Nd.into_stream_spec sources.nd
  obtain ⟨nonces, dad, -⟩ := LinkEffect.Nd.dad_into_stream_spec sources.dad
  obtain ⟨rm, next, sample, -⟩ := LinkEffect.Nd.sample_from_spec r0 nd.REACHABLE_TIME_MS
    (by simp [nd.REACHABLE_TIME_MS, U32.max, U32.numBits, UScalarTy.numBits]) bounded
  obtain ⟨own, one, -⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec nd.Own.Insts.CoreCloneClone arenas.own.to_slice nd.NO_OWN (own_clone_eq _))
  obtain ⟨cache, two, -⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec nd.Neighbour6.Insts.CoreCloneClone arenas.neighbours6.to_slice
      nd.NO_NEIGHBOUR6 (nb6_clone_eq _))
  obtain ⟨routers, three, -⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec nd.Router6.Insts.CoreCloneClone arenas.routers6.to_slice nd.NO_ROUTER6
      (router6_clone_eq _))
  obtain ⟨dests, four, -⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec nd.Dest6.Insts.CoreCloneClone arenas.destinations6.to_slice nd.NO_DEST6
      (dest6_clone_eq _))
  unfold nd.Nd.new
  simp only [stream, Std.bind_ok, sample, dad, is_router_default, Bool.false_eq_true, ↓reduceIte, array_as_mut_eq, one, two, three, four, Std.uncurry_apply_pair]
  exact ⟨_, rfl⟩

/-- The default configuration is taken on every medium, for every MTU of 68 to 65535 octets. -/
theorem new_default (arenas : ArrayArenas) (medium : Medium) (address : Std.Array U8 6#usize) (sources : Sources)
    (mtu : U32) (least : 68 ≤ mtu.val) (most : mtu.val ≤ 65535)
    (valid : LinkEffect.isInvalidEthAddress medium address = false) :
    ∃ s, Link.new Mem memory.Config.DEFAULT arenas medium address sources mtu = ok (some s) := by
  obtain ⟨state, nd_ran⟩ := nd_new_returns arenas sources mtu
  obtain ⟨rows, one, -⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec Neighbour.Insts.CoreCloneClone arenas.neighbours.to_slice NO_NEIGHBOUR
      (nb_clone_eq _))
  obtain ⟨notices, two, -⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec OwedUp.Insts.CoreCloneClone arenas.owed_up.to_slice NOTHING_UP (up_clone_eq _))
  exact ⟨_, LinkEffect.link_new_of_run Mem _ _ _ _ _ _ _ (.created default_layout (default_fit arenas)
    (by simp [memory.Config.DEFAULT, UNREACHABLE_DEFAULT_MS]) least most valid nd_ran (array_as_mut_eq _) one
    (array_as_mut_eq _) two
    (link := LinkEffect.newLink arenas medium address mtu state _ _ _ _ _)
    (by constructor <;> rfl))⟩

/-- The arrays of `memory::Arrays` have four places for IPv4 addresses, so no more are configured. -/
theorem addresses_le_four {config : memory.Config} {arenas : ArrayArenas} {layout : memory.Layout}
    (laid : memory.layout config = ok layout) (fit : memory.Arenas.fit Mem arenas layout = ok true) :
    config.addresses.val ≤ 4 := by
  unfold memory.layout at laid
  obtain ⟨_, -, laid⟩ := Library.bind_ok_inv laid
  obtain ⟨_, -, laid⟩ := Library.bind_ok_inv laid
  obtain ⟨_, -, laid⟩ := Library.bind_ok_inv laid
  obtain ⟨_, -, laid⟩ := Library.bind_ok_inv laid
  obtain ⟨_, -, laid⟩ := Library.bind_ok_inv laid
  rw [ok.injEq] at laid
  subst laid
  unfold memory.Arenas.fit at fit
  simp only [array_as_ref_eq, Std.bind_ok, length_eq] at fit
  by_contra more
  have over : 4#usize < config.addresses := by
    show (4#usize).val < config.addresses.val
    have : (4#usize : Usize).val = 4 := rfl
    omega
  simp [over] at fit

end LinkInUse
