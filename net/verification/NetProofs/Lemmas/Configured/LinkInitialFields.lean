import LinkLayer.Inv.State.Invariant
import Table
import Library

/-! # Initial Link storage and field readback -/

open Aeneas Aeneas.Std Result
open TableProofs (ok_of_spec)

set_option autoImplicit false

namespace NetTopCore

private abbrev bind_eq_ok_elim := @Library.bind_ok_inv

abbrev LinkMem :=
  fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32

abbrev ArrayLink :=
  fictionet_layer_link.Link fictionet_layer_link.memory.Arrays
    (Std.Array U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
    (Std.Array fictionet_layer_link.nd.Own 4#usize)
    (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
    (Std.Array fictionet_layer_link.nd.Router6 2#usize) (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
    (Std.Array fictionet_layer_link.Owed 8#usize)
    (Std.Array fictionet_layer_link.OwedUp 32#usize)

abbrev ArrayLinkArenas :=
  fictionet_layer_link.memory.Arenas fictionet_layer_link.memory.Arrays
    (Std.Array U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
    (Std.Array fictionet_layer_link.nd.Own 4#usize)
    (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
    (Std.Array fictionet_layer_link.nd.Router6 2#usize) (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
    (Std.Array fictionet_layer_link.Owed 8#usize)
    (Std.Array fictionet_layer_link.OwedUp 32#usize)

/-- What `Link::new` leaves in the parts the configured start reads: no
IPv4 address or broadcast, no neighbour row in use, no IPv6 address or
router, nothing owed up, the clock at 0 and no ARP timer. -/
theorem link_new_initial_fields
    (arenas : ArrayLinkArenas) (medium : fictionet_layer_link.Medium)
    (address : Std.Array U8 6#usize) (sources : fictionet_layer_link.Sources)
    (deviceMtu : U32) (link : ArrayLink)
    (hnew : fictionet_layer_link.Link.new LinkMem fictionet_layer_link.memory.Config.DEFAULT
      arenas medium address sources deviceMtu = ok (some link)) :
    link.addresses_len = 0#usize ∧
    link.broadcasts_len = 0#usize ∧
    link.neighbours.val = List.replicate 8 fictionet_layer_link.NO_NEIGHBOUR ∧
    link.neighbours_used = 0#usize ∧
    link.nd.own_len = 0#usize ∧
    link.nd.routers.val = List.replicate 2 fictionet_layer_link.nd.NO_ROUTER6 ∧
    link.owed_up_len = 0#usize ∧
    link.now = 0#u64 ∧
    link.arp_due = core.num.U64.MAX := by
  unfold fictionet_layer_link.Link.new at hnew
  obtain ⟨l, _, hnew⟩ := bind_eq_ok_elim hnew
  obtain ⟨bfit, _, hnew⟩ := bind_eq_ok_elim hnew
  obtain ⟨maxMtu, _, hnew⟩ := bind_eq_ok_elim hnew
  split at hnew
  · simp at hnew
  · obtain ⟨b1, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i0, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i1, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i2, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i3, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i4, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i5, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i6, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i7, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i8, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i9, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i10, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i11, _, hnew⟩ := bind_eq_ok_elim hnew
    split at hnew
    · simp at hnew
    · obtain ⟨nd0, hnd, hnew⟩ := bind_eq_ok_elim hnew
      obtain ⟨⟨s_nb, back_nb⟩, hmut_nb, hnew⟩ := bind_eq_ok_elim hnew
      obtain ⟨s1_nb, hfill_nb, hnew⟩ := bind_eq_ok_elim hnew
      obtain ⟨⟨s_up, back_up⟩, hmut_up, hnew⟩ := bind_eq_ok_elim hnew
      obtain ⟨s1_up, hfill_up, hnew⟩ := bind_eq_ok_elim hnew
      simp only [Result.ok.injEq, Option.some.injEq] at hnew
      subst hnew
      have hmut_eq : (s_nb, back_nb) = (arenas.neighbours.to_slice, LinkLayerState.arrayMutBack arenas.neighbours) := by
        have hm := LinkLayerState.array_as_mut_eq arenas.neighbours
        change LinkMem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut arenas.neighbours = _ at hmut_nb
        rw [LinkLayerState.mem_nb_mut, hm, Result.ok.injEq] at hmut_nb
        exact hmut_nb.symm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmut_eq
      obtain ⟨nb_filled, hnb_ok, _, hnb_val⟩ := ok_of_spec
        (core.slice.Slice.fill.spec fictionet_layer_link.Neighbour.Insts.CoreCloneClone
          arenas.neighbours.to_slice fictionet_layer_link.NO_NEIGHBOUR
          (LinkLayerState.nb_clone_eq fictionet_layer_link.NO_NEIGHBOUR))
      rw [hnb_ok, Result.ok.injEq] at hfill_nb
      subst hfill_nb
      simp only [Slice.length, Std.Array.val_to_slice, arenas.neighbours.property] at hnb_val
      have hnb_rep : (LinkLayerState.arrayMutBack arenas.neighbours nb_filled).val =
          List.replicate 8 fictionet_layer_link.NO_NEIGHBOUR := by
        rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hnb_val]; simp)]
        simpa using hnb_val
      unfold fictionet_layer_link.nd.Nd.new at hnd
      obtain ⟨random0, _, hnd⟩ := bind_eq_ok_elim hnd
      obtain ⟨⟨rm, st'⟩, _, hnd⟩ := bind_eq_ok_elim hnd
      obtain ⟨_, _, hnd⟩ := bind_eq_ok_elim hnd
      obtain ⟨⟨s_own, back_own⟩, _, hnd⟩ := bind_eq_ok_elim hnd
      obtain ⟨s1_own, _, hnd⟩ := bind_eq_ok_elim hnd
      obtain ⟨⟨s_cache, back_cache⟩, _, hnd⟩ := bind_eq_ok_elim hnd
      obtain ⟨s1_cache, _, hnd⟩ := bind_eq_ok_elim hnd
      obtain ⟨⟨s_rt, back_rt⟩, hmut_rt, hnd⟩ := bind_eq_ok_elim hnd
      obtain ⟨s1_rt, hfill_rt, hnd⟩ := bind_eq_ok_elim hnd
      obtain ⟨⟨s_d, back_d⟩, _, hnd⟩ := bind_eq_ok_elim hnd
      obtain ⟨s1_d, _, hnd⟩ := bind_eq_ok_elim hnd
      simp only [Result.ok.injEq] at hnd
      subst hnd
      have hmut_rt_eq : (s_rt, back_rt) = (arenas.routers6.to_slice, LinkLayerState.arrayMutBack arenas.routers6) := by
        have hm := LinkLayerState.array_as_mut_eq arenas.routers6
        rw [LinkLayerState.mem_routers_mut, hm, Result.ok.injEq] at hmut_rt
        exact hmut_rt.symm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmut_rt_eq
      obtain ⟨rt_filled, hrt_ok, _, hrt_val⟩ := ok_of_spec
        (core.slice.Slice.fill.spec fictionet_layer_link.nd.Router6.Insts.CoreCloneClone
          arenas.routers6.to_slice fictionet_layer_link.nd.NO_ROUTER6
          (LinkLayerState.router6_clone_eq fictionet_layer_link.nd.NO_ROUTER6))
      rw [hrt_ok, Result.ok.injEq] at hfill_rt
      subst hfill_rt
      simp only [Slice.length, Std.Array.val_to_slice, arenas.routers6.property] at hrt_val
      have hrt_rep : (LinkLayerState.arrayMutBack arenas.routers6 rt_filled).val =
          List.replicate 2 fictionet_layer_link.nd.NO_ROUTER6 := by
        rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hrt_val]; simp)]
        simpa using hrt_val
      exact ⟨rfl, rfl, hnb_rep, rfl, rfl, hrt_rep, rfl, rfl, rfl⟩

/-- With every router place empty, `default_router` answers none (0). -/
theorem default_router_zero_of_empty (nd_st : fictionet_layer_link.nd.Nd
    fictionet_layer_link.memory.Arrays
    (Std.Array U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
    (Std.Array fictionet_layer_link.nd.Own 4#usize)
    (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
    (Std.Array fictionet_layer_link.nd.Router6 2#usize) (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
    (Std.Array fictionet_layer_link.Owed 8#usize)
    (Std.Array fictionet_layer_link.OwedUp 32#usize))
    (hrt : nd_st.routers.val = List.replicate 2 fictionet_layer_link.nd.NO_ROUTER6)
    {out : U128}
    (hok : fictionet_layer_link.nd.Nd.default_router LinkMem nd_st = ok out) :
    out = 0#u128 := by
  have hno_rt : fictionet_layer_link.nd.NO_ROUTER6.address = 0#u128 := by
    unfold fictionet_layer_link.nd.NO_ROUTER6; rfl
  have hlen_rt : fictionet_layer_link.nd.Nd.routers_len LinkMem nd_st = ok 2#usize := by
    unfold fictionet_layer_link.nd.Nd.routers_len
    change (do let s ← ok nd_st.routers.to_slice; ok (Slice.len s)) = ok 2#usize
    simp only [Std.bind_ok, Result.ok.injEq]
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Std.Array.val_to_slice, nd_st.routers.property]
  have hreach_zero : ∀ (rem : Nat) (idx : Usize) (res : U128), idx.val + rem = 2 →
      fictionet_layer_link.nd.Nd.reachable_router_loop LinkMem nd_st 2#usize idx = ok res →
      res = 0#u128 := by
    intro rem
    induction rem with
    | zero =>
      intro idx res hsum hcall
      have hnot : ¬ (idx < 2#usize) := by intro hlt; have : idx.val < 2 := hlt; omega
      rw [fictionet_layer_link.nd.Nd.reachable_router_loop] at hcall
      simp [hnot] at hcall
      exact hcall.symm
    | succ rem ih =>
      intro idx res hsum hcall
      have hlt2 : idx.val < 2 := by omega
      have hlt_u : idx < 2#usize := hlt2
      rw [fictionet_layer_link.nd.Nd.reachable_router_loop] at hcall
      simp only [hlt_u, ↓reduceIte] at hcall
      obtain ⟨s, hs, hcall⟩ := bind_eq_ok_elim hcall
      have hs_eq : s = nd_st.routers.to_slice := by
        change LinkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref nd_st.routers = ok s at hs
        rw [LinkLayerState.mem_routers_ref, Result.ok.injEq] at hs
        exact hs.symm
      subst hs_eq
      obtain ⟨r, hr, hcall⟩ := bind_eq_ok_elim hcall
      obtain ⟨r', hr', hr'v⟩ := ok_of_spec
        (Slice.index_usize_spec nd_st.routers.to_slice idx
          (by simp [Slice.length, Std.Array.val_to_slice, nd_st.routers.property]; omega))
      rw [hr', Result.ok.injEq] at hr; subst hr
      have hr'v' : r' = nd_st.routers.val[idx.val]'(by rw [nd_st.routers.property]; exact hlt2) := by
        simpa [Std.Array.val_to_slice] using hr'v
      have hr_addr : r'.address = 0#u128 := by
        have hget : nd_st.routers.val[idx.val]? = some r' := by
          rw [List.getElem?_eq_getElem (by rw [nd_st.routers.property]; exact hlt2), hr'v']
        rw [hrt, List.getElem?_replicate] at hget
        simp only [hlt2, ↓reduceIte, Option.some.injEq] at hget
        rw [← hget]; exact hno_rt
      obtain ⟨o_res, _, hcall⟩ := bind_eq_ok_elim hcall
      simp only [hr_addr, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcall
      obtain ⟨idx1, hidx1, hcall⟩ := bind_eq_ok_elim hcall
      obtain ⟨idx1', hidx1', hidx1'v⟩ := ok_of_spec
        (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
      rw [hidx1', Result.ok.injEq] at hidx1; subst hidx1
      have h1 : (1#usize : Usize).val = 1 := rfl
      exact ih idx1' res (by omega) hcall
  have hlen_sl : Slice.len nd_st.routers.to_slice = 2#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Std.Array.val_to_slice, nd_st.routers.property]
  have hall_zero : ∀ (k : Usize) (r : fictionet_layer_link.nd.Router6),
      Slice.index_usize nd_st.routers.to_slice k = ok r → r.address = 0#u128 := by
    intro k r hk
    by_cases hlt2 : k.val < 2
    · obtain ⟨r', hr', hr'v⟩ := ok_of_spec
        (Slice.index_usize_spec nd_st.routers.to_slice k
          (by simp [Slice.length, Std.Array.val_to_slice, nd_st.routers.property]; omega))
      rw [hr', Result.ok.injEq] at hk; subst hk
      have hr'v' : r' = nd_st.routers.val[k.val]'(by rw [nd_st.routers.property]; exact hlt2) := by
        simpa [Std.Array.val_to_slice] using hr'v
      have hget : nd_st.routers.val[k.val]? = some r' := by
        rw [List.getElem?_eq_getElem (by rw [nd_st.routers.property]; exact hlt2), hr'v']
      rw [hrt, List.getElem?_replicate] at hget
      simp only [hlt2, ↓reduceIte, Option.some.injEq] at hget
      rw [← hget]; exact hno_rt
    · exfalso
      simp [Slice.index_usize, Std.Array.val_to_slice, nd_st.routers.property, hlt2] at hk
  have hany_zero : ∀ (rem : Nat) (step : Usize) (res : U128), step.val + rem = 2 →
      fictionet_layer_link.nd.Nd.any_router_loop nd_st.router_next nd_st.routers.to_slice 2#usize step
        = ok res → res = 0#u128 := by
    intro rem
    induction rem with
    | zero =>
      intro step res hsum hcall
      have hnot : ¬ (step < 2#usize) := by intro hlt; have : step.val < 2 := hlt; omega
      rw [fictionet_layer_link.nd.Nd.any_router_loop] at hcall
      simp [hnot] at hcall
      exact hcall.symm
    | succ rem ih =>
      intro step res hsum hcall
      have hlt_u : step < 2#usize := by have : step.val < 2 := by omega
                                        exact this
      rw [fictionet_layer_link.nd.Nd.any_router_loop] at hcall
      simp only [hlt_u, ↓reduceIte] at hcall
      obtain ⟨_, _, hcall⟩ := bind_eq_ok_elim hcall
      obtain ⟨at1, _, hcall⟩ := bind_eq_ok_elim hcall
      obtain ⟨r, hr, hcall⟩ := bind_eq_ok_elim hcall
      simp only [hall_zero at1 r hr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hcall
      obtain ⟨step1, hstep1, hcall⟩ := bind_eq_ok_elim hcall
      obtain ⟨s', hs', _⟩ := ok_of_spec
        (Usize.add_spec (x := step) (y := 1#usize) (by scalar_tac))
      rw [hs', Result.ok.injEq] at hstep1; subst hstep1
      have h1 : (1#usize : Usize).val = 1 := rfl
      exact ih s' res (by scalar_tac) hcall
  unfold fictionet_layer_link.nd.Nd.default_router
    fictionet_layer_link.nd.Nd.reachable_router at hok
  rw [hlen_rt, Std.bind_ok] at hok
  obtain ⟨reach, hreach, hok⟩ := bind_eq_ok_elim hok
  have hr0 := hreach_zero 2 0#usize reach rfl hreach
  subst hr0
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok
  unfold fictionet_layer_link.nd.Nd.any_router at hok
  rw [LinkLayerState.mem_routers_ref, Std.bind_ok] at hok
  simp only [hlen_sl] at hok
  exact hany_zero 2 0#usize out rfl hok

end NetTopCore
