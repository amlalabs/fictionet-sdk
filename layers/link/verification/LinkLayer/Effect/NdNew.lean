import FictionetLayerLink

/-! # `nd::Nd::new`, the one place proofs read it

Effect relation characterizing every callee result and initial field value
produced by `nd.Nd.new`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

private theorem bind_ok_elim {α β : Type _} {m : Result α} {f : α → Result β} {y : β}
    (h : (do let x ← m; f x) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa only [Std.bind_ok] using h⟩
  | vis _ _ => simp at h
  | div => simp at h

/-- Witness data produced by `nd::Nd::new`. -/
structure NdNewWitness (O N6 R6 D6 : Type _) where
  stream : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20
  reachableMs : U64
  nextStream : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20
  nonceStream : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20
  ownSlice : Slice nd.Own
  ownFilled : Slice nd.Own
  ownBack : Slice nd.Own → O
  cacheSlice : Slice nd.Neighbour6
  cacheFilled : Slice nd.Neighbour6
  cacheBack : Slice nd.Neighbour6 → N6
  routersSlice : Slice nd.Router6
  routersFilled : Slice nd.Router6
  routersBack : Slice nd.Router6 → R6
  destsSlice : Slice nd.Dest6
  destsFilled : Slice nd.Dest6
  destsBack : Slice nd.Dest6 → D6
  isRouter : Bool

/-- Pure effect relation of `nd::Nd::new`. -/
structure NdNewRun
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (source : fictionet_core.entropy.NdSource) (dad : fictionet_core.entropy.DadSource)
    (own : O) (cache : N6) (routers : R6) (dests : D6)
    (linkMtu : U32)
    (out : nd.Nd M A N O N6 R6 D6 Ow OU) (w : NdNewWitness O N6 R6 D6) : Prop where
  intoStream : fictionet_core.entropy.NdSource.into_stream source = ok w.stream
  sampleCall : nd.sample_from w.stream nd.REACHABLE_TIME_MS = ok (w.reachableMs, w.nextStream)
  dadIntoStream : fictionet_core.entropy.DadSource.into_stream dad = ok w.nonceStream
  ownMut : mem.coreconvertAsMutSelf_OwnSliceOwnInst.as_mut own = ok (w.ownSlice, w.ownBack)
  ownFill : core.slice.Slice.fill nd.Own.Insts.CoreCloneClone w.ownSlice nd.NO_OWN = ok w.ownFilled
  cacheMut : mem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut cache =
    ok (w.cacheSlice, w.cacheBack)
  cacheFill : core.slice.Slice.fill nd.Neighbour6.Insts.CoreCloneClone w.cacheSlice nd.NO_NEIGHBOUR6 =
    ok w.cacheFilled
  routersMut : mem.coreconvertAsMutSelf_Routers6SliceRouter6Inst.as_mut routers =
    ok (w.routersSlice, w.routersBack)
  routersFill : core.slice.Slice.fill nd.Router6.Insts.CoreCloneClone w.routersSlice nd.NO_ROUTER6 =
    ok w.routersFilled
  destsMut : mem.coreconvertAsMutSelf_Destinations6SliceDest6Inst.as_mut dests =
    ok (w.destsSlice, w.destsBack)
  destsFill : core.slice.Slice.fill nd.Dest6.Insts.CoreCloneClone w.destsSlice nd.NO_DEST6 =
    ok w.destsFilled
  ownEq : out.own = w.ownBack w.ownFilled
  ownLenEq : out.own_len = 0#usize
  cacheEq : out.cache = w.cacheBack w.cacheFilled
  routersEq : out.routers = w.routersBack w.routersFilled
  baseReachableEq : out.base_reachable_ms = nd.REACHABLE_TIME_MS
  reachableEq : out.reachable_ms = w.reachableMs
  retransEq : out.retrans_ms = nd.RETRANS_TIMER_MS
  curHopLimitEq : out.cur_hop_limit = 0#u8
  linkMtuEq : out.link_mtu = linkMtu
  dadTransmitsEq : out.dad_transmits = nd.DUP_ADDR_DETECT_TRANSMITS
  solicitationsEq : out.solicitations = 0#u8
  solicitAtEq : out.solicit_at = core.num.U64.MAX
  randomEq : out.random = w.nextStream
  noncesEq : out.nonces = w.nonceStream
  generationEq : out.generation = 0#u64
  routerToldEq : out.router_told = 0#u128
  routerNextEq : out.router_next = 0#usize
  destsEq : out.dests = w.destsBack w.destsFilled
  enabledEq : out.enabled = if w.isRouter then nd.Enabled.Yes else nd.Enabled.No
  enabledAtEq : out.enabled_at = 0#u64
  rsDelayEq : out.rs_delay = 0#u64
  lastRsEq : out.last_rs = When.Never
  nsUnheldEq : out.ns_unheld = unheld.Unheld.NONE
  destNextEq : out.dest_next = 0#usize
  isRouterEq : mem.IS_ROUTER = ok w.isRouter

private theorem enabled_ite (isRouter : Bool) :
    (if isRouter then ok nd.Enabled.Yes else ok nd.Enabled.No) =
      ok (if isRouter then nd.Enabled.Yes else nd.Enabled.No) := by
  cases isRouter <;> rfl

theorem nd_new_to_run
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (source : fictionet_core.entropy.NdSource) (dad : fictionet_core.entropy.DadSource)
    (own : O) (cache : N6) (routers : R6) (dests : D6)
    (linkMtu : U32)
    (out : nd.Nd M A N O N6 R6 D6 Ow OU)
    (h : nd.Nd.new mem source dad own cache routers dests linkMtu = ok out) :
    ∃ w, NdNewRun mem source dad own cache routers dests linkMtu out w := by
  unfold nd.Nd.new at h
  obtain ⟨stream, hinto, h⟩ := bind_ok_elim h
  obtain ⟨⟨reachableMs, nextStream⟩, hsample, h⟩ := bind_ok_elim h
  obtain ⟨isRouter, hisRouter, h⟩ := bind_ok_elim h
  rw [enabled_ite, Std.bind_ok] at h
  obtain ⟨nonceStream, hdad, h⟩ := bind_ok_elim h
  obtain ⟨⟨ownSlice, ownBack⟩, hownMut, h⟩ := bind_ok_elim h
  obtain ⟨ownFilled, hownFill, h⟩ := bind_ok_elim h
  obtain ⟨⟨cacheSlice, cacheBack⟩, hcacheMut, h⟩ := bind_ok_elim h
  obtain ⟨cacheFilled, hcacheFill, h⟩ := bind_ok_elim h
  obtain ⟨⟨routersSlice, routersBack⟩, hroutersMut, h⟩ := bind_ok_elim h
  obtain ⟨routersFilled, hroutersFill, h⟩ := bind_ok_elim h
  obtain ⟨⟨destsSlice, destsBack⟩, hdestsMut, h⟩ := bind_ok_elim h
  obtain ⟨destsFilled, hdestsFill, h⟩ := bind_ok_elim h
  obtain rfl := Result.ok_injective h
  exact ⟨{
    stream := stream
    reachableMs := reachableMs
    nextStream := nextStream
    nonceStream := nonceStream
    ownSlice := ownSlice
    ownFilled := ownFilled
    ownBack := ownBack
    cacheSlice := cacheSlice
    cacheFilled := cacheFilled
    cacheBack := cacheBack
    routersSlice := routersSlice
    routersFilled := routersFilled
    routersBack := routersBack
    destsSlice := destsSlice
    destsFilled := destsFilled
    destsBack := destsBack
    isRouter := isRouter
  }, {
    intoStream := hinto
    sampleCall := hsample
    dadIntoStream := hdad
    ownMut := hownMut
    ownFill := hownFill
    cacheMut := hcacheMut
    cacheFill := hcacheFill
    routersMut := hroutersMut
    routersFill := hroutersFill
    destsMut := hdestsMut
    destsFill := hdestsFill
    ownEq := rfl
    ownLenEq := rfl
    cacheEq := rfl
    routersEq := rfl
    baseReachableEq := rfl
    reachableEq := rfl
    retransEq := rfl
    curHopLimitEq := rfl
    linkMtuEq := rfl
    dadTransmitsEq := rfl
    solicitationsEq := rfl
    solicitAtEq := rfl
    randomEq := rfl
    noncesEq := rfl
    generationEq := rfl
    routerToldEq := rfl
    routerNextEq := rfl
    destsEq := rfl
    enabledEq := rfl
    enabledAtEq := rfl
    rsDelayEq := rfl
    lastRsEq := rfl
    nsUnheldEq := rfl
    destNextEq := rfl
    isRouterEq := hisRouter
  }⟩

theorem nd_new_of_run
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (source : fictionet_core.entropy.NdSource) (dad : fictionet_core.entropy.DadSource)
    (own : O) (cache : N6) (routers : R6) (dests : D6)
    (linkMtu : U32)
    (out : nd.Nd M A N O N6 R6 D6 Ow OU) {w : NdNewWitness O N6 R6 D6}
    (r : NdNewRun mem source dad own cache routers dests linkMtu out w) :
    nd.Nd.new mem source dad own cache routers dests linkMtu = ok out := by
  unfold nd.Nd.new
  simp only [Std.bind_ok, r.intoStream, r.sampleCall, r.dadIntoStream, r.isRouterEq, enabled_ite, r.ownMut, r.ownFill,
    r.cacheMut, r.cacheFill, r.routersMut, r.routersFill, r.destsMut, r.destsFill,
    Std.uncurry_apply_pair, ok.injEq]
  cases out
  have h1 := r.ownEq; have h2 := r.ownLenEq; have h3 := r.cacheEq; have h4 := r.routersEq
  have h5 := r.baseReachableEq; have h6 := r.reachableEq; have h7 := r.retransEq
  have h8 := r.curHopLimitEq; have h9 := r.linkMtuEq; have h10 := r.dadTransmitsEq
  have h11 := r.solicitationsEq; have h12 := r.solicitAtEq
  have h13 := r.randomEq; have h14 := r.noncesEq; have h15 := r.generationEq; have h16 := r.destsEq
  have h17 := r.enabledEq; have h18 := r.enabledAtEq; have h19 := r.rsDelayEq
  have h20 := r.lastRsEq; have h21 := r.nsUnheldEq; have h22 := r.destNextEq
  have told := r.routerToldEq; have next := r.routerNextEq
  dsimp only at told next h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22
  subst told next h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22
  rfl

/-- Characterization of `nd::Nd::new` in terms of `NdNewRun`. -/
theorem nd_new_effect
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (source : fictionet_core.entropy.NdSource) (dad : fictionet_core.entropy.DadSource)
    (own : O) (cache : N6) (routers : R6) (dests : D6)
    (linkMtu : U32)
    (out : nd.Nd M A N O N6 R6 D6 Ow OU) :
    nd.Nd.new mem source dad own cache routers dests linkMtu = ok out ↔
      ∃ w, NdNewRun mem source dad own cache routers dests linkMtu out w :=
  ⟨nd_new_to_run mem source dad own cache routers dests linkMtu out,
   fun ⟨_, r⟩ => nd_new_of_run mem source dad own cache routers dests linkMtu out r⟩

end LinkEffect
