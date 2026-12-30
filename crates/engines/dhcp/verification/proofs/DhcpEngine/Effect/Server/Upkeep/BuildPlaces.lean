import DhcpEngine.Record.Address
import FictionetEngineDhcp.Groups.server_upkeep_Server_build_places_loop0
import DhcpEngine.Lemmas.Server.Lib
import CoreProofs.Lemmas.Loop.For

/-! # `upkeep::Server::build_places`, the one place proofs read it

`upkeep.Server.build_places`: resets `self.arenas.places`, notes every binding
(as `Recorded` and, when active, `Live`) and every declined row (as
`Declined`), and links all rows into their free lists via `places::link_all`.

Form: straight-line sequence of two `Loop.LoopFold` passes (`BuildBindingsStep`
and `BuildDeclinedStep`). `build_places_effect` states a run as
`BuildPlacesRun` and is the only proof that unfolds
`server.upkeep.Server.build_places`, `build_places_loop0`, or
`build_places_loop1`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerUpkeep

variable {M B O D Pl J : Type}

/-- One binding step of `build_places_loop0`. -/
inductive BuildBindingStep (inst : server.Memory M B O D Pl J) (bindings : B)
    (pools : Slice server.config.Pool) (now_s : U64) : Usize → Pl → Pl → Prop
  | live {i : Usize} {sb : Slice server.Binding} {b : server.Binding}
      {p p' : Pl} {pl1 pl2 pl3 pl4 : Slice server.places.Place}
      {back1 back2 : Slice server.places.Place → Pl}
      (view_b : inst.coreconvertAsRefSelf_BindingsSliceBindingInst.as_ref bindings = ok sb)
      (read_b : Slice.index_usize sb i = ok b)
      (mut1 : inst.coreconvertAsMutSelf_PlacesSlicePlaceInst.as_mut p = ok (pl1, back1))
      (noted_rec : server.places.note pl1 pools (num b.address) .Recorded = ok pl2)
      (is_live : server.table.active b now_s = ok true)
      (mut2 : inst.coreconvertAsMutSelf_PlacesSlicePlaceInst.as_mut (back1 pl2) = ok (pl3, back2))
      (noted_live : server.places.note pl3 pools (num b.address) .Live = ok pl4)
      (result : p' = back2 pl4) :
      BuildBindingStep inst bindings pools now_s i p p'
  | inactive {i : Usize} {sb : Slice server.Binding} {b : server.Binding}
      {p p' : Pl} {pl1 pl2 : Slice server.places.Place}
      {back1 : Slice server.places.Place → Pl}
      (view_b : inst.coreconvertAsRefSelf_BindingsSliceBindingInst.as_ref bindings = ok sb)
      (read_b : Slice.index_usize sb i = ok b)
      (mut1 : inst.coreconvertAsMutSelf_PlacesSlicePlaceInst.as_mut p = ok (pl1, back1))
      (noted_rec : server.places.note pl1 pools (num b.address) .Recorded = ok pl2)
      (not_live : server.table.active b now_s = ok false)
      (result : p' = back1 pl2) :
      BuildBindingStep inst bindings pools now_s i p p'

/-- One declined-row step of `build_places_loop1`. -/
inductive BuildDeclinedStep (inst : server.Memory M B O D Pl J) (declined : D)
    (pools : Slice server.config.Pool) : Usize → Pl → Pl → Prop
  | noted {j : Usize} {sd : Slice server.Declined} {d : server.Declined}
      {p p' : Pl} {pl1 pl2 : Slice server.places.Place}
      {back : Slice server.places.Place → Pl}
      (view_d : inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst.as_ref declined = ok sd)
      (read_d : Slice.index_usize sd j = ok d)
      (mut_p : inst.coreconvertAsMutSelf_PlacesSlicePlaceInst.as_mut p = ok (pl1, back))
      (noted_decl : server.places.note pl1 pools (num d.address) .Declined = ok pl2)
      (result : p' = back pl2) :
      BuildDeclinedStep inst declined pools j p p'

/-- A run of `upkeep::Server::build_places`. -/
inductive BuildPlacesRun (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J) :
    server.Server M B O D Pl J → Prop
  | built {pl0 pl1 pl2 pl3 : Slice server.places.Place}
      {back0 back1 : Slice server.places.Place → Pl} {now_s : U64} {p1 p2 : Pl}
      (mut_reset : inst.coreconvertAsMutSelf_PlacesSlicePlaceInst.as_mut s.arenas.places =
        ok (pl0, back0))
      (reset_done : server.places.reset pl0 s.config.pools s.heads = ok pl1)
      (clock : server.receive.Server.now_s inst
        { s with arenas := { s.arenas with places := back0 pl1 } } = ok now_s)
      (bindings_noted : Loop.LoopFold s.bindings_len
        (BuildBindingStep inst s.arenas.bindings s.config.pools now_s) 0#usize (back0 pl1) p1)
      (declined_noted : Loop.LoopFold s.declined_len
        (BuildDeclinedStep inst s.arenas.declined s.config.pools) 0#usize p1 p2)
      (mut_link : inst.coreconvertAsMutSelf_PlacesSlicePlaceInst.as_mut p2 = ok (pl2, back1))
      (linked : server.places.link_all pl2 s.config.pools s.heads = ok pl3) :
      BuildPlacesRun inst s { s with arenas := { s.arenas with places := back1 pl3 } }

private theorem build_places_loop0_effect (inst : server.Memory M B O D Pl J)
    (len : Usize) (bindings : B) (pools : Slice server.config.Pool) (now_s : U64) :
    ∀ i p r,
      server.upkeep.Server.build_places_loop0 inst len bindings p pools now_s i = ok r ↔
        Loop.LoopFold len (BuildBindingStep inst bindings pools now_s) i p r := by
  apply Loop.loopFold_iff
    (fun p i => server.upkeep.Server.build_places_loop0 inst len bindings p pools now_s i)
    len (BuildBindingStep inst bindings pools now_s)
  · intro p i r hge
    rw [server.upkeep.Server.build_places_loop0]
    have hnot : ¬ (i < len) := fun h => hge ((UScalar.lt_equiv _ _).1 h)
    simp only [hnot, ↓reduceIte, ok.injEq, eq_comm]
  · intro p i i1 r hlt hi1
    have hlt' : i < len := (UScalar.lt_equiv _ _).2 hlt
    rw [server.upkeep.Server.build_places_loop0]
    simp only [hlt', ↓reduceIte, DhcpAddress.to_bits_eq, bind_ok]
    constructor
    · intro h
      obtain ⟨sb, hvb, h⟩ := Library.bind_eq_ok.1 h
      obtain ⟨b, hrb, h⟩ := Library.bind_eq_ok.1 h
      obtain ⟨⟨pl1, back1⟩, hm1, h⟩ := Library.bind_eq_ok.1 h
      obtain ⟨pl2, hn1, h⟩ := Library.bind_eq_ok.1 h
      obtain ⟨act, hact, h⟩ := Library.bind_eq_ok.1 h
      cases act with
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨t2, ht2, h⟩ := Library.bind_eq_ok.1 h
        obtain ⟨⟨pl3, back2⟩, hm2, ht2⟩ := Library.bind_eq_ok.1 ht2
        obtain ⟨pl4, hn2, ht2⟩ := Library.bind_eq_ok.1 ht2
        cases Library.ok_inj ht2
        rw [hi1, bind_ok] at h
        exact ⟨back2 pl4, .live hvb hrb hm1 hn1 hact hm2 hn2 rfl, h⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hi1] at h
        exact ⟨back1 pl2, .inactive hvb hrb hm1 hn1 hact rfl, h⟩
    · rintro ⟨p', hst, hrest⟩
      match hst with
      | .live (view_b := hvb) (read_b := hrb) (mut1 := hm1) (noted_rec := hn1)
          (is_live := hact) (mut2 := hm2) (noted_live := hn2) (result := hres) .. =>
        subst hres
        rw [hvb, bind_ok, hrb, bind_ok, bind_pair _ _ _ _ hm1, hn1, bind_ok, hact, bind_ok]
        simp only [↓reduceIte]
        rw [bind_pair _ _ _ _ hm2, hn2, bind_ok, bind_ok, hi1, bind_ok]
        exact hrest
      | .inactive (view_b := hvb) (read_b := hrb) (mut1 := hm1) (noted_rec := hn1)
          (not_live := hact) (result := hres) .. =>
        subst hres
        rw [hvb, bind_ok, hrb, bind_ok, bind_pair _ _ _ _ hm1, hn1, bind_ok, hact, bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hi1]
        exact hrest

private theorem build_places_loop1_effect (inst : server.Memory M B O D Pl J)
    (len : Usize) (declined : D) (pools : Slice server.config.Pool) :
    ∀ j p r,
      server.upkeep.Server.build_places_loop1 inst len declined p pools j = ok r ↔
        Loop.LoopFold len (BuildDeclinedStep inst declined pools) j p r := by
  apply Loop.loopFold_iff
    (fun p j => server.upkeep.Server.build_places_loop1 inst len declined p pools j)
    len (BuildDeclinedStep inst declined pools)
  · intro p j r hge
    rw [server.upkeep.Server.build_places_loop1]
    have hnot : ¬ (j < len) := fun h => hge ((UScalar.lt_equiv _ _).1 h)
    simp only [hnot, ↓reduceIte, ok.injEq, eq_comm]
  · intro p j j1 r hlt hj1
    have hlt' : j < len := (UScalar.lt_equiv _ _).2 hlt
    rw [server.upkeep.Server.build_places_loop1]
    simp only [hlt', ↓reduceIte, DhcpAddress.to_bits_eq, bind_ok]
    constructor
    · intro h
      obtain ⟨sd, hvd, h⟩ := Library.bind_eq_ok.1 h
      obtain ⟨d, hrd, h⟩ := Library.bind_eq_ok.1 h
      obtain ⟨⟨pl1, back⟩, hmp, h⟩ := Library.bind_eq_ok.1 h
      obtain ⟨pl2, hnd, h⟩ := Library.bind_eq_ok.1 h
      rw [hj1, bind_ok] at h
      exact ⟨back pl2, .noted hvd hrd hmp hnd rfl, h⟩
    · rintro ⟨p', hst, hrest⟩
      match hst with
      | .noted (view_d := hvd) (read_d := hrd) (mut_p := hmp) (noted_decl := hnd) (result := hres) .. =>
        subst hres
        rw [hvd, bind_ok, hrd, bind_ok, bind_pair _ _ _ _ hmp, hnd, bind_ok, hj1, bind_ok]
        exact hrest

/-- The effect lemma of `upkeep::Server::build_places`. -/
theorem build_places_effect (inst : server.Memory M B O D Pl J) (s s' : server.Server M B O D Pl J) :
    server.upkeep.Server.build_places inst s = ok s' ↔ BuildPlacesRun inst s s' := by
  unfold server.upkeep.Server.build_places
  constructor
  · intro h
    obtain ⟨⟨pl0, back0⟩, hm0, h⟩ := Library.bind_eq_ok.1 h
    obtain ⟨pl1, hrst, h⟩ := Library.bind_eq_ok.1 h
    obtain ⟨ns, hns, h⟩ := Library.bind_eq_ok.1 h
    obtain ⟨p1, hp1, h⟩ := Library.bind_eq_ok.1 h
    obtain ⟨p2, hp2, h⟩ := Library.bind_eq_ok.1 h
    obtain ⟨⟨pl2, back1⟩, hm1, h⟩ := Library.bind_eq_ok.1 h
    obtain ⟨pl3, hlk, h⟩ := Library.bind_eq_ok.1 h
    cases Library.ok_inj h
    exact .built hm0 hrst hns
      ((build_places_loop0_effect inst s.bindings_len s.arenas.bindings s.config.pools ns 0#usize _ p1).1 hp1)
      ((build_places_loop1_effect inst s.declined_len s.arenas.declined s.config.pools 0#usize p1 p2).1 hp2)
      hm1 hlk
  · intro hr
    match hr with
    | .built (mut_reset := hm0) (reset_done := hrst) (clock := hns)
        (bindings_noted := hb) (declined_noted := hd) (mut_link := hm1) (linked := hlk) .. =>
      rw [bind_pair _ _ _ _ hm0, hrst, bind_ok]
      dsimp only
      rw [hns, bind_ok,
        (build_places_loop0_effect inst s.bindings_len s.arenas.bindings s.config.pools _ 0#usize _ _).2 hb,
        bind_ok,
        (build_places_loop1_effect inst s.declined_len s.arenas.declined s.config.pools 0#usize _ _).2 hd,
        bind_ok, bind_pair _ _ _ _ hm1, hlk, bind_ok]

end DhcpServerUpkeep
