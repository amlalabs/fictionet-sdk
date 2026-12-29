import LinkLayer.Lemmas.NoHangs.Mono
import LinkLayer.Lemmas.NoHangs.Places
import LinkLayer.Top.NoHangs.Bare
import LinkLayer.Top.NoHangs.Disabled
import LinkLayer.Top.NoHangs.Top
import LinkLayer.Step.NoHangs.RankWake

/-! # The link layer does not hang

`link_no_hangs_of`: from `Link.new`, on every memory of a host's link, for every medium and MTU, the link
meets its RFC specification under a relation `Rel` (`link_meets_rfc_on`'s
statement) on whose states it does not hang (`Machines.Calls.NoHangs`) with
at most `silentTicks` silent moves in a row, a number that grows with the places for neighbours. The relation is the one
`link_meets_rfc_on` gives (`LinkLayerTop.link_rel_of_deps`): `TopRel`
(Ethernet, MTU at least 1280, `top_no_hangs`), `DisabledV6EthRel`
(Ethernet, MTU below 1280, `disabled_no_hangs`) or `BareIpRel` (the IP
medium, `bare_no_hangs`, with no silent move at all), on links with the places the program gave, given the strict rank
clause `RankWake`; `link_no_hangs` discharges it with `rank_wake_holds`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState Machines Machines.Calls

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The `NhGround` lemmas, proved (`RankWake` aside). -/
theorem restLater_holds : RestLater (lm := lm) := fun g early re ew => rest_wake_later g early re ew

theorem rankStep_holds : RankStep (lm := lm) := fun g early ew le st => rank_step g early ew le st

theorem rankRest_holds : RankRest (lm := lm) := fun g early ew le re => rank_rest g early ew le re

theorem silentLe_holds : SilentLe (lm := lm) :=
  fun ground early keep later g run => silent_le ground early keep later g run

/-- A layer that hangs in no state of `P` hangs in no state of a relation inside `P` that meets the rules. -/
theorem no_hangs_of_meets {S Bl Ab Rf Ur Rq Rd N K E B U W D Q A : Type}
    {m : fictionet_core.layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Machines.Calls.Api S Q A} {r : Machines.Rfc E B U W D}
    {rd bound back backUp Rel sized sizedDown allow arrives} {P : S → Prop} {ticks : Nat}
    (hm : Machines.Calls.MeetsRfc m api r rd bound back backUp Rel sized sizedDown allow arrives)
    (inside : ∀ s, (∃ l h, Rel s l h) → P s) (never : NoHangs m P ticks) :
    NoHangs m (fun s => ∃ l h, Rel s l h) ticks where
  keepsStep := keepsStep_of_meetsRfc hm
  keepsRest := keepsRest_of_meetsRfc hm
  silent early p := never.silent early (inside _ p)
  ends :=
    let ⟨work, step, rest⟩ := never.ends
    ⟨work, fun early p => step early (inside _ p), fun early p => rest early (inside _ p)⟩
  wakes :=
    let ⟨rank, step, rest, quiet⟩ := never.wakes
    ⟨rank, fun early p => step early (inside _ p), fun early p => rest early (inside _ p),
      fun early p => quiet early (inside _ p)⟩

/-- **The link layer does not hang**, given `RankWake`: from `Link.new`, it
meets its RFC specification under a relation on whose states it does not
hang. -/
theorem link_no_hangs_of (m : _root_.Link.Calls.LinkMemory) (rankWake : RankWake (lm := m))
    (config : memory.Config) (arenas : m.Arenas) (medium : Medium)
    (address : Std.Array Std.U8 6#usize) (sources : Sources) (deviceMtu : Std.U32) (s₀ : m.State)
    (start : Link.new m.mem config arenas medium address sources deviceMtu = ok (some s₀)) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      Machines.Calls.MeetsRfc m.takes (Machines.Calls.Api.mk (fun s now q => Link.call m.mem s now q) (fun _ _ => True))
        (_root_.Link.Calls.rfc
          (_root_.Link.Calls.linkLayerConfig address sources.nd
            (Medium.casesOn (motive := fun _ => Bool) medium false true)
            nd.sample_from KEEP_MS config.unreachable_ms config.upward_notices nd.REACHABLE_TIME_MS
            (_root_.Link.Calls.linkRouterPlaces m.mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6)
            (_root_.Link.Calls.placesOf m.noticesRef arenas.owed_up).length deviceMtu))
        _root_.Link.Calls.linkReading
        (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
        (fun _ _ => True) (fun _ _ => True) Rel
        _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu) ∧
      NoHangs m.takes (fun s => ∃ l h, Rel s l h)
        (silentTicks (_root_.Link.Calls.placesOf m.neighboursRef arenas.neighbours).length
          (_root_.Link.Calls.placesOf m.neighbours6Ref arenas.neighbours6).length) := by
  obtain ⟨Rel, h₀, hm, form⟩ := LinkLayerTop.link_rel_of_deps m config arenas medium address
    sources deviceMtu s₀ start (fun _ => LinkLayerNdBridge.topDeps _)
  have hm := hm.restrict (places_keep _ (tablePlaces s₀))
  have made := new_places start
  change ∃ Rel, _ ∧ _ ∧ NoHangs _ _ (silentTicks arenas.neighbours.val.length arenas.neighbours6.val.length)
  rw [← made.neighbours, ← made.neighbours6]
  refine ⟨fun s l h => Rel s l h ∧ tablePlaces s = tablePlaces s₀, ⟨h₀, rfl⟩, hm, ?_⟩
  rcases form with ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩
  · exact no_hangs_of_meets hm (fun _ ⟨l, h, rel⟩ => ⟨l, h, rel.1.1, rel.2⟩) (top_no_hangs c (tablePlaces s₀) rankWake)
  · exact no_hangs_of_meets hm (fun _ ⟨l, h, rel⟩ => ⟨l, h, rel.1.1, rel.2⟩) (disabled_no_hangs c (tablePlaces s₀)
      restLater_holds rankStep_holds rankRest_holds rankWake silentLe_holds)
  · exact no_hangs_of_meets hm (fun _ ⟨l, h, rel⟩ => ⟨l, h, rel.1.1⟩)
      (NoHangs.mono (bare_no_hangs c) (Nat.zero_le _))

/-- **The link layer does not hang**: from `Link.new`, for every medium and
configuration, it meets its RFC specification under a relation on whose
states, polled with no input at a time before `U64.max / 2`, it sends or
rests within `silentTicks` moves, ends its work at each time, and wakes for
nothing only finitely often unless the layer below keeps refusing or
deferring (`Machines.Calls.NoHangs`). -/
theorem link_no_hangs
    (m : _root_.Link.Calls.LinkMemory) (config : memory.Config) (arenas : m.Arenas) (medium : Medium)
    (address : Std.Array Std.U8 6#usize) (sources : Sources) (deviceMtu : Std.U32) (s₀ : m.State)
    (start : Link.new m.mem config arenas medium address sources deviceMtu = ok (some s₀)) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      Machines.Calls.MeetsRfc m.takes (Machines.Calls.Api.mk (fun s now q => Link.call m.mem s now q) (fun _ _ => True))
        (_root_.Link.Calls.rfc
          (_root_.Link.Calls.linkLayerConfig address sources.nd
            (Medium.casesOn (motive := fun _ => Bool) medium false true)
            nd.sample_from KEEP_MS config.unreachable_ms config.upward_notices nd.REACHABLE_TIME_MS
            (_root_.Link.Calls.linkRouterPlaces m.mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6)
            (_root_.Link.Calls.placesOf m.noticesRef arenas.owed_up).length deviceMtu))
        _root_.Link.Calls.linkReading
        (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
        (fun _ _ => True) (fun _ _ => True) Rel
        _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu) ∧
      NoHangs m.takes (fun s => ∃ l h, Rel s l h)
        (silentTicks (_root_.Link.Calls.placesOf m.neighboursRef arenas.neighbours).length
          (_root_.Link.Calls.placesOf m.neighbours6Ref arenas.neighbours6).length) :=
  link_no_hangs_of m rank_wake_holds config arenas medium address sources deviceMtu s₀ start

#print axioms link_no_hangs_of
#print axioms link_no_hangs

end LinkNoHangs
