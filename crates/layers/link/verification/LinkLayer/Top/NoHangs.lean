import LinkLayer.Lemmas.NoHangs.Mono
import LinkLayer.Top.NoHangs.Bare
import LinkLayer.Top.NoHangs.Disabled
import LinkLayer.Top.NoHangs.Top
import LinkLayer.Step.NoHangs.RankWake

/-! # The link layer does not hang

`link_no_hangs_of`: from `Link.new`, for every medium and MTU, the link
meets its RFC specification under a relation `Rel` (`link_meets_rfc`'s
statement) on whose states it does not hang (`Machines.Calls.NoHangs`) with
at most `silentTicks` silent moves in a row. The relation is the one
`link_meets_rfc` gives (`LinkLayerTop.link_rel_of_deps`): `TopRel`
(Ethernet, MTU at least 1280, `top_no_hangs`), `DisabledV6EthRel`
(Ethernet, MTU below 1280, `disabled_no_hangs`) or `BareIpRel` (the IP
medium, `bare_no_hangs`, with no silent move at all), given the strict rank
clause `RankWake`; `link_no_hangs` discharges it with `rank_wake_holds`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState Machines Machines.Calls

set_option autoImplicit false

namespace LinkNoHangs

/-! The `#rfc_acceptance`-clean macros of `LinkLayerTop` (local there), as in
`Top/Nd/Bridge.lean`. -/

local macro "memInst!" : term =>
  `(fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32)

local macro "arrayLink!" : term =>
  `(fictionet_layer_link.Link fictionet_layer_link.memory.Arrays
      (Std.Array Std.U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 4#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize)
      (Std.Array fictionet_layer_link.OwedUp 32#usize))

local macro "arrayArenas!" : term =>
  `(fictionet_layer_link.memory.Arenas fictionet_layer_link.memory.Arrays
      (Std.Array Std.U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 4#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize)
      (Std.Array fictionet_layer_link.OwedUp 32#usize))

local macro "linkTakes!" : term =>
  `(fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple memInst!)

local macro "linkApi!" : term =>
  `(Machines.Calls.Api.mk
      (S := arrayLink!)
      (Q := fictionet_interface_packets.LinkCall)
      (A := fictionet_interface_packets.LinkAnswer)
      (fun s now q => fictionet_layer_link.Link.call memInst! s now q)
      (fun _ _ => True))

/-- The `NhGround` lemmas, proved (`RankWake` aside). -/
theorem restLater_holds : RestLater := fun g early re ew => rest_wake_later g early re ew

theorem rankStep_holds : RankStep := fun g early ew le st => rank_step g early ew le st

theorem rankRest_holds : RankRest := fun g early ew le re => rank_rest g early ew le re

theorem silentLe_holds : SilentLe silentTicks :=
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
theorem link_no_hangs_of (rankWake : RankWake)
    (config : fictionet_layer_link.memory.Config)
    (arenas : arrayArenas!)
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array Std.U8 6#usize)
    (sources : fictionet_layer_link.Sources)
    (deviceMtu : Std.U32)
    (s₀ : arrayLink!)
    (start : fictionet_layer_link.Link.new memInst! config arenas medium address sources deviceMtu = ok (some s₀)) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      Machines.Calls.MeetsRfc linkTakes! linkApi!
        (_root_.Link.Calls.rfc
          (_root_.Link.Calls.linkLayerConfig address sources.nd
            (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
            fictionet_layer_link.nd.sample_from
            fictionet_layer_link.KEEP_MS
            config.unreachable_ms
            config.upward_notices
            fictionet_layer_link.nd.REACHABLE_TIME_MS
            (_root_.Link.Calls.linkRouterPlaces
              (memInst!).coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6)
            deviceMtu))
        _root_.Link.Calls.linkReading
        (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
        (fun _ _ => True) (fun _ _ => True) Rel
        _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu) ∧
      NoHangs linkTakes! (fun s => ∃ l h, Rel s l h) silentTicks := by
  obtain ⟨Rel, h₀, hm, form⟩ := LinkLayerTop.link_rel_of_deps config arenas medium address
    sources deviceMtu s₀ start (fun _ => LinkLayerNdBridge.topDeps _)
  refine ⟨Rel, h₀, hm, ?_⟩
  rcases form with ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩
  · exact no_hangs_of_meets hm (fun _ ⟨l, h, rel⟩ => ⟨l, h, rel.1⟩) (top_no_hangs c rankWake)
  · exact no_hangs_of_meets hm (fun _ ⟨l, h, rel⟩ => ⟨l, h, rel.1⟩) (disabled_no_hangs c silentTicks
      restLater_holds rankStep_holds rankRest_holds rankWake silentLe_holds)
  · exact no_hangs_of_meets hm (fun _ ⟨l, h, rel⟩ => ⟨l, h, rel.1⟩)
      (NoHangs.mono (bare_no_hangs c) (Nat.zero_le _))

/-- **The link layer does not hang**: from `Link.new`, for every medium and
configuration, it meets its RFC specification under a relation on whose
states, polled with no input at a time before `U64.max / 2`, it sends or
rests within `silentTicks` moves, ends its work at each time, and wakes for
nothing only finitely often unless the layer below keeps refusing or
deferring (`Machines.Calls.NoHangs`). -/
theorem link_no_hangs
    (config : fictionet_layer_link.memory.Config)
    (arenas : arrayArenas!)
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array Std.U8 6#usize)
    (sources : fictionet_layer_link.Sources)
    (deviceMtu : Std.U32)
    (s₀ : arrayLink!)
    (start : fictionet_layer_link.Link.new memInst! config arenas medium address sources deviceMtu = ok (some s₀)) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      Machines.Calls.MeetsRfc linkTakes! linkApi!
        (_root_.Link.Calls.rfc
          (_root_.Link.Calls.linkLayerConfig address sources.nd
            (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
            fictionet_layer_link.nd.sample_from
            fictionet_layer_link.KEEP_MS
            config.unreachable_ms
            config.upward_notices
            fictionet_layer_link.nd.REACHABLE_TIME_MS
            (_root_.Link.Calls.linkRouterPlaces
              (memInst!).coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6)
            deviceMtu))
        _root_.Link.Calls.linkReading
        (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
        (fun _ _ => True) (fun _ _ => True) Rel
        _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu) ∧
      NoHangs linkTakes! (fun s => ∃ l h, Rel s l h) silentTicks :=
  link_no_hangs_of rank_wake_holds config arenas medium address sources deviceMtu s₀ start

#print axioms link_no_hangs_of
#print axioms link_no_hangs

end LinkNoHangs
