import IpLayer.Top.Held4
import IpLayer.Top.Routes.Ordered4
import StackProofs.Top.Accept.MessagesHop
import StackProofs.Top.Accept.StationsNextHop

/-! # The first hop of an answer, by the routes the program gave

`HasHop` and `MayHaveHop` say of the program's routes when the answer to a plain packet has a first hop. The host finds
one for every packet of the first kind (`hop_of_hasHop`), and for none beyond the second (`mayHaveHop_of_hop`). -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip IpLayerHost IpLayerTop IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

/-- What IP routes by is what the program gave: its routes, at the time `clock`, and a Redirect only for a destination
that a Redirect came for. -/
structure RoutesByProgram (view : IpAdmissionView) (now : U64) (g : Program) (clock : Int) : Prop where
  few : g.routes.length ≤ 8
  sizes : ∀ e ∈ view.addresses4, e.«prefix».val ≤ 32
  soon : now.val < U64.max
  now : now.val = clock.toNat / 1000
  rows : ∃ own, view.routes4 = rowsOf (g.routes.foldl (IpGiven.routeStep own g.routes) given.Routing.NONE) ∧
    view.config.gateway4 = (g.routes.foldl (IpGiven.routeStep own g.routes) given.Routing.NONE).gateway4
  redirect : ∀ r, view.redirect4 = some r → Redirected g r.2.1.val

theorem RoutesByProgram.kept {im : IpMemory} {host host' : StackDifftest.StackHost im} {now : U64} {g : Program} {clock : Int}
    (by_ : RoutesByProgram (ipAdmissionView host) now g clock) (same : held4 host' = held4 host) :
    RoutesByProgram (ipAdmissionView host') now g clock := by
  simp only [held4, given4, Prod.mk.injEq] at same
  obtain ⟨⟨⟨addresses, count⟩, ⟨rows, rowCount⟩, gateway, -⟩, redirect⟩ := same
  exact { by_ with
    sizes := by simpa only [ipAdmissionView, addresses, count] using by_.sizes
    rows := by simpa only [ipAdmissionView, rows, rowCount, gateway] using by_.rows
    redirect := by simpa only [ipAdmissionView, redirect] using by_.redirect }

section

variable {im : IpMemory} {host : StackDifftest.StackHost im} {g : Program} {clock : Int} {most : Nat} {p : List U8}
  {tos : U8}

local notation "view" => ipAdmissionView host
local notation "nets" => netsOf (IpAdmissionView.addresses4 (ipAdmissionView host))

/-- The hop back is straight to the neighbour, or that of a Redirect that came for it, or one through a router. -/
private theorem hopBack_cases (by_ : RoutesByProgram view host.now g clock) (plain : PlainPacket nets most p) :
    (Straight nets (long p 16) (long p 12) ∧ hopBack host p tos = some (wordAt p 12)) ∨
    ¬ Straight nets (long p 16) (long p 12) ∧ (Redirected g (long p 12) ∨
      ∀ hop, hopBack host p tos = some hop ↔
        (selectRoute4 (view).tried4 (wordAt p 12) host.now = some hop ∨
          selectRoute4 (view).tried4 (wordAt p 12) host.now = none ∧ (view).config.gateway4 = hop ∧ hop ≠ 0#u32) ∧
        bcastHop4 (view).addresses4 hop = false) := by
  have own : takenDirect4 (view).addresses4 (wordAt p 16) (wordAt p 12) = false := by
    obtain ⟨e, member, same⟩ := plain_held plain.taken
    have held : (view).addresses4.any (fun e => decide (e.address = wordAt p 16)) = true :=
      List.any_eq_true.mpr ⟨e, member, decide_eq_true (UScalar.eq_of_val_eq same)⟩
    simp [takenDirect4, held]
  have hop : hopBack host p tos = hop4Routed (view).config (view).addresses4 (view).router4 (view).redirect4
      (selectRoute4 (view).tried4 (wordAt p 12) host.now) (wordAt p 16) (wordAt p 12) tos :=
    IpAdmissionView.nextHop4_far (by rw [own, Bool.and_false])
  obtain ⟨zero, -, low, -, -, last⟩ := plain.2.2.2.2.2.2.2.2.2
  have direct := direct_iff (c := (view).config) by_.sizes (wordAt p 16) (wordAt p 12)
  rw [wordAt_val, wordAt_val] at direct
  have justNear : (Straight nets (long p 16) (long p 12) ∨ long p 12 = 0 ∨ ToAll nets (long p 12) ∨ long p 12 / 2 ^ 28 = 14) →
      Straight nets (long p 16) (long p 12) := by
    rintro (near | none_ | (all | link | ⟨c, member, short, inside, ones⟩) | group)
    · exact near
    · omega
    · omega
    · exact .inr (.inl (by omega))
    · exact absurd ones (last c member inside short).2
    · omega
  by_cases near : Straight nets (long p 16) (long p 12)
  · exact .inl ⟨near, hop.trans (hop4Routed_direct (by rw [wordAt_val, wordAt_val]; exact direct.mpr (.inl near)))⟩
  refine .inr ⟨near, ?_⟩
  have away := mt direct.mp (mt justNear near)
  have remote : direct4 (hostOf (view).config (view).addresses4 ⟨[], []⟩ [] []) (natBytes 4 (wordAt p 16).val)
      (natBytes 4 (wordAt p 12).val) = false := by
    rw [wordAt_val, wordAt_val]; exact Bool.eq_false_iff.mpr away
  have static := hop4WithStatic_iff (view).config (view).addresses4
    (selectRoute4 (view).tried4 (wordAt p 12) host.now) (wordAt p 16) (wordAt p 12) tos
  simp only [wordAt_val, ite_eq_right away] at static
  by_cases came : ∃ r, (view).redirect4 = some r ∧ r.2.1 = wordAt p 12
  · obtain ⟨r, learned, same⟩ := came
    exact .inl (by have told := by_.redirect r learned; rwa [same, wordAt_val] at told)
  · exact .inr fun next => by
      rw [← static next, hop, hop4WithStatic_remote remote,
        hop4Routed_routes remote fun _ learned => absurd ⟨_, learned, rfl⟩ came]

/-- The routes of the program lead to the sender as IP's table does. -/
private theorem chosen (by_ : RoutesByProgram view host.now g clock) : ∃ own,
    (view).config.gateway4 = (g.routes.foldl (IpGiven.routeStep own g.routes) given.Routing.NONE).gateway4 ∧
    LongestPrefixRoute4 ((rowsOf (g.routes.foldl (IpGiven.routeStep own g.routes) given.Routing.NONE)).map toSpecRoute4)
      (wordAt p 12).bv (clock.toNat / 1000)
      ((selectRoute4 (view).tried4 (wordAt p 12) host.now).map UScalar.bv) := by
  obtain ⟨own, rows, gateway⟩ := by_.rows
  have row := selectRoute4_longest_of_mem (order := (view).tried4) (rows := (view).routes4) (fun _ => mem_triedOrder)
    (wordAt p 12) host.now
  rw [by_.now, rows] at row
  exact ⟨own, gateway, row⟩

/-- The host finds a first hop for the answer that surely has one. -/
theorem hop_of_hasHop (by_ : RoutesByProgram view host.now g clock) (plain : PlainPacket nets most p)
    (has : HasHop g nets clock p) : hopBack host p tos ≠ none := by
  rcases hopBack_cases (tos := tos) by_ plain with ⟨-, hop⟩ | ⟨far, sent | hops⟩
  · simp [hop]
  · exact absurd sent (has.resolve_left far).1
  obtain ⟨-, ⟨r, mem, leads, -⟩, legal⟩ := has.resolve_left far
  obtain ⟨own, gateway, row⟩ := chosen (p := p) by_
  have soon := by_.now ▸ by_.soon
  have found {hop : U32} (router : selectRoute4 (view).tried4 (wordAt p 12) host.now = some hop ∨
      selectRoute4 (view).tried4 (wordAt p 12) host.now = none ∧ (view).config.gateway4 = hop ∧ hop ≠ 0#u32) :
      hopBack host p tos ≠ none := by
    obtain ⟨best, there, leads, via, longest⟩ := best_router by_.few soon row (gateway ▸ router)
    rw [wordAt_val] at leads longest
    have narrow := mt (bcastHop4_iff (view).addresses4 hop).mp (via ▸ legal best ⟨there, leads, longest⟩)
    rw [(hops hop).mpr ⟨router, Bool.eq_false_iff.mpr narrow⟩]
    exact Option.some_ne_none _
  cases selected : selectRoute4 (view).tried4 (wordAt p 12) host.now with
  | some hop => exact found (.inl selected)
  | none =>
    by_cases set : (view).config.gateway4 = 0#u32
    · rw [selected] at row
      exact absurd (by rwa [wordAt_val]) (no_router by_.few soon row (gateway ▸ set) r mem)
    · exact found (.inr ⟨selected, rfl, set⟩)

/-- The host finds a first hop only for an answer that may have one. -/
theorem mayHaveHop_of_hop (by_ : RoutesByProgram view host.now g clock) (plain : PlainPacket nets most p) {hop : U32}
    (found : hopBack host p tos = some hop) : MayHaveHop g nets clock p := by
  rcases hopBack_cases (tos := tos) by_ plain with ⟨near, -⟩ | ⟨-, sent | hops⟩
  · exact .inl near
  · exact .inr (.inl sent)
  obtain ⟨router, narrow⟩ := (hops hop).mp found
  obtain ⟨own, gateway, row⟩ := chosen (p := p) by_
  obtain ⟨best, there, leads, via, longest⟩ := best_router by_.few (by_.now ▸ by_.soon) row (gateway ▸ router)
  rw [wordAt_val] at leads longest
  refine .inr (.inr ⟨best, ⟨there, leads, longest⟩, fun all => ?_⟩)
  rw [← via, ← bcastHop4_iff, narrow] at all
  cases all

end

#print axioms hop_of_hasHop
#print axioms mayHaveHop_of_hop

end StackAccept
