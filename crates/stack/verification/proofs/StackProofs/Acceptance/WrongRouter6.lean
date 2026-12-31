import StackProofs.Acceptance.NdAlone

/-! # An IPv6 datagram to the wrong router

The interface has 2001:db8::1/64. To 2001:db8:1::/48 the program has a route by the router fe80::7, and to 2001:db8:2::/48 one by
fe80::8. Both routers told their hardware addresses in Neighbor Advertisements. The datagram to 2001:db8:1::5 is right for the
station of fe80::7 (`right_router`), and wrong for that of the other router of the list (`wrong_router`). Of two default routes the
second is right only when the router of the first failed (`second_default_iff`). So it is wrong for a host that asked for the first
router and had its answer (`second_default_refuted`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip.given (GivenRoute)

set_option autoImplicit false

namespace StackAccept

/-- 2001:db8:`net`::`last`. -/
def global (net last : U8) : addresses.Address :=
  .V6 (Std.Array.make 16#usize [32#u8, 1#u8, 13#u8, 184#u8, 0#u8, net, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, last]
    (by simp))

/-- fe80::`last`. -/
def linkLocal (last : U8) : addresses.Address :=
  .V6 (Std.Array.make 16#usize [254#u8, 128#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, last]
    (by simp))

/-- To 2001:db8:`net`::/48 by fe80::`via`. -/
def route6 (net via : U8) : GivenRoute := ⟨⟨global net 0#u8, 48#u8⟩, linkLocal via, none⟩

def twoRoutes : List GivenRoute := [route6 1#u8 7#u8, route6 2#u8 8#u8]

/-- The router fe80::7 or fe80::8 tells every host its address 02:00:00:00:00:07 or :08, in a Neighbor Advertisement. -/
def advert (second : Bool) : List U8 :=
  let last := if second then 8#u8 else 7#u8
  [51#u8, 51#u8, 0#u8, 0#u8, 0#u8, 1#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, last, 134#u8, 221#u8,
    96#u8, 0#u8, 0#u8, 0#u8, 0#u8, 32#u8, 58#u8, 255#u8,
    254#u8, 128#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, last,
    255#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8,
    136#u8, 0#u8, 215#u8, if second then 133#u8 else 136#u8, 160#u8, 0#u8, 0#u8, 0#u8,
    254#u8, 128#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, last,
    2#u8, 1#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, last]

/-- The datagram with "abc" from port 1024 of 2001:db8::1 to port 53 of 2001:db8:1::5, for the station 02:00:00:00:00:`last`. -/
def datagram6 (last : U8) : List U8 :=
  [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, last, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 134#u8, 221#u8,
    96#u8, 0#u8, 0#u8, 0#u8, 0#u8, 11#u8, 17#u8, 64#u8,
    32#u8, 1#u8, 13#u8, 184#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8,
    32#u8, 1#u8, 13#u8, 184#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 5#u8,
    4#u8, 0#u8, 0#u8, 53#u8, 0#u8, 11#u8, 219#u8, 199#u8, 97#u8, 98#u8, 99#u8]

/-! ## What the advertisements say -/

open _root_.Link _root_.Link.Nd in
/-- The message: the router's own address as the target, with the router's station. -/
def told (second : Bool) : Message :=
  ⟨.na true false true (ip6At ((advert second).map ofWire) 62), [.targetLinkAddr (((advert second).drop 80).map ofWire)]⟩

/-- It is all that the frame brings. -/
theorem advert_alone (second : Bool) : NdAlone ((advert second).map _root_.Link.ofWire) .neighborAdvertisement (told second) := by
  constructor <;> cases second <;> decide +kernel

/-- The number of the router that sent `advert second`, and its station. -/
def routerIn (second : Bool) : Nat := valueOf (linkLocal (if second then 8#u8 else 7#u8))
def stationIn (second : Bool) : List U8 := [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, if second then 8#u8 else 7#u8]

abbrev bothCame : List (List U8) := [advert false, advert true]

/-- The two advertisements name the two routers at their stations, and nothing else. -/
theorem names_iff {hop : Nat} {second : Bool} : Names bothCame hop (stationIn second) ↔ hop = routerIn second := by
  constructor
  · rintro ⟨frame, mem, ip, m, address, mac, brings, station, same, is⟩
    obtain ⟨sender, rfl⟩ : ∃ sender, frame = advert sender := by
      rcases List.mem_pair.mp mem with rfl | rfl <;> exact ⟨_, rfl⟩
    cases (advert_alone sender).says brings
    obtain ⟨rfl, inIt⟩ := is
    cases List.mem_singleton.mp inIt
    have mac_ := Option.some.inj (station.symm.trans (show _ =
      some (_root_.Link.Eth.macAt ((advert sender).map _root_.Link.ofWire) 80) by
      cases sender <;> decide +kernel))
    subst mac_
    revert same
    cases sender <;> cases second <;> decide +kernel
  · rintro rfl
    obtain ⟨ip, brings⟩ := (advert_alone second).brings
    exact ⟨advert second, by cases second <;> simp, ip, told second, ((advert second).drop 80).map _root_.Link.ofWire,
      _root_.Link.Eth.macAt ((advert second).map _root_.Link.ofWire) 80, brings, by cases second <;> decide +kernel,
      by cases second <;> decide +kernel, by cases second <;> decide +kernel, List.mem_singleton.mpr rfl⟩

/-! ## The next hop -/

/-- The first route leads to 2001:db8:1::5, and the second does not. -/
theorem first_leads (clock : Int) : LeadsTo clock (global 1#u8 5#u8) (route6 1#u8 7#u8) :=
  ⟨rfl, rfl, by decide, by decide, fun _ never => (Option.some_ne_none _ never.symm).elim, by unfold Shares; decide⟩

theorem second_leads_not (clock : Int) : ¬ LeadsTo clock (global 1#u8 5#u8) (route6 2#u8 8#u8) :=
  fun leads => absurd leads.2.2.2.2.2 (by unfold Shares; decide)

theorem beyond_the_link : ¬ Straight6 [(valueOf (global 0#u8 1#u8), 64)] (valueOf (global 1#u8 5#u8)) := by
  rintro (no | ⟨c, mem, no⟩)
  · revert no; decide
  · cases List.mem_singleton.mp mem; unfold Shares at no; revert no; decide

theorem next_router_iff {failed : addresses.Address → Prop} {listed : Nat → Prop} {clock : Int} {hop : Nat} :
    NextHop6 [(valueOf (global 0#u8 1#u8), 64)] twoRoutes failed listed clock (global 1#u8 5#u8) hop ↔ hop = routerIn false := by
  unfold NextHop6
  rw [ite_eq_right beyond_the_link]
  constructor
  · rintro (⟨before, r, after, split, leads, same, _⟩ | ⟨none_, _⟩)
    · have mem : r ∈ twoRoutes := split ▸ by simp
      rcases List.mem_pair.mp mem with rfl | rfl
      · exact same
      · exact absurd leads (second_leads_not clock)
    · exact absurd (first_leads clock) (none_ _ (List.mem_cons_self ..))
  · rintro rfl
    refine .inl ⟨[], route6 1#u8 7#u8, [route6 2#u8 8#u8], rfl, first_leads clock, rfl, ?_, .inr ?_⟩
    · exact fun other mem _ => by rcases List.mem_pair.mp mem with rfl | rfl <;> exact Nat.le_refl _
    · exact fun _ no => (List.not_mem_nil no).elim

/-! ## The datagram -/

/-- What the program did and what came, in the call of this step or before it. -/
structure TwoRouters (g : Program) (step : Step) : Prop where
  held : heldBy step.addressing true = [(valueOf (global 0#u8 1#u8), 64)]
  routes : g.routes = twoRoutes
  came : g.got.map Prod.snd ++ step.read = bothCame

theorem station_iff {s : Settings} {g : Program} {r more : Records} {step : Step} (two : TwoRouters g step)
    (before : List (List U8)) (second : Bool) :
    RightStation6 s g r more step before (datagram6 (if second then 8#u8 else 7#u8)) (global 1#u8 5#u8) ↔ second = false := by
  have station : (datagram6 (if second then 8#u8 else 7#u8)).take 6 = stationIn second := by cases second <;> rfl
  unfold RightStation6
  rw [ite_eq_right (by cases second <;> decide), ite_eq_right (by decide), two.held, two.routes, two.came, station]
  constructor
  · rintro ⟨hop, names, next⟩
    have same := (names_iff.mp names).symm.trans (next_router_iff.mp next)
    revert same
    cases second <;> decide
  · rintro rfl
    exact ⟨_, names_iff.mpr rfl, next_router_iff.mpr rfl⟩

theorem right_router {s : Settings} {g : Program} {r more : Records} {step : Step} (two : TwoRouters g step)
    (before : List (List U8)) :
    RightStation6 s g r more step before (datagram6 7#u8) (global 1#u8 5#u8) := (station_iff two before false).mpr rfl

theorem wrong_router {s : Settings} {g : Program} {r more : Records} {step : Step} (two : TwoRouters g step)
    (before : List (List U8)) :
    ¬ RightStation6 s g r more step before (datagram6 8#u8) (global 1#u8 5#u8) :=
  fun right => Bool.false_ne_true ((station_iff two before true).mp right).symm

/-! ## Two default routes -/

/-- To everything by fe80::`via`. -/
def defaultBy (via : U8) : GivenRoute := ⟨⟨global 0#u8 0#u8, 0#u8⟩, linkLocal via, none⟩

theorem default_leads (clock : Int) (second : Bool) :
    LeadsTo clock (global 1#u8 5#u8) (defaultBy (if second then 8#u8 else 7#u8)) :=
  ⟨rfl, rfl, by cases second <;> decide, by cases second <;> decide, fun _ never => (Option.some_ne_none _ never.symm).elim,
    by unfold Shares; cases second <;> decide⟩

/-- The second is wrong while the first has not failed. -/
theorem second_default_iff {failed : addresses.Address → Prop} {listed : Nat → Prop} {clock : Int} :
    NextHop6 [(valueOf (global 0#u8 1#u8), 64)] [defaultBy 7#u8, defaultBy 8#u8] failed listed clock (global 1#u8 5#u8)
      (routerIn true) ↔ failed (linkLocal 7#u8) := by
  unfold NextHop6
  rw [ite_eq_right beyond_the_link]
  have second : LeadsTo clock (global 1#u8 5#u8) (defaultBy 8#u8) := default_leads clock true
  have two {before after : List GivenRoute} {r : GivenRoute} (split : [defaultBy 7#u8, defaultBy 8#u8] = before ++ r :: after)
      (same : routerIn true = valueOf r.via_router) : defaultBy 7#u8 ∈ before := by
    cases before with
    | nil => cases split; exact absurd same (by decide)
    | cons one rest => exact (List.cons.inj split).1 ▸ List.mem_cons_self ..
  constructor
  · rintro (⟨before, r, after, split, _, same, _, ⟨⟨_, _, _, split', _, same', all⟩, _⟩ | earliest⟩ | ⟨none_, _⟩)
    · exact all _ (two split' same') (default_leads clock false)
    · have less := earliest _ (two split same) (default_leads clock false)
      have mem : r ∈ [defaultBy 7#u8, defaultBy 8#u8] := split ▸ by simp
      rcases List.mem_pair.mp mem with rfl | rfl <;> exact absurd less (Nat.lt_irrefl _)
    · exact absurd (default_leads clock false) (none_ _ (List.mem_cons_self ..))
  · refine fun no => .inl ⟨[defaultBy 7#u8], defaultBy 8#u8, [], rfl, second, rfl, ?_, .inl ⟨⟨[defaultBy 7#u8], defaultBy 8#u8, [],
      rfl, second, rfl, fun other mem _ => List.mem_singleton.mp mem ▸ no⟩, rfl⟩⟩
    exact fun other mem _ => by rcases List.mem_pair.mp mem with rfl | rfl <;> exact Nat.le_refl _

/-- 2001:db8::1 asks for the hardware address of fe80::7, in a Neighbor Solicitation. -/
def question : List U8 :=
  [51#u8, 51#u8, 255#u8, 0#u8, 0#u8, 7#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 134#u8, 221#u8,
    96#u8, 0#u8, 0#u8, 0#u8, 0#u8, 32#u8, 58#u8, 255#u8,
    32#u8, 1#u8, 13#u8, 184#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8,
    255#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 255#u8, 0#u8, 0#u8, 7#u8,
    135#u8, 0#u8, 75#u8, 85#u8, 0#u8, 0#u8, 0#u8, 0#u8,
    254#u8, 128#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 7#u8,
    1#u8, 1#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]

/-- The host asked for the router of the first default route, both routers told their addresses, and the packet goes to the station
of the second. No record of Link makes that right. -/
theorem second_default_refuted {s : Settings} {g : Program} {r more : Records} {step : Step}
    (held : heldBy step.addressing true = [(valueOf (global 0#u8 1#u8), 64)]) (routes : g.routes = [defaultBy 7#u8, defaultBy 8#u8])
    (sent : g.sent.map Prod.snd = [question]) (came : g.got.map Prod.snd ++ step.read = bothCame) :
    ¬ RightStation6 s g r more step [] (datagram6 8#u8) (global 1#u8 5#u8) := by
  unfold RightStation6
  rw [ite_eq_right (by decide), ite_eq_right (by decide), held, routes, sent, came]
  rintro ⟨hop, names, next⟩
  obtain rfl := (names_iff (second := true)).mp names
  have three := (second_default_iff.mp next).1
  exact absurd (three.trans (List.length_filter_le ..)) (by decide)

end StackAccept

#print axioms StackAccept.station_iff
#print axioms StackAccept.second_default_refuted
