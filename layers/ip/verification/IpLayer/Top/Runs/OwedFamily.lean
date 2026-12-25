import IpLayer.Top.Runs.CachedRoutes
import IpLayer.Top.Runs.LeftHops4

/-! # An owed IPv6 message goes to an IPv6 station

The next hop of an IPv6 packet is its destination or an IPv6 router, so it has 16 octets: `SixHop`. Here for one step of
the host, with what it rests on, the default router and the cached routes. -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerOwedSource

set_option autoImplicit false

namespace IpLayerTop

/-- The message is an IPv4 datagram, or an IPv6 packet on its way to an IPv6 station. -/
def SixHop (f : StackBoundary.Frame) : Prop :=
  (20 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 4) ∨
    (40 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 6) ∧ f.nextHop.length = 16

/-- The gateways of cached IPv6 routes are IPv6 addresses. -/
def SixRoutes (paths : HostPaths) : Prop := ∀ e ∈ paths.routes, e.key.ipv6 = true → e.gateway.length = 16

/-- The default routers for IPv6 are IPv6 addresses. -/
def SixGateways (cfg : HostConfig) : Prop := ∀ g ∈ cfg.gateways6, g.length = 16

variable {wide cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev} {paths paths' : HostPaths} {k : PathKey}
  {hop : List UInt8} {f : StackBoundary.Frame}

theorem SixGateways.static (gateways : SixGateways cfg) (sg4 : Option U32) (sg6 : Option U128) :
    SixGateways (hostConfigWithStatic cfg sg4 sg6) := by
  cases sg6 with
  | none => exact gateways
  | some gw => intro g named; rw [List.mem_singleton.mp named]; simp

private theorem SixRoutes.entry (routes : SixRoutes paths) {e : RouteEntry} (six : k.ipv6 = true)
    (found : paths.route k = some e) : e.gateway.length = 16 := by
  have key : e.key = k := by simpa using List.find?_some found
  exact routes e (List.mem_of_find?_eq_some found) (key ▸ six)

theorem destination6_length {b : List UInt8} (long : 40 ≤ b.length) : (destination6 b).length = 16 := by
  simp only [destination6, slice, List.length_take, List.length_drop]; omega

theorem firstHop_six (first : FirstHop cfg paths k hop) (gateways : SixGateways cfg) (routes : SixRoutes paths)
    (six : k.ipv6 = true) (destination : k.destination.length = 16) : hop.length = 16 := by
  cases first with
  | onLink => exact destination
  | cached _ _ found => exact routes.entry six found
  | byDefault _ _ _ listed => rw [defaultGateways, six] at listed; exact gateways _ listed

theorem firstHopWithStatic_six {r4 : List routes.Route4} {r6 : List routes.Route6} {now : Nat}
    (first : FirstHopWithStatic cfg r4 r6 paths now k hop) (gateways : SixGateways cfg) (routes : SixRoutes paths)
    (six : k.ipv6 = true) (destination : k.destination.length = 16) : hop.length = 16 := by
  cases first with
  | onLink => exact destination
  | cached _ _ found => exact routes.entry six found
  | static4 _ v4 => rw [six] at v4; cases v4
  | static6 => simp
  | byDefault _ _ _ _ listed => rw [defaultGateways, six] at listed; exact gateways _ listed

/-- The first hop that a table of routes gives an IPv6 packet. -/
theorem orderedFirstHop_six {r4 : List routes.Route4} {r6 : List routes.Route6} {now : Nat}
    (first : OrderedFirstHopWithStatic cfg r4 r6 paths now (key6 f.bytes) hop) (gateways : SixGateways cfg)
    (routes : SixRoutes paths) (long : 40 ≤ f.bytes.length) : hop.length = 16 := by
  cases first with
  | onLink => exact destination6_length long
  | cached _ _ found => exact routes.entry rfl found
  | static4 _ v4 => cases v4
  | static6 => simp
  | byDefault _ _ _ _ listed => exact gateways _ listed

theorem SixHop.of_first {f' : StackBoundary.Frame} (before : SixHop f) (bytes : f'.bytes = f.bytes)
    (first : ∀ {key}, frameKey f = key → key.ipv6 = true → key.destination.length = 16 → f'.nextHop.length = 16) :
    SixHop f' := by
  rw [SixHop, bytes]
  refine before.imp_right fun ⟨packet, _⟩ => ⟨packet, first rfl ?_ ?_⟩ <;> rw [frameKey, ite_eq_left (by simpa using packet)]
  · rfl
  · exact destination6_length packet.1

private theorem SixRoutes.after (routes : SixRoutes paths) {new : RouteEntry}
    (added : ∀ e ∈ paths'.routes, e ∈ paths.routes ∨ e = new) (six : new.key.ipv6 = true → new.gateway.length = 16) :
    SixRoutes paths' :=
  fun e inside v6 => (added e inside).elim (routes e · v6) fun is => is ▸ six (is ▸ v6)

private theorem HandsLink6.routes {now : Nat} (hands : HandsLink6 cfg paths now f paths')
    (gateways : SixGateways cfg) (routes : SixRoutes paths) (long : 40 ≤ f.bytes.length) : SixRoutes paths' :=
  routes.after hands.2.1.2.2.2.1 fun _ => firstHop_six hands.1 gateways routes rfl (destination6_length long)

private theorem answer4_six {ch : Choices} {now : Nat} {p : List UInt8} {link : StackBoundary.LinkCast}
    {act : Icmp4Action} {owe : List StackBoundary.Frame} (answer : Answer4 cfg ch now paths p link act owe paths')
    (routes : SixRoutes paths) : SixRoutes paths' := by
  by_cases takes : IcmpAccepted4 cfg p link ch.timestampOption
  · obtain ⟨d, -, right, wrong⟩ := answer.1 takes
    by_cases error : ∃ e, Icmp4HasError d.payload e
    · rw [(wrong error).2.2]; exact routes
    · obtain ⟨_, _, -, -, _, _, _, _, _, -, is⟩ := right (not_exists.mp error)
      split at is
      · rw [is.2]; exact routes
      · obtain ⟨-, taken, refused⟩ := is
        exact (Classical.em _).elim (fun right => routes.after (taken right).2.1 nofun) fun wrong => refused wrong ▸ routes
      · obtain ⟨-, is⟩ := is
        have same : paths'.routes = paths.routes := by unfold TooBigReceived4 PathUpdated at is; grind
        exact fun e inside => routes e (same ▸ inside)
      · rw [is.2]; exact routes
  · rw [(answer.2 takes).2.2]; exact routes

/-- **A step of the host caches IPv6 routes to IPv6 addresses only.** -/
theorem takenStep_routes6 (step : TakenStep wide cfg ipChoices q ev q') (gateways : SixGateways wide)
    (routes : SixRoutes q.paths) (owed : ∀ f ∈ q.owed, SixHop f) : SixRoutes q'.paths := by
  rcases takenStep_routes step with caches | fewer
  swap
  · exact fun e inside => routes e (fewer inside)
  cases ev with
  | send4 now clock req r =>
    obtain ⟨-, _, sent, -, -, -, rfl⟩ := step
    cases r with
    | sent =>
      obtain ⟨_, -, _, ⟨built, -, cached, -⟩, -⟩ := sent
      exact routes.after cached.2.2.2.1 fun six => by rw [sendKey, built.1] at six; cases six
    | refused => obtain ⟨rfl, -⟩ := sent; exact routes
    | localError => obtain rfl := sent; exact routes
  | send6 =>
    obtain ⟨-, -, -, -, -, _, _, sent, rfl⟩ := step
    rcases sent with ⟨-, rfl, -⟩ | ⟨f, -, built, hands, -⟩ | ⟨-, -, f0, _, _, _, pkts, -, split, fragments, count, each, -⟩
    · exact routes
    · obtain ⟨-, -, -, -, _, _, encodes, -⟩ := built
      exact HandsLink6.routes hands gateways routes (Witness.encodes6_len encodes)
    · have ⟨_, two, same, _⟩ := fragments
      have some_ : 0 < pkts.length := by omega
      have pair : (pkts[0], _) ∈ pkts.zip _ :=
        List.mem_iff_getElem.mpr ⟨0, by rw [List.length_zip, count]; omega, List.getElem_zip⟩
      obtain ⟨bytes, -, hands⟩ := each _ pair
      exact HandsLink6.routes hands gateways routes
        (bytes ▸ (fragment6_source split fragments _ (List.getElem_mem some_)).1)
  | out now f =>
    obtain ⟨rest, paths, queue, -, -, -, cached, after⟩ := step
    have new : SixRoutes paths := routes.after cached.2.2.2.1 fun six => by
      dsimp only at six ⊢
      split at six
      · exact ((owed f (queue ▸ .head _)).resolve_left fun four => by simp_all).2
      · cases six
    split at after
    · subst after; exact new
    · obtain ⟨_, _, _, rfl⟩ := after; exact new
  | icmp4 => obtain ⟨-, -, -, _, _, answer, -, rfl⟩ := step; exact answer4_six answer routes
  | completeReasmIcmp4 =>
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, _, _, answer, -, rfl⟩ := step
    exact answer4_six answer routes
  | _ => exact caches.elim

theorem forall₂_six {P : StackBoundary.Frame → StackBoundary.Frame → Prop} {owed owed' : List StackBoundary.Frame}
    (moved : List.Forall₂ P owed owed') (each : ∀ {f f'}, P f f' → SixHop f → SixHop f')
    (six : ∀ f ∈ owed, SixHop f) : ∀ f ∈ owed', SixHop f := by
  induction moved with
  | nil => exact six
  | cons one _ ih =>
    exact List.forall_mem_cons.mpr ⟨each one (six _ (.head _)), ih fun f inside => six f (.tail _ inside)⟩

theorem rerouted_six {owed owed' : List StackBoundary.Frame} (moved : Rerouted cfg paths owed owed')
    (gateways : SixGateways cfg) (routes : SixRoutes paths) (six : ∀ f ∈ owed, SixHop f) : ∀ f ∈ owed', SixHop f :=
  forall₂_six moved (fun ⟨bytes, _, hop⟩ before => hop.elim
    (fun same => by rw [SixHop, bytes, same]; exact before)
    fun first => before.of_first bytes fun is v6 long => firstHop_six (is ▸ first) gateways routes v6 long) six

/-- **After a step of the host the IPv6 messages owed go to IPv6 stations**, once those it makes do. -/
theorem takenStep_owed6 (step : TakenStep wide cfg ipChoices q ev q') (gateways : SixGateways wide)
    (routes : SixRoutes q.paths) (owed : ∀ f ∈ q.owed, SixHop f) (made : ∀ f ∈ owedMadeBy ev, SixHop f) :
    ∀ f ∈ q'.owed, SixHop f := by
  cases ev with
  | icmp4 =>
    obtain ⟨-, -, -, _, _, answer, moved, rfl⟩ := step
    exact List.forall_mem_append.mpr ⟨rerouted_six moved gateways (answer4_six answer routes) owed, made⟩
  | completeReasmIcmp4 =>
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, _, _, answer, moved, rfl⟩ := step
    exact List.forall_mem_append.mpr ⟨rerouted_six moved gateways (answer4_six answer routes) owed, made⟩
  | out =>
    obtain ⟨rest, _, queue, _, _, _, _, after⟩ := step
    have same : q'.owed = rest := by
      split at after
      · subst after; rfl
      · obtain ⟨_, _, _, rfl⟩ := after; rfl
    exact same ▸ fun f inside => owed f (queue ▸ .tail _ inside)
  | outUnsent => obtain ⟨_, queue, _, rfl⟩ := step; exact fun f inside => owed f (queue ▸ .tail _ inside)
  | outTooBig => obtain ⟨_, queue, _, _, rfl⟩ := step; exact fun f inside => owed f (queue ▸ .tail _ inside)
  | linkUnreachable => obtain ⟨_, _, rfl⟩ := step; exact fun f inside => owed f (List.mem_filter.mp inside).1
  | _ =>
    simp only [TakenStep, Whole.Step, Whole.Aged, Whole.Queued6] at step
    grind [owedMadeBy, Whole.State.owe]

theorem encodes4_packet {d : Ipv4Datagram} {b : List UInt8} (encodes : Ipv4Encodes d b) :
    20 ≤ b.length ∧ byteAt b 0 / 16 = 4 :=
  have ⟨formed, _⟩ := encodes4_source encodes
  ⟨formed.1, formed.2.1⟩

/-- The frames of an answer over IPv4 are IPv4 datagrams. -/
theorem carries4Reply_packet {limit : Nat} {out : Ipv4Datagram} {owe : List StackBoundary.Frame}
    (carries : Carries4Reply limit out owe) : ∀ f ∈ owe, 20 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 4 := by
  rcases carries with ⟨g, rfl, carried, _⟩ | ⟨_, dgs, _, same, each⟩
  · exact List.forall_mem_singleton.mpr (encodes4_packet carried.1)
  · intro f member
    obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
    exact encodes4_packet (each (dgs[i], owe[i]) (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)).1.1

private theorem answer4_packet {ch : Choices} {now : Nat} {p : List UInt8} {link : StackBoundary.LinkCast}
    {act : Icmp4Action} {owe : List StackBoundary.Frame} (answer : Answer4 cfg ch now paths p link act owe paths') :
    ∀ f ∈ owe, 20 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 4 := by
  by_cases takes : IcmpAccepted4 cfg p link ch.timestampOption
  · obtain ⟨d, -, right, wrong⟩ := answer.1 takes
    by_cases error : ∃ e, Icmp4HasError d.payload e
    · rw [(wrong error).2.1]; nofun
    · obtain ⟨_, _, -, -, _, _, _, _, _, -, is⟩ := right (not_exists.mp error)
      split at is
      · obtain ⟨⟨carries, -⟩ | ⟨rfl, -⟩, -⟩ := is
        · exact carries4Reply_packet carries
        · nofun
      all_goals rw [is.1]; nofun
  · rw [(answer.2 takes).2.1]; nofun

/-- What an event about an IPv4 datagram makes is an IPv4 datagram. -/
theorem takenStep_makes4 (four : touchesHops4 ev ≠ false) (step : TakenStep wide cfg ipChoices q ev q')
    (member : f ∈ owedMadeBy ev) : 20 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 4 := by
  cases ev with
  | icmp4 => obtain ⟨-, -, -, _, _, answer, -⟩ := step; exact answer4_packet answer f member
  | completeReasmIcmp4 =>
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, _, _, answer, -⟩ := step
    exact answer4_packet answer f member
  | handBack4 =>
    obtain ⟨rfl | ⟨_, _, _, _, carries, _⟩, _⟩ := step
    · cases member
    · exact carries4Reply_packet carries f member
  | expireReasm4 =>
    obtain ⟨_, _, _, _, _, ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, carries, _⟩, _⟩ := step
    · cases member
    · exact carries4Reply_packet carries f member
  | setGateway4 => cases member
  | _ => exact absurd rfl four

/-- An event about an IPv6 packet puts the message it makes last. -/
theorem takenStep_adds6 (six : touchesHops4 ev = false) (step : TakenStep wide cfg ipChoices q ev q')
    (member : f ∈ owedMadeBy ev) : q'.owed = q.owed ++ owedMadeBy ev := by
  cases ev with
  | icmp6 | reject6 | handBack6 | completeReasmIcmp6 | completeReasmReject6 | expireReasm6 =>
    simp only [TakenStep, Whole.Step] at step
    grind [owedMadeBy, Whole.State.owe]
  | _ => first | (cases six; done) | (cases member; done)

end IpLayerTop
