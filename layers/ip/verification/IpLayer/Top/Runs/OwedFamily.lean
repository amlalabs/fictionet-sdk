import IpLayer.Top.Runs.LeftHops4
import IpLayer.Top.Runs.Routes6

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

/-- A cached IPv6 route goes to its destination or to an IPv6 address. -/
abbrev SixRoutes (paths : HostPaths) : Prop := Routes6 (·.length = 16) paths

/-- The default routers for IPv6 are IPv6 addresses. -/
abbrev SixGateways (cfg : HostConfig) : Prop := Gateways6 (·.length = 16) cfg

variable {wide cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev} {paths paths' : HostPaths} {k : PathKey}
  {hop : List UInt8} {f : StackBoundary.Frame}

theorem SixGateways.static (gateways : SixGateways cfg) (sg4 : Option U32) (sg6 : Option U128) :
    SixGateways (hostConfigWithStatic cfg sg4 sg6) :=
  Gateways6.withStatic gateways sg4 fun _ _ => by simp

private theorem SixRoutes.entry (routes : SixRoutes paths) {e : RouteEntry} (six : k.ipv6 = true)
    (destination : k.destination.length = 16) (found : paths.route k = some e) : e.gateway.length = 16 :=
  (Routes6.entry routes found six).elim (fun same => same ▸ destination) id

theorem destination6_length {b : List UInt8} (long : 40 ≤ b.length) : (destination6 b).length = 16 := by
  simp only [destination6, slice, List.length_take, List.length_drop]; omega

theorem firstHop_six (first : FirstHop cfg paths k hop) (gateways : SixGateways cfg) (routes : SixRoutes paths)
    (six : k.ipv6 = true) (destination : k.destination.length = 16) : hop.length = 16 :=
  (firstHop_toward first gateways routes six).elim (fun same => same ▸ destination) id

theorem firstHopWithStatic_six {r4 : List routes.Route4} {r6 : List routes.Route6} {now : Nat}
    (first : FirstHopWithStatic cfg r4 r6 paths now k hop) (gateways : SixGateways cfg) (routes : SixRoutes paths)
    (six : k.ipv6 = true) (destination : k.destination.length = 16) : hop.length = 16 := by
  cases first with
  | onLink => exact destination
  | cached _ _ found => exact routes.entry six destination found
  | static4 _ v4 => rw [six] at v4; cases v4
  | static6 => simp
  | byDefault _ _ _ _ listed => rw [defaultGateways, six] at listed; exact gateways _ listed

/-- The first hop that a table of routes gives an IPv6 packet. -/
theorem orderedFirstHop_six {r4 : List routes.Route4} {r6 : List routes.Route6} {now : Nat}
    (first : OrderedFirstHopWithStatic cfg r4 r6 paths now (key6 f.bytes) hop) (gateways : SixGateways cfg)
    (routes : SixRoutes paths) (long : 40 ≤ f.bytes.length) : hop.length = 16 := by
  cases first with
  | onLink => exact destination6_length long
  | cached _ _ found => exact routes.entry rfl (destination6_length long) found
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
    exact List.forall_mem_append.mpr ⟨rerouted_six moved gateways (answer4_routes6 answer routes) owed, made⟩
  | completeReasmIcmp4 =>
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, _, _, answer, moved, rfl⟩ := step
    exact List.forall_mem_append.mpr ⟨rerouted_six moved gateways (answer4_routes6 answer routes) owed, made⟩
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
  | _ => first | (cases six; done) | cases member

end IpLayerTop
