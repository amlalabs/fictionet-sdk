import IpLayer.Top.Runs.LeftHops4
import IpLayer.Top.Runs.RoutesToward

/-! # An owed message goes to a station of its own family

The next hop of a packet is its destination or a router of its family, so it has 16 octets for IPv6 and 4 for IPv4, and
an IPv6 packet to a group goes to that group (`Station`, `OwnHop`). Here for one step of the host, with what it rests on, the
default routers and the cached routes. -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerOwedSource

set_option autoImplicit false

namespace IpLayerTop

/-- The octets of an address: an IPv6 one, or with `six` false an IPv4 one. -/
def addressOctets (six : Bool) : Nat := if six then 16 else 4

/-- `hop` is an address of the family of `k`, and the destination of an IPv6 packet to a group. -/
structure Station (k : PathKey) (hop : List UInt8) : Prop where
  octets : hop.length = addressOctets k.ipv6
  group : k.ipv6 = true → multicast6 k.destination = true → hop = k.destination

/-- The message is an IPv4 datagram on its way to an IPv4 station, or an IPv6 packet on its way to an IPv6 one. -/
def OwnHop (f : StackBoundary.Frame) : Prop :=
  Owed4 f ∨ (40 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 6) ∧ Station (Whole.key6 f.bytes) f.nextHop

/-- A cached route goes to its destination or to an address of its family. -/
abbrev OwnRoutes (paths : HostPaths) : Prop := ∀ six, Routes six (·.length = addressOctets six) paths

/-- The default routers of each family are addresses of it. -/
abbrev OwnGateways (cfg : HostConfig) : Prop := ∀ six, Gateways six (·.length = addressOctets six) cfg

variable {wide cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev} {paths paths' : HostPaths} {k : PathKey}
  {hop : List UInt8} {f f' : StackBoundary.Frame} {r4 : List routes.Route4} {r6 : List routes.Route6} {now : Nat}

theorem OwnGateways.static (gateways : OwnGateways cfg) (sg4 : Option U32) (sg6 : Option U128) :
    OwnGateways (hostConfigWithStatic cfg sg4 sg6) := fun six =>
  (gateways six).withStatic (by rintro rfl; simp [addressOctets]) (by rintro rfl; simp [addressOctets])

/-- An IPv4 Redirect names an IPv4 address. -/
theorem redirect_own {six : Bool} (four : six = false) (g : BitVec 32) :
    (natBytes 4 g.toNat).length = addressOctets six := by subst four; simp [addressOctets]

private theorem OwnRoutes.entry (routes : OwnRoutes paths) {e : RouteEntry}
    (destination : k.destination.length = addressOctets k.ipv6) (found : paths.route k = some e) :
    e.gateway.length = addressOctets k.ipv6 :=
  ((routes _).entry found rfl).elim (fun same => same ▸ destination) id

private theorem group_direct (six : k.ipv6 = true) (group : multicast6 k.destination = true) :
    direct cfg k.ipv6 k.source k.destination = true := by simp [direct, direct6, six, group]

theorem firstHop_own (first : FirstHop cfg paths k hop) (gateways : OwnGateways cfg) (routes : OwnRoutes paths)
    (destination : k.destination.length = addressOctets k.ipv6) : Station k hop where
  octets := (firstHop_toward first (gateways _) (routes _) rfl).elim (fun same => same ▸ destination) id
  group six group := by
    have here := group_direct (cfg := cfg) six group
    cases first with
    | onLink => rfl
    | _ => simp_all

theorem firstHopWithStatic_own (first : FirstHopWithStatic cfg r4 r6 paths now k hop) (gateways : OwnGateways cfg)
    (routes : OwnRoutes paths) (destination : k.destination.length = addressOctets k.ipv6) : Station k hop where
  octets := by
    cases first with
    | onLink => exact destination
    | cached _ _ found => exact routes.entry destination found
    | static4 _ four => simp [four, addressOctets]
    | static6 _ six => simp [six, addressOctets]
    | byDefault _ _ _ _ listed => exact gateways _ _ listed
  group six group := by
    have here := group_direct (cfg := cfg) six group
    cases first with
    | onLink => rfl
    | _ => simp_all

/-- The first hop that a table of routes gives a packet. -/
theorem orderedFirstHop_own (first : OrderedFirstHopWithStatic cfg r4 r6 paths now k hop) (gateways : OwnGateways cfg)
    (routes : OwnRoutes paths) (destination : k.destination.length = addressOctets k.ipv6) : Station k hop where
  octets := by
    cases first with
    | onLink => exact destination
    | cached _ _ found => exact routes.entry destination found
    | static4 _ four => simp [four, addressOctets]
    | static6 _ six => simp [six, addressOctets]
    | byDefault _ _ _ _ listed => exact gateways _ _ listed
  group six group := by
    have here := group_direct (cfg := cfg) six group
    cases first with
    | onLink => rfl
    | _ => simp_all

theorem key4_own (long : 20 ≤ f.bytes.length) :
    (Whole.key4 f.bytes).destination.length = addressOctets (Whole.key4 f.bytes).ipv6 := by
  simp [Whole.key4, destination4, slice, addressOctets]; omega

theorem key6_own (long : 40 ≤ f.bytes.length) :
    (Whole.key6 f.bytes).destination.length = addressOctets (Whole.key6 f.bytes).ipv6 := by
  simp [Whole.key6, destination6, slice, addressOctets]; omega

/-- The next hop is a station for the message's key. -/
theorem OwnHop.station (own : OwnHop f) : Station (frameKey f) f.nextHop := by
  unfold frameKey
  rcases own with four | ⟨packet, hop⟩
  · rw [ite_eq_right (by simp [four.version])]; exact ⟨four.hop, nofun⟩
  · rw [ite_eq_left (by simpa using packet)]; exact hop

theorem OwnHop.of_first (before : OwnHop f) (bytes : f'.bytes = f.bytes)
    (first : (frameKey f).destination.length = addressOctets (frameKey f).ipv6 → Station (frameKey f) f'.nextHop) : OwnHop f' := by
  unfold frameKey at first
  rcases before with four | ⟨packet, -⟩
  · rw [ite_eq_right (by simp [four.version])] at first
    exact .inl ⟨(first (key4_own four.long)).octets, bytes ▸ four.long, bytes ▸ four.version⟩
  · rw [ite_eq_left (by simpa using packet)] at first
    exact .inr ⟨bytes ▸ packet, bytes ▸ first (key6_own packet.1)⟩

theorem forall₂_each {P : StackBoundary.Frame → StackBoundary.Frame → Prop} {Q : StackBoundary.Frame → Prop}
    {owed owed' : List StackBoundary.Frame} (moved : List.Forall₂ P owed owed') (each : ∀ {f f'}, P f f' → Q f → Q f')
    (all : ∀ f ∈ owed, Q f) : ∀ f ∈ owed', Q f := by
  induction moved with
  | nil => exact all
  | cons one _ ih =>
    exact List.forall_mem_cons.mpr ⟨each one (all _ (.head _)), ih fun f inside => all f (.tail _ inside)⟩

theorem rerouted_own {owed owed' : List StackBoundary.Frame} (moved : Rerouted cfg paths owed owed')
    (gateways : OwnGateways cfg) (routes : OwnRoutes paths) (own : ∀ f ∈ owed, OwnHop f) : ∀ f ∈ owed', OwnHop f :=
  forall₂_each (moved_all moved fun _ => ⟨rfl, rfl, .inl rfl⟩) (fun ⟨bytes, _, hop⟩ before => before.of_first bytes
      fun destination =>
    hop.elim (fun same => same ▸ before.station) fun first => firstHop_own first gateways routes destination) own

/-- After a step of the host each message owed was owed before, or the step makes it. A step may reroute
the old ones. -/
theorem takenStep_each {P : StackBoundary.Frame → Prop} (step : TakenStep wide cfg ipChoices q ev q')
    (moved : ∀ {paths owed'}, (OwnRoutes q.paths → OwnRoutes paths) → Rerouted wide paths q.owed owed' →
      ∀ f ∈ owed', P f)
    (owed : ∀ f ∈ q.owed, P f) (made : ∀ f ∈ owedMadeBy ev, P f) : ∀ f ∈ q'.owed, P f := by
  cases ev with
  | icmp4 =>
    obtain ⟨-, -, -, _, _, answer, away, rfl⟩ := step
    exact List.forall_mem_append.mpr ⟨moved (fun own six => answer4_toward answer redirect_own (own six)) away, made⟩
  | completeReasmIcmp4 =>
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, _, _, answer, away, rfl⟩ := step
    exact List.forall_mem_append.mpr ⟨moved (fun own six => answer4_toward answer redirect_own (own six)) away, made⟩
  | out =>
    exact fun f inside => owed f (takenStep_out_owed step ▸ .tail _ inside)
  | outUnsent =>
    obtain ⟨_, queue, _, rfl⟩ := step
    exact fun f inside => owed f (queue ▸ .tail _ ((List.dropWhile_sublist _).subset inside))
  | outTooBig =>
    obtain ⟨_, queue, _, _, rfl⟩ := step
    exact fun f inside => owed f (queue ▸ .tail _ ((List.dropWhile_sublist _).subset inside))
  | linkUnreachable => obtain ⟨-, _, -, rfl⟩ := step; exact fun f inside => owed f (List.mem_filter.mp inside).1
  | refused => rw [Whole.Loses.frame step]; exact owed
  | _ =>
    simp only [TakenStep, Whole.Step, Whole.Aged, Whole.Queued6] at step
    grind [owedMadeBy, Whole.State.owe]

/-- **After a step of the host each message owed goes to a station of its family**, once those it makes do. -/
theorem takenStep_ownHop (step : TakenStep wide cfg ipChoices q ev q') (gateways : OwnGateways wide)
    (routes : OwnRoutes q.paths) (owed : ∀ f ∈ q.owed, OwnHop f) (made : ∀ f ∈ owedMadeBy ev, OwnHop f) :
    ∀ f ∈ q'.owed, OwnHop f :=
  takenStep_each step (fun kept moved => rerouted_own moved gateways (kept routes) owed) owed made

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
    {act : Icmp4Action} {owe : List StackBoundary.Frame} {cache : Pmtu4Cache} {longest : Nat}
    (answer : Answer4 cfg ch now paths cache longest p link act owe paths') :
    ∀ f ∈ owe, 20 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 4 := by
  by_cases takes : IcmpAccepted4 cfg p link ch.timestampOption
  · obtain ⟨d, -, right, wrong⟩ := answer.1 takes
    by_cases error : ∃ e, Icmp4HasError d.payload e
    · rw [(wrong error).2.1]; nofun
    · obtain ⟨_, _, -, -, _, _, _, _, -, is⟩ := right (not_exists.mp error)
      cases act with
      | reply =>
        obtain ⟨carries | ⟨rfl, -⟩, -⟩ := is
        · exact carries4Reply_packet carries
        · nofun
      | toTransport _ message => cases message <;> (rw [is.1]; nofun)
      | _ => rw [is.1]; nofun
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
