import IpLayer.Top.Arrive.Settings
import IpLayer.Top.Arrive.Packet
import StackProofs.Lemmas.Driven.IpMemory
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4Fragment
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4ControlLocal
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalControl
import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedSixEmit
import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedSixArrive

/-! Every native IPv4 packet arrival on the unified relation: whole,
malformed, unaddressed, acquiring and fragmented packets, with the delivery,
the held datagram and every refusal. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Every native reading of an IPv4 packet at a local routed state, by the parser, address
class, fragmentation and ICMP handler the native call takes. -/
private theorem routed_v4_read
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState}
    (base : RoutedV4Base c₀ c e4 r4 r6 st) (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    (unfinished : ∀ e ∈ st.q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (now : U64) (entered : r4 = [] ∨ (callNow now).val ≤ s.host.now.val)
    (p : Slice U8) (link : fictionet_interface_packets.LinkCast) :
    ∃ a s', v4.arrive (ipMem R MB) s (callNow now) link p = ok (a, s') ∧
      RoutedV4Arrival c₀ c e4 e6 r4 r6 st.groups4 st.groups6 s st (max (callTime now) s.host.now.val) now p link a s' := by
  classical
  obtain ⟨parsed, taken, info⟩ := ok_of_spec (taken_ingress_spec p)
  cases parsed with
  | none => exact ⟨_, _, routed_v4_malformed_arrival base ready now p link _ taken⟩
  | some header =>
    have info := info.1
    by_cases addressed : Addressed4 (hostTaking4 c e4 e6 st.groups4 st.groups6 s.host (wire p.val))
        (wire p.val) (castOf link)
    swap
    · exact routed_v4_unaddressed_arrival base ready now entered p link _ header taken info addressed
    by_cases whole : Whole4 (wire p.val)
    swap
    · refine routed_v4_fragment_arrival base ready unfinished now p link header taken ?_ addressed
      unfold v4.is_fragment
      rw [ok.injEq]
      by_contra quiet
      rw [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at quiet
      exact whole ⟨info.more_fragments_eq.symm.trans quiet.1, by rw [← info.fragment_offset_eq, quiet.2]; rfl⟩
    by_cases icmp : v4Protocol (wire p.val) = 1
    swap
    · cases named : (takenFor4 s.host (wire p.val)).v4 with
      | some d => exact routed_v4_transport_taken_arrival base ready now entered p link _ header taken info named addressed whole icmp
      | none =>
        have plain := takenFor4_named.2.1 named
        have atHost : Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link) := by
          unfold hostTaking4 at addressed
          rw [plain, hostConfigTaking_none] at addressed; exact addressed
        exact routed_v4_transport_arrival base ready now entered p link _ header taken info plain atHost whole icmp
    by_cases redirect : ChecksumVerifies (payload4 (wire p.val)) ∧ 8 ≤ (payload4 (wire p.val)).length ∧
        byteAt (payload4 (wire p.val)) 0 = 5
    · exact routed_v4_redirect_arrival base ready now entered p link header taken info addressed whole icmp
        redirect.1 redirect.2.1 redirect.2.2
    by_cases echo : ChecksumVerifies (payload4 (wire p.val)) ∧ 8 ≤ (payload4 (wire p.val)).length ∧
        byteAt (payload4 (wire p.val)) 0 = 8 ∧
          (hostTaking4 c e4 e6 st.groups4 st.groups6 s.host (wire p.val)).local4 (destination4 (wire p.val)) = true ∧
          link ≠ .Broadcast
    · obtain ⟨checksum, length, kind, own, unicast⟩ := echo
      exact routed_v4_echo_arrival base ready now p link header taken info addressed own unicast whole icmp
        checksum length kind
    · exact routed_v4_icmp_arrival base ready now p link header taken info addressed whole icmp
        fun checksum length => ⟨fun kind => redirect ⟨checksum, length, kind⟩,
          fun request => echo ⟨checksum, length, request⟩⟩

/-- Every native IPv4 arrival at a local routed state: with IPv4 routes the clock is set first,
then the packet is read by the parser, address class, fragmentation and ICMP handler the native
call takes. -/
theorem routed_v4_arrival
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState}
    (base : RoutedV4Base c₀ c e4 r4 r6 st) (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    (unfinished : ∀ e ∈ st.q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast) :
    ∃ a s', (ipTakes R MB).arrive s now (.Packet (.Ipv4 p link)) = ok (a, s') ∧
      RoutedV4Arrival c₀ c e4 e6 r4 r6 st.groups4 st.groups6 s st (max (callTime now) s.host.now.val) now p link a s' := by
  obtain ⟨hE, q1, pre, entered, ready1, reasm1, suffix, obs, later, left, set⟩ := routed_v4_enter base ready now
  obtain ⟨a, s', run, arrival⟩ := routed_v4_read (st := { st with q := q1 }) (base.at_state q1) ready1
    (fun e member => unfinished e (reasm1 ▸ member)) now set p link
  rw [later] at arrival
  exact ⟨a, s', routed_v4_call entered run, arrival.entered suffix obs left⟩

section

variable {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
  {six₀ : StartSix} {ctor : Whole.State → Prop}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}

/-- A local state one or more calls reached is the state of the relation, with the IPv6 table it has. -/
theorem IpNativeUnifiedAt.of_v4_reached (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    {a : StackDriven.IpState R MB} {q : Whole.State} {l' : List IpNativeRoutedEv} {h' : List IpEv}
    (six : a.host.six = s.host.six) (limits : tableLimits a.host = tableLimits s.host)
    (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 a q)
    (runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀) l' { st with q := q })
    (kept : Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l' h')
    (latest : a.host.now.val = (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest l')
    (errors : ErrorsCounted a.host.limit4 a.host.now.val (errorTimes4 l'))
    (control : Controlled c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) l' { st with q := q })
    (left : IpLeftOnly c₀ e4₀ g4 g6 six₀ ctor l' h')
    (plain : (∀ ev ∈ l', TakesNoRedirect c₀ ev) → redirOf b.host = none ∧ DefaultHops4 c₀ l' { st with q := q }) :
    IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 a l' h' { st with q := q } :=
  { atSt with
    places := atSt.places.kept limits
    runs := runs
    inv := ready.inv
    noStale4 := ready.noStale
    clean6 := ready.clean6
    noRedirect := fun taken => (plain taken).1
    hops := fun taken => (plain taken).2.hops
    v6_entries := ready.v6_entries
    kept := kept, now_eq := latest, errors := latest ▸ errors, aged := ready.aged, control := control, left := left }

/-- The unified relation with its quiet tail reads its own state, with the IPv6 table and the table limits the
call found. -/
theorem IpNativeUnifiedAt.routedV4View_quiet {l₀ : List IpNativeRoutedEv}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    RoutedV4View c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor st True l₀
      (IpQuietFrom (IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) l₀)
<<<<<<< HEAD
      (ReadsShadowSix s e6) where
  sixHeld := atSt.inv.six.held
  sixDefault := by
    unfold Whole.Six.defaultRouter
    rw [atSt.inv.six.gateway, atSt.inv.six.router]
    rfl
  arrive := fun {a b now p link a' b'} ⟨six, limits, shadow⟩ run => by
    subst shadow
    obtain ⟨s', actual, six', -, shadow'⟩ := sixLim_transport
      (f := fun ip => (ipTakes R MB).arrive ip now (.Packet (.Ipv4 p link)))
      (fun ip configured limit => ip_takes_packet_arrive_sixLim ip now p link configured limit) run
    exact ⟨s', actual, six'.trans six, (SameFitted.of (IpLayerTop.arrive_reads StackDriven.ipMem_laws actual)).settled.limits.trans limits, shadow'⟩
  refused := fun {a b now why b'} ⟨six, limits, shadow⟩ run => by
    subst shadow
    obtain ⟨s', actual, six', -, shadow'⟩ := sixLim_transport_state
      (f := fun ip => (ipTakes R MB).refused ip now why)
      (fun ip configured limits => ip_takes_refused_sixLim (ipMem R MB) ip now why configured limits) run
    exact ⟨s', actual, six'.trans six, (SameSettled.of (IpLayerTop.refused_reads StackDriven.ipMem_laws actual)).limits.trans limits, shadow'⟩
  held := fun {a b o} ⟨_, _, shadow⟩ run => by
    subst shadow
    exact sixLim_transport_read (f := fun ip => (ipTakes R MB).held ip)
      (fun ip configured limits => ip_takes_held_sixLim (ipMem R MB) ip configured limits) run
  heldRefused := fun _ run => run
  release := fun {a b now o b'} ⟨six, limits, shadow⟩ run => by
    subst shadow
    obtain ⟨s', actual, six', -, shadow'⟩ := sixLim_transport_state
      (f := fun ip => (ipTakes R MB).HoldsInst.release ip now o)
      (fun ip configured limits => ip_release_sixLim (ipMem R MB) ip now o configured limits) run
    exact ⟨s', actual, six'.trans six, (SameSettled.of (IpLayerTop.release_reads StackDriven.ipMem_laws actual)).limits.trans limits, shadow'⟩
  close := fun reads ready local6 runs kept latest errors control left redirect tail =>
    ⟨⟨c, e4, e6, r4, r6, _, atSt.of_v4_reached reads ready local6 runs kept latest (errors trivial) (control trivial)
      (left trivial) (redirect trivial)⟩, tail⟩
||||||| parent of 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
      (ReadsShadowSix s e6) where
  sixHeld := atSt.inv.six.held
  sixDefault := by
    unfold Whole.Six.defaultRouter
    rw [atSt.inv.six.gateway, atSt.inv.six.router]
    rfl
  arrive := fun {a b now p link a' b'} ⟨six, limits, shadow⟩ run => by
    subst shadow
    obtain ⟨s', actual, six', -, shadow'⟩ := sixLim_transport
      (f := fun ip => (ipTakes R MB).arrive ip now (.Packet (.Ipv4 p link)))
      (fun ip configured limit => ip_takes_packet_arrive_sixLim ip now p link configured limit) run
    exact ⟨s', actual, six'.trans six, (ip_arrive_keeps_six_fit actual).2.1.trans limits, shadow'⟩
  refused := fun {a b now why b'} ⟨six, limits, shadow⟩ run => by
    subst shadow
    obtain ⟨s', actual, six', -, shadow'⟩ := sixLim_transport_state
      (f := fun ip => (ipTakes R MB).refused ip now why)
      (fun ip configured limits => ip_takes_refused_sixLim (ipMem R MB) ip now why configured limits) run
    exact ⟨s', actual, six'.trans six, (ip_refused_keeps_six_room actual).2.1.trans limits, shadow'⟩
  held := fun {a b o} ⟨_, _, shadow⟩ run => by
    subst shadow
    exact sixLim_transport_read (f := fun ip => (ipTakes R MB).held ip)
      (fun ip configured limits => ip_takes_held_sixLim (ipMem R MB) ip configured limits) run
  heldRefused := fun _ run => run
  release := fun {a b now o b'} ⟨six, limits, shadow⟩ run => by
    subst shadow
    obtain ⟨s', actual, six', -, shadow'⟩ := sixLim_transport_state
      (f := fun ip => (ipTakes R MB).HoldsInst.release ip now o)
      (fun ip configured limits => ip_release_sixLim (ipMem R MB) ip now o configured limits) run
    exact ⟨s', actual, six'.trans six, (ip_release_keeps_six_room actual).2.1.trans limits, shadow'⟩
  close := fun reads ready local6 runs kept latest errors control left tail =>
    ⟨⟨c, e4, e6, r4, r6, _, atSt.of_v4_reached reads ready local6 runs kept latest (errors trivial) (control trivial)
      (left trivial)⟩, tail⟩
=======
      (fun a => a.host.six = s.host.six ∧ tableLimits a.host = tableLimits s.host) where
  arrive := fun ⟨six, limits⟩ run =>
    ⟨(IpLayerTop.arrive_packet StackDriven.ipMem_laws run).2.trans six, (ip_arrive_keeps_six_room run).2.1.trans limits⟩
  refused := fun ⟨six, limits⟩ run =>
    have kept := ip_refused_keeps_six run
    ⟨kept.1.trans six, kept.2.2.1.trans limits⟩
  release := fun ⟨six, limits⟩ run =>
    have kept := ip_release_keeps_six run
    ⟨kept.1.trans six, kept.2.2.1.trans limits⟩
  close := fun ⟨six, limits⟩ ready runs kept latest errors control left tail =>
    ⟨⟨c, e4, e6, r4, r6, _, atSt.of_v4_reached six limits ready runs kept latest (errors trivial) (control trivial)
      (left trivial)⟩, tail⟩
>>>>>>> 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))

/-- The unified relation reads its own state, with the IPv6 table and the table limits the call found. -/
theorem IpNativeUnifiedAt.routedV4View {l₀ : List IpNativeRoutedEv}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    RoutedV4View c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor st True l₀
      (IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor)
      (fun a => a.host.six = s.host.six ∧ tableLimits a.host = tableLimits s.host) :=
  let v := atSt.routedV4View_quiet (l₀ := l₀)
  { v with close := fun reads ready runs kept latest errors control left redirect tail =>
    (v.close reads ready runs kept latest errors control left redirect tail).1 }

/-- The local routed state of a unified one. -/
private theorem unified_local
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    RoutedV4Base c₀ c e4 r4 r6 st ∧
    RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s st.q ∧
    ∀ e ∈ st.q.reasm, ¬ ∃ n z, Finished e.2 n z := by
  refine ⟨⟨atSt.cfgBase, atSt.addrs4Eq, atSt.routes4Eq, atSt.routes6Eq⟩,
    ⟨atSt.inv, atSt.v6_entries, atSt.noStale4, atSt.clean6, atSt.aged⟩, ?_⟩
  rintro ⟨k, r⟩ member ⟨n, z, finished⟩
  have held := (ipNativeRoutedRuns_specInv atSt.runsInit).2 k r n z member finished
  have heldNone : st.q.held = none := atSt.inv.heldNone
  rw [heldNone] at held
  cases held

/-- The relative receipt of any native IPv4 packet: the actual call, the unchanged IPv6 table and
address limits, and the exact suffix of routed events. -/
theorem ipNativeUnifiedAt_v4_receipt
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast) :
    ∃ a s', (ipTakes R MB).arrive s now (.Packet (.Ipv4 p link)) = ok (a, s') ∧
      s'.host.six = s.host.six ∧ s'.host.address_limits = s.host.address_limits ∧
      RoutedV4Arrival c₀ c e4 e6 r4 r6 st.groups4 st.groups6 s st
        ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now) now p link a s' := by
  obtain ⟨base, ready, unfinished⟩ := unified_local atSt
  have clock : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now = max (callTime now) s.host.now.val := by
    simp only [Machines.Rfc.clock, atSt.now_eq]
  obtain ⟨a, s', run, arrival⟩ := routed_v4_arrival base ready unfinished now p link
  obtain ⟨six, limits⟩ := (atSt.routedV4View (l₀ := l)).arrive ⟨rfl, rfl⟩ run
  rw [clock]
  exact ⟨a, s', run, six, address_limits_eq limits, arrival⟩

/-- Quiet-tail IPv4 packet arrival on the unified relation. -/
theorem ipNativeUnifiedAt_arrive_v4_quiet {l₀ : List IpNativeRoutedEv}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom IpEvQuiet l₀ l)
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (clock : s.host.now.val ≤ callTime now) :
    IpNativeUnifiedArrivesQuiet c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now (.Packet (.Ipv4 p link)) := by
  obtain ⟨base, ready, unfinished⟩ := unified_local atSt
<<<<<<< HEAD
  obtain ⟨a, shadow', run, arrival⟩ := routed_v4_arrival (st := { st with q := withShadowQSix st.q s.host.six e6 })
    (base.at_state _) ready unfinished now p link
  exact RoutedV4Arrival.arrives (atSt.routedV4View_quiet (l₀ := l₀)) base ready (s := s) (local_ := withShadowSix s e6)
    (q := withShadowQSix st.q s.host.six e6) ⟨rfl, rfl, rfl⟩
    { runs := atSt.runs, kept := atSt.kept, latest := atSt.now_eq, six := rfl
      sound := fun k r member _ => atSt.inv.shadowRouted.sound k r member
||||||| parent of 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
  obtain ⟨a, shadow', run, arrival⟩ := routed_v4_arrival (st := { st with q := withShadowQSix st.q s.host.six e6 })
    (base.at_state _) ready unfinished now p link
  exact RoutedV4Arrival.arrives (atSt.routedV4View_quiet (l₀ := l₀)) base (s := s) (local_ := withShadowSix s e6)
    (q := withShadowQSix st.q s.host.six e6) ⟨rfl, rfl, rfl⟩
    { runs := atSt.runs, kept := atSt.kept, latest := atSt.now_eq, six := rfl
      sound := fun k r member _ => atSt.inv.shadowRouted.sound k r member
=======
  obtain ⟨a, s', run, arrival⟩ := routed_v4_arrival base ready unfinished now p link
  exact RoutedV4Arrival.arrives (atSt.routedV4View_quiet (l₀ := l₀)) base ⟨rfl, rfl⟩
    { runs := atSt.runs, kept := atSt.kept, latest := atSt.now_eq
      sound := fun k r member _ => atSt.inv.sound k r member
>>>>>>> 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
      errors := fun _ => atSt.now_eq.symm ▸ atSt.errors, control := fun _ => atSt.control, left := fun _ => atSt.left
      plain := fun _ taken => have ⟨stored, routes, hops⟩ := atSt.defaultHops taken; ⟨atSt.noRedirect taken, stored, ⟨routes.gateway, routes.learned⟩, hops⟩
      tail := htail }
    (fun left => atSt.waiting_of_leftOwed now clock left) run arrival

/-- Every native IPv4 packet arrival refines the capacity-bearing relation,
through its delivery, held datagram, refusals and pending control output. -/
theorem ipNativeUnifiedAt_arrive_v4
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (clock : s.host.now.val ≤ callTime now) :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) :=
  (ipNativeUnifiedAt_arrive_v4_quiet (l₀ := l) atSt (.refl) now p link clock).imp (·.1)

end

#print axioms routed_v4_arrival
#print axioms ipNativeUnifiedAt_v4_receipt
#print axioms ipNativeUnifiedAt_arrive_v4_quiet
#print axioms ipNativeUnifiedAt_arrive_v4

end StackGlue.Poll
