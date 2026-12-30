import StackProofs.Lemmas.Driven.IpMemory
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4Fragment
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4ControlLocal
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalControl

/-! Every native IPv4 packet arrival on the unified relation: whole,
malformed, unaddressed, acquiring and fragmented packets, with the delivery,
the held datagram and every refusal. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop}

variable {im : IpMemory}

/-- Every native reading of an IPv4 packet at a local routed state, by the parser, address
class, fragmentation and ICMP handler the native call takes. -/
private theorem routed_v4_read
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState im} {st : IpEvolvedState}
    (base : RoutedV4Base c₀ c e4 r4 r6 st) (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    (unfinished : ∀ e ∈ st.q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (now : U64) (entered : r4 = [] ∨ (callNow now).val ≤ s.host.now.val)
    (p : Slice U8) (link : fictionet_interface_packets.LinkCast) :
    ∃ a s', v4.arrive (ipMem im) s (callNow now) link p = ok (a, s') ∧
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
      exact routed_v4_echo_arrival base ready now entered p link header taken info addressed own unicast whole icmp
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
    {s : StackDriven.IpState im} {st : IpEvolvedState}
    (base : RoutedV4Base c₀ c e4 r4 r6 st) (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    (unfinished : ∀ e ∈ st.q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast) :
    ∃ a s', (ipTakes im).arrive s now (.Packet (.Ipv4 p link)) = ok (a, s') ∧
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
  {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}

/-- A local state one or more calls reached is the state of the relation, with the settings it has. -/
theorem IpNativeUnifiedAt.of_v4_reached (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    {a : StackDriven.IpState im} {q : Whole.State} {l' : List IpNativeRoutedEv} {h' : List IpEv}
    (settled : SameSettled s a)
    (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 a q)
    (runs : RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor (IpLayerId4.hostIds a.host) l' { st with q := q })
    (kept : Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l' h')
    (latest : a.host.now.val = (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).latest l')
    (errors : ErrorsCounted a.host.limit4 a.host.now.val (errorTimes4 l'))
    (control : Controlled c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) l' { st with q := q })
    (passed : IpPassed c₀ e4₀ g4 g6 six₀ ctor l' h')
    (plain : (∀ ev ∈ l', TakesNoRedirect c₀ ev) → redirOf a.host = none ∧ DefaultHops4 c₀ l' { st with q := q })
    (heard : ∀ r, redirOf a.host = some r → RedirectIn4 (l'.flatMap (ipNativeRoutedBelow c₀)) r) :
    IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 a l' h' { st with q := q } :=
  { atSt with
    places := atSt.places.kept settled.limits
    tables := settled.liveTables_eq.trans atSt.tables
    runs := runs
    inv := ready.inv
    noStale4 := ready.noStale
    clean6 := ready.clean6
    redirects := ⟨fun taken => (plain taken).1, heard⟩
    hops := fun taken => (plain taken).2.hops
    v6_entries := ready.v6_entries
    kept := kept, now_eq := latest, errors := latest ▸ errors, aged := ready.aged, control := control, passed }

/-- The unified relation with its quiet tail reads its own state, with the settings the call found. -/
theorem IpNativeUnifiedAt.routedV4View_quiet {l₀ : List IpNativeRoutedEv}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    RoutedV4View apart c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor st True l₀
      (IpQuietFrom apart (IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor) l₀)
      (SameSettled s) where
  arrive := fun settled run =>
    settled.trans (SameFitted.of (IpLayerTop.arrive_reads StackDriven.ipMem_laws run)).settled
  refused := fun settled run => settled.trans (.of (IpLayerTop.refused_reads StackDriven.ipMem_laws run))
  release := fun settled run => settled.trans (.of (IpLayerTop.release_reads StackDriven.ipMem_laws run))
  close := fun settled ready runs kept latest errors control passed redirect heard tail =>
    ⟨⟨c, e4, e6, r4, r6, _, atSt.of_v4_reached settled ready runs kept latest (errors trivial) (control trivial)
      (passed trivial) (redirect trivial) (heard trivial)⟩, tail⟩

/-- The unified relation reads its own state, with the settings the call found. -/
theorem IpNativeUnifiedAt.routedV4View {l₀ : List IpNativeRoutedEv}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    RoutedV4View apart c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor st True l₀
      (IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor)
      (SameSettled s) :=
  let v := atSt.routedV4View_quiet (l₀ := l₀)
  { v with close := fun reads ready runs kept latest errors control passed redirect heard tail =>
    (v.close reads ready runs kept latest errors control passed redirect heard tail).1 }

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

/-- The relative receipt of any native IPv4 packet: the actual call, the unchanged
address limits, and the exact suffix of routed events. -/
theorem ipNativeUnifiedAt_v4_receipt
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast) :
    ∃ a s', (ipTakes im).arrive s now (.Packet (.Ipv4 p link)) = ok (a, s') ∧
      s'.host.address_limits = s.host.address_limits ∧
      RoutedV4Arrival c₀ c e4 e6 r4 r6 st.groups4 st.groups6 s st
        ((ipOwnClockRfc c₀ e4₀ g4 g6 six₀).clock l now) now p link a s' := by
  obtain ⟨base, ready, unfinished⟩ := unified_local atSt
  have clock : (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).clock l now = max (callTime now) s.host.now.val := by
    simp only [Machines.Rfc.clock, atSt.now_eq]
  obtain ⟨a, s', run, arrival⟩ := routed_v4_arrival base ready unfinished now p link
  have settled := (atSt.routedV4View (apart := True) (l₀ := l)).arrive (.refl s) run
  rw [clock]
  exact ⟨a, s', run, address_limits_eq settled.limits, arrival⟩

/-- Quiet-tail IPv4 packet arrival on the unified relation. -/
theorem ipNativeUnifiedAt_arrive_v4_quiet {l₀ : List IpNativeRoutedEv}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom (IpEvQuiet apart) l₀ l)
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (clock : s.host.now.val ≤ callTime now) :
    IpNativeUnifiedArrivesQuiet apart c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now (.Packet (.Ipv4 p link)) := by
  obtain ⟨base, ready, unfinished⟩ := unified_local atSt
  obtain ⟨a, s', run, arrival⟩ := routed_v4_arrival base ready unfinished now p link
  exact RoutedV4Arrival.arrives (atSt.routedV4View_quiet (l₀ := l₀)) base ready (.refl s)
    { runs := atSt.runs, kept := atSt.kept, latest := atSt.now_eq
      sound := fun k r member _ => atSt.inv.sound k r member
      errors := fun _ => show ErrorsCounted _ s.host.now _ from atSt.now_eq ▸ atSt.errors,
      control := fun _ => atSt.control, passed := fun _ => atSt.passed
      plain := fun _ taken => have ⟨stored, routes, hops⟩ := atSt.defaultHops taken;
          ⟨atSt.redirects.none_ taken, stored, ⟨routes.gateway, routes.learned⟩, hops⟩
      heard := fun _ => atSt.redirects.came
      tail := htail }
    (fun left => atSt.waiting_of_leftOwed now clock left) run arrival

/-- Every native IPv4 packet arrival refines the capacity-bearing relation,
through its delivery, held datagram, refusals and pending control output. -/
theorem ipNativeUnifiedAt_arrive_v4
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (clock : s.host.now.val ≤ callTime now) :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) :=
  (ipNativeUnifiedAt_arrive_v4_quiet (apart := True) (l₀ := l) atSt (.refl) now p link clock).imp (·.1)

end

#print axioms routed_v4_arrival
#print axioms ipNativeUnifiedAt_v4_receipt
#print axioms ipNativeUnifiedAt_arrive_v4_quiet
#print axioms ipNativeUnifiedAt_arrive_v4

end StackGlue.Poll
