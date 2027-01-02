import IpLayer.Top.Arrive.Redirect4
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4WholeLocal
import IpLayer.Top.Routed.Icmp4
import StackProofs.Top.Glue.PollAnyIpV4Held
import StackProofs.Top.Glue.PollEntryIpNativeRouted
import StackProofs.Top.Glue.PollAnyIpRedirect4Deliver

/-! Native arrival of whole IPv4 ICMP packets at a local routed state: the
Echo Reply, the Redirect, and every message that takes neither handler. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open IpLayerId4

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
  {s : StackDriven.IpState im} {st : IpEvolvedState}

/-- The messages owed that no longer fit their paths go before an Echo Request is read. -/
private theorem settle_suffix (base : RoutedV4Base c₀ c e4 r4 r6 st)
    (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s st.q) {now : U64} {host : StackHost im}
    {drops left : List StackBoundary.Frame} {t : Nat} (atCall : max (callNow now).val s.host.now.val = t)
    (settled : OwedSettled (ipMem im) c e4 e6 r4 r6 st.groups4 st.groups6 s st.q now host drops left) :
    ∃ es q, RoutedV4Suffix c₀ st (hostIds s.host) t es (hostIds host) q ∧ RoutedV4Obs c₀ es [] [] [] ∧
      RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 { s with host } q ∧
      (host.now.val = t → ∃ e ∈ es, ipNativeRoutedTime c₀ e = some t) := by
  subst atCall
  have still (none_ : drops = []) : host.now = s.host.now :=
    settled.clock.elim (congrArg (·.now) ·.2) fun late => (late.1 none_).elim
  have moved (some_ : drops ≠ []) := (settled.clock.resolve_left fun same => some_ same.1).2
  obtain ⟨_, suffix, obs⟩ := RoutedV4Suffix.drops (i0 := hostIds s.host) (i1 := hostIds host)
    (base.config (q := st.q) ready.inv.six ready.inv.gateway4 ready.inv.loopback ready.inv.timeout4) settled.went
    (hostIds_idle (by rw [settled.rest]) (by
      by_cases none_ : drops = []
      · exact (congrArg UScalar.val (still none_)).ge
      · exact (le_max_right _ _).trans_eq (moved none_).symm)) (congrArg UScalar.val <| still ·) moved
  obtain ⟨_, q, closed, quiet, done, -, dated⟩ := RoutedV4Suffix.close (s' := { s with host }) base suffix
    (.of_routed settled.inv (by rw [settled.rest]; exact ready.inv.six.held_assigned)) ready.v6_entries
    (by rw [settled.rest]; exact ready.noStale) ready.clean6 (by
      by_cases none_ : drops = []
      · exact .inl (ready.aged.trans (congrArg UScalar.val (still none_)).symm)
      · exact .inr (moved none_))
  exact ⟨_, q, closed, obs.quiet quiet, done, dated⟩

/-- A datagram to an address the host no longer counts as its own gets no answer. -/
private theorem receive_unanswered {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} {p : Slice U8} {header : fictionet_proto_ip.ipv4.Header} {link : StackBoundary.LinkCast}
    (icmp : v4Protocol (wire p.val) = 1)
    (taken : v4.taken_ingress p = ok (some header)) (info : TakenPost p header) (whole : Whole4 (wire p.val))
    (free : (hostOf c e4 e6 g4 g6).local4 (destination4 (wire p.val)) = false)
    (dest : ¬ IsBcast4 e4 header.destination ∧ header.destination.val / 2 ^ 28 < 14) :
    Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv4 (wire p.val) link .none) q := by
  have long : 20 ≤ (wire p.val).length := info.well_formed.1
  have octets : destination4 (wire p.val) = natBytes 4 header.destination.val :=
    slice4_word (by omega) info.destination_eq
  have outside : ¬ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) link := by
    intro addressed
    have destined := addressed.1
    unfold destined4 at destined
    have far : broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 (wire p.val)) = false :=
      Bool.eq_false_iff.mpr (by rw [ne_eq, octets, broadcastTo4_hostOf_iff]; exact dest.1)
    have single : multicast4 (destination4 (wire p.val)) = false :=
      Bool.eq_false_iff.mpr (by rw [ne_eq, octets, multicast4_natBytes]; have := dest.2; omega)
    rw [free, far, single] at destined
    simp at destined
  -- A host that is acquiring its address would take UDP only.
  have udp : ∀ {d}, ipv4Meaning (wire p.val) false ipChoices.timestampOption = some d →
      d.header.protocol.toNat = 17 → False := by
    intro d meaning is
    unfold ipv4Meaning at meaning; dsimp only at meaning
    split at meaning
    · split at meaning
      · cases meaning; simp [icmp] at is
      · cases meaning
    · cases meaning
  exact ⟨Or.inl ⟨taken_source_route_allowed taken,
    ⟨fun accepted => absurd accepted.left.right.right.left outside,
      fun ⟨⟨_, _, _, meaning, takes⟩, _⟩ => udp meaning takes.2.2.1⟩,
    fun accepted => absurd accepted.right.right.right.left outside, fun frag => absurd whole frag.2.2.2⟩, rfl⟩

/-- What the host takes in for a datagram rests on its clock only with a static route. -/
private theorem takenFor4_still {q q' : Whole.State} {host : StackHost im} (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (inv' : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host } q') {p : Slice U8} {header : fictionet_proto_ip.ipv4.Header}
    (info : TakenPost p header) (rest : host = { s.host with icmp := host.icmp, now := host.now })
    (still : r4 = [] ∨ host.now.val = s.host.now.val) :
    takenFor4 host (wire p.val) = takenFor4 s.host (wire p.val) := by
  have redirect : redirOf host = redirOf s.host ∧ host.redirect4_router = s.host.redirect4_router := by
    rw [rest]; exact ⟨rfl, rfl⟩
  rw [inv.takenFor4_eq info.source_eq info.destination_eq, inv'.takenFor4_eq info.source_eq info.destination_eq]
  rcases still with rfl | same
  · rfl
  · simp only [IpAdmissionView.arrivesFor4, IpAdmissionView.takenFrom4, IpAdmissionView.takes4, IpAdmissionView.holds4,
      IpAdmissionView.tried4, hostView, UScalar.eq_of_val_eq same, redirect.1, redirect.2]
    rfl

/-- A validated Echo Request to an address of the host, held or taken in. It waits behind an
owed control message; or its reply is queued, from the address asked, or its octets are refused; or the route that took
the address in has ended when the host would answer, and the host drops the request. -/
theorem routed_v4_echo_arrival (base : RoutedV4Base c₀ c e4 r4 r6 st)
    (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    (now : U64) (entered : r4 = [] ∨ (callNow now).val ≤ s.host.now.val)
    (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (header : fictionet_proto_ip.ipv4.Header) (taken : v4.taken_ingress p = ok (some header))
    (info : TakenPost p header)
    (addressed : Addressed4 (hostTaking4 c e4 e6 st.groups4 st.groups6 s.host (wire p.val)) (wire p.val) (castOf link))
    (own : (hostTaking4 c e4 e6 st.groups4 st.groups6 s.host (wire p.val)).local4 (destination4 (wire p.val)) = true)
    (unicast : link ≠ .Broadcast)
    (whole : Whole4 (wire p.val)) (icmp : v4Protocol (wire p.val) = 1)
    (valid : ChecksumVerifies (payload4 (wire p.val))) (length : 8 ≤ (payload4 (wire p.val)).length)
    (kind : byteAt (payload4 (wire p.val)) 0 = 8) :
    ∃ a s', v4.arrive (ipMem im) s (callNow now) link p = ok (a, s') ∧
      RoutedV4Arrival c₀ c e4 e6 r4 r6 st.groups4 st.groups6 s st (max (callTime now) s.host.now.val) now p link a s' := by
  have atCall : max (callNow now).val s.host.now.val = max (callTime now) s.host.now.val := by rw [callNow_val, callTime]
  obtain ⟨cast, classRun, _, accepted, ours, _⟩ := class4_hostTaking4 ready.inv info link
  obtain rfl : cast = .Ours := ours.mpr ⟨addressed, own, unicast⟩
  have protocol : header.protocol = 1#u8 := UScalar.eq_of_val_eq (info.protocol_eq.trans icmp)
  have goes {s' : StackDriven.IpState im} (delivered : v4.deliver (ipMem im) s.host (callNow now) header
      { cast := .Ours, link } p = ok (.Done, s'.host)) (rest : s' = { s with host := s'.host })
      (arrival : RoutedV4Arrival c₀ c e4 e6 r4 r6 st.groups4 st.groups6 s st (max (callTime now) s.host.now.val) now p link .Done s') :
      ∃ a s', v4.arrive (ipMem im) s (callNow now) link p = ok (a, s') ∧
        RoutedV4Arrival c₀ c e4 e6 r4 r6 st.groups4 st.groups6 s st (max (callTime now) s.host.now.val) now p link a s' :=
    ⟨.Done, s', by rw [rest]; exact routed_v4_whole_call taken info whole classRun (by simp) delivered, arrival⟩
  -- What a host with room for the reply does, once the messages that no longer fit are gone.
  have answers {host : StackHost im} {es : List IpNativeRoutedEv} {q : Whole.State}
      (suffix : RoutedV4Suffix c₀ st (hostIds s.host) (max (callTime now) s.host.now.val) es (hostIds host) q)
      (obs : RoutedV4Obs c₀ es [] [] []) (ready' : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 { s with host } q)
      {len : Usize} (octets : len.val = 20 + (payload4 (wire p.val)).length)
      (found : EchoTaken (ipMem im) s.host { s with host } q (callNow now) len) :
      ∃ host', v4.deliver (ipMem im) s.host (callNow now) header { cast := .Ours, link } p = ok (.Done, host') ∧
        RoutedV4Arrival c₀ c e4 e6 r4 r6 st.groups4 st.groups6 s st (max (callTime now) s.host.now.val) now p link .Done
          { s with host := host' } := by
    obtain ⟨host1, host', keep4, keep6, qa, delivered, atTime, sameIds, nowSame, redirect, ages, shape, inv1,
        answered⟩ :=
      native_v4_deliver_echo_routed (s := { s with host }) ready'.inv ready'.noStale ready.inv (callNow now) link p header
        taken protocol whole addressed own valid length kind octets found
    refine ⟨host', delivered, ?_⟩
    have time : max (callNow (callNow now)).val host.now.val = max (callTime now) s.host.now.val := by
      have at_ : host.now.val = s.host.now.val ∨ host.now.val = max (callTime now) s.host.now.val :=
        suffix.clock.imp And.left And.left
      rw [callNow_callNow, callNow_val, ← callTime]
      omega
    dsimp only at atTime ages shape answered
    rw [time] at atTime ages shape answered
    have routes : qa.paths.routes = q.paths.routes := by rw [shape]
    have aged := suffix.append (.at_clock (st := { st with q }) (i1 := hostIds host1)
      (base.normal ready'.inv.six ready'.inv.gateway4 ready'.inv.loopback ready'.inv.timeout4 (by simp [Whole.Ev.Reconfig])
        (ages _ _)) (.silent rfl (hostIds_idle sameIds ((suffix.after_le (Nat.le_max_right _ _)).trans_eq atTime.symm)))
      atTime nofun rfl)
    have obs := obs.quiet (.one (ev := .evolved (.normal (.age (max (callTime now) s.host.now.val) keep4 keep6))) rfl rfl rfl rfl)
    have fresh : r4 = [] ∨ NoStaleRoute4 (redirOf host') qa.paths := by
      unfold NoStaleRoute4
      rw [redirect, routes]
      exact ready'.noStale
    have clean6 := ready'.clean6.of_same_routes routes
    have v6 : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) qa.reasm := by rw [shape]; exact ready'.v6_entries
    have clock : qa.aged = host'.now.val := by rw [nowSame, atTime, shape]
    rcases answered with ⟨rfl, ended⟩ | ⟨action, owe, step, ids, inv, hops⟩
    · -- The address is no longer the host's: the request is dropped.
      have dest := hostTaking4_local ready.inv info.well_formed.1 own
      rw [show wireDestination4 (wire p.val) = header.destination from word4_of info.destination_eq] at dest
      have free : (hostOf c e4 e6 st.groups4 st.groups6).local4 (destination4 (wire p.val)) = false := by
        have octets : destination4 (wire p.val) = natBytes 4 header.destination.val :=
          slice4_word (by have : 20 ≤ (wire p.val).length := info.well_formed.1; omega) info.destination_eq
        refine Bool.eq_false_iff.mpr fun held => ?_
        rw [octets, local4_hostOf_iff] at held
        obtain ⟨e, inside, same_⟩ := held
        obtain ⟨_, _, addrs, _⟩ := inv1.reading
        have holds : (ipAdmissionView host').holds4 header.destination = true := by
          unfold IpAdmissionView.holds4
          rw [show (ipAdmissionView host').addresses4 = e4 from addrs, List.any_eq_true]
          exact ⟨e, inside, decide_eq_true (UScalar.eq_of_val_eq same_)⟩
        unfold IpAdmissionView.sends4 at ended
        rw [holds] at ended; cases ended
      exact .done (aged.append (.untimed (st := { st with q := qa }) (base.normal inv1.six inv1.gateway4 inv1.loopback
          inv1.timeout4 (by simp [Whole.Ev.Reconfig]) (receive_unanswered icmp taken info whole free ⟨dest.narrow, dest.low⟩))
          (.still rfl) rfl nofun rfl)) (obs.after (.one rfl rfl rfl rfl)) ⟨inv1, v6, fresh, clean6, clock⟩
    · let ev : Whole.Ev := .icmp4 (max (callTime now) s.host.now.val) (wire p.val) (castOf link) .none action owe
      have ordinary : ¬ ev.Reconfig := by simp [ev, Whole.Ev.Reconfig]
      have host_ := base.config (q := qa) inv1.six inv1.gateway4 inv1.loopback inv1.timeout4
      have anyIp : st.anyIp = c.any_ip := by rw [base.cfgBase]
      have timeOf : ipEvolvedTime c₀ (.normal ev) = some host1.now.val := by rw [atTime]; rfl
      have routed := arrivalEv4_step (t := host1.now) (address := takenFor4 host1 (wire p.val))
        (sg4 := selectRoute4 r4 header.source host1.now) host_ ordinary (.inr timeOf) takenFor4_named.2.1
        (takenFor4_taking (s := { s with host := host1 }) inv1 host_ anyIp base.addrs4Eq base.routes4Eq
          (arrivingDatagram ev) fun _ is => ⟨(Option.some.inj is).symm, info.well_formed.1⟩)
        (fun gw is => by
          have found := selectRoute4_longest r4 header.source host1.now
          rw [is] at found
          exact ⟨_, longest4_set (base.routes4Eq ▸ found)⟩) step
      have reads := arrivalEv4_reads (c₀ := c₀) ev host1.now (takenFor4 host1 (wire p.val))
        (selectRoute4 r4 header.source host1.now)
      exact .done (aged.append (.at_clock (st := { st with q := qa }) routed (arrivalEv4_ids _ _ _ (ids.of_key base.idKey))
          (clock.symm.trans (by rw [shape])) (arrivalEv4_preservesSix ordinary _ _ _) (reads.2.2.2.2.trans rfl)
          (answerRule4_answered trivial takenFor4_named.2.1 rfl (by rw [host_, base.routes4Eq, base.routes6Eq]; exact hops)
            (.icmp4 (by rw [kind]; decide)))))
        (obs.after (.one (reads.1.trans rfl) (reads.2.1.trans rfl) (reads.2.2.1.trans rfl) (reads.2.2.2.1.trans rfl)))
        ⟨inv, v6, fresh, clean6, clock⟩
  -- A host with a place for the reply asks for its octets.
  have asks {host : StackHost im} {es : List IpNativeRoutedEv} {q : Whole.State}
      (suffix : RoutedV4Suffix c₀ st (hostIds s.host) (max (callTime now) s.host.now.val) es (hostIds host) q)
      (obs : RoutedV4Obs c₀ es [] [] []) (ready' : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 { s with host } q)
      (rest : host = { s.host with icmp := host.icmp, now := host.now })
      (asked : EchoAsked4 (ipMem im) c e4 e6 r4 r6 st.groups4 st.groups6 s (callNow now) header link p host q) :
      ∃ host', v4.deliver (ipMem im) s.host (callNow now) header { cast := .Ours, link } p = ok (.Done, host') ∧
        RoutedV4Arrival c₀ c e4 e6 r4 r6 st.groups4 st.groups6 s st (max (callTime now) s.host.now.val) now p link .Done
          { s with host := host' } := by
    obtain @⟨_, ring, octets, found, inv⟩ | @⟨no, ring, run, asked, inv⟩ := asked
    · exact answers (host := { host with icmp := ring }) suffix obs
        ⟨.of_routed inv ready'.inv.six.held_assigned, ready'.v6_entries, ready'.noStale, ready'.clean6, ready'.aged⟩ octets found
    let ev : Whole.Ev := .refused (.answer (.input (.ipv4 (wire p.val) (castOf link)))) no
    have reads := arrivalEv4_reads (c₀ := c₀) ev host.now (takenFor4 host (wire p.val)) none
    refine ⟨_, run, .done (suffix.append (.untimed (st := { st with q })
      (base.arrival ready' (ev := ev) id info.well_formed.1 nofun ⟨⟨whole, icmp, length, valid, kind, ?_⟩, asked.1, asked.2, rfl⟩)
      (arrivalEv4_ids _ _ _ (.silent rfl (.refl _))) rfl (arrivalEv4_preservesSix id _ _ _) (reads.2.2.2.2.trans rfl)))
      (obs.after (.one (reads.1.trans rfl) (reads.2.1.trans rfl) (reads.2.2.1.trans rfl) (reads.2.2.2.1.trans rfl)))
      ⟨.of_routed inv ready'.inv.six.held_assigned, ready'.v6_entries,
        ready'.noStale, ready'.clean6, ready'.aged⟩⟩
    unfold hostTaking4 at own ⊢
    rwa [takenFor4_still ready.inv ready'.inv info rest (entered.imp_right fun late => by
      rcases suffix.clock with ⟨same, -⟩ | ⟨same, -⟩
      · exact same
      · exact same.trans (by rw [← atCall]; exact Nat.max_eq_right late))]
  obtain asked | ⟨-, host, drops, left, settled, stage⟩ :=
    ready.inv.routed.asks_echo4 (callNow now) taken protocol valid length kind link
  · obtain ⟨host', answer, arrival⟩ := asks .nil .nil ready rfl asked
    exact goes (s' := { s with host := host' }) answer rfl arrival
  obtain ⟨_, _, suffix, obs, ready', dated⟩ := settle_suffix base ready (t := max (callTime now) s.host.now.val)
    (by rw [callNow_callNow, atCall]) settled
  obtain ⟨still, run⟩ | asked := stage
  · have clock (late : (callNow now).val ≤ s.host.now.val) : host.now = s.host.now :=
      settled.clock.elim (congrArg (·.now) ·.2) fun moved => UScalar.eq_of_val_eq
          (by rw [moved.2, callNow_callNow, Nat.max_eq_right late])
    refine goes (s' := { s with host }) run rfl (.waiting (fun T is => ?_)
      (settled.owes.mp ((settled.inv.ringFrozen ▸ settled.inv.ringPos).trans_le still)) still suffix
      (entered.imp_right fun late =>
        have here := (congrArg UScalar.val (clock late)).trans ((Nat.max_eq_right late).symm.trans atCall)
        ⟨here, dated here⟩) obs ready')
    have host_ := base.config (q := st.q) ready.inv.six ready.inv.gateway4 ready.inv.loopback ready.inv.timeout4
    have taking := takenFor4_taking (c₀ := c₀) ready.inv host_ (by rw [base.cfgBase]) base.addrs4Eq base.routes4Eq
      (p := wire p.val) none (fun _ no => by cases no)
    refine ⟨(takenFor4 s.host (wire p.val)).v4, none, fun d named => ?_,
        (fun _ no => by cases no), whole, icmp, length, valid,
      kind, ?_⟩
    · have takes := (taking.v4 d named).1
      refine ⟨s.host.now, ?_, takes⟩
      have empty : r4 = [] ∨ T = s.host.now.val := is.elim .inl fun is =>
        entered.imp_right fun late => is.trans (congrArg UScalar.val (clock late))
      rcases empty with none_ | is
      · unfold IpEvolvedState.takes4 at takes
        rw [show ({ st with q := st.q } : IpEvolvedState).tried4 = [] from base.routes4Eq.trans none_] at takes
        simp [selectRoute4] at takes
      · exact is.symm
    · rw [host_]
      exact own
  · obtain ⟨host', answer, arrival⟩ := asks suffix obs ready' settled.rest (asked _ ready'.inv.routed)
    exact goes (s' := { s with host := host' }) answer rfl arrival

/-- A whole Redirect to an address held, joined or taken in is answered on the live routes, whatever
the host owes. -/
theorem routed_v4_redirect_arrival (base : RoutedV4Base c₀ c e4 r4 r6 st)
    (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    (now : U64) (entered : r4 = [] ∨ (callNow now).val ≤ s.host.now.val)
    (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (header : fictionet_proto_ip.ipv4.Header) (taken : v4.taken_ingress p = ok (some header))
    (info : TakenPost p header)
    (addressed : Addressed4 (hostTaking4 c e4 e6 st.groups4 st.groups6 s.host (wire p.val)) (wire p.val) (castOf link))
    (whole : Whole4 (wire p.val)) (icmp : v4Protocol (wire p.val) = 1)
    (valid : ChecksumVerifies (payload4 (wire p.val))) (length : 8 ≤ (payload4 (wire p.val)).length)
    (kind : byteAt (payload4 (wire p.val)) 0 = 5) :
    ∃ a s', v4.arrive (ipMem im) s (callNow now) link p = ok (a, s') ∧
      RoutedV4Arrival c₀ c e4 e6 r4 r6 st.groups4 st.groups6 s st (max (callTime now) s.host.now.val) now p link a s' := by
  have atCall : max (callNow now).val s.host.now.val = max (callTime now) s.host.now.val := by rw [callNow_val, callTime]
  obtain ⟨cast, classRun, _, accepted, _⟩ := class4_hostTaking4 ready.inv info link
  obtain ⟨host', sg, action, paths, owed, taking, delivered, _, _, clock, same, inv, noStale, step⟩ :=
    native_v4_deliver_redirect_taking (c₀ := c₀) (base.config (q := st.q) ready.inv.six ready.inv.gateway4 ready.inv.loopback ready.inv.timeout4) (by rw [base.cfgBase])
      base.addrs4Eq base.routes4Eq
      ready.inv ready.noStale (callNow now) entered (callNow_callNow now) ready.aged link p header taken
      info.well_formed whole info.clean addressed info.header_len_eq info.total_len_eq
      info.source_eq info.protocol_eq (UScalar.eq_of_val_eq (info.protocol_eq.trans icmp))
      info.meaning length valid kind cast
  refine ⟨.Done, _, routed_v4_whole_call taken info whole classRun (accepted.mpr addressed) delivered, ?_⟩
  rw [atCall] at clock step
  have empty : r6 = [] ↔ st.routes6 = [] := base.routes6Eq ▸ triedOrder_eq_nil
  have clean6 : IpNativeStaticRoutes6Clean r6 paths := fun some_ => routedRedirect4_routes6Clean step
    (fun some_ => ready.clean6 (mt empty.mp some_)) (mt empty.mpr some_)
  obtain ⟨tail, q', closed, quiet, done, -, -⟩ := RoutedV4Suffix.close (s' := { s with host := host' }) base
    (.at_clock (st := st) step (hostIds_idle same ((Nat.le_max_right _ _).trans_eq clock.symm)) clock trivial rfl
      (answerRule4_redirect (isRedirect4_of_payload icmp kind)))
    inv ready.v6_entries noStale clean6 (Or.inr clock)
  exact .done closed (RoutedV4Obs.quiet (.one rfl rfl rfl rfl) quiet) done

/-- Every other whole ICMP message, to an address held, joined or taken in, is observed and
discarded, or hands its quoted error up. -/
theorem routed_v4_icmp_arrival (base : RoutedV4Base c₀ c e4 r4 r6 st)
    (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (header : fictionet_proto_ip.ipv4.Header) (taken : v4.taken_ingress p = ok (some header))
    (info : TakenPost p header)
    (addressed : Addressed4 (hostTaking4 c e4 e6 st.groups4 st.groups6 s.host (wire p.val)) (wire p.val) (castOf link))
    (whole : Whole4 (wire p.val)) (icmp : v4Protocol (wire p.val) = 1)
    (other : ChecksumVerifies (payload4 (wire p.val)) → 8 ≤ (payload4 (wire p.val)).length →
      byteAt (payload4 (wire p.val)) 0 ≠ 5 ∧
      ¬ (byteAt (payload4 (wire p.val)) 0 = 8 ∧
        (hostTaking4 c e4 e6 st.groups4 st.groups6 s.host (wire p.val)).local4 (destination4 (wire p.val)) = true ∧
        link ≠ .Broadcast)) :
    ∃ a s', v4.arrive (ipMem im) s (callNow now) link p = ok (a, s') ∧
      RoutedV4Arrival c₀ c e4 e6 r4 r6 st.groups4 st.groups6 s st (max (callTime now) s.host.now.val) now p link a s' := by
  have time : (callNow (callNow now)).val = callTime now := by rw [callNow_callNow, callNow_val]; rfl
  have protocol : header.protocol = 1#u8 := UScalar.eq_of_val_eq (info.protocol_eq.trans icmp)
  have octets : destination4 (wire p.val) = natBytes 4 header.destination.val :=
    slice4_word (by have : 20 ≤ (wire p.val).length := info.well_formed.1; omega) info.destination_eq
  -- One receipt of the host that takes in `address`, and the native call.
  obtain ⟨cast, address, a, host', out, action, classRun, acceptedCast, delivered, empty, taking, step, clock, same, inv,
      outcome⟩ : ∃ (cast : v4.Cast4) (address : TakenAddress) (a : _) (host' : StackHost im)
        (out : FictionetSpec.Ip.Host.Upward) (action : Icmp4Action),
      v4.Host.addressed4 (ipMem im) s.host header.source header.destination link = ok cast ∧ cast ≠ .Not ∧
      v4.deliver (ipMem im) s.host (callNow now) header { cast := cast, link := link } p = ok (a, host') ∧
      (address.v4 = none → address = {}) ∧
      ({ st with q := st.q } : IpEvolvedState).Taking c₀ s.host.now address (some (wire p.val)) ∧
      Whole.Step (hostConfigTaking (hostOf c e4 e6 st.groups4 st.groups6) address) ipChoices st.q
        (.icmp4 (max (callTime now) s.host.now.val) (wire p.val) (castOf link) out action []) st.q ∧
      host'.now.val = max (callTime now) s.host.now.val ∧ host'.ident4 = s.host.ident4 ∧
      IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 { s with host := host' } st.q ∧
      ((a = .Done ∧ out = .none) ∨ ∃ u, a = .Up u ∧ ReadUp4 u (.upward out) ∧ ∃ pr err, u = .Upward (.Error pr err)) := by
    have host_ := base.config (q := st.q) ready.inv.six ready.inv.gateway4 ready.inv.loopback ready.inv.timeout4
    have taking := takenFor4_taking (p := wire p.val) ready.inv host_ (by rw [base.cfgBase]) base.addrs4Eq base.routes4Eq
      (some (wire p.val)) fun _ is => ⟨(Option.some.inj is).symm, info.well_formed.1⟩
    cases named : (takenFor4 s.host (wire p.val)).v4 with
    | none =>
      have plain := takenFor4_named.2.1 named
      have atHost := addressed
      unfold hostTaking4 at atHost
      rw [plain, hostConfigTaking_none] at atHost
      obtain ⟨cast, classRun, nonAcquiring, accepted, ours, broadcast, multicast⟩ := routed_v4_class ready.inv info plain link
      obtain ⟨a, host', out, action, delivered, step, clock, same, limits, inv, outcome⟩ :=
        ready.inv.routed.deliver_quiet4 (callNow now) taken protocol whole (accepted.mpr atHost) nonAcquiring atHost ours
          broadcast multicast (fun checksum length => ⟨(other checksum length).1, fun ⟨echo, localCast⟩ =>
            (other checksum length).2 ⟨echo, by
              unfold hostTaking4
              rw [plain, hostConfigTaking_none, octets, local4_hostOf_iff]; exact (ours.mp localCast).2.1,
              (ours.mp localCast).2.2⟩⟩)
      exact ⟨cast, {}, a, host', out, action, classRun, accepted.mpr atHost, delivered, fun _ => rfl,
        ⟨fun _ no => (by cases no), fun _ no => (by cases no), fun no => (by cases no)⟩,
        by rw [hostConfigTaking_none, ← time]; exact step, clock.trans (by rw [time]), same,
        .of_routed inv (by rw [limits]; exact ready.inv.six.held_assigned), outcome⟩
    | some d =>
      obtain ⟨classRun, unicast⟩ := class4_taken ready.inv info named addressed
      have to_ : header.destination = d := by
        rw [(takenFor4_named.2.2 d named).1]; exact (word4_of info.destination_eq).symm
      have own : (hostTaking4 c e4 e6 st.groups4 st.groups6 s.host (wire p.val)).local4 (destination4 (wire p.val)) =
          true := by
        show ((hostOf c e4 e6 st.groups4 st.groups6).local4 _ || (takenFor4 s.host (wire p.val)).names4 _) = true
        rw [octets, TakenAddress.names4, named, to_]; simp
      obtain ⟨_, single, narrow⟩ := takenFor4_unicast named
      have free := takenFor4_free ready.inv named
      rw [ready.inv.reading.2.2.1] at narrow
      -- Whether the address is on the source's network does not matter to whom the datagram is for.
      have atTaken : Addressed4 (hostConfigTaking (hostOf c e4 e6 st.groups4 st.groups6) { v4 := some d }) (wire p.val)
          (castOf link) := by
        have no6 := (takenFor4_named (host := s.host) (p := wire p.val)).1
        unfold hostTaking4 at addressed
        cases all : takenFor4 s.host (wire p.val) with
        | mk v4 connected v6 =>
          rw [all] at named no6 addressed
          subst named no6
          exact addressed
      subst to_
      obtain ⟨a, host', out, action, delivered, step, clock, same, limits, inv, outcome⟩ :=
        ready.inv.routed.deliver_quiet_taken4 (callNow now) taken protocol whole single narrow free unicast
          atTaken
          (fun checksum length => ⟨(other checksum length).1, fun echo =>
            (other checksum length).2 ⟨echo, own, unicast⟩⟩)
      exact ⟨.Ours, { v4 := some header.destination }, a, host', out, action, classRun, by nofun, delivered, fun no => (by cases no),
        ⟨fun a is => taking.v4 a (named.trans is), fun _ no => (by cases no),
          fun _ => taking.source (by rw [named]; rfl)⟩, by rw [← time]; exact step, clock.trans (by rw [time]), same,
        .of_routed inv (by rw [limits]; exact ready.inv.six.held_assigned), outcome⟩
  refine ⟨a, _, routed_v4_whole_call taken info whole classRun acceptedCast delivered, ?_⟩
  let ev : Whole.Ev := .icmp4 (max (callTime now) s.host.now.val) (wire p.val) (castOf link) out action []
  have ordinary : ¬ ev.Reconfig := by simp [ev, Whole.Ev.Reconfig]
  have redirect : redirOf host' = redirOf s.host :=
    (deliver_redirect4 delivered).resolve_right fun learned =>
      (other learned.2.checksum learned.2.long).1 learned.2.type
  have routed : IpNativeRoutedStep c₀ st (arrivalEv4 ev s.host.now address none) { st with q := st.q } :=
    arrivalEv4_step (st := st) (q := st.q) (base.config (q := st.q) ready.inv.six ready.inv.gateway4 ready.inv.loopback ready.inv.timeout4) ordinary (.inl ready.aged.symm) empty
      taking (fun _ no => by cases no) step
  have reads := arrivalEv4_reads (c₀ := c₀) ev s.host.now address none
  obtain ⟨tail, q', closed, quiet, done, -, -⟩ := RoutedV4Suffix.close (s' := { s with host := host' }) (q := st.q) base
    (.at_clock routed (arrivalEv4_ids _ _ _ (.silent rfl (hostIds_idle same ((Nat.le_max_right _ _).trans_eq clock.symm))))
      clock (arrivalEv4_preservesSix ordinary _ _ _) (reads.2.2.2.2.trans rfl))
    inv ready.v6_entries (by rw [redirect]; exact ready.noStale) ready.clean6 (Or.inr clock)
  have seen : RoutedV4Obs c₀ [arrivalEv4 ev s.host.now address none] [.input (.ipv4 (wire p.val) (castOf link))] []
      (ipNativeRoutedUp c₀ (.evolved (.normal ev))) :=
    .one (reads.1.trans rfl) (reads.2.1.trans rfl) reads.2.2.1 (reads.2.2.2.1.trans rfl)
  rcases outcome with ⟨rfl, rfl⟩ | ⟨u, rfl, readUp, error⟩
  · exact .done closed (RoutedV4Obs.quiet seen quiet) done
  · cases out with
    | none => obtain ⟨_, _, rfl⟩ := error; exact False.elim readUp
    | transport => obtain ⟨_, _, rfl⟩ := error; exact False.elim readUp
    | error =>
      exact .up closed (RoutedV4Obs.quiet seen quiet) done readUp (.inl error)
          (by obtain ⟨_, _, rfl⟩ := error; exact ⟨trivial, nofun⟩)

#print axioms routed_v4_echo_arrival
#print axioms routed_v4_redirect_arrival
#print axioms routed_v4_icmp_arrival

end StackGlue.Poll
