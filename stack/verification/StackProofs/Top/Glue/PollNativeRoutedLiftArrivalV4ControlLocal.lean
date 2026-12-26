import IpLayer.Top.Arrive.Redirect4
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4WholeLocal
import IpLayer.Top.Routed.Icmp4
import StackProofs.Top.Glue.PollAnyIpV4Held
import StackProofs.Top.Glue.PollEntryIpNativeRouted
import StackProofs.Top.Glue.PollAnyIpRedirect4Deliver

/-! Native arrival of whole IPv4 ICMP packets at a local routed state: the
Echo Reply, the Redirect, and every message that takes neither handler. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
  {s : StackDriven.IpState R MB} {st : IpEvolvedState}

/-- Events that set neither the loopback setting nor the reassembly timeout keep both. -/
private theorem runs_keep_host {cfg : HostConfig} {q0 q' : Whole.State} {es : List Whole.Ev}
    (runs : Machines.Rfc.Runs (· = q0) (Whole.Step cfg ipChoices) es q')
    (quiet : ∀ e ∈ es, ¬ e.SetsHost) :
    q'.loopback = q0.loopback ∧ q'.timeout4 = q0.timeout4 ∧ q'.gateway4 = q0.gateway4 := by
  induction runs with
  | nil same => subst same; exact ⟨rfl, rfl, rfl⟩
  | @snoc pre qa qb e _ step ih =>
    obtain ⟨lb, tm, gw⟩ := ih fun x member => quiet x (List.mem_append_left _ member)
    have sets := quiet e (List.mem_append_right _ List.mem_cons_self)
    have keeps : e.loopbackAfter qa.loopback = qa.loopback ∧ e.timeout4After qa.timeout4 = qa.timeout4 := by
      cases e <;> first | exact ⟨rfl, rfl⟩ | exact absurd trivial sets
    exact ⟨(Whole.step_loopback step).trans (keeps.1.trans lb), (Whole.step_timeout4 step).trans (keeps.2.trans tm),
      (Whole.step_gateway4 step).trans gw⟩

/-- Silent timed specification events as one routed suffix. -/
private theorem silent_suffix (base : RoutedV4Base c₀ c e4 r4 r6 st)
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s st.q) {n0 t : Nat} {q' : Whole.State} :
    ∀ {es : List Whole.Ev}, Machines.Rfc.Runs (· = st.q) (Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices) es q' →
    (∀ e ∈ es, ¬ e.Reconfig ∧ ipNativeRoutedBelow c₀ (.evolved (.normal e)) = [] ∧
      ipNativeRoutedAbove c₀ (.evolved (.normal e)) = [] ∧ ipNativeRoutedUp c₀ (.evolved (.normal e)) = [] ∧
      ipNativeRoutedDown c₀ (.evolved (.normal e)) = [] ∧ ipNativeRoutedTime c₀ (.evolved (.normal e)) = some t) →
    (∀ e ∈ es, endsReasm4 e = false ∧ e.AtArrival4 ∧ answer4 e = [] ∧ ¬ Asks4 e) →
    q'.six = st.q.six ∧
    RoutedV4Suffix c₀ st n0 t (es.map fun e => .evolved (.normal e)) (if es = [] then n0 else t) q' ∧
      RoutedV4Obs c₀ (es.map fun e => IpNativeRoutedEv.evolved (.normal e)) [] [] [] := by
  intro es runs
  induction runs with
  | nil same => subst same; exact fun _ _ => ⟨rfl, .nil, .nil⟩
  | @snoc pre q0 q1 e before step ih =>
    intro all other
    obtain ⟨six, suffix, obs⟩ := ih (fun x member => all x (List.mem_append_left _ member))
      fun x member => other x (List.mem_append_left _ member)
    have keep := runs_keep_host before fun x member =>
      Whole.not_setsHost_of_above_nil (H := .fixed (hostOf c e4 e6 st.groups4 st.groups6)) (ch := ipChoices)
        (all x (List.mem_append_left _ member)).2.2.1
    obtain ⟨ordinary, below, above, up, down, time⟩ := all e (List.mem_append_right _ List.mem_cons_self)
    have nonempty : pre ++ [e] ≠ [] := by simp
    rw [List.map_append, List.map_singleton, ite_eq_right nonempty]
    refine ⟨(Whole.step_six step).trans six, suffix.append (.at_clock (st := { st with q := q0 })
      (base.normal (by rw [six]; exact inv.six) (by rw [keep.2.2]; exact inv.gateway4) (by rw [keep.1]; exact inv.loopback)
        (by rw [keep.2.1]; exact inv.timeout4)
        ordinary step (other e (List.mem_append_right _ List.mem_cons_self)).1
        (Whole.not_setsHost_of_above_nil (H := .fixed (hostOf c e4 e6 st.groups4 st.groups6)) (ch := ipChoices) above)
        (Whole.readsIds4_of_silent (H := .fixed (hostOf c e4 e6 st.groups4 st.groups6)) (H' := .fixed (hostOf c e4 e6 st.groups4 st.groups6))
          (ch := ipChoices) (ch' := ipChoices) above down)) ordinary time
      (by
        obtain ⟨-, kind, silent, asks⟩ := other e (List.mem_append_right _ List.mem_cons_self)
        exact answerRule4_normal kind silent fun yes => (asks yes).elim)), obs.after (.one below above up down)⟩

/-- The native settlement of owed control messages before an ICMP delivery. -/
private theorem settle_suffix (base : RoutedV4Base c₀ c e4 r4 r6 st) (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    {now : U64} {host : StackHost R MB} {state : Whole.State} {pre : List Whole.Ev} {t : Nat}
    (atCall : max now.val s.host.now.val = t)
    (settled : RoutedArrivalSettlePost c e4 e6 r4 r6 st.groups4 st.groups6 s st.q now host state pre) :
    ∃ es, RoutedV4Suffix c₀ st s.host.now.val t es host.now.val state ∧ RoutedV4Obs c₀ es [] [] [] ∧
      RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 { s with host := host } state := by
  subst atCall
  have silent : ∀ e ∈ pre, ¬ e.Reconfig ∧ ipNativeRoutedBelow c₀ (.evolved (.normal e)) = [] ∧
      ipNativeRoutedAbove c₀ (.evolved (.normal e)) = [] ∧ ipNativeRoutedUp c₀ (.evolved (.normal e)) = [] ∧
      ipNativeRoutedDown c₀ (.evolved (.normal e)) = [] ∧
      ipNativeRoutedTime c₀ (.evolved (.normal e)) = some (max now.val s.host.now.val) ∧
      ∀ {q0 q1 : Whole.State}, Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q0 e q1 → q1.reasm = q0.reasm := by
    intro e member
    rcases settled.eventsShape with none | ⟨_, _, drops, _, shape⟩
    · rw [none] at member; cases member
    · rw [shape] at member
      rcases List.mem_cons.mp member with rfl | drop
      · exact ⟨by simp [Whole.Ev.Reconfig], rfl, rfl, rfl, rfl, rfl, fun step => by rw [step.2.2]⟩
      · obtain ⟨frame, _, rfl⟩ := List.mem_map.mp drop
        exact ⟨by simp [Whole.Ev.Reconfig], rfl, rfl, rfl, rfl, rfl, fun step => by
          obtain ⟨rest, _, _, _, eq⟩ := step; rw [eq]⟩
  have other : ∀ e ∈ pre, endsReasm4 e = false ∧ e.AtArrival4 ∧ answer4 e = [] ∧ ¬ Asks4 e := by
    intro e member
    rcases settled.eventsShape with none | ⟨_, _, drops, _, shape⟩
    · rw [none] at member; cases member
    · rw [shape] at member
      rcases List.mem_cons.mp member with rfl | drop
      · exact ⟨rfl, trivial, rfl, id⟩
      · obtain ⟨frame, _, rfl⟩ := List.mem_map.mp drop; exact ⟨rfl, trivial, rfl, id⟩
  have reasm : state.reasm = st.q.reasm := by
    have all : ∀ {es q'}, Machines.Rfc.Runs (· = st.q) (Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices) es q' →
        (∀ e ∈ es, e ∈ pre) → q'.reasm = st.q.reasm := by
      intro es q' runs
      induction runs with
      | nil same => intro _; rw [same]
      | snoc _ step ih =>
        intro inside
        exact ((silent _ (inside _ (List.mem_append_right _ List.mem_cons_self))).2.2.2.2.2.2 step).trans
          (ih fun e member => inside e (List.mem_append_left _ member))
    exact all settled.runs fun _ member => member
  obtain ⟨_, suffix, obs⟩ := silent_suffix (n0 := s.host.now.val) base ready.inv settled.runs (fun e member =>
    ⟨(silent e member).1, (silent e member).2.1, (silent e member).2.2.1, (silent e member).2.2.2.1,
      (silent e member).2.2.2.2.1, (silent e member).2.2.2.2.2.1⟩) other
  have clock : host.now.val = if pre = [] then s.host.now.val else max now.val s.host.now.val := by
    by_cases empty : pre = []
    · rw [ite_eq_left empty, (settled.unchanged empty).1]
    · rw [ite_eq_right empty, settled.advanced empty]
  rw [← clock] at suffix
  exact ⟨_, suffix, obs, settled.inv, by rw [reasm]; exact ready.v6_entries, by
    unfold NoStaleRoute4 at *
    rw [settled.keepsRedirect, settled.keepsRoutes]
    exact ready.noStale, ready.clean6.of_same_routes settled.keepsRoutes, settled.aged⟩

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

/-- The settlement before an Echo Request: the native one when the reply ring is full, none
when it has room. -/
private theorem settle_suffix_echo (base : RoutedV4Base c₀ c e4 r4 r6 st)
    (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    {now : U64} {host : StackHost R MB} {state : Whole.State} {pre : List Whole.Ev} {t : Nat}
    (atCall : max now.val s.host.now.val = t)
    (settled : (s.host.icmp.count.val ≤ s.host.icmp.len.val ∧
        RoutedArrivalSettlePost c e4 e6 r4 r6 st.groups4 st.groups6 s st.q now host state pre) ∨
      (s.host.icmp.len.val < s.host.icmp.count.val ∧ host = s.host ∧ state = st.q ∧ pre = [])) :
    ∃ es, RoutedV4Suffix c₀ st s.host.now.val t es host.now.val state ∧ RoutedV4Obs c₀ es [] [] [] ∧
      RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 { s with host := host } state := by
  rcases settled with ⟨_, settled⟩ | ⟨_, rfl, rfl, rfl⟩
  · exact settle_suffix base ready atCall settled
  · exact ⟨[], .nil, .nil, ready⟩

/-- A validated Echo Request to an address of the host, held or taken in. It waits behind an
owed control message; or its reply is queued, from the address asked; or the route that took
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
    ∃ a s', v4.arrive (ipMem R MB) s (callNow now) link p = ok (a, s') ∧
      RoutedV4Arrival c₀ c e4 e6 r4 r6 st.groups4 st.groups6 s st (max (callTime now) s.host.now.val) now p link a s' := by
  have atCall : max (callNow now).val s.host.now.val = max (callTime now) s.host.now.val := by rw [callNow_val, callTime]
  obtain ⟨cast, classRun, _, accepted, ours, _⟩ := class4_hostTaking4 ready.inv info link
  obtain rfl : cast = .Ours := ours.mpr ⟨addressed, own, unicast⟩
  obtain ⟨host, state, pre, host', settled, delivered, result⟩ :=
    native_v4_deliver_echo_routed ready.inv ready.noStale (callNow now) (callNow_callNow now) ready.aged link p header taken
      info.well_formed whole info.clean addressed own info.header_len_eq info.total_len_eq info.source_eq
      info.destination_eq info.protocol_eq (UScalar.eq_of_val_eq (info.protocol_eq.trans icmp)) info.meaning
      length valid kind
  refine ⟨.Done, _, routed_v4_whole_call taken info whole classRun (by simp) delivered, ?_⟩
  obtain ⟨es, suffix, obs, settledReady⟩ := settle_suffix_echo (c₀ := c₀) base ready atCall settled
  rcases result with ⟨rfl, full, left⟩ | ⟨host1, atTime, nowSame, redirect, inv1, answered⟩
  · refine .waiting ?_ left full suffix obs settledReady
    have host_ := base.config (q := st.q) ready.inv.six ready.inv.gateway4 ready.inv.loopback ready.inv.timeout4
    have taking := takenFor4_taking (c₀ := c₀) ready.inv host_ (by rw [base.cfgBase]) base.addrs4Eq base.routes4Eq
      (p := wire p.val) none (fun _ no => by cases no)
    refine ⟨(takenFor4 s.host (wire p.val)).v4, none, fun d named => ?_, (fun _ no => by cases no), whole, icmp, length, valid,
      kind, ?_⟩
    · have takes := (taking.v4 d named).1
      refine ⟨s.host.now, ?_, takes⟩
      rcases entered with none_ | le
      · unfold IpEvolvedState.takes4 at takes
        rw [show ({ st with q := st.q } : IpEvolvedState).routes4 = [] from base.routes4Eq.trans none_] at takes
        simp [selectRoute4] at takes
      · rcases settled with ⟨_, settled⟩ | ⟨_, rfl, _⟩
        · by_cases none_ : pre = []
          · rw [(settled.unchanged none_).1]
          · rw [settled.advanced none_, Nat.max_eq_right le]
        · rfl
    · rw [host_]
      exact own
  rw [atCall] at atTime
  have fresh : r4 = [] ∨ NoStaleRoute4 (redirOf host') state.paths := by rw [redirect]; exact settledReady.noStale
  rcases answered with ⟨rfl, ended⟩ | ⟨action, owe, step, inv, hops⟩
  · -- The address is no longer the host's: the request is dropped, and the clock has moved.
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
    have dropped : RoutedV4Suffix c₀ { st with q := state } host.now.val (max (callTime now) s.host.now.val)
        [.evolved (.normal (.recv4 (wire p.val) (castOf link) .none))] host.now.val state :=
      .untimed (base.normal (q := state) settledReady.inv.six settledReady.inv.gateway4 settledReady.inv.loopback settledReady.inv.timeout4 (by simp [Whole.Ev.Reconfig])
        (receive_unanswered icmp taken info whole free ⟨dest.1, dest.2.1⟩)) nofun rfl
    obtain ⟨k4, k6, qa, age, agedInv, shape⟩ := inv1.age_step host'.now.val inv1.agedLe (le_refl _)
    have routes : qa.paths.routes = state.paths.routes := by rw [shape]
    have ageStep : IpNativeRoutedStep c₀ { st with q := state }
        (.evolved (.normal (.age host'.now.val k4 k6))) { st with q := qa } :=
      base.normal settledReady.inv.six settledReady.inv.gateway4 settledReady.inv.loopback settledReady.inv.timeout4 (by simp [Whole.Ev.Reconfig]) age
    have aged := RoutedV4Suffix.at_clock (st := { st with q := state }) (n0 := host.now.val)
      (t := max (callTime now) s.host.now.val) ageStep nofun (by rw [← atTime]; rfl)
    have all := (suffix.append dropped).append aged
    rw [← atTime] at all ⊢
    refine .done all (((obs.after (.one rfl rfl rfl rfl))).quiet (.one rfl rfl rfl rfl))
      ⟨agedInv, by rw [shape]; exact settledReady.v6_entries, fresh.imp id fun none_ => ?_,
        settledReady.clean6.of_same_routes routes, by rw [shape]⟩
    unfold NoStaleRoute4 at *
    rw [routes]; exact none_
  · have clock : host'.now.val = max (callTime now) s.host.now.val := by rw [nowSame]; exact atTime
    let ev : Whole.Ev := .icmp4 (max (callNow now).val s.host.now.val) (wire p.val) (castOf link) .none action owe
    have ordinary : ¬ ev.Reconfig := by simp [ev, Whole.Ev.Reconfig]
    have host_ := base.config (q := state) settledReady.inv.six settledReady.inv.gateway4 settledReady.inv.loopback settledReady.inv.timeout4
    have anyIp : st.anyIp = c.any_ip := by rw [base.cfgBase]
    have timeOf : ipEvolvedTime c₀ (.normal ev) = some host1.now.val := by rw [atTime, ← atCall]; rfl
    have routed := arrivalEv4_step (t := host1.now) (address := takenFor4 host1 (wire p.val))
      (sg4 := selectRoute4 r4 header.source host1.now) host_ ordinary (.inr timeOf) takenFor4_named.2.1
      (takenFor4_taking (s := { s with host := host1 }) inv1 host_ anyIp base.addrs4Eq base.routes4Eq
        (arrivingDatagram ev) fun _ is => ⟨(Option.some.inj is).symm, info.well_formed.1⟩)
      (fun gw is => by
        have found := selectRoute4_longest (host1.routes4.to_slice.val.take host1.routes4_len.val) header.source host1.now
        have table : host1.routes4.to_slice.val.take host1.routes4_len.val = r4 := by
          rw [Array.val_to_slice]; exact inv1.routes4Take
        rw [table, is] at found
        rw [base.routes4Eq]
        exact ⟨_, found⟩) step
    have reads := arrivalEv4_reads (c₀ := c₀) ev host1.now (takenFor4 host1 (wire p.val))
      (selectRoute4 r4 header.source host1.now)
    have after := suffix.append (.at_clock (st := { st with q := state }) (n0 := host.now.val)
      (t := max (callTime now) s.host.now.val) routed (arrivalEv4_preservesSix ordinary _ _ _)
      (reads.2.2.2.2.trans (by rw [← atCall]; rfl))
      (answerRule4_answered trivial takenFor4_named.2.1 rfl (by rw [host_, base.routes4Eq, base.routes6Eq]; exact hops)
        (.icmp4 (by rw [kind]; decide))))
    obtain ⟨tail, q', closed, quiet, done, -⟩ := RoutedV4Suffix.close (s' := { s with host := host' }) base
      (by rw [clock]; exact after) inv settledReady.v6_entries fresh settledReady.clean6 (Or.inr clock)
    exact .done closed ((obs.after (.one (reads.1.trans rfl) (reads.2.1.trans rfl) (reads.2.2.1.trans rfl)
      (reads.2.2.2.1.trans rfl))).quiet quiet) done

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
    ∃ a s', v4.arrive (ipMem R MB) s (callNow now) link p = ok (a, s') ∧
      RoutedV4Arrival c₀ c e4 e6 r4 r6 st.groups4 st.groups6 s st (max (callTime now) s.host.now.val) now p link a s' := by
  have atCall : max (callNow now).val s.host.now.val = max (callTime now) s.host.now.val := by rw [callNow_val, callTime]
  obtain ⟨cast, classRun, _, accepted, _⟩ := class4_hostTaking4 ready.inv info link
  obtain ⟨host', sg, action, paths, owed, taking, delivered, _, _, clock, inv, noStale, _, step⟩ :=
    native_v4_deliver_redirect_taking (c₀ := c₀) (base.config (q := st.q) ready.inv.six ready.inv.gateway4 ready.inv.loopback ready.inv.timeout4) (by rw [base.cfgBase])
      base.addrs4Eq base.routes4Eq
      ready.inv ready.noStale (callNow now) entered (callNow_callNow now) ready.aged link p header taken
      info.well_formed whole info.clean addressed info.header_len_eq info.total_len_eq
      info.source_eq info.protocol_eq (UScalar.eq_of_val_eq (info.protocol_eq.trans icmp))
      info.meaning length valid kind cast
  refine ⟨.Done, _, routed_v4_whole_call taken info whole classRun (accepted.mpr addressed) delivered, ?_⟩
  rw [atCall] at clock step
  have clean6 : IpNativeStaticRoutes6Clean r6 paths := by
    have before : IpNativeStaticRoutes6Clean ({ st with q := st.q } : IpEvolvedState).routes6 st.q.paths := by
      simpa only [base.routes6Eq] using ready.clean6
    have after := ipNativeRoutedStep_preserves_routes6Clean step before fun _ no => by cases no
    simpa only [base.routes6Eq] using after
  obtain ⟨tail, q', closed, quiet, done, -⟩ := RoutedV4Suffix.close (s' := { s with host := host' }) base
    (by rw [clock]; exact .at_clock (st := st) (n0 := s.host.now.val) step trivial rfl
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
    ∃ a s', v4.arrive (ipMem R MB) s (callNow now) link p = ok (a, s') ∧
      RoutedV4Arrival c₀ c e4 e6 r4 r6 st.groups4 st.groups6 s st (max (callTime now) s.host.now.val) now p link a s' := by
  have time : (callNow (callNow now)).val = callTime now := by rw [callNow_callNow, callNow_val]; rfl
  have protocol : header.protocol = 1#u8 := UScalar.eq_of_val_eq (info.protocol_eq.trans icmp)
  have octets : destination4 (wire p.val) = natBytes 4 header.destination.val :=
    slice4_word (by have : 20 ≤ (wire p.val).length := info.well_formed.1; omega) info.destination_eq
  -- One receipt of the host that takes in `address`, and the native call.
  obtain ⟨cast, address, a, host', out, action, classRun, acceptedCast, delivered, empty, taking, step, clock, inv,
      outcome⟩ : ∃ (cast : v4.Cast4) (address : TakenAddress) (a : _) (host' : StackHost R MB)
        (out : FictionetSpec.Ip.Host.Upward) (action : Icmp4Action),
      v4.Host.addressed4 (ipMem R MB) s.host header.source header.destination link = ok cast ∧ cast ≠ .Not ∧
      v4.deliver (ipMem R MB) s.host (callNow now) header { cast := cast, link := link } p = ok (a, host') ∧
      (address.v4 = none → address = {}) ∧
      ({ st with q := st.q } : IpEvolvedState).Taking c₀ s.host.now address (some (wire p.val)) ∧
      Whole.Step (hostConfigTaking (hostOf c e4 e6 st.groups4 st.groups6) address) ipChoices st.q
        (.icmp4 (max (callTime now) s.host.now.val) (wire p.val) (castOf link) out action []) st.q ∧
      host'.now.val = max (callTime now) s.host.now.val ∧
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
      obtain ⟨a, host', out, action, delivered, step, clock, limits, inv, outcome⟩ :=
        ready.inv.routed.deliver_quiet4 (callNow now) taken protocol whole (accepted.mpr atHost) nonAcquiring atHost ours
          broadcast multicast (fun checksum length => ⟨(other checksum length).1, fun ⟨echo, localCast⟩ =>
            (other checksum length).2 ⟨echo, by
              unfold hostTaking4
              rw [plain, hostConfigTaking_none, octets, local4_hostOf_iff]; exact (ours.mp localCast).2.1,
              (ours.mp localCast).2.2⟩⟩)
      exact ⟨cast, {}, a, host', out, action, classRun, accepted.mpr atHost, delivered, fun _ => rfl,
        ⟨fun _ no => (by cases no), fun _ no => (by cases no), fun no => (by cases no)⟩,
        by rw [hostConfigTaking_none, ← time]; exact step, clock.trans (by rw [time]),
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
      obtain ⟨a, host', out, action, delivered, step, clock, limits, inv, outcome⟩ :=
        ready.inv.routed.deliver_quiet_taken4 (callNow now) taken protocol whole single narrow free unicast
          atTaken
          (fun checksum length => ⟨(other checksum length).1, fun echo =>
            (other checksum length).2 ⟨echo, own, unicast⟩⟩)
      exact ⟨.Ours, { v4 := some header.destination }, a, host', out, action, classRun, by nofun, delivered, fun no => (by cases no),
        ⟨fun a is => taking.v4 a (named.trans is), fun _ no => (by cases no),
          fun _ => taking.source (by rw [named]; rfl)⟩, by rw [← time]; exact step, clock.trans (by rw [time]),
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
  obtain ⟨tail, q', closed, quiet, done, -⟩ := RoutedV4Suffix.close (s' := { s with host := host' }) (q := st.q) base
    (by rw [clock]; exact .at_clock (n0 := s.host.now.val) routed (arrivalEv4_preservesSix ordinary _ _ _)
          (reads.2.2.2.2.trans rfl))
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
      exact .up closed (RoutedV4Obs.quiet seen quiet) done readUp (.inl error) (by obtain ⟨_, _, rfl⟩ := error; exact nofun)

#print axioms routed_v4_echo_arrival
#print axioms routed_v4_redirect_arrival
#print axioms routed_v4_icmp_arrival

end StackGlue.Poll
