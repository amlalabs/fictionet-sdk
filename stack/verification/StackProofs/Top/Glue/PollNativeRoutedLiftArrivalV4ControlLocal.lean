import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4RedirectKept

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

variable {R MB : Usize} {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
  {s : StackDriven.IpState R MB} {st : IpEvolvedState}

/-- Silent timed specification events as one routed suffix. -/
private theorem silent_suffix (base : RoutedV4Base c₀ c e4 r4 r6 st)
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s st.q) {n0 t : Nat} {q' : Whole.State} :
    ∀ {es : List Whole.Ev}, Machines.Rfc.Runs (· = st.q) (Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices) es q' →
    (∀ e ∈ es, ¬ e.Reconfig ∧ ipNativeRoutedBelow c₀ (.evolved (.normal e)) = [] ∧
      ipNativeRoutedAbove c₀ (.evolved (.normal e)) = [] ∧ ipNativeRoutedUp c₀ (.evolved (.normal e)) = [] ∧
      ipNativeRoutedDown c₀ (.evolved (.normal e)) = [] ∧ ipNativeRoutedTime c₀ (.evolved (.normal e)) = some t) →
    q'.six = st.q.six ∧
    RoutedV4Suffix c₀ st n0 t (es.map fun e => .evolved (.normal e)) (if es = [] then n0 else t) q' ∧
      RoutedV4Obs c₀ (es.map fun e => IpNativeRoutedEv.evolved (.normal e)) [] [] [] := by
  intro es runs
  induction runs with
  | nil same => subst same; exact fun _ => ⟨rfl, .nil, .nil⟩
  | @snoc pre q0 q1 e before step ih =>
    intro all
    obtain ⟨six, suffix, obs⟩ := ih fun x member => all x (List.mem_append_left _ member)
    obtain ⟨ordinary, below, above, up, down, time⟩ := all e (List.mem_append_right _ List.mem_cons_self)
    have nonempty : pre ++ [e] ≠ [] := by simp
    rw [List.map_append, List.map_singleton, ite_eq_right nonempty]
    refine ⟨(Whole.step_six step).trans six, suffix.append (.at_clock (st := { st with q := q0 })
      (base.normal (by rw [six]; exact inv.six) ordinary step) ordinary time), obs.after (.one below above up down)⟩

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
  obtain ⟨_, suffix, obs⟩ := silent_suffix (n0 := s.host.now.val) base ready.inv settled.runs fun e member =>
    ⟨(silent e member).1, (silent e member).2.1, (silent e member).2.2.1, (silent e member).2.2.2.1,
      (silent e member).2.2.2.2.1, (silent e member).2.2.2.2.2.1⟩
  have clock : host.now.val = if pre = [] then s.host.now.val else max now.val s.host.now.val := by
    by_cases empty : pre = []
    · rw [ite_eq_left empty, (settled.unchanged empty).1]
    · rw [ite_eq_right empty, settled.advanced empty]
  rw [← clock] at suffix
  exact ⟨_, suffix, obs, settled.inv, by rw [reasm]; exact ready.v6_entries, by
    unfold NoStaleRoute4 at *
    rw [settled.keepsRedirect, settled.keepsRoutes]
    exact ready.noStale, ready.clean6.of_same_routes settled.keepsRoutes, settled.aged⟩

/-- A validated local Echo Request queues its reply on the live route, or waits
behind an owed control message. -/
theorem routed_v4_echo_arrival (base : RoutedV4Base c₀ c e4 r4 r6 st)
    (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (header : fictionet_proto_ip.ipv4.Header) (taken : v4.taken_ingress p = ok (some header))
    (info : TakenPost p header)
    (plain : takenFor4 s.host (wire p.val) = {})
    (addressed : Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link))
    (localDest : IsLocal4 e4 header.destination) (unicast : link ≠ .Broadcast)
    (whole : Whole4 (wire p.val)) (icmp : v4Protocol (wire p.val) = 1)
    (valid : ChecksumVerifies (payload4 (wire p.val))) (length : 8 ≤ (payload4 (wire p.val)).length)
    (kind : byteAt (payload4 (wire p.val)) 0 = 8) (code : byteAt (payload4 (wire p.val)) 1 = 0) :
    ∃ a s', (ipTakes R MB).arrive s now (.Packet (.Ipv4 p link)) = ok (a, s') ∧
      RoutedV4Arrival c₀ c e4 e6 r4 r6 st.groups4 st.groups6 s st (max (callTime now) s.host.now.val) now p link a s' := by
  have atCall : max (callNow now).val s.host.now.val = max (callTime now) s.host.now.val := by rw [callNow_val, callTime]
  obtain ⟨cast, classRun, _, accepted, ours, _⟩ := routed_v4_class ready.inv info plain link
  obtain rfl : cast = .Ours := ours.mpr ⟨addressed, localDest, unicast⟩
  obtain ⟨host, state, pre, host', settled, delivered, result⟩ :=
    native_v4_deliver_echo_routed ready.inv ready.noStale (callNow now) (callNow_callNow now) ready.aged link p header taken
      info.well_formed whole info.clean addressed localDest info.header_len_eq info.total_len_eq info.source_eq
      info.destination_eq info.protocol_eq (UScalar.eq_of_val_eq (info.protocol_eq.trans icmp)) info.meaning
      length valid kind code
  refine ⟨.Done, _, routed_v4_whole_call taken info whole classRun (by simp) delivered, ?_⟩
  obtain ⟨es, suffix, obs, settledReady⟩ := settle_suffix (c₀ := c₀) base ready atCall settled
  rcases result with ⟨rfl, left⟩ | ⟨sg, action, owe, selected, step, clock, inv⟩
  · exact .waiting icmp left suffix obs settledReady
  · rw [atCall] at selected step clock
    have routed : IpNativeRoutedStep c₀ { st with q := state }
        (.evolved (.routed (.icmp4 (max (callTime now) s.host.now.val) (wire p.val) (castOf link) .none action owe)
          (max (callTime now) s.host.now.val) sg none)) { st with q := { state with owed := state.owed ++ owe } } := by
      refine ⟨by simp [Whole.Ev.Reconfig], Or.inr rfl, fun gw eq => ?_, (fun _ no => by cases no), _, ?_, rfl⟩
      · rw [base.routes4Eq]; exact selected gw eq
      · rw [base.config settledReady.inv.six]; exact step
    have redirect : redirOf host' = redirOf host := by
      rw [settled.keepsRedirect]
      exact v4_deliver_keeps_redirect taken info (fun _ _ => by omega) delivered
    obtain ⟨tail, q', closed, quiet, done⟩ := RoutedV4Suffix.close (s' := { s with host := host' }) base
      (by rw [clock]; exact suffix.append (.at_clock (st := { st with q := state }) routed trivial rfl))
      inv settledReady.v6_entries (by rw [redirect]; exact settledReady.noStale) settledReady.clean6 (Or.inr clock)
    exact .done closed ((obs.after (.one rfl rfl rfl rfl)).quiet quiet) done

/-- A whole addressed Redirect is applied on the live routes, or waits behind
an owed control message. -/
theorem routed_v4_redirect_arrival (base : RoutedV4Base c₀ c e4 r4 r6 st)
    (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (header : fictionet_proto_ip.ipv4.Header) (taken : v4.taken_ingress p = ok (some header))
    (info : TakenPost p header)
    (plain : takenFor4 s.host (wire p.val) = {})
    (addressed : Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link))
    (whole : Whole4 (wire p.val)) (icmp : v4Protocol (wire p.val) = 1)
    (valid : ChecksumVerifies (payload4 (wire p.val))) (length : 8 ≤ (payload4 (wire p.val)).length)
    (kind : byteAt (payload4 (wire p.val)) 0 = 5) :
    ∃ a s', (ipTakes R MB).arrive s now (.Packet (.Ipv4 p link)) = ok (a, s') ∧
      RoutedV4Arrival c₀ c e4 e6 r4 r6 st.groups4 st.groups6 s st (max (callTime now) s.host.now.val) now p link a s' := by
  have atCall : max (callNow now).val s.host.now.val = max (callTime now) s.host.now.val := by rw [callNow_val, callTime]
  obtain ⟨cast, classRun, _, accepted, _⟩ := routed_v4_class ready.inv info plain link
  obtain ⟨host, state, pre, host', settled, delivered, result⟩ :=
    native_v4_deliver_redirect_routed_step (c₀ := c₀) (base.config (q := st.q) ready.inv.six) base.routes4Eq base.routes6Eq rfl
      ready.inv ready.noStale (callNow now) (callNow_callNow now) ready.aged link p header taken
      info.well_formed whole info.clean addressed info.header_len_eq info.total_len_eq
      info.source_eq info.protocol_eq (UScalar.eq_of_val_eq (info.protocol_eq.trans icmp))
      info.meaning length valid kind cast
  refine ⟨.Done, _, routed_v4_whole_call taken info whole classRun (accepted.mpr addressed) delivered, ?_⟩
  obtain ⟨es, suffix, obs, settledReady⟩ := settle_suffix (c₀ := c₀) base ready atCall settled
  rcases result with ⟨rfl, left⟩ | ⟨_, _, sg, action, paths, owed, _, _, _, _, _, _, _, clock, inv, noStale, _, step⟩
  · exact .waiting icmp left suffix obs settledReady
  · rw [atCall] at clock step
    have clean6 : IpNativeStaticRoutes6Clean r6 paths := by
      have before : IpNativeStaticRoutes6Clean ({ st with q := state } : IpEvolvedState).routes6 state.paths := by
        simpa only [base.routes6Eq] using settledReady.clean6
      have after := ipNativeRoutedStep_preserves_routes6Clean step before fun _ no => by cases no
      simpa only [base.routes6Eq] using after
    obtain ⟨tail, q', closed, quiet, done⟩ := RoutedV4Suffix.close (s' := { s with host := host' }) base
      (by rw [clock]; exact suffix.append (.at_clock (st := { st with q := state }) step trivial rfl))
      inv settledReady.v6_entries noStale clean6 (Or.inr clock)
    exact .done closed ((obs.after (.one rfl rfl rfl rfl)).quiet quiet) done

/-- Every other whole ICMP message is observed and discarded, or hands its
quoted error up. -/
theorem routed_v4_icmp_arrival (base : RoutedV4Base c₀ c e4 r4 r6 st)
    (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (header : fictionet_proto_ip.ipv4.Header) (taken : v4.taken_ingress p = ok (some header))
    (info : TakenPost p header)
    (plain : takenFor4 s.host (wire p.val) = {})
    (addressed : Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link))
    (whole : Whole4 (wire p.val)) (icmp : v4Protocol (wire p.val) = 1)
    (other : ChecksumVerifies (payload4 (wire p.val)) → 8 ≤ (payload4 (wire p.val)).length →
      byteAt (payload4 (wire p.val)) 0 ≠ 5 ∧
      ¬ (byteAt (payload4 (wire p.val)) 0 = 8 ∧ byteAt (payload4 (wire p.val)) 1 = 0 ∧
        IsLocal4 e4 header.destination ∧ link ≠ .Broadcast)) :
    ∃ a s', (ipTakes R MB).arrive s now (.Packet (.Ipv4 p link)) = ok (a, s') ∧
      RoutedV4Arrival c₀ c e4 e6 r4 r6 st.groups4 st.groups6 s st (max (callTime now) s.host.now.val) now p link a s' := by
  obtain ⟨cast, classRun, nonAcquiring, accepted, ours, broadcast, multicast⟩ := routed_v4_class ready.inv info plain link
  have callClock : callTime (callNow now) = callTime now := by
    simpa only [callNow_val, callTime] using congrArg (fun clock : U64 => clock.val) (callNow_callNow now)
  obtain ⟨a, host', out, action, delivered, step, clock, inv, outcome⟩ :=
    native_v4_deliver_icmp_without_echo_or_redirect_routed ready.inv (callNow now)
      (max (callTime now) s.host.now.val) link p header cast taken
      info.well_formed info.clean whole info.meaning info.header_len_eq info.total_len_eq info.ttl_eq info.protocol_eq
      info.source_eq info.destination_eq (accepted.mpr addressed) nonAcquiring addressed ours broadcast multicast
      (UScalar.eq_of_val_eq (info.protocol_eq.trans icmp)) (by rw [callClock])
      (fun checksum length => ⟨(other checksum length).1, fun ⟨echo, code, localCast⟩ =>
        (other checksum length).2 ⟨echo, code, (ours.mp localCast).2⟩⟩)
  refine ⟨a, _, routed_v4_whole_call taken info whole classRun (accepted.mpr addressed) delivered, ?_⟩
  have ordinary : ¬ (Whole.Ev.icmp4 (max (callTime now) s.host.now.val) (wire p.val) (castOf link) out action []).Reconfig := by
    simp [Whole.Ev.Reconfig]
  have redirect : redirOf host' = redirOf s.host :=
    v4_deliver_keeps_redirect taken info (fun checksum length => (other checksum length).1) delivered
  obtain ⟨tail, q', closed, quiet, done⟩ := RoutedV4Suffix.close (s' := { s with host := host' }) (q := st.q) base
    (by rw [clock]; exact .at_clock (n0 := s.host.now.val) (base.normal (q := st.q) ready.inv.six ordinary step) ordinary rfl)
    inv ready.v6_entries (by rw [redirect]; exact ready.noStale) ready.clean6 (Or.inr clock)
  rcases outcome with ⟨rfl, rfl⟩ | ⟨u, rfl, readUp, error⟩
  · exact .done closed (RoutedV4Obs.quiet (.one rfl rfl rfl rfl) quiet) done
  · cases out with
    | none => obtain ⟨_, _, rfl⟩ := error; exact False.elim readUp
    | transport => obtain ⟨_, _, rfl⟩ := error; exact False.elim readUp
    | error => exact .up closed (RoutedV4Obs.quiet (.one rfl rfl rfl rfl) quiet) done readUp (Or.inl error)

#print axioms routed_v4_echo_arrival
#print axioms routed_v4_redirect_arrival
#print axioms routed_v4_icmp_arrival

end StackGlue.Poll
