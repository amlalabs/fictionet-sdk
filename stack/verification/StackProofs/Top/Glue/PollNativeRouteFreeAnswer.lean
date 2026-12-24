import IpLayer.Top.Routed.Answers6
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuRefuse
import StackProofs.Top.Glue.PollEntryIpNativeArrivalOwes
import StackProofs.Top.Glue.PollNativeRouteFreeClose

/-! # A whole IPv6 packet arrives, on a host with no static route

IP says what the call does with the packet: `Answered6` or `Unanswered6`. Here that is the arrival the form asks for
(`IpNativeEvolvedArrives`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
  {six₀ : StartSix} {ctor : Whole.State → Prop} {s s' : StackDriven.IpState R MB} {l : List IpEvolvedEv}
  {h xs : List IpEv} {st st0 st' : IpEvolvedState} {q' : Whole.State} {es : List IpNativeRoutedEv} {now : U64}
  {a : fictionet_core.layer.Arrival RfcFormIpReading.IpLayerUp fictionet_interface_packets.Taken}
  {b : fictionet_interface_packets.ToIp (Slice U8)} {above : RfcFormIpReading.IpLayerUp}

/-- With no static route IP takes no address in. -/
theorem IpNativeEvolvedAt.takes_none (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 [] [] s l h st)
    (at_ : U64) (p : List UInt8) :
    hostConfigTaking (hostOf c e4 e6 st.groups4 st.groups6) (st.takenFor6 c₀ at_ p) =
      hostOf c e4 e6 st.groups4 st.groups6 := by
  rw [takenFor6_free atSt.routes6Eq, hostConfigTaking_none]

/-- The clock that a call at `now` runs at. -/
theorem IpNativeEvolvedAt.clocked {r6 : List routes.Route6} {r4 : List routes.Route4}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (admitted : s.host.now.val ≤ callTime now) :
    (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now = callTime now :=
  Nat.max_eq_left (atSt.now_eq ▸ admitted)

/-- The steps of an arrival go on the record. -/
theorem IpNativeEvolvedAt.close_arrival (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 [] [] s l h st)
    (admitted : s.host.now.val ≤ callTime now) (actual : (ipTakes R MB).arrive s now b = ok (a, s'))
    (events : ∀ e ∈ es, Arrived6 (callNow now) e)
    (run : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es { st with q := q' }) (tells : Tells c₀ h xs es)
    (left : RoutedAt (ipMem R MB) c₀ ⟨c, e4, e6, [], [], st.groups4, st.groups6⟩ s' { st with q := q' })
    (table : q'.six = st.q.six)
    (timed : ∀ e ∈ es, ipNativeRoutedTime c₀ e = none ∨ ipNativeRoutedTime c₀ e = some (callNow now).val)
    (clock : (s'.host.now = s.host.now ∧ q' = st.q ∧ ∀ e ∈ es, ipNativeRoutedTime c₀ e = none) ∨
      s'.host.now = callNow now) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ fs st', IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 [] [] s' (l ++ fs) (h ++ xs) st' ∧
      r.At (r.clock l now) fs ∧ OnTime r l fs (r.clock l now) (r.clock l now) ∧
      st'.groups4 = st.groups4 ∧ st'.groups6 = st.groups6 := by
  intro r
  have limits := (ip_arrive_keeps_six_fit actual).2.1
  have nowT : (callNow now).val = callTime now := callNow_val now
  rw [atSt.clocked admitted]
  refine atSt.record.close events run tells left ?_ (atSt.places.kept limits) (nowT ▸ timed) ?_
  · rw [table, address_limits_eq limits]
    exact atSt.inv.six.held_assigned
  · rcases clock with ⟨same, still, untimed⟩ | moved
    · exact .inl ⟨by rw [still, same]; exact atSt.aged, by rw [same]; exact atSt.now_eq, untimed⟩
    · exact .inr ⟨by rw [moved]; exact nowT, atSt.now_eq ▸ admitted⟩

/-- What a layer above may refuse is a record IP gives: a datagram the host accepts, or an error. -/
def Handed6 (host : HostConfig) (above : RfcFormIpReading.IpLayerUp) : Prop :=
  (∃ record, above = .Upward record) ∧ ∀ protocol d, above = .Upward (.Transport protocol d) →
    (∃ protocol position, Accepted6 host (wire d.packet.val) protocol position) ∧ limit6 (wire d.packet.val) ≤ U32.max

/-- The layer above refuses it, on a link of any MTU. An error it refuses in the call that gave it. -/
theorem IpNativeEvolvedAt.refused6 (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 [] [] s l h st) (now : U64)
    (handed : Handed6 (hostOf c e4 e6 st.groups4 st.groups6) above)
    (errors : ∀ protocol e, above = .Upward (.Error protocol e) → callTime now ≤ s.host.now.val) {why}
    (back : RfcFormIpReading.ipBackUp why above) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ s'' es', (ipTakes R MB).refused s now why = ok s'' ∧
      IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
      r.At (r.clock l now) es' ∧ OnTime r l es' (r.clock l now) (r.clock l now) := by
  obtain ⟨record, datagram⟩ := handed
  by_cases low : c₀.mtu.val < 1280
  · refine ipNativeEvolvedRel_refused_v6_of_lt_1280 now above atSt low (fun protocol d is_ => ?_) record why back
    obtain ⟨accepted, -⟩ := datagram protocol d is_
    have whole := accepted.choose_spec.choose_spec.1
    exact ⟨by simpa [wire_length] using whole.1, whole.2.1, accepted⟩
  · exact ipNativeEvolvedRel_refused_of_ge_576 now above atSt (by omega) (.inr datagram) errors record why back
      (.inr rfl)

/-- The events that take the packet `p` in whole. -/
def TakesIn6 (now : U64) (p : List UInt8) (group : Bool) (ev : Whole.Ev) : Prop :=
  (∃ out, ev = .recv6 p group out) ∨ (∃ out act owe, ev = .icmp6 now.val p group out act owe) ∨
    ∃ e owe, ev = .reject6 now.val p group e owe

/-- They show the packet, and what goes up. -/
theorem TakesIn6.shows {p : List UInt8} {group : Bool} {ev : Whole.Ev} (takes : TakesIn6 now p group ev) :
    ¬ ev.Reconfig ∧ ipNativeRoutedBelow c₀ (.evolved (.normal ev)) = [.input (.ipv6 p group)] ∧
      ipNativeRoutedAbove c₀ (.evolved (.normal ev)) = [] ∧ ipNativeRoutedDown c₀ (.evolved (.normal ev)) = [] ∧
      (ipNativeRoutedTime c₀ (.evolved (.normal ev)) = none ∨
        ipNativeRoutedTime c₀ (.evolved (.normal ev)) = some now.val) := by
  rcases takes with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact ⟨id, rfl, rfl, rfl, .inl rfl⟩
  · exact ⟨id, rfl, rfl, rfl, .inr rfl⟩
  · exact ⟨id, rfl, rfl, rfl, .inr rfl⟩

/-- **The call takes the packet in**, and answers that it is done or hands up what the event says. -/
theorem IpNativeEvolvedAt.arrives_answered
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 [] [] s l h st) (admitted : s.host.now.val ≤ callTime now)
    {p : Slice U8} {group : Bool} {ev : Whole.Ev} {taken : TakenAddress} {router : Option U128}
    (actual : (ipTakes R MB).arrive s now (.Packet (.Ipv6 p group)) = ok (a, s'))
    (answered : Answered6 (ipMem R MB) c₀ ⟨c, e4, e6, [], [], st.groups4, st.groups6⟩ (callNow now) s st ev taken router
      st0 s' st')
    (takes : TakesIn6 (callNow now) (wire p.val) group ev)
    (told : (a = .Done ∧ ipNativeRoutedUp c₀ (.evolved (.normal ev)) = []) ∨ ∃ above up, a = .Up above ∧
      ReadUp6 above up ∧ ipNativeRoutedUp c₀ (.evolved (.normal ev)) = [up] ∧
      Handed6 (hostOf c e4 e6 st.groups4 st.groups6) above ∧
      ∀ protocol e, above = .Upward (.Error protocol e) → ipNativeRoutedTime c₀ (.evolved (.normal ev)) ≠ none) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p group)) := by
  obtain ⟨before, first, quiet, clock⟩ := answered.first
  obtain ⟨q', rfl⟩ : ∃ q', st' = { st with q := q' } := ⟨_, answered.same.1⟩
  obtain ⟨ordinary, takesBelow, takesAbove, takesDown, takesTime⟩ := takes.shows (c₀ := c₀)
  obtain ⟨below, untold, up, down, time⟩ := routedEv_shows (c₀ := c₀) ev (callNow now) taken router
  have shown : Shows6 c₀ (callNow now).val before [] := shows_all fun e member => (quiet e member).shows
  have closed (tells : Tells c₀ h (.below (.Packet (.Ipv6 p group)) :: answer a)
      (before ++ [routedEv ev _ taken router])) :=
    atSt.close_arrival admitted actual
      (fun e member => (List.mem_append.mp member).imp (quiet e) fun last =>
        ⟨ev, taken, router, ordinary, List.mem_singleton.mp last⟩)
      (runs_step_mem (first.snoc answered.step) fun _ _ _ _ one => one.1) tells answered.left answered.same.2.2.1
      (fun e member => (List.mem_append.mp member).elim (shown.timed e) fun last => by
        rw [List.mem_singleton.mp last, time]; exact takesTime)
      (clock.imp_left fun ⟨same, none_, still, untimed⟩ => ⟨same, congrArg (·.q) still, by simpa [none_] using untimed⟩)
  have tells {xs : List IpEv} (packet : tookBelow RfcFormIpReading.ipReading h xs = [.input (.ipv6 (wire p.val) group)])
      (above : tookAbove RfcFormIpReading.ipReading h xs = []) (nothing : downs xs = [])
      (gives : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs) (ipNativeRoutedUp c₀ (.evolved (.normal ev)))) :
      Tells c₀ h xs (before ++ [routedEv ev (callNow now) taken router]) where
    below := by
      rw [List.flatMap_append, shown.below, List.flatMap_singleton, below, takesBelow, packet]; rfl
    above := by
      rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr shown.above, List.flatMap_singleton, untold, takesAbove,
        above]
      rfl
    up := by rwa [List.flatMap_append, List.flatMap_eq_nil_iff.mpr shown.up, List.flatMap_singleton, up]
    down := by
      rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr shown.down, List.flatMap_singleton, down, takesDown, nothing]
      exact .nil
  rcases told with ⟨rfl, none_⟩ | ⟨above, given, rfl, reads, gives, handed, errors⟩
  · obtain ⟨fs, _, here, at_, onTime, -⟩ := closed (tells (by
      simp [answer, tookBelow, RfcFormIpReading.ipReading, ipWire_eq_ev]) rfl rfl (by rw [none_]; exact .nil))
    exact ⟨.Done, s', actual, trivial, .inl ⟨fs, fun _ => ⟨_, _, _, _, _, _, here⟩, at_, onTime, nofun, nofun⟩⟩
  · obtain ⟨fs, st', here, at_, onTime, groups4, groups6⟩ := closed (tells (by
      simp [answer, tookBelow, RfcFormIpReading.ipReading, ipWire_eq_ev]) rfl rfl (by
        rw [gives]; exact .cons (readUp6_to_reading above given reads) .nil))
    refine ⟨.Up above, s', actual, trivial, .inl ⟨fs, fun _ => ⟨_, _, _, _, _, _, here⟩, at_, onTime, nofun, ?_⟩⟩
    rintro _ ⟨⟩ why back
    refine here.refused6 now (by rw [groups4, groups6]; exact handed) (fun protocol e is_ => ?_) back
    have moved := clock.resolve_left fun ⟨_, _, _, untimed⟩ => errors protocol e is_ (time.symm.trans untimed)
    rw [moved, callNow_val]; rfl

/-- **The packet waits** for room in the ring of owed messages, and a message the ring holds can go. -/
theorem IpNativeEvolvedAt.arrives_unanswered
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 [] [] s l h st) (admitted : s.host.now.val ≤ callTime now)
    {p : Slice U8} {group : Bool} {asks : Prop}
    (actual : (ipTakes R MB).arrive s now (.Packet (.Ipv6 p group)) = ok (.Done, s'))
    (waits : Unanswered6 (ipMem R MB) c₀ ⟨c, e4, e6, [], [], st.groups4, st.groups6⟩ (callNow now) s st s' asks)
    (control : Whole.controlOnly (hostOf c e4 e6 st.groups4 st.groups6) [] (.input (.ipv6 (wire p.val) group))) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p group)) := by
  obtain ⟨fs, st', here, at_, onTime, groups4, groups6⟩ := atSt.close_arrival (es := []) (q' := st.q)
    (xs := [.offered (.Packet (.Ipv6 p group))]) admitted actual nofun (.nil rfl) ⟨rfl, rfl, .nil, .nil⟩ waits.left rfl
    nofun (waits.clock.imp_left fun same => ⟨same, rfl, nofun⟩)
  exact ⟨.Done, s', actual, trivial, .inr ⟨rfl,
    ipNativeEvolvedAt_owes_of_fits now atSt (.of_empty ..) admitted waits.waits (.inr rfl), fs,
    controlOnly_of_nativeEvolvedAt here (by rw [groups4, groups6]; exact control), ⟨_, _, _, _, _, _, here⟩, at_,
    onTime⟩⟩

#print axioms IpNativeEvolvedAt.refused6
#print axioms IpNativeEvolvedAt.arrives_answered
#print axioms IpNativeEvolvedAt.arrives_unanswered

end StackGlue.Poll
