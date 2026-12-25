import StackProofs.Top.Glue.PollEntryIpNativeArrivalOwes
import StackProofs.Top.Glue.PollNativeRefused6
import StackProofs.Top.Glue.PollNativeRouteFreeClose

/-! # A whole IPv6 packet arrives, on a host with no static route

The call takes the packet in (`Took6`) or leaves it unanswered (`Unanswered6`). Here that is the arrival the form asks
for (`IpNativeEvolvedArrives`). -/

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
  {h xs : List IpEv} {st st' : IpEvolvedState} {q' : Whole.State} {es : List IpNativeRoutedEv} {now : U64}
  {a : fictionet_core.layer.Arrival RfcFormIpReading.IpLayerUp fictionet_interface_packets.Taken}
  {above : RfcFormIpReading.IpLayerUp}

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

/-- The steps of a call go on the record. -/
theorem IpNativeEvolvedAt.close_call (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 [] [] s l h st)
    (admitted : s.host.now.val ≤ callTime now) (limits : tableLimits s'.host = tableLimits s.host)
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
  have nowT : (callNow now).val = callTime now := callNow_val now
  rw [atSt.clocked admitted]
  refine atSt.record.close events run tells left ?_ (atSt.places.kept limits) (nowT ▸ timed) ?_
  · rw [table, address_limits_eq limits]
    exact atSt.inv.six.held_assigned
  · rcases clock with ⟨same, still, untimed⟩ | moved
    · exact .inl ⟨by rw [still, same]; exact atSt.aged, by rw [same]; exact atSt.now_eq, untimed⟩
    · exact .inr ⟨by rw [moved]; exact nowT, atSt.now_eq ▸ admitted⟩

/-- **The layer above refuses what IP handed up**, with the steps on the record. -/
theorem IpNativeEvolvedAt.refused6 (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 [] [] s l h st)
    (admitted : s.host.now.val ≤ callTime now)
    (handed : Handed6 c₀ (hostOf c e4 e6 st.groups4 st.groups6) st (callNow now) above) {why}
    (back : RfcFormIpReading.ipBackUp why above) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ s'' es', (ipTakes R MB).refused s now why = ok s'' ∧
      IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
      r.At (r.clock l now) es' ∧ OnTime r l es' (r.clock l now) (r.clock l now) := by
  obtain ⟨s'', es, st', run, took⟩ := atSt.routedAt.refused6 admitted h handed back
  obtain ⟨q', rfl⟩ : ∃ q', st' = { st with q := q' } := ⟨_, took.same.1⟩
  obtain ⟨fs, _, here, at_, onTime, -⟩ := atSt.close_call admitted took.host.2.1 took.events
    (steps_of_judged took.run) took.tells took.left took.same.2.2 took.timed
    (took.clock.imp_left fun ⟨same, still, untimed⟩ => ⟨same, congrArg (·.q) still, untimed⟩)
  exact ⟨s'', fs, run, ⟨_, _, _, _, _, _, here⟩, at_, onTime⟩

/-- **The call takes the packet in**, and answers that it is done or hands up what the event says. -/
theorem IpNativeEvolvedAt.arrives_took
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 [] [] s l h st) (admitted : s.host.now.val ≤ callTime now)
    {p : Slice U8} {group : Bool} (actual : (ipTakes R MB).arrive s now (.Packet (.Ipv6 p group)) = ok (a, s'))
    (took : Took6 c₀ ⟨c, e4, e6, [], [], st.groups4, st.groups6⟩ (callNow now) s st h p group a s' es st') :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p group)) := by
  obtain ⟨q', rfl⟩ : ∃ q', st' = { st with q := q' } := ⟨_, took.same.1⟩
  obtain ⟨fs, st', here, at_, onTime, groups4, groups6⟩ := atSt.close_call admitted
    (ip_arrive_keeps_six_fit actual).2.1 took.events
    (runs_step_mem took.run fun _ _ _ _ one => one.1) took.tells took.left took.same.2.2 took.timed
    (took.clock.imp_left fun ⟨_, same, still, untimed⟩ => ⟨same, congrArg (·.q) still, untimed⟩)
  rcases took.gives with rfl | ⟨above, rfl, handed⟩
  · exact ⟨.Done, s', actual, trivial, .inl ⟨fs, fun _ => ⟨_, _, _, _, _, _, here⟩, at_, onTime, (nomatch ·),
      by rintro _ ⟨⟩⟩⟩
  refine ⟨.Up above, s', actual, trivial, .inl ⟨fs, fun _ => ⟨_, _, _, _, _, _, here⟩, at_, onTime, (nomatch ·), ?_⟩⟩
  rintro _ ⟨⟩ why back
  refine here.refused6 (took.clock.elim (fun ⟨_, same, _⟩ => same ▸ admitted) fun atNow => by
    rw [atNow, callNow_val]; rfl) ?_ back
  rw [groups4, groups6]
  exact handed.of_same fun _ => by rw [takenFor6_free here.routes6Eq, takenFor6_free atSt.routes6Eq]

/-- **The packet waits** for room in the ring of owed messages, and a message the ring holds can go. -/
theorem IpNativeEvolvedAt.arrives_unanswered
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 [] [] s l h st) (admitted : s.host.now.val ≤ callTime now)
    {p : Slice U8} {group : Bool}
    (actual : (ipTakes R MB).arrive s now (.Packet (.Ipv6 p group)) = ok (.Done, s'))
    (waits : Unanswered6 (ipMem R MB) c₀ ⟨c, e4, e6, [], [], st.groups4, st.groups6⟩ (callNow now) s st s'
      (Asks6 (hostConfigTaking (hostOf c e4 e6 st.groups4 st.groups6) (st.takenFor6 c₀ (callNow now) (wire p.val)))
        (wire p.val))) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p group)) := by
  obtain ⟨fs, st', here, at_, onTime, groups4, groups6⟩ := atSt.close_call (es := []) (q' := st.q)
    (xs := [.offered (.Packet (.Ipv6 p group))]) admitted (ip_arrive_keeps_six_fit actual).2.1
    (List.forall_mem_nil _) (.nil rfl) ⟨rfl, rfl, .nil, .nil⟩ waits.left rfl (List.forall_mem_nil _)
    (waits.clock.imp_left fun ⟨_, same⟩ => ⟨same, rfl, List.forall_mem_nil _⟩)
  exact ⟨.Done, s', actual, trivial, .inr ⟨rfl,
    ipNativeEvolvedAt_owes_of_fits now atSt (.of_empty ..) admitted waits.waits (.inr rfl), fs,
    controlOnly_of_nativeEvolvedAt here (by
      rw [groups4, groups6, ← atSt.takes_none (callNow now) (wire p.val)]; exact waits.asks.control group),
    ⟨_, _, _, _, _, _, here⟩, at_, onTime⟩⟩

#print axioms IpNativeEvolvedAt.refused6
#print axioms IpNativeEvolvedAt.arrives_took
#print axioms IpNativeEvolvedAt.arrives_unanswered

end StackGlue.Poll
