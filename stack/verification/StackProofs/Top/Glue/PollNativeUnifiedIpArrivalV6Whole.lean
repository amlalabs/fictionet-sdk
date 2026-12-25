import IpLayer.Top.Arrive.Packet
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalControl
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6FragmentHeld
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6Waits

/-! # Any IPv6 packet that is not a fragment arrives, on a host with any static routes

By IP's own theorems (`RoutedAt.arrive_whole6`), with the steps on the record. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
  {s s' : StackDriven.IpState R MB} {l₀ l es : List IpNativeRoutedEv} {h : List IpEv} {st st' : IpEvolvedState}
  {q' : Whole.State} {now : U64} {p : Slice U8} {group : Bool}
  {a : fictionet_core.layer.Arrival RfcFormIpReading.IpLayerUp fictionet_interface_packets.Taken}

/-- What the message asks for does not depend on the address the host takes in for it. -/
theorem Asks6.bare {host : HostConfig} {taken : TakenAddress} {p : List UInt8}
    (asks : Asks6 (hostConfigTaking host taken) p) : EchoRequest6 host p ∨ ∃ e, Stops6 host p e := by
  rcases asks with ⟨-, position, walk, asks⟩ | stops
  · rw [walked, walkFrom_taking] at walk
    exact .inl ⟨position, walk, asks⟩
  · exact .inr stops

/-- **The call takes the packet in**, and is done or hands up what the steps show. -/
theorem IpNativeUnifiedAt.arrives_took
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) (quiet : EventTailFrom IpEvQuiet l₀ l)
    (admitted : s.host.now.val ≤ callTime now)
    (actual : (ipTakes R MB).arrive s now (.Packet (.Ipv6 p group)) = ok (a, s'))
    (took : Took6 c₀ ⟨c, e4, e6, r4, r6, st.groups4, st.groups6⟩ (callNow now) s st h p group a s' es st') :
    IpNativeUnifiedArrivesQuiet c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now (.Packet (.Ipv6 p group)) := by
  obtain ⟨q', rfl⟩ : ∃ q', st' = { st with q := q' } := ⟨_, took.same.1⟩
  have fit := ip_arrive_keeps_six_fit actual
  have run := runs_step_mem took.run fun e inside _ _ one => JudgedStep.of_reasoned one (took.untold e inside)
  have shows : UnifiedFragmentSuffix c₀ h (.below (.Packet (.Ipv6 p group)) :: answer a) es :=
    { took.tells with
      six := fun e inside => (took.events e inside).preservesSix c₀
      quiet4 := errorTimes4_silent (steps_of_judged run) (List.Subset.refl _) (List.flatMap_eq_nil_iff.mpr took.untold)
      taken := by rcases took.gives with rfl | ⟨_, rfl, _⟩ <;> simp [answer] }
  obtain ⟨extra, q, here, table, tail, at_, onTime⟩ := atSt.close_v6_fragment quiet run shows took.left took.same.2.2
    (IpLayerTop.arrive_packet StackDriven.ipMem_laws actual).2 fit.2.1 fit.limit4_eq took.redirect took.same.2.1
    admitted (at_callTime took.timed)
    (atSt.in_time (took.clock.imp_left fun ⟨_, same, still, untimed⟩ => ⟨same, congrArg (·.q) still, untimed⟩))
  rw [← show (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now = callTime now from
    Nat.max_eq_left (atSt.now_eq ▸ admitted)] at at_ onTime
  rcases took.gives with rfl | ⟨above, rfl, handed⟩
  · exact ⟨.Done, s', actual, trivial,
      .inl ⟨es ++ extra, fun _ => ⟨⟨_, _, _, _, _, _, here⟩, tail⟩, at_, onTime, (nomatch ·), by rintro _ ⟨⟩⟩⟩
  refine ⟨.Up above, s', actual, trivial,
    .inl ⟨es ++ extra, fun _ => ⟨⟨_, _, _, _, _, _, here⟩, tail⟩, at_, onTime, (nomatch ·), ?_⟩⟩
  rintro _ ⟨⟩ why back
  exact here.refused6 tail now
    (took.clock.elim (fun ⟨_, same, _⟩ => same ▸ admitted) fun atNow => by rw [atNow, callNow_val]; rfl)
    (handed.of_same fun _ => takenFor6_same (here.hostConfig_eq.trans atSt.hostConfig_eq.symm) rfl rfl table rfl _) back

/-- **The packet waits** for room in the ring of owed messages, and a message the ring holds can go. -/
theorem IpNativeUnifiedAt.arrives_unanswered
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) (quiet : EventTailFrom IpEvQuiet l₀ l)
    (admitted : s.host.now.val ≤ callTime now)
    (actual : (ipTakes R MB).arrive s now (.Packet (.Ipv6 p group)) = ok (.Done, s'))
    (waits : Unanswered6 (ipMem R MB) c₀ ⟨c, e4, e6, r4, r6, st.groups4, st.groups6⟩ (callNow now) s st s'
      (Asks6 (hostConfigTaking (hostOf c e4 e6 st.groups4 st.groups6) (st.takenFor6 c₀ (callNow now) (wire p.val)))
        (wire p.val))) :
    IpNativeUnifiedArrivesQuiet c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now (.Packet (.Ipv6 p group)) := by
  have fit := ip_arrive_keeps_six_fit actual
  obtain ⟨extra, q, here, table, tail, at_, onTime⟩ := atSt.close_v6_fragment (xs := []) (es := []) (q' := st.q) quiet
    (.nil rfl) ⟨⟨rfl, rfl, .nil, .nil⟩, List.forall_mem_nil _, rfl, nofun⟩ waits.left rfl
    (IpLayerTop.arrive_packet StackDriven.ipMem_laws actual).2 fit.2.1 fit.limit4_eq waits.redirect rfl admitted
    (List.forall_mem_nil _) (atSt.in_time (waits.clock.imp_left fun ⟨_, same⟩ => ⟨same, rfl, List.forall_mem_nil _⟩))
  rw [← show (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now = callTime now from
    Nat.max_eq_left (atSt.now_eq ▸ admitted)] at at_ onTime
  rw [List.append_nil] at here
  have same := takenFor6_same (p := wire p.val) (here.hostConfig_eq.trans atSt.hostConfig_eq.symm) rfl rfl table rfl
    (callNow now)
  have waiting := here.v6_control_waits (t := callNow now) (p := wire p.val)
    (by rw [same]; exact waits.clock.imp_left fun ⟨none_, _⟩ => by rw [takenFor6_free (atSt.routes6Eq.trans none_)])
    (by rw [same]; exact waits.asks.control group)
  have full := waits.full
  rw [waits.left.inv.ringFrozen, waits.left.inv.owed.frames_len] at full
  exact ⟨.Done, s', actual, trivial, .inr ⟨rfl, atSt.waiting_of_leftOwed now admitted waits.waits, _, waiting,
    ⟨⟨_, _, _, _, _, _, here.leave6 waiting full waits.asks.bare⟩, tail⟩, at_, onTime⟩⟩

/-- **Any IPv6 packet arrives**, when a fragment does. The quiet-event tail from `l₀` is kept. -/
theorem IpNativeUnifiedAt.arrive_v6_of_fragment_quiet
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) (quiet : EventTailFrom IpEvQuiet l₀ l)
    (now : U64) (p : Slice U8) (group : Bool) (admitted : s.host.now.val ≤ callTime now)
    (fragment : ∀ (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize),
      fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
        ok (.Ok header) → header.tail = .Fragment offset →
      IpNativeUnifiedArrivesQuiet c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now (.Packet (.Ipv6 p group))) :
    IpNativeUnifiedArrivesQuiet c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now (.Packet (.Ipv6 p group)) := by
  obtain ⟨decoded, decode, _⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode p)
  by_cases piece : ∃ header offset, decoded = .Ok header ∧ header.tail = .Fragment offset
  · obtain ⟨header, offset, rfl, tail⟩ := piece
    exact fragment header offset decode tail
  obtain ⟨a, s', actual, ⟨es, st', took⟩ | ⟨rfl, waits⟩⟩ := atSt.routedAt.arrive_whole6 admitted p group h decode
    fun header offset is_ tail => piece ⟨header, offset, is_, tail⟩
  · exact atSt.arrives_took quiet admitted actual took
  · exact atSt.arrives_unanswered quiet admitted actual waits

#print axioms IpNativeUnifiedAt.arrives_took
#print axioms IpNativeUnifiedAt.arrives_unanswered
#print axioms IpNativeUnifiedAt.arrive_v6_of_fragment_quiet

end StackGlue.Poll
