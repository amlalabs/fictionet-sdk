import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6Prelude
import StackProofs.Top.Glue.PollAnyIpV6ArrivalEvent

/-! An IPv6 packet that leaves IP as it is, on the unified routed relation: the clock step of the
arrival, then one receipt of the host that accepts packets at that clock. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

theorem IpNativeUnifiedAt.arrive_v6_quiet_tail
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor l₀ s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom IpEvQuiet l₀ l)
    (now : U64) (p : Slice U8) (mc : Bool) (admitted : s.host.now.val ≤ callTime now)
    {s1 : StackDriven.IpState R MB} {q1 : Whole.State} {pre : List IpNativeRoutedEv}
    (prelude : UnifiedV6ArrivalPrelude c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ s l st now s1 q1 pre)
    (quiet : v6.arrive (ipMem R MB) s1 (callNow now) (if mc then .Multicast else .Unicast) p = ok (.Done, s1))
    (step : Whole.Step (hostTaking6 c e4 e6 st.groups4 st.groups6 s1.host (wire p.val)) ipChoices q1
      (.recv6 (wire p.val) mc .none) q1) :
    IpNativeUnifiedArrivesQuiet c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now (.Packet (.Ipv6 p mc)) := by
  let stSh : IpEvolvedState := { st with q := withShadowQSix st.q s.host.six e6 }
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let t := callTime now
  let packet := fictionet_interface_packets.IpInput.Ipv6 p mc
  let b : fictionet_interface_packets.ToIp (Slice U8) := .Packet packet
  have clock : r.clock l now = t := by
    change max (callTime now) (r.latest l) = t
    rw [← atSt.now_eq]
    exact Nat.max_eq_left admitted
  let st1 := { st with q := q1 }
  have configAt {q' : Whole.State} {s' : StackDriven.IpState R MB}
      (inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q') :
      ({ st with q := q' } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
    rw [atSt.addrs4Eq]
    exact hostsOfConfig_now atSt.cfgBase inv.six (inv.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) inv.loopback inv.timeout4
  have preSix : ∀ e ∈ pre, e.PreservesSix := by
    rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;>
      simp [IpNativeRoutedEv.PreservesSix, IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig]
  let address := (takenFor6 s1.host (wire p.val)).v6
  have takenHere : TakenAt6 st1 (hostOf c e4 e6 st.groups4 st.groups6) e6 s1.host.now address :=
    takenAt6_packet prelude.inv (by rw [atSt.cfgBase]) atSt.routes6Eq _
  let ev : IpNativeRoutedEv := arrivalEv6 (.recv6 (wire p.val) mc .none) s1.host.now address none
  have evBelow : ipNativeRoutedBelow c₀ ev = _ := arrivalEv6_below _ _ _ _
  have evAbove : ipNativeRoutedAbove c₀ ev = _ := arrivalEv6_above _ _ _ _
  have evUp : ipNativeRoutedUp c₀ ev = _ := arrivalEv6_up _ _ _ _
  have evDown : ipNativeRoutedDown c₀ ev = _ := arrivalEv6_down _ _ _ _
  have evTime : ipNativeRoutedTime c₀ ev = none := arrivalEv6_time _ _ _ _
  have runs : Machines.Rfc.Runs (· = stSh) (IpNativeRoutedStep c₀) (pre ++ [ev]) st1 := by
    exact prelude.run.snoc (arrivalEv6_step (configAt prelude.inv) (by simp [Whole.Ev.Reconfig])
      (.inl prelude.aged.symm) (fun no => absurd rfl no) takenHere.takes (fun _ none => by cases none) step)
  have preserves : ∀ e ∈ pre ++ [ev], e.PreservesSix := by
    intro e member
    rcases List.mem_append.mp member with early | last
    · exact preSix e early
    · rw [List.mem_singleton] at last
      subst e
      exact arrivalEv6_preservesSix (by simp [Whole.Ev.Reconfig]) _ _ _
  have nowEq : s1.host.now.val = r.latest (l ++ (pre ++ [ev])) := by
    rw [← List.append_assoc, IpLayerTop.latest_append, latest_singleton_none _ _ evTime, Nat.max_zero]
    exact prelude.clock
  have timed : r.At t (pre ++ [ev]) := by
    intro event member time ht
    rcases List.mem_append.mp member with before | exactEv
    · exact prelude.timed event before time ht
    · rw [List.mem_singleton] at exactEv
      subst event
      rw [show r.time ev = none from evTime] at ht
      cases ht
  obtain ⟨so, actual, related, atTime, onTime⟩ :=
    atSt.arrive_routed_shadow_onTime (xs := [.below b]) now packet (prelude.arrive p mc quiet)
      runs preserves prelude.inv prelude.redirect prelude.routes
      prelude.reasm
      (by rw [List.flatMap_append, List.flatMap_singleton, evBelow]
          rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;>
            simp [packet, b, ipNativeRoutedBelow, ipEvolvedBelow, tookBelow, RfcFormIpReading.ipReading,
              Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_ev])
      (by rw [List.flatMap_append, List.flatMap_singleton, evAbove]
          rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> rfl)
      (by rw [List.flatMap_append, List.flatMap_singleton, evUp]
          rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> exact .nil)
      (by rw [List.flatMap_append, List.flatMap_singleton, evDown]
          rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> exact .nil)
      nowEq prelude.aged (by rw [clock]; exact timed)
  exact ⟨.Done, so, actual, trivial, Or.inl ⟨pre ++ [ev],
    fun _ => ⟨⟨c, e4, e6, r4, r6, _, related⟩, htail.append fun e he => ipEvQuiet_of_preservesSix (preserves e he)⟩,
    atTime, onTime, (fun impossible => by cases impossible), (fun _ impossible => by cases impossible)⟩⟩

theorem IpNativeUnifiedAt.arrive_v6_quiet
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (now : U64) (p : Slice U8) (mc : Bool) (admitted : s.host.now.val ≤ callTime now)
    {s1 : StackDriven.IpState R MB} {q1 : Whole.State} {pre : List IpNativeRoutedEv}
    (prelude : UnifiedV6ArrivalPrelude c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ s l st now s1 q1 pre)
    (quiet : v6.arrive (ipMem R MB) s1 (callNow now) (if mc then .Multicast else .Unicast) p = ok (.Done, s1))
    (step : Whole.Step (hostTaking6 c e4 e6 st.groups4 st.groups6 s1.host (wire p.val)) ipChoices q1
      (.recv6 (wire p.val) mc .none) q1) :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) :=
  (atSt.arrive_v6_quiet_tail (l₀ := l) (.refl) now p mc admitted prelude quiet step).imp (·.1)

end StackGlue.Poll
