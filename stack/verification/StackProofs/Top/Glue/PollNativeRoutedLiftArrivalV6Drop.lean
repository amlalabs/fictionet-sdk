import StackProofs.Top.Glue.PollAnyIpV6ArrivalQuiet
import StackProofs.Top.Glue.PollNativeRoutedLiftArrival
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Arrive

/-! Actual unaddressed IPv6 arrival with routed state and conditional clock advancement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The actual conditional IPv6 route clock and local model age, with
exact unchanged IPv6 assignment state and IPv4 route freshness readbacks. -/
theorem native_v6_arrival_clock_prelude_routed {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (now : U64)
    (inv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (aged : q.aged = s.host.now.val)
    (hMono : r6 = [] ∨ s.host.now.val ≤ (callNow now).val) :
    ∃ (s1 : StackDriven.IpState R MB) (q1 : Whole.State) (pre : List IpNativeRoutedEv),
      (if s.host.routes6_len != 0#usize then Host.set_now (ipMem R MB) s.host (callNow now) else ok s.host) = ok s1.host ∧
      s1 = { s with host := s1.host } ∧
      IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s1 q1 ∧
      q1.reasm = q.reasm ∧ q1.paths.routes = q.paths.routes ∧
      q1.six = q.six ∧ redirOf s1.host = redirOf s.host ∧
      (pre = [] ∧ s1 = s ∧ q1 = q ∨
       ∃ k4 k6, pre = [.evolved (.normal (.age (callNow now).val k4 k6))] ∧
         s1.host.now = callNow now ∧ q1.aged = (callNow now).val ∧
         s.host.now.val ≤ (callNow now).val ∧
         Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.age (callNow now).val k4 k6) q1) := by
    by_cases hr6z : s.host.routes6_len = 0#usize
    · refine ⟨s, q, [], by simp [hr6z], rfl, inv, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · have hr6ne : r6 ≠ [] := by
        intro hnil
        have hlen : (liveRoutes6 s).length = s.host.routes6_len.val := by
          unfold liveRoutes6; rw [List.length_take]; have : s.host.routes6.val.length = 8 := by simp
          have := inv.routes6Len; omega
        rw [inv.routes6Take, hnil] at hlen
        exact hr6z (UScalar.eq_of_val_eq (by simpa using hlen.symm))
      have hle : s.host.now.val ≤ (callNow now).val := hMono.resolve_left hr6ne
      have hcn_id : callNow (callNow now) = callNow now :=
        UScalar.eq_of_val_eq (by rw [callNow_val, callNow_val]; omega)
      obtain ⟨h0, hset, h0Now, _, _, redirect, hinv0⟩ := inv.with_set_now (callNow now) (by rw [hcn_id]; exact hle)
      have h0Now' : h0.now = callNow now := h0Now.trans hcn_id
      obtain ⟨k4, k6, q1, hStepA, hInvA, hShapeA⟩ :=
        hinv0.age_step (callNow now).val (by rw [aged]; exact hle) (by rw [h0Now'])
      have hb : (s.host.routes6_len != 0#usize) = true := by simpa using hr6z
      refine ⟨{ s with host := h0 }, q1, [.evolved (.normal (.age (callNow now).val k4 k6))],
        by simp only [hb, ↓reduceIte]; exact hset, rfl, hInvA, by rw [hShapeA], by rw [hShapeA], by rw [hShapeA], redirect,
        Or.inr ⟨k4, k6, rfl, h0Now', by rw [hShapeA], hle, hStepA⟩⟩

end StackGlue.Poll
