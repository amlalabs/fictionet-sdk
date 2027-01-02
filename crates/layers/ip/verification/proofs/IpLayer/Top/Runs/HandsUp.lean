import IpLayer.Top.Runs.Routed

/-! What IP hands a transport came to it as a packet. From a state with no completed datagram held,
which is every state between two calls, the events a log goes on with hand up no more datagrams and ICMP
errors than packets came in them (`upwards_le_packets`): an event that hands one up takes a packet
itself or takes the one completed reassembly held, and only a fragment completes one. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace IpLayerTop

/-- IP took a packet. -/
def isPacket : Whole.Below → Bool
  | .input (.ipv4 ..) | .input (.ipv6 ..) => true
  | _ => false

/-- IP handed a transport a datagram or an ICMP error. -/
def isUpward : Whole.Up → Bool
  | .upward _ => true
  | _ => false

/-- An event hands up what it took, or the completed datagram that was held; it holds one more only for a packet. -/
def Paid (q q' : Whole.State) (ups : List Whole.Up) (took : List Whole.Below) : Prop :=
  ups.countP isUpward + q'.held.isSome.toNat ≤ took.countP isPacket + q.held.isSome.toNat

theorem Paid.of_held {q q' : Whole.State} (same : q'.held = q.held) : Paid q q' [] [] := by simp [Paid, same]

section Host

variable {H host : Whole.Hosts} {ch : Whole.Choices} {cfg wide : HostConfig} {q q' : Whole.State} {e : Whole.Ev}

theorem step_paid (inv : IpLayerRuns.SpecInv q) (step : Whole.Step cfg ch q e q') :
    Paid q q' ((Whole.whole H ch).up e) ((Whole.whole H ch).below e) := by
  have most := Bool.toNat_le q'.held.isSome
  unfold Paid
  by_cases touches : IpLayerRuns.TouchesReasm e
  · obtain ⟨k, removed⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ :=
      IpLayerRuns.touches_cases e touches
    · have held := (IpLayerRuns.step_remove step removed).2.1
      have less : q'.held.isSome.toNat ≤ q.held.isSome.toNat := by rw [held]; split <;> simp
      cases e with
      | completeReasm4 _ _ _ out | completeReasmIcmp4 _ _ _ _ out =>
        obtain ⟨_, _, _, _, _, inside, _, done, _⟩ := step
        cases removed
        rw [held, inv.2 _ _ _ _ inside done]
        cases out <;> simp [Whole.whole, Rfc.ofSteps, isUpward]
      | completeReasm6 _ _ _ out | completeReasmIcmp6 _ _ _ _ out =>
        obtain ⟨_, _, _, _, _, inside, _, _, _, done, _⟩ := step
        cases removed
        rw [held, inv.2 _ _ _ _ inside done]
        cases out <;> simp [Whole.whole, Rfc.ofSteps, isUpward]
      | discardOverlap4 | dropReasm4 | expireReasm4 | completeReasmReject6 | dropReasm6 | releaseHeld | expireReasm6 =>
        simp [Whole.whole, Rfc.ofSteps, isPacket]
        omega
      | _ => cases removed
    · simp [Whole.whole, Rfc.ofSteps, isPacket]; omega
    · simp [Whole.whole, Rfc.ofSteps, isPacket]; omega
    · obtain ⟨_, _, _, _, _, inside, _, _, _, done, _⟩ := step
      rw [inv.2 _ _ _ _ inside done]
      simpa [Whole.whole, Rfc.ofSteps] using most
  · rw [(IpLayerRuns.step_frame step touches).2]
    refine Nat.add_le_add_right ?_ _
    cases e with
    | recv4 _ _ out | recv6 _ _ out | icmp4 _ _ _ out | icmp6 _ _ _ out =>
      cases out <;> simp [Whole.whole, Rfc.ofSteps, isUpward, isPacket]
    | completeReasm4 | completeReasmIcmp4 | completeReasm6 | completeReasmIcmp6 => exact (touches trivial).elim
    | send4 _ _ _ _ _ result | send6 _ _ _ result => cases result <;> simp [Whole.whole, Rfc.ofSteps, isUpward]
    | setReassemblyTimeout _ ok => cases ok <;> simp [Whole.whole, Rfc.ofSteps, isUpward]
    | _ => exact Nat.zero_le _

theorem hostStep_paid (inv : IpLayerRuns.SpecInv q) (step : Whole.HostStep host ch q e q') :
    Paid q q' ((Whole.whole H ch).up e) ((Whole.whole H ch).below e) := by
  by_cases anew : e.Reconfig
  · have held := (step.reconfig_frame anew).2.1
    cases e <;> first | exact anew.elim | exact .of_held held
  · obtain step | ⟨_, _, rfl, lost⟩ := step.step_or_loses anew
    · exact step_paid inv step
    · obtain held | held := IpLayerRuns.loses_held lost <;> simp [Paid, held, Whole.whole, Rfc.ofSteps]

theorem takenStep_paid (inv : IpLayerRuns.SpecInv q) (step : TakenStep wide cfg ch q e q') :
    Paid q q' ((Whole.whole H ch).up e) ((Whole.whole H ch).below e) := by
  cases e with
  | reject6 =>
    have most := Bool.toNat_le q'.held.isSome
    simp [Paid, Whole.whole, Rfc.ofSteps, isPacket]; omega
  | handBack6 _ _ _ _ owe =>
    obtain ⟨_, rfl⟩ := step
    exact .of_held (by cases owe <;> rfl)
  | completeReasmReject6 =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
    simp only [Paid, Whole.whole, Rfc.ofSteps, List.countP_nil, Nat.zero_add]
    split <;> simp
  | refused => obtain held | held := IpLayerRuns.loses_held step <;> simp [Paid, held, Whole.whole, Rfc.ofSteps]
  | _ => exact step_paid inv (takenStep_plain rfl step)

end Host

variable {c₀ : Config} {st st' : IpEvolvedState}

theorem ipEvolvedStep_paid {e : IpEvolvedEv} (inv : IpLayerRuns.SpecInv st.q) (step : IpEvolvedStep c₀ st e st') :
    Paid st.q st'.q (ipEvolvedUp c₀ e) (ipEvolvedBelow c₀ e) := by
  cases e with
  | normal =>
    obtain ⟨⟨_, _, ⟨_, step, rfl⟩, rfl⟩, -⟩ := step
    exact (hostStep_paid (q := { st.q with sent4 := [] }) inv step :)
  | routed =>
    obtain ⟨_, _, _, _, _, _, ⟨_, step, rfl⟩, rfl⟩ := step
    exact (step_paid (q := { st.q with sent4 := [] }) inv step :)
  | taken =>
    obtain ⟨_, _, _, _, _, _, _, ⟨_, step, rfl⟩, rfl⟩ := step
    exact (takenStep_paid (q := { st.q with sent4 := [] }) inv step :)
  | routedWrap4 =>
    have held := (ipEvolvedStep_routedWrap4_frame_fields step).2.2.2.2.2.1
    obtain ⟨_, _, _, _, _, _, _, rfl, -⟩ := step
    exact .of_held held
  | routedWrap6 =>
    have held := (ipEvolvedStep_routedWrap6_frame_fields step).2.2.2.2.2.1
    obtain ⟨_, _, _, _, rfl, -⟩ := step
    exact .of_held held
  | commit => obtain ⟨_, rfl⟩ := step; exact .of_held rfl
  | setting change =>
    have held := (IpSettingStep.kept step).heldKey
    cases change with
    | timeout _ ok => cases ok <;> simp [Paid, ipEvolvedUp, ipEvolvedBelow, Whole.whole, Rfc.ofSteps, isUpward, held]
    | _ => exact .of_held held
  | configuredOut => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact .of_held rfl
  | configuredOutUnsent => obtain ⟨_, _, _, _, rfl⟩ := step; simp [Paid, ipEvolvedUp, ipEvolvedBelow]
  | groupOut => obtain ⟨_, _, _, rfl⟩ := step; simp [Paid, ipEvolvedUp, ipEvolvedBelow]
  | groupOutUnsent => obtain ⟨_, _, rfl⟩ := step; simp [Paid, ipEvolvedUp, ipEvolvedBelow]
  | configuredExpire4 =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := step
    simp only [Paid, ipEvolvedUp, ipEvolvedBelow, List.countP_nil, Nat.zero_add]
    split <;> simp
  | configuredReconfig6 =>
    obtain ⟨_, _, _, _, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ := step <;> simp [Paid, ipEvolvedUp, ipEvolvedBelow]

theorem ipNativeRoutedStep_paid {e : IpNativeRoutedEv} (inv : IpLayerRuns.SpecInv st.q)
    (step : IpNativeRoutedStep c₀ st e st') :
    Paid st.q st'.q (ipNativeRoutedUp c₀ e) (ipNativeRoutedTakes c₀ e) := by
  cases e with
  | evolved => exact ipEvolvedStep_paid inv step.1
  | inHost =>
    obtain ⟨start, _, move, rfl⟩ := step.inside
    exact (takenStep_paid (q := { start.state st.q with sent4 := [] }) inv move.step :)
  | orderedExpire4 =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := step
    simp only [Paid, ipNativeRoutedUp, ipNativeRoutedTakes, ipNativeRoutedBelow, List.countP_nil, Nat.zero_add]
    split <;> simp
  | routedRedirect4 _ k =>
    have most := Bool.toNat_le st'.q.held.isSome
    cases k with
    | none => simp [Paid, ipNativeRoutedUp, ipNativeRoutedTakes, ipNativeRoutedBelow, isPacket]; omega
    | some =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      simp only [Paid, ipNativeRoutedUp, ipNativeRoutedTakes, ipNativeRoutedBelow, List.countP_nil, Nat.zero_add]
      split <;> simp

/-- **What went up to a transport came in packets**, one each, among the events `more` that a log goes on with
from a state in which IP holds no completed datagram. -/
theorem upwards_le_packets {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {log more : List IpNativeRoutedEv} (before : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st) (rest : st.q.held = none)
    (after : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (log ++ more) st') :
    (more.flatMap (ipNativeRoutedUp c₀)).countP isUpward ≤ (more.flatMap (ipNativeRoutedTakes c₀)).countP isPacket := by
  suffices all : Paid st.q st'.q (more.flatMap (ipNativeRoutedUp c₀)) (more.flatMap (ipNativeRoutedTakes c₀)) by
    unfold Paid at all
    rw [rest] at all
    exact (Nat.le_add_right _ _).trans all
  induction more using List.reverseRecOn generalizing st' with
  | nil =>
    rw [List.append_nil] at after
    exact .of_held (ipNativeRoutedRuns_det after before).2.2.2.2.2.1
  | append_singleton more e ih =>
    rw [← List.append_assoc] at after
    obtain ⟨_, runs, step⟩ := ipNativeRoutedRuns_snoc_inv after
    have early := ih runs
    have last := ipNativeRoutedStep_paid (ipNativeRoutedRuns_specInv runs) step
    simp only [Paid, List.flatMap_append, List.flatMap_singleton, List.countP_append] at early last ⊢
    omega

end IpLayerTop

