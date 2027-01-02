import IpLayer.Top.Runs.HandsUp

/-! # What IP hands up came from the link, but for what crossed inside the host

`upwards_le_link`: of the datagrams and errors of a kind that IP handed the transports, no more than it took packets from the link,
when no event inside the host handed one of that kind up, and none took a fragment. -/

open Aeneas.Std
open fictionet_layer_ip IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}

/-- An event inside the host that takes no fragment holds no completed datagram more. -/
private theorem inHost_held {now : Nat} {ev : Whole.Ev} {taken : TakenAddress}
    (step : IpNativeRoutedStep c₀ st (.inHost now ev taken) st')
    (whole : (IpNativeRoutedEv.inHost now ev taken).partInside = false) :
    st'.q.held.isSome.toNat ≤ st.q.held.isSome.toNat := by
  obtain ⟨start, q, move, rfl⟩ := step.inside
  have step := move.step
  change q.held.isSome.toNat ≤ _
  have fewer (k : Key) : (if st.q.held = some k then none else st.q.held).isSome.toNat ≤ st.q.held.isSome.toNat := by
    split <;> simp
  have plain {host} (step : Whole.Step host ipChoices { start.state st.q with sent4 := [] } ev q) :
      q.held.isSome.toNat ≤ st.q.held.isSome.toNat := by
    by_cases touches : IpLayerRuns.TouchesReasm ev
    · obtain ⟨k, removed⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ := IpLayerRuns.touches_cases ev touches
      · rw [(IpLayerRuns.step_remove step removed).2.1]; exact fewer k
      all_goals cases whole
    · rw [(IpLayerRuns.step_frame step touches).2]
  cases ev with
  | reject6 => obtain ⟨-, rfl⟩ := step; exact le_rfl
  | handBack6 _ _ _ _ owe => obtain ⟨-, rfl⟩ := step; cases owe <;> exact le_rfl
  | completeReasmReject6 =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
    exact fewer _
  | refused => obtain held | held := IpLayerRuns.loses_held step <;> simp [held]
  | _ => exact plain (takenStep_plain rfl step)

/-- **What went up to a transport came in packets of the link**, one each, among the events `more` that a log goes on with from a
state in which IP holds no completed datagram. `K` is the kind counted. -/
theorem upwards_le_link {K : Whole.Up → Bool} (up : ∀ u, K u = true → isUpward u = true) {e4₀ : List Cidr4} {g4 : List U32}
    {g6 : List U128} {six₀ : StartSix} {log more : List IpNativeRoutedEv} (before : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st)
    (rest : st.q.held = none) (after : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (log ++ more) st')
    (whole : ∀ e ∈ more, e.partInside = false)
    (inside : ∀ now ev taken, .inHost now ev taken ∈ more → ∀ u ∈ ipEvolvedUp c₀ (.normal ev), K u = false) :
    (more.flatMap (ipNativeRoutedUp c₀)).countP K ≤ (more.flatMap (ipNativeRoutedBelow c₀)).countP isPacket := by
  suffices all : (more.flatMap (ipNativeRoutedUp c₀)).countP K + st'.q.held.isSome.toNat ≤
      (more.flatMap (ipNativeRoutedBelow c₀)).countP isPacket + st.q.held.isSome.toNat by
    rw [rest] at all
    exact (Nat.le_add_right _ _).trans all
  induction more using List.reverseRecOn generalizing st' with
  | nil =>
    rw [List.append_nil] at after
    simp [(ipNativeRoutedRuns_det after before).2.2.2.2.2.1]
  | append_singleton more e ih =>
    rw [← List.append_assoc] at after
    obtain ⟨middle, runs, step⟩ := ipNativeRoutedRuns_snoc_inv after
    have early := ih runs (fun e there => whole e (List.mem_append_left _ there))
      fun now ev taken there => inside now ev taken (List.mem_append_left _ there)
    have last : (ipNativeRoutedUp c₀ e).countP K + st'.q.held.isSome.toNat ≤
        (ipNativeRoutedBelow c₀ e).countP isPacket + middle.q.held.isSome.toNat := by
      cases e with
      | inHost now ev taken =>
        rw [show (ipNativeRoutedUp c₀ (.inHost now ev taken)).countP K = 0 from List.countP_eq_zero.mpr fun u there => by
          simp [inside now ev taken (by simp) u there]]
        simpa [ipNativeRoutedBelow] using inHost_held step (whole _ (by simp))
      | _ =>
        have paid := ipNativeRoutedStep_paid (ipNativeRoutedRuns_specInv runs) step
        exact (Nat.add_le_add_right (List.countP_mono_left fun u _ => up u) _).trans paid
    simp only [List.flatMap_append, List.flatMap_singleton, List.countP_append]
    omega

end IpLayerTop
