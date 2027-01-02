import IpLayer.Top.Form.Taken

/-! # A step with no address taken in is the host's own step

`takenStep_self`; `HostStep.taken` and `HostStep.of_taken` say the same for a host whose memory may refuse the octets of a message. -/

open Aeneas Aeneas.Std Result
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

theorem errorAddresses6_self (cfg : HostConfig) : errorAddresses6 cfg cfg = nodeAddresses cfg := by
  have same : (fun a : BitVec 128 => cfg.anycast6 (natBytes 16 a.toNat) = true ∨
      (cfg.own6 (natBytes 16 a.toNat) = true ∧ cfg.own6 (natBytes 16 a.toNat) = false)) =
      fun a => cfg.anycast6 (natBytes 16 a.toNat) = true := by
    funext a
    cases cfg.own6 (natBytes 16 a.toNat) <;> simp
  unfold errorAddresses6
  rw [same]
  rfl

theorem reject6From_self {cfg : HostConfig} {ch : Whole.Choices} {now : Nat} {past : List Nat}
    {p : List UInt8} {group : Bool} {e : Ipv6Error} {owe : Option StackBoundary.Frame} :
    Reject6From cfg cfg ch now past p group e owe ↔ Whole.Reject6 cfg ch now past p group e owe :=
  Iff.rfl

theorem handBack6From_self {cfg : HostConfig} {ch : Whole.Choices} {now : Nat} {past : List Nat}
    {p : List UInt8} {group : Bool} {why : Whole.HandBack} {owe : Option StackBoundary.Frame} :
    HandBack6From cfg cfg ch now past p group why owe ↔
      Whole.HandBack6 cfg ch now past p group why owe := by
  unfold HandBack6From
  rw [errorAddresses6_self]
  exact Iff.rfl

/-- With nothing taken in it is the step there is, but for the loss of a message, which is none (`HostStep.taken`). -/
theorem takenStep_self {cfg : HostConfig} {ch : Whole.Choices} {q q' : Whole.State}
    {ev : Whole.Ev} (kept : ∀ lost no, ev ≠ .refused lost no) :
    TakenStep cfg cfg ch q ev q' ↔ Whole.Step cfg ch q ev q' := by
  cases ev with
  | refused lost no => exact absurd rfl (kept lost no)
  | handBack6 _ _ _ _ _ =>
    unfold TakenStep
    simp only [handBack6From_self]
    exact Iff.rfl
  | _ => exact Iff.rfl

theorem takenStep_of_step {cfg : HostConfig} {ch : Whole.Choices} {q q' : Whole.State} {ev : Whole.Ev}
    (step : Whole.Step cfg ch q ev q') : TakenStep cfg cfg ch q ev q' :=
  (takenStep_self fun _ _ is => by subst is; exact step).2 step

/-- A step of the host is one with nothing taken in. -/
theorem _root_.FictionetSpec.Ip.Host.Whole.HostStep.taken {H : Whole.Hosts} {ch : Whole.Choices} {q q' : Whole.State}
    {ev : Whole.Ev} (step : Whole.HostStep H ch q ev q') (plain : ¬ ev.Reconfig) :
    TakenStep (H.now q) (H.now q) ch q ev q' := by
  obtain step | ⟨_, _, rfl, lost⟩ := step.step_or_loses plain
  · exact takenStep_of_step step
  · exact lost

/-- And a step with nothing taken in is one of the host, whose memory may be one that grows. -/
theorem _root_.FictionetSpec.Ip.Host.Whole.HostStep.of_taken {H : Whole.Hosts} {ch : Whole.Choices} {q q' : Whole.State}
    {ev : Whole.Ev} (grows : H.grows₀) (plain : ¬ ev.Reconfig) (step : TakenStep (H.now q) (H.now q) ch q ev q') :
    Whole.HostStep H ch q ev q' := by
  cases ev with
  | refused lost no => exact ⟨grows, step⟩
  | _ => exact Whole.Step.host ((takenStep_self (by exact fun _ _ => nofun)).1 step) plain

end IpLayerTop
