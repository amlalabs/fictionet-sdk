import StackProofs.Top.Control.Judged6
import StackProofs.Top.Glue.PollNativeUnifiedIpOrigin

/-! # A record without an IPv6 packet has only covered events

An event that judges an IPv6 packet takes it from the link, or completes a reassembly of fragments that were
taken before. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip fictionet_interface_packets
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls IpLayerTop StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {st st' : IpEvolvedState}

private theorem step_judges6 {H : Whole.Hosts} {cfg wide own : HostConfig} {ch : Choices} {q q' : Whole.State}
    {ev : Whole.Ev} {p : List UInt8} (step : Whole.Step cfg ch q ev q' ∨ TakenStep wide own ch q ev q')
    (judges : judged6 ev = some p) :
    (∃ g, (Whole.whole H ch).below ev = [.input (.ipv6 p g)]) ∨ ∃ kr ∈ q.reasm, ∃ a b i, kr.1 = .v6 a b i := by
  cases ev <;> first
    | (cases judges; done)
    | (obtain rfl := Option.some.inj judges; exact .inl ⟨_, rfl⟩)
    | (right
       rcases step with step | step <;>
         (obtain ⟨_, _, _, _, _, member, key, _⟩ := step; exact ⟨_, member, key⟩))

/-- Where the IPv6 packet an event judges comes from. -/
theorem judged6_origin {e : IpNativeRoutedEv} {ev : Whole.Ev} {p : List UInt8} (step : IpNativeRoutedStep c₀ st e st')
    (known : wholeEvent e = some ev) (judges : judged6 ev = some p) :
    routedTakesV6 c₀ e ∨ ∃ kr ∈ st.q.reasm, ∃ a b i, kr.1 = .v6 a b i := by
  have origin {H : Whole.Hosts} {cfg wide own : HostConfig} {ch : Choices} {q' : Whole.State}
      (one : Whole.Step cfg ch st.q ev q' ∨ TakenStep wide own ch st.q ev q')
      (same : (Whole.whole H ch).below ev = ipNativeRoutedBelow c₀ e) :
      routedTakesV6 c₀ e ∨ ∃ kr ∈ st.q.reasm, ∃ a b i, kr.1 = .v6 a b i :=
    (step_judges6 (H := H) one judges).imp (fun ⟨g, took⟩ => ⟨p, g, same.symm.trans took⟩) id
  have ordinary : ¬ ev.Reconfig := by cases ev <;> first | cases judges | simp [Whole.Ev.Reconfig]
  cases e with
  | evolved e =>
    cases e with
    | normal ev' =>
      obtain rfl := Option.some.inj known
      obtain ⟨⟨⟨_, _, took, rfl⟩, -⟩, -⟩ := step
      exact origin (wide := {}) (own := {}) (.inl ((Whole.hostStep_iff ordinary).1 took)) rfl
    | routed ev' =>
      obtain rfl := Option.some.inj known
      obtain ⟨⟨_, _, _, _, _, _, took, rfl⟩, -⟩ := step
      exact origin (wide := {}) (own := {}) (.inl took) rfl
    | taken ev' =>
      obtain rfl := Option.some.inj known
      obtain ⟨⟨_, _, _, _, _, _, _, took, rfl⟩, -⟩ := step
      exact origin (cfg := {}) (.inr took) rfl
    | routedWrap4 ev' =>
      obtain rfl := Option.some.inj known
      obtain ⟨⟨_, _, _, _, _, _, _, rfl, _⟩, -⟩ := step
      cases judges
    | routedWrap6 ev' =>
      obtain rfl := Option.some.inj known
      obtain ⟨⟨_, _, _, _, rfl, _⟩, -⟩ := step
      cases judges
    | configuredReconfig6 ev' =>
      obtain rfl := Option.some.inj known
      obtain ⟨⟨_, _, _, moved⟩, -⟩ := step
      rcases moved with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> cases judges
    | _ => cases known
  | _ => cases known

/-- An IPv6 packet the link sent up, which IP took. -/
def packet6 : IpEv → Bool
  | .below (.Packet (.Ipv6 _ _)) => true
  | _ => false

/-- **When no IPv6 packet has come, every event of the record is covered.** -/
theorem covered_without6 {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {l : List IpNativeRoutedEv} {h : List IpEv}
    (kept : Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (none6 : h.any packet6 = false) : ∀ e ∈ l, CoveredEvent c₀ e := by
  have nothing : ∀ e ∈ l, ¬ routedTakesV6 c₀ e := by
    rintro e member ⟨p, g, took⟩
    have input : Whole.Below.input (.ipv6 p g) ∈ l.flatMap (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).below :=
      List.mem_flatMap.mpr ⟨e, member, by
        change Whole.Below.input (.ipv6 p g) ∈ ipNativeRoutedBelow c₀ e
        rw [took]
        exact List.mem_singleton_self _⟩
    rw [kept.below] at input
    obtain ⟨bytes, mc, inside⟩ := mem_tookBelow_ipv6 [] h input
    exact List.any_eq_false.mp none6 _ inside rfl
  obtain ⟨_, run⟩ := kept.allowed
  intro e member ev p known judges
  exfalso
  have own : ∀ {log st}, IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st → (∀ x ∈ log, ¬ routedTakesV6 c₀ x) → e ∉ log := by
    intro log st run nothing inside
    induction run with
    | nil => cases inside
    | snoc before step ih =>
      rcases List.mem_append.mp inside with old | new
      · exact ih (fun x here => nothing x (List.mem_append_left _ here)) old
      · obtain rfl := List.mem_singleton.mp new
        rcases judged6_origin step known judges with took | ⟨kr, held, key⟩
        · exact nothing _ (List.mem_append_right _ (List.mem_singleton_self _)) took
        · obtain ⟨x, here, took⟩ := routed_runs_v6_reasm_origin before kr held key
          exact nothing x (List.mem_append_left _ here) took
  exact own run nothing member

#print axioms judged6_origin
#print axioms covered_without6

end StackGlue.Poll
