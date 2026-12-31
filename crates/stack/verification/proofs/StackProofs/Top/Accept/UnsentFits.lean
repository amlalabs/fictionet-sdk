import IpLayer.Top.Runs.LinkRefused
import StackProofs.Acceptance.HopOctets
import StackProofs.Top.Glue.PollNetTraceModel

/-! # IP asks its link only for a packet that it takes to fit

A SEND that IP offers the link and that the link refuses was no longer than the MTU that IP goes by, and the hop of an IPv4 one has
four octets (`request_fits`). -/

open Aeneas Aeneas.Std Result fictionet_core
open fictionet_layer_ip IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackGlue.Poll (publicInitialSix)

set_option autoImplicit false

namespace StackAccept

/-- What IP asked the link to carry fits: over IPv4 to a hop of four octets, or over IPv6. -/
def RequestFits (mtu4 mtu6 : Nat) (hop : List UInt8) (bytes : Nat) : Prop := hop.length = 4 ∧ bytes ≤ mtu4 ∨ bytes ≤ mtu6

private theorem step_fits {cfg : HostConfig} {ch : Whole.Choices} {q q' : Whole.State} {H : Whole.Hosts} {e : Whole.Ev}
    {req : Whole.SendRequest} {hop : List UInt8} {bytes tos : Nat} (routers : Routers4 cfg)
    (asked : .request req ∈ (Whole.whole H ch).above e) (gave : .request hop bytes tos ∈ (Whole.whole H ch).down e)
    (step : Whole.Step cfg ch q e q')
    (named : Names4 q.paths.routes) : RequestFits cfg.mtu4 (q.cfg6 cfg).mtu6 hop bytes := by
  rcases unsent_event asked gave with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · obtain ⟨each, fits, -⟩ := step
    obtain ⟨-, -, goes, _, ⟨four, -, long, -⟩, -, -⟩ := each (List.replicate _ 0) List.length_replicate
    exact .inl ⟨firstHop_four routers named goes four long, fits⟩
  · exact .inr step.2.1

variable {c : fictionet_layer_ip.Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}

/-- **What IP asks its link to carry for a transport** is no longer than the MTU that IP goes by. -/
theorem request_fits (four : Four st) (step : IpNativeRoutedStep c st e st') {req : Whole.SendRequest}
    {hop : List UInt8} {bytes tos : Nat} (asked : .request req ∈ ipNativeRoutedAbove c e)
    (gave : .request hop bytes tos ∈ ipNativeRoutedDown c e) :
    RequestFits c.mtu.val (st.q.cfg6 (st.hostConfig c)).mtu6 hop bytes := by
  have routers := four.routers c
  let before : Whole.State := { st.q with sent4 := [] }
  cases e with
  | evolved e =>
    obtain ⟨step, -, -⟩ := step
    cases e with
    | normal e =>
      obtain ⟨⟨-, _, ⟨_, step, -⟩, -⟩, -⟩ := step
      have ordinary : ¬ e.Reconfig := by rcases unsent_event asked gave with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact id
      exact step_fits (q := before) routers asked gave ((Whole.hostStep_iff ordinary).1 step) four.named
    | routed e _ sg4 sg6 =>
      obtain ⟨-, -, -, -, -, _, ⟨_, step, -⟩, -⟩ := step
      exact step_fits (q := before) (static_four routers sg4 sg6) asked gave step four.named
    | taken e _ address sg4 sg6 =>
      obtain ⟨-, -, -, -, -, -, _, ⟨left, step, -⟩, -⟩ := step
      have plain : Whole.Step (hostConfigTaking (hostConfigWithStatic (st.hostConfig c) sg4 sg6) address) ipChoices before e
          left := by
        rcases unsent_event asked gave with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact step
      exact step_fits (q := before) (cfg := hostConfigTaking (hostConfigWithStatic (st.hostConfig c) sg4 sg6) address)
        (static_four routers sg4 sg6) asked gave plain four.named
    | routedWrap4 =>
      obtain ⟨_, _, _, _, _, _, _, rfl, -⟩ := step
      exact absurd (List.mem_singleton.mp asked) nofun
    | routedWrap6 =>
      obtain ⟨_, _, _, _, rfl, -⟩ := step
      exact absurd (List.mem_singleton.mp asked) nofun
    | setting => cases gave
    | _ => cases asked
  | inHost => cases gave
  | _ => cases asked

/-! ## The routers have addresses of four octets -/

private theorem gateway_four {gateway : U32} {g : List UInt8} (mem : g ∈ (RfcFormIpReading.ipGateway4 gateway).toList) :
    g.length = 4 := by
  unfold RfcFormIpReading.ipGateway4 at mem
  split at mem
  · cases mem
  · rw [List.mem_singleton.mp mem]; exact FictionetSpec.Ip.Host.Witness.natBytes_length ..

theorem rules_four {c : fictionet_layer_ip.Config} {log : List IpNativeRoutedEv} {st : IpEvolvedState}
    (runs : IpNativeRoutedRuns c [] [] [] publicInitialSix log st) : Four st := by
  induction log using List.reverseRecOn generalizing st with
  | nil =>
    obtain ⟨-, -, -, -, -, -, initial, ⟨-, router, -⟩, -⟩ := ipNativeRoutedRuns_nil_inv runs
    exact ⟨initial.1.1 ▸ (fun _ no => nomatch no), fun g mem => gateway_four (router ▸ mem)⟩
  | append_singleton log e ih => obtain ⟨_, runs, step⟩ := ipNativeRoutedRuns_snoc_inv runs; exact (ih runs).step step

#print axioms request_fits
#print axioms rules_four

end StackAccept
