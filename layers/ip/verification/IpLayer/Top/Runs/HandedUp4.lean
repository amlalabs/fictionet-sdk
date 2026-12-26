import IpLayer.Top.Routed.Reasons6
import IpLayer.Top.Runs.Began4

/-! Each IPv4 datagram that IP hands to a transport came: whole, or as fragments with its sender and its
Identification. -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- The IPv4 datagram that a host event hands to a transport. -/
def handsUp4 : Whole.Ev → Option (List UInt8)
  | .recv4 p _ (.transport ..) | .completeReasm4 _ p _ (.transport ..) => some p
  | _ => none

/-- A step that hands up an IPv4 datagram is a step of the host. -/
theorem ipNativeRoutedStep_handsUp4 {c₀ : fictionet_layer_ip.Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    {ev : Whole.Ev} {address : TakenAddress} {p : List UInt8} (step : IpNativeRoutedStep c₀ st e st')
    (is_ : e.rule = some (ev, address)) (up : handsUp4 ev = some p) :
    (∃ cfg q', Whole.Step cfg IpLayerHost.ipChoices st.q ev q') ∧
      ipNativeRoutedBelow c₀ e = ipEvolvedBelow c₀ (.normal ev) := by
  have silent : ev.readsIds4 = false := by cases ev <;> first | rfl | cases up
  cases e with
  | evolved e =>
    replace step := step.1
    cases e with
    | normal ev =>
      cases is_
      obtain ⟨⟨_, q', host, _⟩, -⟩ := step
      have steady : ¬ ev.Reconfig := by cases ev <;> first | exact id | cases up
      exact ⟨⟨_, q', (Whole.hostStep_iff steady).1 (host.silentHost silent)⟩, rfl⟩
    | routed ev => cases is_; obtain ⟨_, ordinary, _, _, _, q', whole, _⟩ := step; exact ⟨⟨_, q', whole.silentStep ordinary silent⟩, rfl⟩
    | taken ev =>
      cases is_
      obtain ⟨_, ordinary, _, _, _, _, q', taken, _⟩ := step
      exact ⟨⟨_, q', (taken.plain (by cases ev <;> first | rfl | cases up)).silentStep ordinary silent⟩, rfl⟩
    | routedWrap4 => cases is_; obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := step; cases up
    | routedWrap6 => cases is_; obtain ⟨_, _, _, _, rfl, _⟩ := step; cases up
    | configuredReconfig6 => cases is_; obtain ⟨_, _, _, _, ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩⟩ := step <;> cases up
    | _ => cases is_
  | _ => cases is_

/-- A packet came with the sender and the Identification of `p`. -/
def SenderCame4 (came : List Whole.Below) (p : List UInt8) : Prop :=
  ∃ p₀, Came4 came p₀ ∧ source4 p₀ = source4 p ∧ v4Identification p₀ = v4Identification p

theorem wholeStep_handsUp4 {cfg : HostConfig} {came : List Whole.Below} {q q' : Whole.State} {e : Whole.Ev}
    {p : List UInt8} (began : Began4 came q) (step : Whole.Step cfg IpLayerHost.ipChoices q e q')
    (up : handsUp4 e = some p) (c₀ : fictionet_layer_ip.Config) :
    SenderCame4 (came ++ ipEvolvedBelow c₀ (.normal e)) p := by
  cases e with
  | recv4 _ link out =>
    cases out <;> cases up
    exact ⟨p, ⟨link, List.mem_append_right _ (List.mem_singleton_self _)⟩, rfl, rfl⟩
  | completeReasm4 _ _ _ out =>
    cases out <;> cases up
    obtain ⟨r, n, z, body, code, held, v4, finished, _, _, _, rfl, _⟩ := step
    obtain ⟨_, p₀, link, input, key, _⟩ := (began _ r held v4).1 z finished.2.2
    obtain ⟨source, number, _⟩ := (began.reassembled held v4 finished.2.2 n code body).1 p₀ key
    exact ⟨p₀, ⟨link, List.mem_append_left _ input⟩, source.symm, number.symm⟩
  | _ => cases up

/-- In every run, each IPv4 datagram that an event hands to a transport has the sender and the Identification of a
packet that came. -/
theorem ipNativeRoutedRuns_handsUp4 {c₀ : fictionet_layer_ip.Config} {e4₀ : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {log : List IpNativeRoutedEv} {st : IpEvolvedState}
    {e : IpNativeRoutedEv} {ev : Whole.Ev} {address : TakenAddress} {p : List UInt8}
    (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st) (inside : e ∈ log) (is_ : e.rule = some (ev, address))
    (up : handsUp4 ev = some p) : SenderCame4 (log.flatMap (ipNativeRoutedBelow c₀)) p := by
  induction runs with
  | nil => cases inside
  | snoc before step ih =>
    rw [List.flatMap_append, List.flatMap_singleton]
    rcases List.mem_append.mp inside with old | new
    · obtain ⟨p₀, ⟨link, input⟩, same⟩ := ih old
      exact ⟨p₀, ⟨link, List.mem_append_left _ input⟩, same⟩
    · obtain rfl := List.mem_singleton.mp new
      obtain ⟨⟨_, _, host⟩, below⟩ := ipNativeRoutedStep_handsUp4 step is_ up
      rw [below]
      exact wholeStep_handsUp4 (ipNativeRoutedRuns_began4 before) host up c₀

end IpLayerTop
