import StackProofs.Top.Glue.PollPublicPollJoinRoutesReached
import StackProofs.Top.Glue.PollNetTraceReplay

/-! # A `configure` a public call makes, accepted or refused -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

open PublicObservation in
/-- What a configuration shows has no device call and no frame. -/
theorem configurationSeen_quiet (link : List LinkConfigEv) (ip : List IpNativeRoutedEv) :
    device (configurationSeen (p := p) link ip) = [] ∧ framesRead (configurationSeen (p := p) link ip) = [] ∧
      framesOverLimit (configurationSeen (p := p) link ip) = [] ∧
      linkDeviceFrames (links (configurationSeen (p := p) link ip)) =
        deviceLinkFrames (configurationSeen (p := p) link ip) := by
  obtain ⟨_, _, links, _, _, _, _, _, _, frames⟩ := configurationSeen_reads (p := p) link ip
  refine ⟨?_, ?_, ?_, by rw [links, frames]; rfl⟩ <;>
    simp [configurationSeen, device, framesRead, framesOverLimit, List.filterMap_append, List.filterMap_map]

/-- The law of `configure` at any reached state, for the public call that makes it: one with no
device call whose one step is this call of IP. -/
theorem PublicReached.configure_steps {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model) {addressing : iface.Addressing} {answer : Bool} {next : p.Iface}
    (ran : iface.InterfaceOf.configure before.ifaceState addressing = ok (answer, next)) {after : p.State}
    (call : PublicCall p before after) (device_ : call.DeviceCalls [])
    (made : call.IpSteps [⟨.own, [stackCall (.configure addressing.v4 addressing.n4 addressing.v6 addressing.n6
      addressing.routing answer) before.ifaceState.stack next.stack]⟩]) :
    ∃ target seen, call.Valid p model target seen ∧ PublicReached p (before.withIface next) target := by
  obtain ⟨target, link, ip, _, calls, after⟩ := reached.configured (native_interface_configure_of_run ran)
  obtain ⟨device, read, over, frames⟩ := configurationSeen_quiet (p := p) link ip
  have follows := model.configured_follows (if answer then addressing else model.applied) target link ip ⟨_, calls⟩
  exact ⟨_, configurationSeen link ip, {
    follows := follows, device := by rw [device]; exact device_, frames := frames
    ipSteps := ⟨[⟨⟨.own, [_]⟩, model, model⟩], made, .own follows calls (by exact nofun) rfl rfl rfl List.prefix_rfl⟩
    bypass := fun _ here => by simp [configurationSeen] at here
    read := fun _ here => by rw [read] at here; cases here
    overLimit := fun _ here => by rw [over] at here; cases here }, after⟩

#print axioms configurationSeen_quiet
#print axioms PublicReached.configure_steps

end StackGlue.Poll
