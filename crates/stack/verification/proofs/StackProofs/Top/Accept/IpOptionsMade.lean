import Ip.Witnesses.HostRules
import IpLayer.Top.SendOptionsNew
import StackProofs.Acceptance.NotAsked
import StackProofs.Top.Glue.UdpOptionsMade

/-! # Every UDP socket has IP options that a datagram may carry

A program has the options `NONE` and what `Ipv4Options::new` answers (`MadeByNew`), and a datagram may carry either
(`MadeByNew.sendable`). After every sequence of calls these are the options of each UDP socket (`Replay.ipOptions_made`),
and of the settings read back from one (`Replay.read_ipOptions_made`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip.options4 (SendOptions)
open FictionetSpec.Ip.Host.Whole (OptionsSendable)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

theorem new_ipOptions (octets : Slice U8) : ∃ answer, SendOptions.new octets = ok answer ∧ NewIpOptions octets.val answer := by
  obtain ⟨answer, ran, is⟩ := Library.ok_of_spec (IpLayer.sendOptions_new octets)
  refine ⟨answer, ran, ?_⟩
  match answer, is with
  | .Ok _, ⟨_, is, _, _, sendable⟩ => exact ⟨is, sendable⟩
  | .Err .TooLong, long => exact long
  | .Err .Invalid, no | .Err .NoRoomForTime, no => exact no

theorem _root_.StackGlue.Poll.MadeByNew.sendable {options : SendOptions} (made : MadeByNew options) :
    OptionsSendable (bytes (ipOptionOctets options)) := by
  rcases made with rfl | ⟨octets, made⟩
  · rw [show ipOptionOctets SendOptions.NONE = [] by
      simp [ipOptionOctets, SendOptions.NONE, fictionet_interface_datagrams.Options4.NONE]]
    exact ⟨_, _, _, _, rfl, FictionetSpec.Ip.TxFragWitnesses.rfc6864_pos_built_atomic_when_want_unheld⟩
  · obtain ⟨_, ran, new⟩ := new_ipOptions octets
    cases Library.ok_inj (ran.symm.trans made)
    exact new.1 ▸ new.2

theorem ipOptions_bytes {options : SendOptions} (made : MadeByNew options) :
    ∃ octets, SendOptions.bytes options = ok octets ∧ octets.val = ipOptionOctets options :=
  Library.ok_of_spec (DatagramsEffect.Options4.bytes_spec options.options (made.words.counted ▸ made.words.short))

variable {o : Offsets} {s : Settings} {steps : List Step} {g : Program} {r : Records}

/-- The options that these calls set are ones the program can have. -/
def SetsMade (steps : List Step) : Prop :=
  ∀ step ∈ steps, ∀ h options answer, step.call = .udpOptions h options answer → MadeByNew options.ip_options

theorem ProgramSteps.setsMade {p : PublicProfile} {iface last : p.Iface} {sockets final : p.Sockets}
    {calls : ProgramTrace p iface sockets last final} (shown : ProgramSteps (fun _ _ _ => StepOf) calls steps) : SetsMade steps := by
  induction shown with
  | nil => exact fun _ no => nomatch no
  | @cons _ _ _ _ _ _ _ _ _ _ call _ _ _ shown _ ih =>
    refine fun step mem h options answer is => (List.mem_cons.mp mem).elim ?_ fun mem => ih step mem h options answer is
    rintro rfl
    have is := shown.said.symm.trans is
    cases call <;> cases is
    assumption

theorem Replay.ipOptions_made (replay : Replay o s steps g r) (sets : SetsMade steps) (h : sockets.UdpHandle) :
    MadeByNew (g.udpOptions h).ip_options := by
  induction replay generalizing h with
  | nil => exact .inl rfl
  | next _ step _ _ _ _ _ tells _ ih =>
    exact tells.1.udpOptions (kept := fun options => MadeByNew options.ip_options) (.inl rfl)
      (sets step (List.mem_append_right _ List.mem_cons_self)) (ih fun step mem => sets step (List.mem_append_left _ mem)) h

theorem Replay.read_ipOptions_made {step : Step} (replay : Replay o s (steps ++ [step]) g r) (sets : SetsMade steps)
    {h : sockets.UdpHandle} {options : sockets.udp.UdpOptions} (read : step.call = .reads (.udpOptions h (.Ok options))) :
    MadeByNew options.ip_options := by
  obtain ⟨_, _, _, _, _, before, -, -, -, shows_, -⟩ := replay.last
  obtain ⟨-, rfl⟩ := shows_.reads _ read
  exact before.ipOptions_made sets h

#print axioms new_ipOptions
#print axioms MadeByNew.sendable
#print axioms ipOptions_bytes
#print axioms ProgramSteps.setsMade
#print axioms Replay.read_ipOptions_made

end StackAccept
