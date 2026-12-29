import FictionetStack.Groups.Stack_reaches
import FictionetStack.Groups.Stack_went
import IpLayer.Top.WentReturns
import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.UdpStackHolds
import UdpLayer.Top.BootstrapSend

/-! # Whether a datagram may go now, by its source and its remote

0.0.0.0, named under the socket's permission, goes to the limited broadcast address alone
(RFC 1122 3.2.1.3 (a)). Any other source goes when the stack holds it (`udpStackHolds`) and has a way from there to the
remote (`udpWay`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- Whether the stack has a way from `source` to `remote`: the last datagram went there, or `reaches` finds one. -/
def udpWay {im : IpMemory} (st : stackOn! lm im) (source remote : addresses.Address) : Result Bool := do
  let went ← Stack.went lm.mem im.mem st remote
  if went then ok true else Stack.reaches lm.mem im.mem st source remote

/-- Whether a datagram to `remote` with the source and the check `ends` may go, from a socket with the permission
`bootstrap`. -/
def udpMayGo {im : IpMemory} (st : stackOn! lm im) (bootstrap : Bootstrap)
    (remote : addresses.Address) (ends : addresses.Address × SourceCheck) : Result Bool :=
  match ends.2 with
  | .Unspecified => bootstrap_send bootstrap ends.1 remote
  | _ => do
    let unheld ← sockets.udp_calls.unheld lm.mem im.mem st ends.1
    if unheld then ok false else udpWay st ends.1 remote

variable {im : IpMemory} {st : stackOn! lm im} {bootstrap : Bootstrap}
  {remote : addresses.Address} {ends : addresses.Address × SourceCheck}

/-- `went` returns: there is a way when the last datagram went there, and `reaches` judges the rest. -/
private theorem udpWay_cases (source : addresses.Address) :
    udpWay st source remote = ok true ∨ udpWay st source remote = Stack.reaches lm.mem im.mem st source remote := by
  have ⟨went, run⟩ : ∃ went, Stack.went lm.mem im.mem st remote = ok went := by
    unfold Stack.went
    cases remote <;> simp only [lift, Std.bind_ok]
    exacts [IpLayerTop.went4_returns .., IpLayerTop.went6_returns ..]
  cases went <;> simp [udpWay, run]

/-- 0.0.0.0 under the permission is judged by the remote. -/
private theorem udpMayGo_zero (zero : ends.2 = .Unspecified) :
    udpMayGo st bootstrap remote ends = ok (UdpLayerRfc.bootSendOf bootstrap ends.1 remote) := by
  simp [udpMayGo, zero, UdpLayerRfc.bootstrap_send_eq]

/-- Any other source is judged by the stack's addresses, and then by the ways it has. -/
private theorem udpMayGo_named (named : ends.2 ≠ .Unspecified) : udpMayGo st bootstrap remote ends = (do
    let unheld ← sockets.udp_calls.unheld lm.mem im.mem st ends.1
    if unheld then ok false else udpWay st ends.1 remote) := by
  unfold udpMayGo
  split
  · rename_i zero; exact absurd zero named
  · rfl

theorem udpMayGo_of_reaches (named : ends.2 ≠ .Unspecified) (holds : udpStackHolds st ends.1 = true)
    (reaches : Stack.reaches lm.mem im.mem st ends.1 remote = ok true) : udpMayGo st bootstrap remote ends = ok true := by
  rw [udpMayGo_named named, unheld_of_udpStackHolds holds, Std.bind_ok]
  exact (udpWay_cases ends.1).elim id (·.trans reaches)

/-- A datagram that goes is from 0.0.0.0 under the permission, or from a source the stack holds and has a way from. -/
theorem udpMayGo_way (goes : udpMayGo st bootstrap remote ends = ok true) :
    ends.2 = .Unspecified ∨ udpStackHolds st ends.1 = true ∧ udpWay st ends.1 remote = ok true := by
  by_cases zero : ends.2 = .Unspecified
  · exact .inl zero
  rw [udpMayGo_named zero] at goes
  obtain ⟨unheld, judged, goes⟩ := Library.bind_ok_inv goes
  cases unheld with
  | true => cases Library.ok_inj goes
  | false => exact .inr ⟨udpStackHolds_of_unheld judged, goes⟩

theorem udpMayGo_held (goes : udpMayGo st bootstrap remote ends = ok true) :
    ends.2 = .Unspecified ∨ udpStackHolds st ends.1 = true := (udpMayGo_way goes).imp_right And.left

/-- 0.0.0.0 goes to the limited broadcast address alone, under the permission. -/
theorem udpMayGo_boots (goes : udpMayGo st bootstrap remote ends = ok true) (zero : ends.2 = .Unspecified) :
    UdpLayerRfc.bootSendOf bootstrap ends.1 remote = true :=
  Library.ok_inj ((udpMayGo_zero zero).symm.trans goes)

/-- One that may not go is from 0.0.0.0 under the permission, from a source the stack does not hold, or from one it holds
and has no way from. -/
theorem udpMayGo_refused (refused : udpMayGo st bootstrap remote ends = ok false) :
    ends.2 = .Unspecified ∨ UdpSourceUnheld st ends.1 ∨
      udpStackHolds st ends.1 = true ∧ Stack.reaches lm.mem im.mem st ends.1 remote = ok false := by
  by_cases zero : ends.2 = .Unspecified
  · exact .inl zero
  rw [udpMayGo_named zero] at refused
  obtain ⟨unheld, judged, refused⟩ := Library.bind_ok_inv refused
  cases unheld with
  | true => exact .inr (.inl (unheld_iff.mp judged))
  | false =>
    refine .inr (.inr ⟨udpStackHolds_of_unheld judged, ?_⟩)
    exact (udpWay_cases ends.1).elim (fun way => nomatch Library.ok_inj (way.symm.trans refused)) (·.symm.trans refused)

theorem udpMayGo_returns (source : ∃ u, sockets.udp_calls.unheld lm.mem im.mem st ends.1 = ok u)
    (way : ∃ reaches, Stack.reaches lm.mem im.mem st ends.1 remote = ok reaches) :
    ∃ goes, udpMayGo st bootstrap remote ends = ok goes := by
  by_cases zero : ends.2 = .Unspecified
  · exact ⟨_, udpMayGo_zero zero⟩
  obtain ⟨unheld, judged⟩ := source
  rw [udpMayGo_named zero, judged, Std.bind_ok]
  cases unheld with
  | true => exact ⟨_, rfl⟩
  | false => exact (udpWay_cases ends.1).elim (⟨_, ·⟩) (· ▸ way)

end StackGlue.Poll
