import NetProofs.Acceptance.NetworkCalls
import NetProofs.Lemmas.Calls.ForStack
import NetProofs.Lemmas.Calls.Stands
import NetProofs.Top.Calls.BindUdp
import NetProofs.Top.OpenCalls
import StackProofs.Top.Accept.BoundHeld
import StackProofs.Top.Accept.TellsUdpBindRefused
import StackProofs.Top.Glue.UdpStackHoldsRead

/-! # The program can use the addresses IP has

A send from one has a source the host holds, and no bind to one is refused as `NotLocal`. While `any_ip` is off it can
use no other. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackAccept NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n left : NetOf p} {address : addresses.Address} {port : fictionet_net.socket.LocalPort}
  {buffers : UdpBuffers} {options : UdpOptions}

/-- What `Stack::holds_source` answers on a network the program reached. -/
private theorem source_answers (standing : Standing n) :
    ∃ held, Stack.holds_source p.link.mem p.ip.mem n.iface.core.stack address = ok held ∧
      if held then n.iface.core.stack.ip.host.config.any_ip = true ∨ IpHas n.iface.core.stack.ip address
      else ¬ IpHas n.iface.core.stack.ip address := by
  obtain ⟨_, _, _, _, _, _, stood⟩ := standing
  obtain ⟨held, run⟩ := holds_source_returns stood.with_.reached.ipRead address
  exact ⟨held, run, holdsSource_reads run⟩

/-- A bind to an address that IP has is not refused as one to another's. -/
private theorem local_bind (standing : Standing n) (fromNew : MadeByNew options.ip_options)
    (has : IpHas n.iface.core.stack.ip address) :
    bindTo n address port buffers options ≠ ok (.Err .NotLocal, left) := by
  intro ran
  obtain ⟨_, _, _, _, dev, _, _⟩ := id standing
  obtain ⟨_, converted, made⟩ := bind_udp (dev := dev) fromNew ran
  cases Library.ok_inj converted
  split at made
  · cases made.1
  obtain ⟨calls, made⟩ := made
  generalize stateOf left dev = last at calls made
  generalize told : (.Err .NotLocal : SocketAnswer BoundSocket BindError) = answer at made
  cases made with
  | full | refusedOptions | noPort | taken => cases told
  | refused h minted next added kept changed own asks e tried asked =>
    have added : Standing (withSockets n next) := standing.step (.addUdp _ _ next added)
    have set : Standing (withUdp (withSockets n next) kept) :=
      added.step (.setUdpOptions h minted _ fromNew _ kept changed)
    obtain ⟨_, _, _, _, _, _, stood⟩ := set
    obtain ⟨_, _, _, table, bind, -⟩ := public_bind_of_run asked
    have why := bindRefused_of_run stood.with_ stood.settings.addresses minted table bind stood.with_.records.ipLog
    cases e <;> cases told
    cases why with
    | notLocal _ named no =>
      cases (forStack_port asks).1.symm.trans named
      have := (ipHas_iff stood.with_.reached stood.with_.holds stood.with_.records.ipLog _).mp has
      exact no.elim (absurd this.1) this.2

theorem usable_of_ipHas (standing : Standing n) (has : IpHas n.iface.core.stack.ip address) : Usable n address where
  sends := by
    obtain ⟨held, run, reads⟩ := source_answers standing (address := address)
    cases held with
    | true => exact run
    | false => exact absurd has reads
  binds _ _ _ _ fromNew := local_bind standing fromNew has

/-- A bind that is taken names an address IP has. -/
private theorem taken_bind (standing : Standing n) (fromNew : MadeByNew options.ip_options)
    (off : n.iface.core.stack.ip.host.config.any_ip = false)
    {socket : fictionet_net.net.handles.UdpSocket} (ran : bindTo n address port buffers options = ok (.Ok socket, left)) :
    IpHas n.iface.core.stack.ip address := by
  obtain ⟨_, _, _, _, dev, _, _⟩ := id standing
  obtain ⟨_, converted, made⟩ := bind_udp (dev := dev) fromNew ran
  cases Library.ok_inj converted
  split at made
  · cases made.1
  obtain ⟨calls, made⟩ := made
  generalize stateOf left dev = last at calls made
  generalize told : (.Ok socket : SocketAnswer BoundSocket BindError) = answer at made
  cases made with
  | full | refusedOptions | noPort | refused => cases told
  | taken h minted next added kept changed own asks _ asked =>
    have added : Standing (withSockets n next) := standing.step (.addUdp _ _ next added)
    have set : Standing (withUdp (withSockets n next) kept) :=
      added.step (.setUdpOptions h minted _ fromNew _ kept changed)
    obtain ⟨_, _, _, _, _, _, stood⟩ := set
    exact bound_ipHas stood.with_.reached off asked (forStack_port asks).1

theorem unusable_of_lacks (standing : Standing n) (off : n.iface.core.stack.ip.host.config.any_ip = false)
    (lacks : ¬ IpHas n.iface.core.stack.ip address) : Unusable n address where
  sends := by
    obtain ⟨held, run, reads⟩ := source_answers standing (address := address)
    cases held with
    | false => exact run
    | true => exact absurd reads (by simp [off, lacks])
  binds _ _ _ _ _ fromNew ran := lacks (taken_bind standing fromNew off ran)

#print axioms usable_of_ipHas
#print axioms unusable_of_lacks

end NetAccept
