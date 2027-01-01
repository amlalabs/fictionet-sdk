import StackProofs.Top.Glue.PollBareIpLoopbackConfigure
import StackProofs.Top.Glue.PollReceiveLoop
import StackProofs.Top.Glue.PollToldSockets
import StackProofs.Lemmas.StackStorageSliceVec
import StackProofs.Top.Glue.PollConfiguredPublicApplicationsStorage
import StackProofs.Top.Glue.PollReceivePrepBootstrap
import StackProofs.Top.Glue.PollConfiguredPublicApplications

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

private abbrev udpMemory := vecUdpSocketsMemory .Off

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem empty_loopback_receive_frames {im : IpMemory} (s : ifaceOn! lm im)
    (ss : AppVecSockets) (stamp : fictionet_core.Time) :
    iface.ingress.InterfaceOf.receive_frames true false lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory
      udpMemory s stamp ⟨[], none⟩ ss = ok (false, s, ⟨[], none⟩, ss) := by
  unfold iface.ingress.InterfaceOf.receive_frames
  exact (receive_frames_loop_iff true false bareIpLoopbackDevice vecTcpSocketsMemory
    udpMemory stamp s ⟨[], none⟩ ss false _).mpr (.stop rfl)

/-- At the constructor clock, a poll of sockets that know the interface's addresses finds nothing to receive.
It runs maintenance twice and finishes the frame cycle. -/
theorem bare_ip_loopback_told_poll {im : IpMemory} (s : ifaceOn! lm im)
    (told : AppVecSockets) (stamp : fictionet_core.Time)
    (clock : s.now = stamp) (unchanged : s.changed = false) (medium : s.stack.link.medium = .Ip)
    (current : told.config_gen = s.stack.config_gen) :
    iface.InterfaceOf.poll lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpMemory s stamp ⟨[], none⟩ told =
      (do
        let (_, mid, midSocks) ← iface.InterfaceOf.pull_phase lm.mem im.mem vecTcpSocketsMemory udpMemory s
          (clockedSockets told s.stack.last_now s.clockMicros)
        let (udpQuiet, next, sockets) ← iface.InterfaceOf.pull_phase lm.mem im.mem vecTcpSocketsMemory udpMemory mid midSocks
        iface.InterfaceOf.finish_frame_cycle true lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
          next stamp ⟨[], none⟩ sockets false udpQuiet) := by
  rw [poll_dispatch, medium]
  rw [poll_medium_dispatch true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
    s s s stamp stamp ⟨[], none⟩ told (advance_time_still clock) (by simp [unchanged])]
  simp only [current, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  congr 1
  funext ⟨_, mid, midSocks⟩
  exact thenOk (empty_loopback_receive_frames mid midSocks stamp) rfl

#print axioms bare_ip_loopback_told_poll
end StackGlue.Poll
