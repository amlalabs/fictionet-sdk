import StackProofs.Top.Glue.PollBareIpLoopbackConfigure
import StackProofs.Top.Glue.PollReceiveLoop
import StackProofs.Top.Glue.PollToldSockets
import StackProofs.Lemmas.StackStorageSliceVec
import StackProofs.Top.Glue.PollConfiguredPublicApplicationsStorage
import StackProofs.Top.Glue.PollReceivePrepBootstrap
import StackProofs.Top.Glue.PollConfiguredPublicApplications
import StackProofs.Effect.Time.TotalMicros

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev udpMemory := vecUdpSocketsMemory .Off

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem empty_loopback_receive_frames {R MB : Usize} (s : iface.InterfaceOf R MB)
    (ss : AppVecSockets) (stamp : time.Instant) :
    iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice vecTcpSocketsMemory
      udpMemory s stamp ⟨[], none⟩ ss = ok (false, s, ⟨[], none⟩, ss) := by
  unfold iface.ingress.InterfaceOf.receive_frames
  exact (receive_frames_loop_iff true false bareIpLoopbackDevice vecTcpSocketsMemory
    udpMemory stamp s ⟨[], none⟩ ss false _).mpr (.stop rfl)

private theorem still {R MB : Usize} {s : iface.InterfaceOf R MB} {stamp : time.Instant} (clock : s.now = stamp) :
    iface.InterfaceOf.advance_time s stamp = ok (stamp, s) := by
  unfold iface.InterfaceOf.advance_time
  simp [clock, StackTime.total_micros_eq]

/-- At the constructor clock, a poll of sockets that know the interface's addresses finds nothing to receive.
It runs maintenance twice and finishes the frame cycle. -/
theorem bare_ip_loopback_told_poll {R MB : Usize} (s : iface.InterfaceOf R MB)
    (told : AppVecSockets) (stamp : time.Instant)
    (clock : s.now = stamp) (unchanged : s.changed = false) (medium : s.stack.link.medium = .Ip)
    (current : told.config_gen = s.stack.config_gen) :
    iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpMemory s stamp ⟨[], none⟩ told =
      (do
        let (_, mid, midSocks) ← iface.InterfaceOf.pull_phase vecTcpSocketsMemory udpMemory s
          (clockedSockets told s.stack.last_now)
        let (udpQuiet, next, sockets) ← iface.InterfaceOf.pull_phase vecTcpSocketsMemory udpMemory mid midSocks
        iface.InterfaceOf.finish_frame_cycle true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
          next stamp ⟨[], none⟩ sockets false udpQuiet) := by
  rw [poll_dispatch, medium]
  rw [poll_medium_dispatch true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
    s s s stamp stamp ⟨[], none⟩ told (still clock) (by simp [unchanged])]
  simp only [current, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  congr 1
  funext ⟨_, mid, midSocks⟩
  exact thenOk (empty_loopback_receive_frames mid midSocks stamp) rfl

/-- At the constructor clock, the first public bare-IP poll of sockets that were told nothing runs the slow
synchronization, on the socket set with the TCP table's clock at the stack's, and goes on as the poll of
the synchronized set. -/
theorem bare_ip_loopback_first_poll {R MB : Usize} (s : iface.InterfaceOf R MB)
    (queued synced : AppVecSockets) (stamp : time.Instant)
    (clock : s.now = stamp) (unchanged : s.changed = false) (medium : s.stack.link.medium = .Ip)
    (unconfigured : queued.config_gen = 0#u64)
    (generation : StackConfigGenMarked s.stack.config_gen)
    (sync : iface.InterfaceOf.sync_sockets_slow vecTcpSocketsMemory udpMemory s
      (clockedSockets queued s.stack.last_now) = ok synced) :
    iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpMemory s stamp ⟨[], none⟩ queued =
      (do
        let (_, mid, midSocks) ← iface.InterfaceOf.pull_phase vecTcpSocketsMemory udpMemory s synced
        let (udpQuiet, next, sockets) ← iface.InterfaceOf.pull_phase vecTcpSocketsMemory udpMemory mid midSocks
        iface.InterfaceOf.finish_frame_cycle true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
          next stamp ⟨[], none⟩ sockets false udpQuiet) := by
  obtain ⟨current, clocked⟩ := first_sync_current (ss := clockedSockets queued s.stack.last_now) unconfigured generation sync
  rw [poll_after_sync (still clock) unchanged unconfigured generation sync,
    bare_ip_loopback_told_poll s synced stamp clock unchanged medium current, clockedSockets_self synced clocked]

#print axioms bare_ip_loopback_told_poll
#print axioms bare_ip_loopback_first_poll

end StackGlue.Poll
