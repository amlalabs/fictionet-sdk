import StackProofs.Top.Glue.PollBareIpLoopbackConfigure
import StackProofs.Top.Glue.PollReceiveLoop
import StackProofs.Lemmas.StackStorageSliceVec
import StackProofs.Top.Glue.PollConfiguredPublicApplicationsStorage
import StackProofs.Top.Glue.PollReceivePrepBootstrap
import StackProofs.Top.Glue.PollConfiguredPublicApplications

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev udpMemory := vecUdpSocketsMemory .Off

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem marked_generation_nonzero (raw : U64) :
    (raw ||| 1#u64) &&& ~~~9223372036854775808#u64 ≠ 0#u64 := by
  intro same
  have low := congrArg (fun v : U64 => v.bv.getLsbD 0) same
  change ((raw.bv ||| 1#64) &&& ~~~9223372036854775808#64).getLsbD 0 = (0#64).getLsbD 0 at low
  simp at low

private theorem empty_loopback_receive_frames {R MB : Usize} (s : iface.InterfaceOf R MB)
    (ss : AppVecSockets) (stamp : time.Instant) :
    iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice vecTcpSocketsMemory
      udpMemory s stamp ⟨[], none⟩ ss = ok (false, s, ⟨[], none⟩, ss) := by
  unfold iface.ingress.InterfaceOf.receive_frames
  exact (receive_frames_loop_iff true false bareIpLoopbackDevice vecTcpSocketsMemory
    udpMemory stamp s ⟨[], none⟩ ss false _).mpr (.stop rfl)

/-- At the constructor clock, the first public bare-IP poll runs the slow
synchronization and the empty receive pass. It then runs maintenance and
finishes the frame cycle on exactly the synchronized socket set. -/
theorem bare_ip_loopback_first_poll {R MB : Usize} (s : iface.InterfaceOf R MB)
    (queued synced : AppVecSockets) (stamp : time.Instant)
    (clock : s.now = stamp) (unchanged : s.changed = false) (medium : s.stack.link.medium = .Ip)
    (unconfigured : queued.config_gen = 0#u64)
    (generation : ∃ raw : U64, s.stack.config_gen = (raw ||| 1#u64) &&& ~~~9223372036854775808#u64)
    (sync : iface.InterfaceOf.sync_sockets_slow vecTcpSocketsMemory udpMemory s queued = ok synced) :
    iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpMemory s stamp ⟨[], none⟩ queued =
      (do
        let (udpQuiet, next, sockets) ← iface.InterfaceOf.pull_phase vecTcpSocketsMemory udpMemory s synced
        iface.InterfaceOf.finish_frame_cycle true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
          next stamp ⟨[], none⟩ sockets false udpQuiet) := by
  have isIp : Stack.is_ip_medium s.stack = ok true := by
    unfold Stack.is_ip_medium
    rw [medium]
  have effective : iface.InterfaceOf.advance_time s stamp = ok (stamp, s) := by
    unfold iface.InterfaceOf.advance_time
    simp [clock, time.Instant.total_micros]
  obtain ⟨raw, gen⟩ := generation
  have unequal : (queued.config_gen != s.stack.config_gen) = true := by
    rw [unconfigured, gen]
    exact bne_iff_ne.mpr (Ne.symm (marked_generation_nonzero raw))
  have notAcquiring : sockets.upper.SocketSet.has_ipv4_bootstrap vecTcpSocketsMemory
      udpMemory queued = ok false := by
    unfold sockets.upper.SocketSet.has_ipv4_bootstrap
    rw [unconfigured]
    simp [facade.has_aux_flag, aux_gen_bit_ok, lift]
  unfold iface.InterfaceOf.poll
  apply thenOk isIp
  change iface.InterfaceOf.poll_medium true bareIpLoopbackDevice vecTcpSocketsMemory
    udpMemory s stamp ⟨[], none⟩ queued = _
  unfold iface.InterfaceOf.poll_medium
  apply thenOk effective
  simp only [Std.uncurry_apply_pair, unchanged, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
  apply thenOk (a := s.stack.config_gen) rfl
  simp only [unequal, ↓reduceIte]
  apply thenOk notAcquiring
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact thenOk sync (thenOk (empty_loopback_receive_frames s synced stamp) rfl)

#print axioms bare_ip_loopback_first_poll

end StackGlue.Poll
