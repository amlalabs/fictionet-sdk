import StackProofs.Top.Glue.PollPublicPollJoinSocketsRan
import StackProofs.Top.Glue.PollPublicPollJoinSocketsSettled
import StackProofs.Top.Glue.PollPublicPollJoinArrivalMark

/-! # The laws of the sweep and of the end of `poll_ingress_single` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- Host calls on the TCP table in a poll, once TCP has the device MTU. -/
theorem PublicPollAt.tcpRan {before : p.State} {model : PublicModel p} {next : p.TcpTable}
    (at_ : PublicPollAt p before model) (synced : PublicSynced p before model) {opens : Usize → Prop} {calls}
    (ran : TcpHostRan p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer model.base.mtu opens
      before.sockets.tcp.host calls next.host) :
    PublicPollRan p before (before.withTcp next) model (PublicNoDevice before (before.withTcp next))
      (fun last => PublicSynced p (before.withTcp next) last ∧ PublicBookStill model last) := by
  have live := at_.tcp
  unfold PublicTcpReached at live
  have same : tcpAtMtu before.sockets.tcp.host model.base.mtu = before.sockets.tcp.host := by
    change before.sockets.tcp.host.device_mtu = model.base.mtu at synced
    rw [tcpAtMtu, ← synced]
  rw [same] at live
  obtain ⟨steps, after⟩ := ran.related_left live
  obtain ⟨⟨_, _, top, _⟩, _⟩ := id after
  refine (at_.tcpStep top.clock_inv.device_mtu_eq (fun e here => ?_) after).weaken (fun _ h => h)
    fun _ _ _ h => ⟨h.1, h.2.1⟩
  obtain ⟨⟨_, _⟩, _, here⟩ := List.mem_flatMap.mp here
  rcases List.mem_cons.mp here with rfl | here
  · trivial
  · rcases List.mem_singleton.mp here with rfl; trivial

theorem public_sweep_law (p : PublicProfile) : PublicSweepLaw p := by
  intro before swept next run m at_ synced
  obtain ⟨frame, _, ran⟩ := finish_egress_poll_ran (opens := fun _ => False) p.storage.tcpLayer m.base.mtu run
  rw [frame]
  exact (at_.tcpRan (next := next.tcp) synced ran).arrivalMark false

/-- The clock the TCP table keeps is no part of the layer. -/
theorem public_finish_poll_law (p : PublicProfile) : PublicFinishPollLaw p := by
  intro before tick swept next run m at_ synced
  unfold sockets.upper.SocketSet.finish_poll at run
  obtain ⟨frame, _, ran⟩ := finish_egress_poll_ran (opens := fun _ => False) p.storage.tcpLayer m.base.mtu run
  rw [frame]
  exact (at_.tcpRan (next := next.tcp) synced ran).arrivalMark false

#print axioms public_sweep_law
#print axioms public_finish_poll_law

end StackGlue.Poll
