import StackProofs.Top.Glue.PollPublicPollJoinSocketsRan
import StackProofs.Top.Glue.PollPublicPollJoinReportsTcp
import StackProofs.Top.Glue.PollPublicPollJoinArrivalMark

/-! # The laws of the sweep and of the end of `poll_ingress_single` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- What host calls put on TCP's history stays above TCP. -/
theorem tcpHostEvents_above {calls : List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)} :
    ∀ e ∈ tcpHostEvents calls, EvAboveOnly e := by
  intro e here
  obtain ⟨⟨_, _⟩, _, here⟩ := List.mem_flatMap.mp here
  rcases List.mem_cons.mp here with rfl | here
  · trivial
  · rcases List.mem_singleton.mp here with rfl; trivial

/-- A report on TCP's history is the answer of a host call. -/
private theorem tcpHostEvents_tells {calls : List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)} :
    (∃ e ∈ tcpHostEvents calls, TellsReport e) → ∃ call ∈ calls, TellsReport (.up (.answer call.2)) := by
  rintro ⟨e, here, report⟩
  obtain ⟨call, made, here⟩ := List.mem_flatMap.mp here
  rcases List.mem_cons.mp here with rfl | here
  · cases report
  · obtain rfl := List.mem_singleton.mp here
    exact ⟨call, made, report⟩

/-- TCP's relation at a state where it has the device MTU. -/
theorem PublicPollAt.tcpLive {before : p.State} {model : PublicModel p} (at_ : PublicPollAt p before model)
    (synced : PublicSynced p before model) :
    TcpLeftRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer
      model.base.tcpCfg model.base.tcpKey model.base.cookieKey model.base.mtu before.sockets.tcp.host model.tcpLog
      model.tcpEvents := by
  have live := at_.tcp
  unfold PublicTcpReached at live
  have same : tcpAtMtu before.sockets.tcp.host model.base.mtu = before.sockets.tcp.host := by
    rw [tcpAtMtu, ← synced.1]
  rw [same] at live
  exact live

/-- Host calls on the TCP table in a poll, once TCP has the device MTU, at the stack's clock: what they add
to TCP's log is on that clock. -/
theorem PublicPollAt.tcpRan {before : p.State} {model : PublicModel p} {next : p.TcpTable}
    (at_ : PublicPollAt p before model) (synced : PublicSynced p before model) {opens : Usize → Prop} {calls}
    (ran : TcpHostRan p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer model.base.mtu opens true
      before.ifaceState.stack.last_now before.sockets.tcp.host calls next.host)
    (quiet : ∀ e ∈ tcpHostEvents calls, ¬ TcpUserEvent e)
    {told : Prop} (heard : SocketsMarked before.sockets ∨ (∃ call ∈ calls, TellsReport (.up (.answer call.2))) → told)
    (reports : TcpReportsKept before.sockets.tcp next (tcpHostEvents calls)) :
    PublicPollRan (told := told) p before (before.withTcp next) model (PublicNoDevice before (before.withTcp next))
      (fun last => PublicSynced p (before.withTcp next) last ∧ PublicBookStill model last) := by
  obtain ⟨steps, after, _, _, stamped⟩ := ran.stepped_left (at_.tcpLive synced)
  obtain ⟨⟨_, _, top, _⟩, _⟩ := id after
  exact (at_.tcpStep top.clock_inv.device_mtu_eq tcpHostEvents_above quiet after (stamped rfl _ (.refl _ _))
    (heard ∘ Or.imp_right tcpHostEvents_tells) reports).weaken
    (fun _ h => h)
    fun _ base _ h => ⟨by unfold PublicSynced; rw [base]; exact ⟨top.clock_inv.device_mtu_eq, synced.2⟩, h.2.1⟩

/-- The state after host calls on the TCP table at any times is reached, and TCP still has the device MTU. -/
theorem PublicPollAt.tcpRanReached {before : p.State} {model : PublicModel p} {next : p.TcpTable}
    (at_ : PublicPollAt p before model) (synced : PublicSynced p before model) {opens : Usize → Prop} {timed : Bool}
      {now : U64} {calls}
    (ran : TcpHostRan p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer model.base.mtu opens timed now
      before.sockets.tcp.host calls next.host) :
    ∃ last : PublicModel p, last.base = model.base ∧ PublicPollAt p (before.withTcp next) last ∧
      PublicSynced p (before.withTcp next) last := by
  obtain ⟨steps, after, _⟩ := ran.stepped_left (at_.tcpLive synced)
  obtain ⟨⟨_, _, top, _⟩, _⟩ := id after
  exact ⟨{ model with tcpLog := model.tcpLog ++ steps, tcpEvents := model.tcpEvents ++ tcpHostEvents calls }, rfl,
    at_.tcpStepped top.clock_inv.device_mtu_eq tcpHostEvents_above after, top.clock_inv.device_mtu_eq, synced.2⟩

theorem public_sweep_law (p : PublicProfile) : PublicSweepLaw p := by
  intro before swept next run clocked m at_ synced
  obtain ⟨frame, _, ran, quiet, told, reports⟩ := finish_egress_poll_ran (opens := fun _ => False)
    (timed := true) m.base.mtu run
  rw [frame]
  rw [clocked] at ran
  exact (at_.tcpRan (next := next.tcp) synced ran quiet told reports).arrivalMark false

/-- The clock the TCP table keeps is no part of the layer. -/
theorem public_finish_poll_law (p : PublicProfile) : PublicFinishPollLaw p := by
  intro before tick swept next run clocked m at_ synced
  unfold sockets.upper.SocketSet.finish_poll at run
  obtain ⟨frame, _, ran, quiet, told, reports⟩ := finish_egress_poll_ran (opens := fun _ => False)
    (timed := true) m.base.mtu run
  rw [frame]
  change TcpHostRan _ _ _ _ _ tick _ _ _ at ran
  rw [clocked] at ran
  exact (at_.tcpRan (next := next.tcp) synced ran quiet told reports).arrivalMark false

/-- The sweep leaves a reached state where TCP has the device MTU, whatever the clock of the TCP table. -/
theorem public_swept_reached {p : PublicProfile} {before : p.State} {swept : Bool} {next : p.Sockets}
    (run : sockets.upper.SocketSet.finish_egress_poll p.tcp p.udp before.sockets = ok (swept, next))
    {m : PublicModel p} (at_ : PublicPollAt p before m) (synced : PublicSynced p before m) :
    ∃ last : PublicModel p, last.base = m.base ∧ PublicPollAt p (before.withSockets next) last ∧
      PublicSynced p (before.withSockets next) last := by
  obtain ⟨frame, _, ran, -⟩ := finish_egress_poll_ran (opens := fun _ => False)
    (timed := true) m.base.mtu run
  obtain ⟨last, base, there, mtu⟩ := at_.tcpRanReached (next := next.tcp) synced ran
  rw [frame]
  exact ⟨last, base, PublicPollAt.arrivalMark there false, mtu⟩

#print axioms public_sweep_law
#print axioms public_finish_poll_law
#print axioms public_swept_reached

end StackGlue.Poll
