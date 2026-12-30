import StackProofs.Top.Glue.PollPublicPollJoinSocketsRan
import StackProofs.Top.Glue.PollPublicPollJoinRun

/-! # A poll step in which UDP talks to its sockets alone -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerTop Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {model : PublicModel p}

/-- The step of the model when UDP went on by items that stay above it. IP is not called. `heard` says what
tells of a report among the items, and `errors` that the entries hold the errors among them. -/
theorem PublicPollAt.udpRan {next : p.UdpTable} (at_ : PublicPollAt p before model)
    (synced : PublicSynced p (before.withUdp next) model ∨
      before.sockets.config_gen &&& ~~~9223372036854775808#u64 = 0#u64) {items : List PublicUdpHistoryItem} (above : ∀ e ∈ items, EvAboveOnly e)
    {history : PublicSourceHistory} {log : PublicUdpLog} {accepted : List PublicUdpOrdinalEntry}
    {ends : List (Nat × UdpOutcome)} {owing : Option Nat} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (since : PublicUdpAt model next.udp items history log accepted ends owing q tagged) {ordinary : List RetainedUdpEvent}
    (ran : history.ordinary = model.udp.ordinary ++ ordinary) (table : UdpSocketOccupiedTable p.udp next model.udpRows)
    (rooms : UdpRoomsMade p.udp next) (queues : UdpSizesKept before.sockets.udp next)
    {told : Prop} (heard : SocketsMarked before.sockets ∨ (∃ t, .up t ∈ items) → told)
    (errors : UdpErrorsKept model.base.mtu.val before.sockets.udp next items) :
    PublicPollRan (told := told) p before (before.withUdp next) model (PublicNoDevice before (before.withUdp next))
      (fun last => PublicBookStill model last ∧ PublicTransportsLogged model last [] [] ordinary log) := by
  obtain ⟨_, logged, noSend, crossing, ledger, owes, written, lookups, st, ordinals, ledgerKept, noUdpCall⟩ := since
  have shown : PublicObservation.udps (p := p)
      (ordinary.map .udpStep ++ log.map .udp ++ ends.map fun e => .udpEnded e.1 e.2) = log := by
    simp [PublicObservation.udps, List.filterMap_map]
  have noTcp : PublicObservation.tcps (p := p)
      (ordinary.map .udpStep ++ log.map .udp ++ ends.map fun e => .udpEnded e.1 e.2) = [] := by
    simp [PublicObservation.tcps, List.filterMap_map]
  have noSteps : PublicObservation.tcpSteps (p := p)
      (ordinary.map .udpStep ++ log.map .udp ++ ends.map fun e => .udpEnded e.1 e.2) = [] := by
    simp [PublicObservation.tcpSteps, List.filterMap_map]
  have quiet : PublicPollQuiet (told := told) before (before.withUdp next)
      (ordinary.map .udpStep ++ log.map .udp ++ ends.map fun e => .udpEnded e.1 e.2) model.udp.log.sends :=
    .of_normal rfl rfl (by simp [PublicObservation.ipSteps, List.filterMap_map])
      (by simp [PublicObservation.linkSteps, List.filterMap_map])
      ⟨items, by rwa [shown]⟩ (by rw [noTcp]; exact List.forall_mem_nil _) (by rwa [shown]) (by rwa [shown])
      (fun h => heard (h.imp_right fun loud => by_contra fun silent => loud
        ⟨by rw [noTcp]; rfl, by rw [noTcp]; exact List.forall_mem_nil _,
          fun t here => silent ⟨t, crossing.model_mem (by rwa [shown] at here)⟩⟩))
  refine ⟨{ model with udp := history, accepted := accepted, ended := model.ended ++ ends },
    ordinary.map .udpStep ++ log.map .udp ++ ends.map (fun e => .udpEnded e.1 e.2), ?_, ⟨?_, rfl⟩, ?_, ?_, ?_, ?_, rfl,
    ⟨quiet, .of_entries rfl noTcp, ⟨items, by rwa [shown], errors⟩, noSteps ▸ .of_none, noSteps ▸ .same rfl⟩,
    .same rfl rfl rfl rfl, at_.of_same_link rfl rfl rfl { at_.lower with } at_.tcp ?_ ?_ synced,
      .same, rfl, rfl,
      (List.append_nil _).symm, (List.append_nil _).symm, ran, logged⟩
  · constructor <;> try first | exact ledgerKept | exact UdpRowsMade.same
    all_goals simp [ran, logged, PublicObservation.linkSteps, PublicObservation.links, PublicObservation.ipSteps,
      PublicObservation.ips, PublicObservation.tcpSteps, PublicObservation.tcps, PublicObservation.udpSteps,
      PublicObservation.udps, PublicObservation.udpEnds, List.filterMap_map]
  · simp [PublicObservation.device, List.filterMap_map]
  · simp [PublicObservation.links, PublicObservation.deviceLinkFrames, List.filterMap_map, linkDeviceFrames]
  · intro _ here; simp at here
  · intro _ here; simp [PublicObservation.framesRead, List.filterMap_map] at here
  · intro _ here; simp [PublicObservation.framesOverLimit, List.filterMap_map] at here
  · have rows : history.OnRows p.udp model.base.udpCfg model.base.udpFacts model.udpRows
        { before.sockets with udp := next } := ⟨lookups, q, tagged, st⟩
    exact ⟨rows.carrier table ordinals.source_positions, ⟨q, tagged, st, ordinals⟩, ⟨owing, ledger, owes⟩, rooms,
      queues.queues at_.udp.queues, ledgerKept.order at_.udp.order⟩
  · obtain ⟨lower, ip, tcp, _, stays, crossed, H, old, before_, linked, merge, answered⟩ := at_.crossed
    refine ⟨lower, ip, tcp, st.kept.toKept, stays, crossed ++ items, _, ?_, at_.endsRead logged ordinals before_ written, ?_,
      .second items merge ?_ ?_,
      answered.on_second (above_only_lifted above _ _ _ _ _ _)⟩
    · change PublicUdpCrossing [] history.log _
      rw [logged]; exact old.append crossing
    · constructor
      · rw [linked.1, came_append, (above_only_lifted above _ _ _ _ _ _).1, List.append_nil]
      · rw [linked.2, downs_append, (above_only_lifted above _ _ _ _ _ _).2, List.append_nil]
    · intro b here; rw [(above_only_below above).1] at here; cases here
    · exact (above_only_below above).2

/-- The same where the transports hold what the interface's MTU gives: they still do. -/
theorem PublicPollAt.udpStep {next : p.UdpTable} (at_ : PublicPollAt p before model)
    (synced : PublicSynced p (before.withUdp next) model) {items : List PublicUdpHistoryItem} (above : ∀ e ∈ items, EvAboveOnly e)
    {history : PublicSourceHistory} {log : PublicUdpLog} {accepted : List PublicUdpOrdinalEntry}
    {ends : List (Nat × UdpOutcome)} {owing : Option Nat} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (since : PublicUdpAt model next.udp items history log accepted ends owing q tagged) {ordinary : List RetainedUdpEvent}
    (ran : history.ordinary = model.udp.ordinary ++ ordinary) (table : UdpSocketOccupiedTable p.udp next model.udpRows)
    (rooms : UdpRoomsMade p.udp next) (queues : UdpSizesKept before.sockets.udp next)
    {told : Prop} (heard : SocketsMarked before.sockets ∨ (∃ t, .up t ∈ items) → told)
    (errors : UdpErrorsKept model.base.mtu.val before.sockets.udp next items) :
    PublicPollRan (told := told) p before (before.withUdp next) model (PublicNoDevice before (before.withUdp next))
      (fun last => PublicSynced p (before.withUdp next) last ∧ PublicBookStill model last ∧
        PublicTransportsLogged model last [] [] ordinary log) :=
  (at_.udpRan (.inl synced) above since ran table rooms queues heard errors).weaken (fun _ h => h) fun _ base _ h =>
    ⟨by unfold PublicSynced; rw [base]; exact synced, h⟩

#print axioms PublicPollAt.udpRan
#print axioms PublicPollAt.udpStep

end StackGlue.Poll
