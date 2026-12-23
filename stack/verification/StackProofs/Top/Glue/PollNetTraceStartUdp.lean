import StackProofs.Top.Glue.PollPublicUdpLifecycleHandlesCore
import StackProofs.Top.Glue.PollPublicUdpLifecycleOccupancyBridge
import StackProofs.Top.Glue.PollUdpRetainedBundleState
import UdpLayer.Top.NewConfig

/-! The initial UDP history and the actual populated and free rows. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE UM UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Mem" => udp.fictionet_layer_udpmemoryMemoryInst

/-- Both native constructors produce the empty UDP history at the physical row
count, with all facade entries free. Each present row's checks are unchecked. -/
theorem initial_socket_set_udp_history
    (rows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {cfg : memory.Config} {host : memory.HostConfig} {arenas : memory.Arenas UM U P Rows Addr}
    {tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpHost : Udp UM U P Rows Addr} {udpEntries : UE}
    {id : U32} {caps : sockets.Capacities} {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (newUdp : Udp.new Mem cfg host arenas = ok (some udpHost))
    (newSockets : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpHost, udpEntries) caps =
      ok (.Ok ss)) :
    ∃ c capacity facts run,
      LayerFactsOf c facts ∧ UdpNewMade Mem cfg host arenas ss.udp.udp c facts ∧
      ss.udp.count = 0#usize ∧ UdpSocketOccupiedTable udp ss.udp capacity ∧
      RetainedUdpBundleState Mem c facts capacity ss.udp.udp [] [] run [] ∧
      ∀ i sock, (udpRowsOf udp).row ss.udp.udp.rows i = ok (some sock) →
        sock.checked4 = .Unchecked ∧ sock.checked6 = .Unchecked ∧ sock.bootstrap = .Off ∧ sock.tx.len = 0#usize := by
  have fields := socket_set_new_fields newSockets
  have returnedUdp : Udp.new Mem cfg host arenas = ok (some ss.udp.udp) := by
    rw [fields.udpLayerEq]
    exact newUdp
  obtain ⟨c, n, facts, madeFacts, modelFacts, _, slots, run, tagged, cold⟩ :=
    retainedUdpBundleRel_of_new Mem rows cfg host arenas ss.udp.udp returnedUdp
  obtain ⟨asMade, tagsEmpty⟩ : run.live = none ∧ tagged = [] := by
    have history := cold.run
    generalize equation : ([] : List RetainedUdpEvent) = trace at history
    cases history with
    | nil initial =>
      have pending : run.res.pending = [] := by rw [initial.2]
      exact ⟨by rw [initial.2], List.eq_nil_of_map_eq_nil (cold.body.queueMap.trans pending)⟩
    | snoc _ _ =>
      exact (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) equation.symm).elim
  subst tagged
  obtain ⟨capacity, occupied⟩ := (udpSocketTableInv_of_new rows entries newUdp newSockets).1.to_occupied
  have sameCapacity := Library.ok_inj (occupied.rowCount.symm.trans cold.body.count)
  subst capacity
  obtain ⟨_, _, _, _, resetCount, count, reset⟩ := udp_new_initial_rows rows returnedUdp
  have sameResetCount := Library.ok_inj (count.symm.trans cold.body.count)
  subst resetCount
  have body := cold.body
  rw [asMade] at body
  have made := (udp_new_made_of_config Mem returnedUdp madeFacts modelFacts slots body.config body.ephemeral.1
    body.bootstrapMode).2
  refine ⟨c, n, facts, run, modelFacts, made, fields.udpCount, occupied, cold, ?_⟩
  intro i sock read
  by_cases inside : i.val < n.val
  · obtain ⟨_, _, rfl⟩ := reset i sock inside read
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [rows.2.2.1 _ _ _ count (Nat.le_of_not_gt inside)] at read
    cases Library.ok_inj read

#print axioms initial_socket_set_udp_history

end StackGlue.Poll
