import StackProofs.Top.Glue.PollPublicUdpLifecycleHandlesCore
import StackProofs.Top.Glue.PollPublicUdpLifecycleOccupancyBridge
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryState
import UdpLayer.Lemmas.Sim.Prepare
import UdpLayer.Step.New
import UdpLayer.Top.NewFacts
import UdpLayer.Top.RowsOk

/-! # UDP's history, and its rows, when the network is made -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- UDP as `Udp::new` makes it, where no row has checked its source: nothing called and nothing queued. -/
theorem publicSourceState_of_new {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {cfg : memory.Config} {host : memory.HostConfig} {arenas : memory.Arenas UM U P Rows Addr}
    {u : Udp UM U P Rows Addr} (new : Udp.new mem cfg host arenas = ok (some u))
    (fresh : ∀ i sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some sock) →
      sock.checked4 = .Unchecked ∧ sock.checked6 = .Unchecked ∧ sock.bootstrap = .Off) :
    ∃ n, PublicSourceState mem (udpNewCfg mem cfg host arenas u) (udpNewFacts mem cfg host arenas) n u [] []
      { res := { udp := { host := { ports := [] } } } } [] [] none := by
  have made := udp_new_made mem cfg host arenas u new
  have facts := made.layerFacts
  obtain ⟨n, _, sim, _⟩ := new_sim mem (udpRowsOkOfLawful rows) cfg host arenas u made.boot new
  change Sim mem (udpNewCfg mem cfg host arenas u) u _ [] n at sim
  obtain ⟨sends, bound, free, all⟩ := sim.rows
  have coherent : (udpNewFacts mem cfg host arenas).Coherent :=
    factsCoherent_of_cfg made.cfgOk _ facts.settings facts.send_buffer facts.max_send_options facts.host_addresses
      facts.send_tunnel_ports facts.local_fragmentation facts.send_facts facts.host
      (by rw [facts.ephemeral]; exact ephemeralFacts_permitted)
      (fun k ports req => by rw [facts.ephemeral, facts.ephemeral_draw]; exact ephemeralDrawOf_valid _ k ports req)
  have start : Rfc.Runs (udpConfiguredInit (udpNewFacts mem cfg host arenas))
      (RetainedUdpEvent.step (udpNewFacts mem cfg host arenas) (udpNewCfg mem cfg host arenas u)) []
      { res := { udp := { host := { ports := [] } } } } := .nil ⟨coherent, rfl⟩
  refine ⟨n, start, ⟨⟨⟨_, start⟩, rfl, rfl, .nil, .nil⟩, rfl⟩, ?_, fun _ _ _ no => (nomatch no),
    fun _ _ no => (nomatch no), fun i sock read => ?_⟩
  · exact {
      config := sim.config, bootstrapMode := sim.bootstrapMode, ephemeral := sim.ephemeral, count := sim.count
      slots := sim.slots, ports := sim.ports, nodup := sim.nodup, apart := sim.apart, heldPorts := sim.heldPorts
      report := sim.errs, sentBound := sim.sentBound, perm := by simp, far := sim.far, boot := sim.boot
      agrees := rfl, queueMap := rfl, ordered := .nil, queuedPhase := by simp, present := by simp
      emptyRow := fun i inside read => ⟨rfl, (free i inside read).2⟩
      fifo := fun i sock inside read => by
        obtain ⟨handle, rx, es, met, pay, tx⟩ := bound i sock inside read
        have empty := tx.sends
        rw [List.flatMap_eq_nil_iff.mp all.eq_nil i.val (List.mem_range.mpr inside)] at empty
        cases empty
        exact ⟨handle, rx, [], met, pay, tx.view, tx.cap, by simp, .nil, by simp [publicOrdinaryFrom], trivial⟩
      tagPresent := by simp, waits := by simp }
  · obtain ⟨check4, check6, off⟩ := fresh i sock read
    refine ⟨fun on => (nomatch off.symm.trans on), ?_⟩
    split
    · exact ⟨.inl check4, .inl check6⟩
    · exact ⟨.inl check4, check6⟩
    · exact ⟨check4, .inl check6⟩

variable {TM TE UM UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Mem" => udp.fictionet_layer_udpmemoryMemoryInst

/-- Both native constructors make the empty UDP history at the physical row count, with every facade
entry free. No row has checked its source, and none has a datagram to send. -/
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
    ∃ capacity, UdpSocketOccupiedTable udp ss.udp capacity ∧
      PublicSourceState Mem (udpNewCfg Mem cfg host arenas udpHost) (udpNewFacts Mem cfg host arenas) capacity
        ss.udp.udp [] [] { res := { udp := { host := { ports := [] } } } } [] [] none ∧
      ∀ i sock, (udpRowsOf udp).row ss.udp.udp.rows i = ok (some sock) → sock.tx.len = 0#usize := by
  rw [(socket_set_new_fields newSockets).udpLayerEq]
  obtain ⟨capacity, occupied⟩ := (udpSocketTableInv_of_new rows entries newUdp newSockets).1.to_occupied
  obtain ⟨_, _, _, _, resetCount, count, reset⟩ := udp_new_initial_rows rows newUdp
  have fresh : ∀ i sock, (udpRowsOf udp).row udpHost.rows i = ok (some sock) →
      (sock.checked4 = .Unchecked ∧ sock.checked6 = .Unchecked ∧ sock.bootstrap = .Off) ∧ sock.tx.len = 0#usize := by
    intro i sock read
    obtain ⟨_, _, rfl⟩ := reset i sock ((udpRowsOkOfLawful rows).inside count read) read
    exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨n, state⟩ := publicSourceState_of_new rows newUdp fun i sock read => (fresh i sock read).1
  have counted := occupied.rowCount
  rw [(socket_set_new_fields newSockets).udpLayerEq] at counted
  obtain rfl := Library.ok_inj (counted.symm.trans state.body.count)
  exact ⟨capacity, occupied, state, fun i sock read => (fresh i sock read).2⟩

#print axioms publicSourceState_of_new
#print axioms initial_socket_set_udp_history

end StackGlue.Poll
