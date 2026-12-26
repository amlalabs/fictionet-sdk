import StackProofs.Top.Glue.PollReturnsAsk
import StackProofs.Top.Glue.PollReturnsTcpHost
import StackProofs.Top.Glue.PollReturnsUdpDrain
import StackProofs.Top.Glue.PollNetTraceConcreteProfile
import StackProofs.Top.Glue.SocketSync

/-! # `sync_sockets` returns

It gives the sockets the interface's addresses, sizes and device MTU. It is also the first thing a
poll does when the interface changed, so `PollTables` says what it needs of the two tables, and
that they have it again after it.

The address list goes through the caller's memory, `UdpMemory::set_addresses`. `AddressesSet`
says that this returns. Both storage forms of the repository have it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- The caller's memory takes a list of addresses. -/
def AddressesSet (p : PublicProfile) : Prop := ∀ old new, ∃ kept, p.udp.set_addresses old new = ok kept

theorem addressesSet_owned {D : Type} (R MB : Usize) (driver : device.Device D) (boot : fictionet_layer_udp.Bootstrap) :
    AddressesSet (.owned R MB driver boot) := fun _ new => ⟨new, rfl⟩

theorem addressesSet_borrowed {D : Type} (R MB : Usize) (driver : device.Device D)
    (boot : fictionet_layer_udp.Bootstrap) : AddressesSet (.borrowed R MB driver boot) := fun _ new => ⟨new, rfl⟩

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {one : p.TcpTable}

local notation "UdpMem" => p.udp.fictionet_layer_udpmemoryMemoryInst

/-- What the native calls of a poll read of the two tables. -/
structure PollTables (p : PublicProfile) (m : PublicModel p) (ss : p.Sockets) : Prop where
  tcp : TcpTableLive p m ss.tcp
  udp : UdpLayerTop.TableReads p.udp.fictionet_layer_udpmemoryMemoryInst m.base.udpRows ss.udp.udp

theorem PublicReached.pollTables (reached : PublicReached p before m) : PollTables p m before.sockets :=
  ⟨reached.tcpLive, by obtain ⟨_, _, _, state⟩ := reached.udp.carrier.rows; exact state.body.reads⟩

private theorem udp_rows_ok (p : PublicProfile) :
    RowsOk p.udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst :=
  udpRowsOkOfLawful p.storage.udpLayer.rows

/-- TCP forgets which rows the layers below made wait, at the same history, whatever device
MTU the host holds. -/
theorem tcp_unblocked_at_mtu {log events}
    (rel : TcpLayerTopJoin.OpenResolutionRelWithSettle p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer
      m.base.tcpCfg m.base.tcpKey m.base.cookieKey m.base.mtu (tcpAtMtu one.host m.base.mtu) log events) :
    ∃ next, fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
      p.tcp.fictionet_layer_tcpmemoryMemoryInst one.host = ok next ∧
      (tcpLayer p.tcp.fictionet_layer_tcpmemoryMemoryInst).unblocked (tcpAtMtu one.host m.base.mtu) =
        ok (tcpAtMtu next m.base.mtu) ∧
      TcpLayerTopJoin.OpenResolutionRelWithSettle p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer
        m.base.tcpCfg m.base.tcpKey m.base.cookieKey m.base.mtu (tcpAtMtu next m.base.mtu) log events := by
  obtain ⟨next, run, after⟩ := TcpLayerTopJoin.tcp_meets_open_resolution_with_settle.unblocked rel
  suffices own : ∃ host, fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
      p.tcp.fictionet_layer_tcpmemoryMemoryInst one.host = ok host ∧ tcpAtMtu host m.base.mtu = next by
    obtain ⟨host, own, rfl⟩ := own
    exact ⟨host, own, run, after⟩
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
    p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu one.host m.base.mtu) = ok next at run
  unfold fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
    fictionet_layer_tcp.Tcp.clear_deferred at run ⊢
  dsimp only [tcpAtMtu] at run
  simp only [lift, Std.bind_ok] at run ⊢
  split at run
  · rename_i marked
    rw [ite_eq_left marked]
    split at run
    · rename_i waits
      rw [ite_eq_left waits]
      obtain ⟨count, counts, run⟩ := Library.bind_ok_inv run
      obtain ⟨rows, loop, run⟩ := Library.bind_ok_inv run
      rw [counts, Std.bind_ok, loop, Std.bind_ok]
      exact ⟨_, rfl, Library.ok_inj run⟩
    · rename_i waits
      rw [ite_eq_right waits]
      exact ⟨_, rfl, Library.ok_inj run⟩
  · rename_i marked
    rw [ite_eq_right marked]
    exact ⟨_, rfl, Library.ok_inj run⟩

/-- TCP forgets which rows the layers below made wait. -/
theorem TcpTableLive.unblocked (live : TcpTableLive p m one) :
    ∃ next, fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
      p.tcp.fictionet_layer_tcpmemoryMemoryInst one.host = ok next ∧ TcpTableLive p m { one with host := next } :=
  let ⟨_, _, rel⟩ := live
  let ⟨next, run, _, after⟩ := tcp_unblocked_at_mtu rel
  ⟨next, run, _, _, after⟩

theorem udp_unblock_returns {us : p.UdpTable} {n : Usize} (table : UdpLayerTop.TableReads UdpMem n us.udp) :
    ∃ next, sockets.udp.UdpSockets.unblock p.udp us = ok next ∧ UdpLayerTop.TableReads UdpMem n next.udp := by
  unfold sockets.udp.UdpSockets.unblock sockets.udp.UdpSockets.unblock_cold
  split
  · rename_i waits
    obtain ⟨rows, cleared⟩ := clear_deferred_loop_spec UdpMem (udp_rows_ok p) n n.val 0#usize us.udp.rows (by simp)
      (by simp) table.count
    refine ⟨{ us with udp := { us.udp with rows, deferred_at := core.num.U64.MAX } }, ?_,
      ⟨cleared.row_count, fun i sock inside read => ?_, table.addresses, table.bootstrap⟩⟩
    · unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
        fictionet_layer_udp.Udp.clear_deferred
      simp only [waits, ↓reduceIte, show fictionet_core.layer.Rows.count _ us.udp.rows = ok n from table.count,
        cleared.loop, Std.bind_ok]
    · obtain ⟨o, _, acc⟩ := (udp_rows_ok p).law.agree us.udp.rows i
      obtain ⟨none_, some_⟩ := cleared.after i (by simp) inside
      cases o with
      | none => cases Library.ok_inj ((none_ acc.row).symm.trans read)
      | some old =>
        obtain rfl := Option.some.inj (Library.ok_inj ((some_ old acc.row).symm.trans read))
        exact table.views i old inside acc.row
  · exact ⟨us, rfl, table⟩

private theorem aux_bit : ∃ bit, AUX_GEN_BIT = ok bit := by
  unfold AUX_GEN_BIT
  obtain ⟨_, shifts, _, _⟩ := Library.ok_of_spec
    (U64.ShiftLeft_IScalar_spec (x := 1#u64) (y := 63#i32) (by decide) (by decide))
  exact ⟨_, shifts⟩

theorem needs_config_sync_returns (mine theirs : U64) : ∃ needs, facade.needs_config_sync mine theirs = ok needs := by
  obtain ⟨_, bit⟩ := aux_bit
  unfold facade.needs_config_sync
  simp only [bit, lift, Std.bind_ok]
  exact ⟨_, rfl⟩

theorem has_ipv4_bootstrap_returns (ss : p.Sockets) :
    ∃ has, sockets.upper.SocketSet.has_ipv4_bootstrap p.tcp p.udp ss = ok has := by
  obtain ⟨_, bit⟩ := aux_bit
  unfold sockets.upper.SocketSet.has_ipv4_bootstrap facade.has_aux_flag
  simp only [bit, lift, Std.bind_ok]
  exact ⟨_, rfl⟩

theorem aux_gen_set_returns (generation : U64) (has : Bool) : ∃ next, facade.aux_gen_set generation has = ok next := by
  obtain ⟨_, bit⟩ := aux_bit
  unfold facade.aux_gen_set
  simp only [bit, lift, Std.bind_ok]
  split <;> exact ⟨_, rfl⟩

theorem PollTables.unblocked {ss : p.Sockets} (tables : PollTables p m ss) :
    ∃ next, sockets.upper.SocketSet.unblocked_cold p.tcp p.udp ss = ok next ∧ PollTables p m next := by
  obtain ⟨host, clears, live⟩ := tables.tcp.unblocked
  obtain ⟨us, unblocks, table⟩ := udp_unblock_returns tables.udp
  unfold sockets.upper.SocketSet.unblocked_cold sockets.tcp.TcpSockets.mark_input
  simp only [Std.bind_ok, clears, unblocks]
  exact ⟨_, rfl, live.of_host rfl, table⟩

/-- UDP takes the settings of an interface. -/
theorem copy_to_udp_returns {us : p.UdpTable} (table : UdpLayerTop.TableReads UdpMem m.base.udpRows us.udp) (set : AddressesSet p)
    (s : p.Iface) : ∃ next, iface.InterfaceOf.copy_to_udp p.udp s us s.stack.sources s.stack.addresses = ok next ∧
      UdpLayerTop.TableReads UdpMem m.base.udpRows next.udp := by
  obtain ⟨kept, keeps⟩ := set us.udp.addresses s.stack.addresses
  obtain ⟨checked, checks, after⟩ := UdpLayerTop.udp_check_sources_reads p.storage.udpLayer.metas p.storage.udpLayer.rows
    (n := m.base.udpRows) (s := syncedUdp s us.udp kept)
    ⟨table.count, table.views, ⟨_, p.storage.setAddresses _ _ _ keeps⟩, table.bootstrap⟩
  exact ⟨_, copy_to_udp_iff.2 ⟨kept, checked, keeps, checks, rfl⟩, after⟩

/-- The sync of a changed interface. The poll that does it starts from the tables it leaves. -/
theorem PollTables.sync_sockets_slow {ss : p.Sockets} (tables : PollTables p m ss) (set : AddressesSet p) (s : p.Iface) :
    ∃ next, iface.InterfaceOf.sync_sockets_slow p.tcp p.udp s ss = ok next ∧ PollTables p m next := by
  obtain ⟨_, copy, table⟩ := copy_to_udp_returns tables.udp set s
  obtain ⟨kept, checked, keeps, checks, rfl⟩ := copy_to_udp_iff.1 copy
  obtain ⟨flag, flags⟩ := has_ipv4_bootstrap_returns ss
  obtain ⟨generation, generations⟩ := aux_gen_set_returns s.stack.config_gen flag
  obtain ⟨next, unblocks, after⟩ := PollTables.unblocked (p := p) (m := m) (ss := { ss with
    tcp := { ss.tcp with host := { ss.tcp.host with device_mtu := s.cx.device_ip_mtu } }
    udp := { ss.udp with udp := checked }
    config_gen := generation }) ⟨tables.tcp, table⟩
  exact ⟨next, sync_sockets_slow_iff.2 ⟨kept, checked, flag, generation,
    { stored := keeps, checks
      flag := flags, keeps := generations, unblocked := unblocks }⟩, after⟩

theorem PollTables.sync_sockets {ss : p.Sockets} (tables : PollTables p m ss) (set : AddressesSet p) (s : p.Iface) :
    ∃ next, iface.InterfaceOf.sync_sockets p.tcp p.udp s ss = ok next := by
  unfold iface.InterfaceOf.sync_sockets
  obtain ⟨needs, asks⟩ := needs_config_sync_returns ss.config_gen s.stack.config_gen
  simp only [StackEffect.config_gen_eq, asks, Std.bind_ok]
  split
  · obtain ⟨next, run, _⟩ := tables.sync_sockets_slow set s
    exact ⟨next, run⟩
  · exact ⟨_, rfl⟩

theorem PublicReached.syncSockets_returns (reached : PublicReached p before m) (set : AddressesSet p) :
    (PublicAsk.syncSockets : PublicAsk p).Returns before :=
  reached.pollTables.sync_sockets set before.ifaceState

#print axioms tcp_unblocked_at_mtu
#print axioms PollTables.sync_sockets_slow
#print axioms PublicReached.syncSockets_returns

end StackGlue.Poll
