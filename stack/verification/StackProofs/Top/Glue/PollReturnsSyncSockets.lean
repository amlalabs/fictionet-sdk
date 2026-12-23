import StackProofs.Top.Glue.PollReturnsAsk
import StackProofs.Top.Glue.PollReturnsTcpHost
import StackProofs.Top.Glue.PollReturnsUdpDrain
import StackProofs.Top.Glue.PollNetTraceConcreteProfile
import StackProofs.Top.Glue.PollUdpConfiguredSizeStep
import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Effect.Stack.Addresses
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Stack.Sizes
import StackProofs.Effect.Stack.Sources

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
  udp : UdpTableReads p.udp.fictionet_layer_udpmemoryMemoryInst m.base.udpRows ss.udp.udp

theorem PublicReached.pollTables (reached : PublicReached p before m) : PollTables p m before.sockets :=
  ⟨reached.tcpLive, by obtain ⟨_, _, _, state⟩ := reached.udp.carrier.rows; exact state.body.reads⟩

private theorem udp_rows_ok (p : PublicProfile) :
    RowsOk p.udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst :=
  udpRowsOkOfLawful p.storage.udpLayer.rows

/-- TCP forgets which rows the layers below made wait, at the same history. -/
theorem tcp_unblocked_at_mtu {log events}
    (rel : TcpLayerTopJoin.OpenResolutionRelWithSettle p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer
      m.base.tcpCfg m.base.tcpKey m.base.cookieKey m.base.mtu (tcpAtMtu one.host m.base.mtu) log events) :
    ∃ next, fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
      p.tcp.fictionet_layer_tcpmemoryMemoryInst one.host = ok next ∧
      TcpLayerTopJoin.OpenResolutionRelWithSettle p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer
        m.base.tcpCfg m.base.tcpKey m.base.cookieKey m.base.mtu (tcpAtMtu next m.base.mtu) log events := by
  obtain ⟨next, run, after⟩ := TcpLayerTopJoin.tcp_meets_open_resolution_with_settle.unblocked rel
  suffices own : ∃ host, fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
      p.tcp.fictionet_layer_tcpmemoryMemoryInst one.host = ok host ∧ tcpAtMtu host m.base.mtu = next by
    obtain ⟨host, own, rfl⟩ := own
    exact ⟨host, own, after⟩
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
  let ⟨next, run, after⟩ := tcp_unblocked_at_mtu rel
  ⟨next, run, _, _, after⟩

theorem udp_unblock_returns {us : p.UdpTable} {n : Usize} (table : UdpTableReads UdpMem n us.udp) :
    ∃ next, sockets.udp.UdpSockets.unblock p.udp us = ok next ∧ UdpTableReads UdpMem n next.udp := by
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

private theorem check_sources_returns {u : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr} {n : Usize}
    (table : UdpTableReads UdpMem n u) :
    ∃ next, fictionet_layer_udp.Udp.check_sources UdpMem u = ok next ∧ UdpTableReads UdpMem n next := by
  obtain ⟨a, reads⟩ := table.addresses
  have metas := p.storage.udpLayer.metas
  have loop : ∀ (k : Nat) (at_ : Usize) (rows : p.Rows), n.val - at_.val = k → at_.val ≤ n.val →
      UdpTableReads UdpMem n { u with rows } →
      ∃ out, fictionet_layer_udp.Udp.check_sources_loop UdpMem rows (UdpEffect.source4Of u.source4 a) u.source6
        u.addresses n at_ = ok out ∧ UdpTableReads UdpMem n { u with rows := out } := by
    intro k
    induction k with
    | zero =>
      intro at_ rows left le table
      have stop : ¬ at_ < n := by scalar_tac
      exact ⟨rows, by rw [fictionet_layer_udp.Udp.check_sources_loop.eq_def, ite_eq_right stop], table⟩
    | succ k ih =>
      intro at_ rows left le table
      have more : at_ < n := by scalar_tac
      obtain ⟨at1, added, value⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      obtain ⟨o, back, acc⟩ := (udp_rows_ok p).law.agree rows at_
      rw [fictionet_layer_udp.Udp.check_sources_loop.eq_def, ite_eq_left more, acc.row_mut, Std.bind_ok]
      cases o with
      | none =>
        obtain ⟨out, rest, after⟩ := ih at1 (back none) (by scalar_tac) (by scalar_tac) (by
          rw [(udp_rows_ok p).none_back rows at_ back acc.row_mut]; exact table)
        exact ⟨out, by simp only [uncurry_apply_pair, added, Std.bind_ok, rest], after⟩
      | some sock =>
        obtain ⟨es, met, pay, view⟩ := table.views at_ sock (by scalar_tac) acc.row
        obtain ⟨sock', es', met', checked⟩ := UdpQueue.check_source_view _ _ _
          (UdpMem).coreconvertAsMutSelf_PayloadSliceU8Inst _ (Lawful.of_chain metas) sock view
          (UdpEffect.source4Of u.source4 a) u.source6 u.addresses a reads
        have wrote := (udp_rows_ok p).law.write rows at_ sock back acc.row_mut sock'
        obtain ⟨out, rest, after⟩ := ih at1 (back (some sock')) (by scalar_tac) (by scalar_tac)
          ⟨wrote.count.trans table.count, fun j sk lt row => by
            by_cases here : j = at_
            · subst here
              obtain rfl := Option.some.inj (Library.ok_inj ((((wrote.rows j).trans (ite_eq_left rfl)).symm).trans row))
              exact ⟨_, _, _, checked.view⟩
            · exact table.views j sk lt ((((wrote.rows j).trans (ite_eq_right here)).symm).trans row),
            table.addresses, table.bootstrap⟩
        exact ⟨out, by simp only [uncurry_apply_pair, checked.call, added, Std.bind_ok, rest], after⟩
  obtain ⟨out, run, after⟩ := loop n.val 0#usize u.rows (by simp) (by simp) table
  refine ⟨{ u with rows := out, source4 := UdpEffect.source4Of u.source4 a }, ?_,
    after.count, after.views, after.addresses, after.bootstrap⟩
  unfold fictionet_layer_udp.Udp.check_sources
  simp only [UdpEffect.source4_of_eq reads, show fictionet_core.layer.Rows.count _ u.rows = ok n from table.count, run,
    Std.bind_ok]

private theorem set_sizes_returns {us : p.UdpTable} {n : Usize} (table : UdpTableReads UdpMem n us.udp)
    (size4 size6 : Usize) (now : U64) :
    ∃ next, sockets.udp.UdpSockets.set_sizes p.udp us size4 size6 now = ok next ∧ UdpTableReads UdpMem n next.udp := by
  obtain ⟨_, first, pulls1, table1, free1⟩ := udp_send_error_drain_returns (udp_rows_ok p) now table
  obtain ⟨sized, sizes, table2⟩ : ∃ sized, fictionet_layer_udp.Udp.set_sizes UdpMem first size4 size6 = ok sized ∧
      UdpTableReads UdpMem n sized := by
    unfold fictionet_layer_udp.Udp.set_sizes
    simp only [free1, core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
    obtain ⟨sized, run, scanned⟩ := udp_drop_unfit_returns (udp_rows_ok p)
      (u := { first with size4_max := size4, size6_max := size6, send_error := none })
      ⟨table1.count, table1.views, table1.addresses, table1.bootstrap⟩ rfl
    exact ⟨sized, run, scanned.table⟩
  obtain ⟨mid, out0, _, after1, loop0, set0, _⟩ := set_sizes_loops_of_pulls p.storage.udpEntries pulls1 us rfl
  obtain ⟨_, last, pulls2, table3, _⟩ := udp_send_error_drain_returns (udp_rows_ok p) now table2
  obtain ⟨max4, limits4⟩ := StackGlue.Poll.payload_max_returns size4 fictionet_layer_udp.LENGTH4_MAX
  obtain ⟨max6, limits6⟩ := StackGlue.Poll.payload_max_returns size6 fictionet_layer_udp.LENGTH6_MAX
  obtain ⟨next, _, out1, after2, _, _, loop1, set1⟩ := set_sizes_loops_of_pulls p.storage.udpEntries pulls2
    { mid with udp := sized, payload4_max := max4, payload6_max := max6 } rfl
  refine ⟨next, ?_, by rw [after2.udp_eq]; exact table3⟩
  rw [set_sizes_eq, loop0, Std.bind_ok, set0, after1.udp_eq, sizes, Std.bind_ok, limits4, Std.bind_ok, limits6,
    Std.bind_ok, loop1, Std.bind_ok, set1]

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

/-- The sync of a changed interface. The poll that does it starts from the tables it leaves. -/
theorem PollTables.sync_sockets_slow {ss : p.Sockets} (tables : PollTables p m ss) (set : AddressesSet p) (s : p.Iface) :
    ∃ next, iface.InterfaceOf.sync_sockets_slow p.tcp p.udp s ss = ok next ∧ PollTables p m next := by
  obtain ⟨kept, keeps⟩ := set ss.udp.udp.addresses s.stack.addresses
  obtain ⟨sized, sizes, table1⟩ := set_sizes_returns (p := p) (n := m.base.udpRows)
    (us := { ss.udp with
      udp := { ss.udp.udp with
        source4 := s.stack.sources.1, source6 := s.stack.sources.2, addresses := kept } })
    ⟨tables.udp.count, tables.udp.views, ⟨_, p.storage.setAddresses _ _ _ keeps⟩, tables.udp.bootstrap⟩
    s.stack.sizes.1 s.stack.sizes.2 s.stack.last_now
  obtain ⟨checked, checks, table2⟩ := check_sources_returns table1
  obtain ⟨flag, flags⟩ := has_ipv4_bootstrap_returns (p := p) { ss with
    tcp := { ss.tcp with host := { ss.tcp.host with device_mtu := s.cx.device_ip_mtu } },
    udp := { sized with udp := checked } }
  obtain ⟨generation, generations⟩ := aux_gen_set_returns s.stack.config_gen flag
  obtain ⟨next, unblocks, after⟩ := PollTables.unblocked (p := p) (m := m) (ss := { ss with
    tcp := { ss.tcp with host := { ss.tcp.host with device_mtu := s.cx.device_ip_mtu } },
    udp := { sized with udp := checked }, config_gen := generation }) ⟨tables.tcp, table2⟩
  refine ⟨next, ?_, after⟩
  unfold iface.InterfaceOf.sync_sockets_slow fictionet_layer_tcp.Tcp.set_device_mtu
  simp only [StackEffect.sources_eq, StackEffect.sizes_eq, StackEffect.last_now_eq, StackEffect.addresses_eq, StackEffect.config_gen_eq]
  simp only [Std.bind_ok, keeps]
  rw [show s.stack.sources = (s.stack.sources.1, s.stack.sources.2) from rfl,
    show s.stack.sizes = (s.stack.sizes.1, s.stack.sizes.2) from rfl]
  simp only [Std.bind_ok, uncurry_apply_pair, sizes, checks, flags, generations, unblocks]

theorem PublicReached.syncSockets_returns (reached : PublicReached p before m) (set : AddressesSet p) :
    (PublicAsk.syncSockets : PublicAsk p).Returns before := by
  change ∃ next, iface.InterfaceOf.sync_sockets p.tcp p.udp before.ifaceState before.sockets = ok next
  unfold iface.InterfaceOf.sync_sockets
  simp only [StackEffect.config_gen_eq]
  obtain ⟨needs, asks⟩ := needs_config_sync_returns before.sockets.config_gen before.ifaceState.stack.config_gen
  simp only [asks, Std.bind_ok]
  split
  · obtain ⟨next, run, _⟩ := reached.pollTables.sync_sockets_slow set before.ifaceState
    exact ⟨next, run⟩
  · exact ⟨_, rfl⟩

#print axioms tcp_unblocked_at_mtu
#print axioms PollTables.sync_sockets_slow
#print axioms PublicReached.syncSockets_returns

end StackGlue.Poll
