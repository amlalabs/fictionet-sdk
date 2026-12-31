import StackProofs.Top.Glue.PollPublicTcpLoopbackShown
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeOpen

/-! # Native listen and connect on the three-slot bare-IP loopback fixture -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}
  {im : _root_.Ip.Calls.IpMemory} {ipArenas : im.Arenas}

namespace StackGlue.Poll

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem vec_read {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.Insts.CoreConvertAsRefSlice α).as_ref v = ok v.slice := rfl

private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- Native listen/connect state with the original third TCP arena slot still closed
and its entry still free. -/
structure BareIpLoopbackTcpThreeOpenedState
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    (f : BareIpLoopbackTcpThreeFixture arenas ipArenas sources ports ipv4Ids stamp id tcpKey udpKey)
    (serverPort clientPort : U16) where
  ssListen : AppVecSockets
  ssConnect : AppVecSockets
  listenRow : LoopbackTcpRow
  synSentRow : LoopbackTcpRow
  listenCall : ownedTcpListen f.ss2 f.server ⟨none, serverPort⟩ = ok (.Ok (), ssListen)
  connectCall : ownedTcpConnect ssListen f.client f.iface1
    ⟨loopbackIpv4Addr, serverPort⟩ ⟨some loopbackIpv4Addr, clientPort⟩ =
    ok (.Ok (), ssConnect, f.iface1)
  rowsEq : ssConnect.tcp.host.rows = loopbackThreeTcpRows listenRow synSentRow f.closedRow
  tcpListenSet : ssListen.tcp.set = id
  tcpSet : ssConnect.tcp.set = id
  udpEq : ssConnect.udp = f.ss2.udp
  configGenEq : ssConnect.config_gen = 0#u64
  rowOfServer : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ssConnect.tcp f.server = ok (.Ok 0#usize)
  rowOfClient : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ssConnect.tcp f.client = ok (.Ok 1#usize)
  serverState : listenRow.incarnation.state = .Listen
  serverPortEq : listenRow.listener_port = some serverPort
  serverGen : listenRow.generation = 1#u64
  serverBound : listenRow.bound = .Any
  serverAckDelay : listenRow.settings.ack_delay_ms = 10#u64
  clientState : synSentRow.incarnation.state = .SynSent
  clientEnds : synSentRow.incarnation.ends =
    { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address,
      local_port := clientPort, remote_port := serverPort }
  clientGen : synSentRow.generation = 2#u64
  clientOwned : synSentRow.orphaned = false
  clientIss : synSentRow.incarnation.send.iss = fictionet_layer_tcp.seq.CYCLE
  clientNext : synSentRow.incarnation.send.next = fictionet_layer_tcp.seq.CYCLE
  clientIsnDue : synSentRow.incarnation.isn = .Due
  clientOwes : synSentRow.owes = true
  clientAckDelay : synSentRow.settings.ack_delay_ms = 10#u64
  hostGen : ssConnect.tcp.host.generation = 2#u64
  hostClock : ssConnect.tcp.host.clock = 0#u64
  hostMicros : ssConnect.tcp.host.micros = 0#u64
  hostOwedLen : ssConnect.tcp.host.owed_len = 0#usize
  hostPrepared : ssConnect.tcp.host.prepared = .Nothing
  hostTurn : ssConnect.tcp.host.turn = 0#usize
  hostKey : ssConnect.tcp.host.key = tcpKey
  hostCookies : ssConnect.tcp.host.cookies = none
  hostCookieSentAt : ssConnect.tcp.host.cookie_sent_at = none
  hostDeferredMask : ssConnect.tcp.host.deferred_mask = 0#u8
  hostReportsOwed : ssConnect.tcp.host.reports_owed = false
  hostDeviceMtu : ssConnect.tcp.host.device_mtu = 1500#u32
  tcpCount : ssConnect.tcp.count = 2#usize
  tcpNow : ssConnect.tcp.now = 0#u64
  tcpDueAt : ssConnect.tcp.due_at = 0#u64
  tcpInput : ssConnect.tcp.input = true
  tcpTouched : ssConnect.tcp.touched = true
  tcpCalled : ssConnect.tcp.called = true
  tcpReported : ssConnect.tcp.reported = false
  tcpPending : ssConnect.tcp.pending = false
  tcpRoomGiven : ssConnect.tcp.room_given = false
  tcpEntries : ∃ first second : sockets.TcpEntry,
    ssConnect.tcp.entries.slice.val = [first, second, sockets.TcpEntry.EMPTY] ∧
    first.tag = f.tag ∧ first.state = .Named ∧ second.state = .Named
  tcpEntryGenerations : ∀ first second : sockets.TcpEntry,
    ssConnect.tcp.entries.slice.val = [first, second, sockets.TcpEntry.EMPTY] →
    first.generation = 1#u32 ∧ second.generation = 1#u32
  /-- No octet was shown to any socket. -/
  noneShown : LoopbackNoneShown ssConnect.tcp
  alone : ∀ entry ∈ ssConnect.tcp.entries.val, entry.next = none
  tcpEntrySettings : ∀ first second : sockets.TcpEntry,
    ssConnect.tcp.entries.slice.val = [first, second, sockets.TcpEntry.EMPTY] →
    first.opened = some 1#u64 ∧ second.opened = some 2#u64 ∧
    first.settings = sockets.tcp.Settings.NEW ∧ second.settings = sockets.tcp.Settings.NEW ∧
    second.tag = f.tag
  openPassiveRow : ∃ rowL0,
    fictionet_layer_tcp.user.Conn.open_passive
        vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
        vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
        vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
        vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
        f.closedRow serverPort .Any 1#u64 = ok (.Ok (), rowL0) ∧
    listenRow = { rowL0 with settings := { rowL0.settings with ack_delay_ms := 10#u64 } }
  openActiveRow : ∃ rowC0,
    fictionet_layer_tcp.user.Conn.open_active_with_mtu
        vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
        vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
        vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
        vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
        f.closedRow
        { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address,
          local_port := clientPort, remote_port := serverPort }
        0#u64 2#u64 1500#u32 = ok (.Ok (), rowC0) ∧
    synSentRow = { rowC0 with settings := { rowC0.settings with ack_delay_ms := 10#u64 } }

private theorem loopback_three_rows_val_0 (r0 r1 r2 : LoopbackTcpRow) :
    (loopbackThreeTcpRows r0 r1 r2).slice.val[(0#usize).val]? = some r0 := rfl

private theorem loopback_three_rows_val_1 (r0 r1 r2 : LoopbackTcpRow) :
    (loopbackThreeTcpRows r0 r1 r2).slice.val[(1#usize).val]? = some r1 := rfl

private theorem loopback_three_rows_val_2 (r0 r1 r2 : LoopbackTcpRow) :
    (loopbackThreeTcpRows r0 r1 r2).slice.val[(2#usize).val]? = some r2 := rfl

private theorem loopback_three_rows_count (r0 r1 r2 : LoopbackTcpRow) :
    tcpRows.count (loopbackThreeTcpRows r0 r1 r2) = ok 3#usize := by
  change (do
    let rows ← (alloc.vec.Vec.Insts.CoreConvertAsRefSlice LoopbackTcpRow).as_ref
      (loopbackThreeTcpRows r0 r1 r2)
    ok rows.len) = _
  exact thenOk (vec_read _) rfl

private theorem loopback_three_give_ack_delay_10
    (ts : sockets.tcp.TcpSockets Unit (alloc.vec.Vec sockets.TcpEntry)
      (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
      (alloc.vec.Vec LoopbackTcpRow) (alloc.vec.Vec fictionet_layer_tcp.Owed))
    (r0 r1 r2 : LoopbackTcpRow) (at_ : Usize) (gen : U64)
    (hNow : ts.now = 0#u64) (hClk : ts.host.clock = 0#u64)
    (hRows : ts.host.rows = loopbackThreeTcpRows r0 r1 r2)
    (hSlot : at_ = 0#usize ∨ at_ = 1#usize)
    (hNonClosed : (if at_ = 0#usize then r0 else r1).incarnation.state ≠ .Closed)
    (hGen : (if at_ = 0#usize then r0 else r1).generation = gen)
    (hOrph : (if at_ = 0#usize then r0 else r1).orphaned = false)
    (hRowNow : (if at_ = 0#usize then r0 else r1).now = 0#u64) :
    sockets.tcp.TcpSockets.give_changed vecTcpSocketsMemory ts ⟨at_, gen⟩
      sockets.tcp.Settings.OPENED sockets.tcp.Settings.NEW =
      ok { ts with
        host := { ts.host with
          rows := if at_ = 0#usize
            then loopbackThreeTcpRows { r0 with settings.ack_delay_ms := 10#u64 } r1 r2
            else loopbackThreeTcpRows r0 { r1 with settings.ack_delay_ms := 10#u64 } r2 }
        due_at := 0#u64, input := true, touched := true } := by
  have read : ts.host.rows.slice.val[at_.val]? = some (if at_ = 0#usize then r0 else r1) := by
    rw [hRows]
    rcases hSlot with rfl | rfl <;> rfl
  rw [loopback_give_ack_delay_10_at ts _ at_ gen hNow hClk read hNonClosed hGen hOrph hRowNow, hRows]
  rcases hSlot with rfl | rfl <;> rfl

/-- Execute native listen and connect from the actual three-row loopback fixture,
preserving the third row and free socket entry. -/
theorem bare_ip_loopback_tcp_open_three
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    (f : BareIpLoopbackTcpThreeFixture arenas ipArenas sources ports ipv4Ids stamp id tcpKey udpKey)
    (serverPort clientPort : U16) (hS : serverPort ≠ 0#u16) (hC : clientPort ≠ 0#u16) :
    Nonempty (BareIpLoopbackTcpThreeOpenedState f serverPort clientPort) := by
  have hMem : vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst = vecTcpMemory := rfl
  have hStored : f.closedRow.send_buffer.storage.val.length = 8192 := by rw [f.closedSendBuf]; exact loopback_tcp_buf_len
  -- Step 1: `listen` on `f.server` (`row = 0`, `generation = 1`).
  obtain ⟨rowL0, hOpenPass, hRowL0State, hRowL0Gen, hRowL0Port, hRowL0Bound,
    hRowL0Orph, hRowL0Now, _, _, hRowL0Reset⟩ :=
    loopback_closed_row_open_passive_exact f.closedRow serverPort f.closedState f.closedNow
  have hHostPass : fictionet_layer_tcp.Tcp.host_call vecTcpMemory f.ss2.tcp.host 0#u64
      (.OpenPassive 0#usize serverPort .Any) =
      ok (.Named ⟨0#usize, 1#u64⟩,
        { f.ss2.tcp.host with rows := loopbackThreeTcpRows rowL0 f.closedRow f.closedRow, generation := 1#u64 }) := by
    rw [TcpEffect.Tcp.host_call_eq,
      loopback_step_clock_zero f.ss2.tcp.host (by rw [f.tcpHostEq, f.tcpClock]),
      Std.bind_ok, Std.uncurry_apply_pair]
    dsimp only
    rw [TcpEffect.Tcp.host_open_passive_eq]
    have hBound : fictionet_layer_tcp.bound_of .Any = ok .Any := rfl
    have hRd0 : tcpRows.row f.ss2.tcp.host.rows 0#usize = ok (some f.closedRow) := by
      rw [f.tcpHostEq, f.tcpRowsEq, loopback_vec_row]; rfl
    have hRef0 : fictionet_layer_tcp.user.Conn.open_passive_refusal f.closedRow = ok none := by
      rw [TcpLayerHostOpenPassive.open_passive_refusal_eq, f.closedState]
    have hReus0 : fictionet_layer_tcp.Tcp.row_reusable vecTcpMemory f.ss2.tcp.host 0#usize = ok true := by
      unfold fictionet_layer_tcp.Tcp.row_reusable
      rw [f.tcpHostEq, f.tcpRowsEq, loopback_vec_row, Std.bind_ok, loopback_three_rows_val_0]
      dsimp only
      rw [f.tcpGen, f.closedPending, ite_eq_right (by decide), f.closedReset, Std.bind_ok]
      refine thenOk (vec_read _) ?_
      simp
    have hFlush0 : fictionet_layer_tcp.Tcp.flush_row_reset vecTcpMemory f.ss2.tcp.host 0#usize =
        ok f.ss2.tcp.host := by
      unfold fictionet_layer_tcp.Tcp.flush_row_reset
      rw [f.tcpHostEq, f.tcpRowsEq, loopback_vec_row_mut, Std.bind_ok, Std.uncurry_apply_pair,
        loopback_three_rows_val_0]
      dsimp only
      rw [f.closedReset]
      dsimp only
      have hBack : alloc.vec.Vec.mk ((loopbackThreeTcpRows f.closedRow f.closedRow f.closedRow).slice.set_opt
          0#usize (some f.closedRow)) = loopbackThreeTcpRows f.closedRow f.closedRow f.closedRow := rfl
      rw [hBack, ← f.tcpRowsEq]
    have hGen1 : (0#u64 + 1#u64 : Result U64) = ok 1#u64 := by
      obtain ⟨g, hg, hgv⟩ := Library.ok_of_spec (U64.add_spec (x := 0#u64) (y := 1#u64) (by scalar_tac))
      rwa [show g = 1#u64 from UScalar.eq_of_val_eq hgv] at hg
    rw [hBound, Std.bind_ok, loopback_has_memory hRd0 hStored, Std.bind_ok, ite_eq_left rfl, hRd0, Std.bind_ok]
    dsimp only
    rw [hRef0, Std.bind_ok, hReus0, Std.bind_ok, ite_eq_left rfl, hFlush0, Std.bind_ok]
    rw [show f.ss2.tcp.host.generation = 0#u64 by rw [f.tcpHostEq, f.tcpGen], hGen1, Std.bind_ok]
    rw [show f.ss2.tcp.host.rows = loopbackThreeTcpRows f.closedRow f.closedRow f.closedRow by rw [f.tcpHostEq, f.tcpRowsEq],
      loopback_vec_row_mut, Std.bind_ok, Std.uncurry_apply_pair]
    change (do
      let (r, conn2) ← fictionet_layer_tcp.user.Conn.open_passive bRef bMut eRef eMut f.closedRow serverPort .Any 1#u64
      _) = _
    rw [hOpenPass, bind_tc_ok]
    rfl
  let listenRow : LoopbackTcpRow := { rowL0 with settings.ack_delay_ms := 10#u64 }
  let hostL0 : AppVecTcpHost :=
    { f.ss2.tcp.host with rows := loopbackThreeTcpRows rowL0 f.closedRow f.closedRow, generation := 1#u64 }
  let hostL : AppVecTcpHost :=
    { hostL0 with rows := loopbackThreeTcpRows listenRow f.closedRow f.closedRow }
  let eL0 : sockets.TcpEntry :=
    { loopbackNamedTcpEntry f.tag with
      opened := some 1#u64, listen := ⟨none, serverPort⟩,
      icmp := none, abandoned := 0#u64, room := 0#usize, shown := 0#usize }
  let entriesL : alloc.vec.Vec sockets.TcpEntry :=
    alloc.vec.Vec.mk (f.ss2.tcp.entries.slice.set_opt 0#usize (some eL0))
  have hEntriesLVal : entriesL.slice.val = [eL0, loopbackNamedTcpEntry f.tag, sockets.TcpEntry.EMPTY] := by
    change (f.ss2.tcp.entries.slice.set_opt 0#usize (some eL0)).val = _
    rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some, f.tcpEntriesVal]
    rfl
  let tsListen : sockets.tcp.TcpSockets Unit (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_tcp.assemble.Run) (alloc.vec.Vec LoopbackTcpRow)
      (alloc.vec.Vec fictionet_layer_tcp.Owed) :=
    { f.ss2.tcp with
      host := hostL, entries := entriesL, now := 0#u64, called := true,
      due_at := 0#u64, input := true, touched := true }
  let ssListen : AppVecSockets := { f.ss2 with tcp := tsListen }
  have hListenCall : ownedTcpListen f.ss2 f.server ⟨none, serverPort⟩ = ok (.Ok (), ssListen) := by
    unfold ownedTcpListen
    refine thenOk (a := (f.ss2.tcp, fun tcp => { f.ss2 with tcp })) rfl ?_
    have hTcpListen : sockets.tcp_calls.TcpSockets.listen vecTcpSocketsMemory f.ss2.tcp f.server
        ⟨none, serverPort⟩ = ok (.Ok (), tsListen) := by
      unfold sockets.tcp_calls.TcpSockets.listen
      rw [f.rowOfServer, Std.bind_ok]; dsimp only
      rw [ite_eq_right hS]
      have hBoundOf : sockets.tcp.bound_of none = ok .Any := rfl
      rw [hBoundOf, Std.bind_ok]
      unfold sockets.tcp_calls.TcpSockets.open_passive
      rw [f.tcpNow, hMem, hHostPass, Std.bind_ok, Std.uncurry_apply_pair]; dsimp only
      rw [Std.bind_ok, Std.uncurry_apply_pair]; dsimp only
      unfold sockets.tcp.TcpSockets.finish_open
      have hSet0 : sockets.tcp.TcpSockets.settings_at vecTcpSocketsMemory
          { f.ss2.tcp with host := hostL0, now := 0#u64 } 0#usize = ok sockets.tcp.Settings.NEW := by
        unfold sockets.tcp.TcpSockets.settings_at
        refine thenOk (vec_read f.ss2.tcp.entries) ?_
        simp only [core.slice.Slice.get, core.slice.index.Usize.get, Std.bind_ok]
        have hIdx0 : f.ss2.tcp.entries.slice[0#usize]? = some (loopbackNamedTcpEntry f.tag) := by
          show f.ss2.tcp.entries.slice.val[0]? = _; rw [f.tcpEntriesVal]; rfl
        rw [hIdx0]; unfold loopbackNamedTcpEntry sockets.TcpEntry.EMPTY; rfl
      rw [hSet0, Std.bind_ok]
      dsimp only
      have hAsMut0 : vecTcpSocketsMemory.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut
          f.ss2.tcp.entries = ok (f.ss2.tcp.entries.slice, alloc.vec.Vec.mk) := rfl
      rw [hAsMut0, Std.bind_ok, Std.uncurry_apply_pair]
      have hMut0 : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry)
          f.ss2.tcp.entries.slice 0#usize =
          ok (some (loopbackNamedTcpEntry f.tag),
              fun v => f.ss2.tcp.entries.slice.set_opt 0#usize v) := by
        unfold core.slice.Slice.get_mut
        change ok (f.ss2.tcp.entries.slice.val[0]?, _) = _
        rw [f.tcpEntriesVal]; rfl
      rw [hMut0, Std.bind_ok, Std.uncurry_apply_pair]
      dsimp only
      rw [Std.bind_ok, Std.uncurry_apply_pair]
      unfold sockets.tcp.TcpSockets.mark_input
      rw [Std.bind_ok]
      let tsL0 : sockets.tcp.TcpSockets Unit (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
          (alloc.vec.Vec fictionet_layer_tcp.assemble.Run) (alloc.vec.Vec LoopbackTcpRow)
          (alloc.vec.Vec fictionet_layer_tcp.Owed) :=
        { f.ss2.tcp with
          host := hostL0, entries := entriesL, now := 0#u64,
          due_at := 0#u64, input := true, touched := true, called := true }
      have hGive0 := loopback_three_give_ack_delay_10 tsL0 rowL0 f.closedRow f.closedRow 0#usize 1#u64 rfl
        (by change f.ss2.tcp.host.clock = 0#u64; rw [f.tcpHostEq, f.tcpClock]) rfl (Or.inl rfl)
        (by simp [hRowL0State]) (by simp [hRowL0Gen]) (by simp [hRowL0Orph]) (by simp [hRowL0Now])
      dsimp only
      exact thenOk hGive0 rfl
    exact thenOk hTcpListen rfl
  -- Step 2: `connect` on `f.client` (`row = 1`, `generation = 2`).
  have hCast0 : UScalar.cast .Usize 0#u32 = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
  have hCast1 : UScalar.cast .Usize 1#u32 = 1#usize := UScalar.eq_of_val_eq (by scalar_tac)
  have hRowOfCListen : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory tsListen f.client =
      ok (.Ok 1#usize) := by
    unfold sockets.tcp.TcpSockets.row_of
    simp only [lift, Std.bind_ok]
    refine thenOk (vec_read entriesL) ?_
    simp only [core.slice.Slice.get, core.slice.index.Usize.get]
    rw [f.clientEq, hCast1]
    have hIdx : entriesL.slice[1#usize]? = some (loopbackNamedTcpEntry f.tag) := by
      change entriesL.slice.val[1]? = _; rw [hEntriesLVal]; rfl
    rw [hIdx]; simp [loopbackNamedTcpEntry]
  have hStateAt1 : sockets.tcp.TcpSockets.state_at vecTcpSocketsMemory tsListen 1#usize =
      ok .Closed := by
    unfold sockets.tcp.TcpSockets.state_at fictionet_layer_tcp.stream.Tcp.row_state
    rw [hMem]
    have hRd1 : tcpRows.row tsListen.host.rows 1#usize = ok (some f.closedRow) := by
      rw [show tsListen.host.rows = loopbackThreeTcpRows listenRow f.closedRow f.closedRow from rfl, loopback_vec_row]; rfl
    rw [hRd1, Std.bind_ok]; dsimp only
    rw [f.closedState]
    unfold fictionet_layer_tcp.tcp_state_of sockets.tcp.state_of
    rw [Std.bind_ok]
  let ends : fictionet_layer_tcp.conn.Ends :=
    { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address,
      local_port := clientPort, remote_port := serverPort }
  have hActiveRef : fictionet_layer_tcp.user.Conn.open_active_refusal f.closedRow ends = ok none := by
    rw [TcpEffect.open_active_refusal_eq]
    unfold TcpEffect.openActiveRefusal
    rw [f.closedState]
    congr 1
    simp only [ends, hS, bareIpLoopbackCidr]
    unfold TcpEffect.unspecifiedRemote TcpEffect.invalidRemote
    rfl
  have hDevMssPos : 0 < (TcpEffect.deviceMss ends.network 1500#u32).val := by
    change 0 < (TcpEffect.deviceMss (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) 1500#u32).val
    unfold TcpEffect.deviceMss
    decide
  obtain ⟨rowC0, hOpenAct, -⟩ := TcpLayerTopHandshakeOpenMtu.open_active_mtu_full_spec bRef bMut eRef eMut
    (TcpLayerTopInv.bufLaw vecTcpStorageLaws) f.closedRow ends 0#u64 2#u64 1500#u32 hDevMssPos hActiveRef
  obtain ⟨hOpenActCall, hRowC0State, hRowC0Gen, hRowC0Ends, -, hRowC0Now, hRowC0Owes, -, -,
      -, hRowC0Isn, -, -, hRowC0Iss, -, hRowC0Next, -, -, -,
      -, -, -, -, -, -, -, -, -, -,
      -, -, -, -⟩ := hOpenAct
  have hRowC0Orph : rowC0.orphaned = false := by
    have hRun := TcpEffect.open_active_with_mtu_to_run bRef bMut eRef eMut hOpenActCall
    cases hRun with
    | opened _ hRst _ _ _ _ hStart _ hRefr =>
      rw [TcpEffect.reset_settings_eq] at hRst
      obtain rfl := Result.ok_injective hRst
      obtain ⟨_, hM⟩ := TcpLayerTier1.refresh_cold_mask_eq bRef bMut eRef eMut _
      rw [hM] at hRefr
      obtain rfl := Result.ok_injective hRefr
      exact loopback_start_sending_orphaned_eq hStart
  have hHostLClk : hostL.clock = 0#u64 := by
    change f.ss2.tcp.host.clock = 0#u64; rw [f.tcpHostEq, f.tcpClock]
  have hHostLOwed : hostL.owed_len = 0#usize := by
    change f.ss2.tcp.host.owed_len = 0#usize; rw [f.tcpHostEq, f.tcpOwedLen]
  have hHostLMtu : hostL.device_mtu = 1500#u32 := by
    change f.ss2.tcp.host.device_mtu = 1500#u32; rw [f.tcpHostEq, f.tcpDeviceMtu]
  have hHostLPrep : hostL.prepared = .Nothing := by
    change f.ss2.tcp.host.prepared = .Nothing; rw [f.tcpHostEq, f.tcpPrepared]
  have hHostAct : fictionet_layer_tcp.Tcp.host_call vecTcpMemory hostL 0#u64
      (.OpenActive 1#usize loopbackIpv4Addr clientPort loopbackIpv4Addr serverPort) =
      ok (.Named ⟨1#usize, 2#u64⟩,
        { hostL with rows := loopbackThreeTcpRows listenRow rowC0 f.closedRow, generation := 2#u64, text_untimed := true }) := by
    rw [TcpEffect.Tcp.host_call_eq, loopback_step_clock_zero hostL hHostLClk,
      Std.bind_ok, Std.uncurry_apply_pair]
    dsimp only
    rw [TcpEffect.Tcp.host_open_active_eq]
    have hNet : fictionet_layer_tcp.network_of loopbackIpv4Addr loopbackIpv4Addr =
        ok (some ends.network) := by
      unfold fictionet_layer_tcp.network_of loopbackIpv4Addr
      simp only [lift, Std.bind_ok, loopback_ipv4_u32]; rfl
    have hRd1 : tcpRows.row hostL.rows 1#usize = ok (some f.closedRow) := by
      rw [show hostL.rows = loopbackThreeTcpRows listenRow f.closedRow f.closedRow from rfl, loopback_vec_row]; rfl
    have hConf : fictionet_layer_tcp.Tcp.connect_conflicts vecTcpMemory hostL 1#usize ends =
        ok false := by
      unfold fictionet_layer_tcp.Tcp.connect_conflicts
      rw [show hostL.rows = loopbackThreeTcpRows listenRow f.closedRow f.closedRow from rfl, loopback_three_rows_count,
        Std.bind_ok, fictionet_layer_tcp.Tcp.connect_conflicts_loop]
      simp only [show (0#usize : Usize) < 3#usize by decide, ↓reduceIte,
        loopback_vec_row, Std.bind_ok]
      rw [ite_eq_left (by decide), loopback_three_rows_val_0]
      dsimp only
      have hSame0 : ∃ b, fictionet_layer_tcp.same_ends listenRow.incarnation.ends ends = ok b := by
        unfold fictionet_layer_tcp.same_ends
        split
        · exact ⟨_, rfl⟩
        · cases listenRow.incarnation.ends.network <;> exact ⟨_, rfl⟩
      obtain ⟨bSame, hbSame⟩ := hSame0
      rw [show listenRow.incarnation.state = .Listen from hRowL0State, Std.bind_ok,
        hbSame, Std.bind_ok, ite_eq_right (by simp),
        StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, Std.bind_ok]
      rw [fictionet_layer_tcp.Tcp.connect_conflicts_loop]
      simp only [show (1#usize : Usize) < 3#usize by decide, ↓reduceIte, bne_self_eq_false,
        Bool.false_eq_true, StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl, Std.bind_ok]
      rw [fictionet_layer_tcp.Tcp.connect_conflicts_loop]
      simp only [show (2#usize : Usize) < 3#usize by decide, ↓reduceIte,
        loopback_vec_row, Std.bind_ok]
      rw [ite_eq_left (by decide), loopback_three_rows_val_2]
      dsimp only
      have hSame2 : ∃ b, fictionet_layer_tcp.same_ends f.closedRow.incarnation.ends ends = ok b := by
        unfold fictionet_layer_tcp.same_ends
        split
        · exact ⟨_, rfl⟩
        · cases f.closedRow.incarnation.ends.network <;> exact ⟨_, rfl⟩
      obtain ⟨bSame, hSame⟩ := hSame2
      rw [f.closedState, Std.bind_ok, hSame, Std.bind_ok, ite_eq_right (by simp),
        StackDifftest.usize_add_eq 2#usize 1#usize 3#usize rfl, Std.bind_ok]
      rw [fictionet_layer_tcp.Tcp.connect_conflicts_loop]
      simp
    have hReus1 : fictionet_layer_tcp.Tcp.row_reusable vecTcpMemory hostL 1#usize = ok true := by
      unfold fictionet_layer_tcp.Tcp.row_reusable
      rw [show hostL.rows = loopbackThreeTcpRows listenRow f.closedRow f.closedRow from rfl, loopback_vec_row,
        Std.bind_ok, loopback_three_rows_val_1]
      dsimp only
      rw [show hostL.generation = 1#u64 from rfl, f.closedPending, ite_eq_right (by decide),
        f.closedReset, Std.bind_ok]
      refine thenOk (vec_read _) ?_
      simp
    have hOwed0 : fictionet_layer_tcp.Tcp.cookie_waits vecTcpMemory hostL ends = ok false := by
      unfold fictionet_layer_tcp.Tcp.cookie_waits
      rw [hHostLOwed]
      refine thenOk (vec_read _) ?_
      dsimp only
      split
      · rfl
      · rename_i hSz
        have hLim : (if 0#usize < hostL.owed.slice.len then ok 0#usize else ok hostL.owed.slice.len) =
            ok 0#usize := by
          split
          · rfl
          · exfalso; apply hSz; apply UScalar.eq_of_val_eq; scalar_tac
        split <;> rw [Std.bind_ok, hLim, Std.bind_ok, fictionet_layer_tcp.Tcp.cookie_waits_loop] <;> simp
    have hUse : fictionet_layer_tcp.Tcp.ends_in_use vecTcpMemory hostL 1#usize ends = ok false := by
      rw [fictionet_layer_tcp.Tcp.ends_in_use, hConf, Std.bind_ok, ite_eq_right (by decide), hOwed0]
    have hResets : fictionet_layer_tcp.Tcp.resets_first vecTcpMemory hostL 1#usize ends = ok 0#usize := by
      refine TcpEffect.resets_first_quiet (loopback_three_rows_count _ _ _) fun i =>
        ⟨_, loopback_vec_row _ _, fun row there => ?_⟩
      have member : row ∈ [listenRow, f.closedRow, f.closedRow] := List.mem_of_getElem? there
      have : listenRow.reset = .None := hRowL0Reset.trans f.closedReset
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> first | assumption | exact f.closedReset
    obtain ⟨room, hRoom, -⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := Slice.len hostL.owed.slice) (y := 0#usize) (by scalar_tac))
    have hGen2 : (1#u64 + 1#u64 : Result U64) = ok 2#u64 := by
      obtain ⟨g, hg, hgv⟩ := Library.ok_of_spec (U64.add_spec (x := 1#u64) (y := 1#u64) (by scalar_tac))
      rwa [show g = 2#u64 from UScalar.eq_of_val_eq hgv] at hg
    rw [hNet, Std.bind_ok]; dsimp only
    rw [loopback_has_memory hRd1 hStored, Std.bind_ok, ite_eq_left rfl, hUse, Std.bind_ok, ite_eq_right (by decide), hRd1,
      Std.bind_ok]
    dsimp only
    rw [f.closedState]
    dsimp only
    rw [Std.bind_ok]
    change (if false = true then _ else _) = _
    rw [ite_eq_right (by decide)]
    have hSameClosed :
        { f.closedRow with incarnation := { f.closedRow.incarnation with state := .Closed } } =
        f.closedRow := by
      cases hC : f.closedRow with
      | mk inc =>
        have hSt : inc.state = .Closed := by simpa [hC] using f.closedState
        cases hI : inc
        simp only [hI] at hSt
        subst hSt; rfl
    rw [hSameClosed, hActiveRef, Std.bind_ok]
    dsimp only
    rw [hReus1, Std.bind_ok, ite_eq_left rfl, hHostLMtu,
      ite_eq_right (by intro h; have : (TcpEffect.deviceMss ends.network 1500#u32).val = 0 := congrArg UScalar.val h; omega),
      ite_eq_right hC, hResets, Std.bind_ok]
    refine thenOk (vec_read _) ?_
    rw [hHostLOwed, hRoom, Std.bind_ok, ite_eq_right (by scalar_tac), TcpEffect.flush_resets_first_none hResets,
      Std.bind_ok, show hostL.generation = 1#u64 from rfl, hGen2, Std.bind_ok,
      show hostL.rows = loopbackThreeTcpRows listenRow f.closedRow f.closedRow from rfl, loopback_vec_row_mut,
      Std.bind_ok, Std.uncurry_apply_pair]
    change (do
      let (r, conn2) ← fictionet_layer_tcp.user.Conn.open_active_with_mtu bRef bMut eRef eMut
        f.closedRow ends 0#u64 2#u64 1500#u32
      _) = _
    rw [hOpenActCall, bind_tc_ok]
    change ok (fictionet_interface_streams.tcp.TcpHostAnswer.Named ⟨1#usize, 2#u64⟩,
      { hostL with
        rows := alloc.vec.Vec.mk ((loopbackThreeTcpRows listenRow f.closedRow f.closedRow).slice.set_opt 1#usize (some rowC0)),
        generation := 2#u64, text_untimed := true }) = _
    have hSetRow1 : alloc.vec.Vec.mk ((loopbackThreeTcpRows listenRow f.closedRow f.closedRow).slice.set_opt
        1#usize (some rowC0)) = loopbackThreeTcpRows listenRow rowC0 f.closedRow := by
      apply congrArg alloc.vec.Vec.mk
      apply Slice.ext
      rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some]; rfl
    rw [hSetRow1, hHostLMtu, hHostLOwed]
  let synSentRow : LoopbackTcpRow := { rowC0 with settings.ack_delay_ms := 10#u64 }
  let hostC0 : AppVecTcpHost :=
    { hostL with rows := loopbackThreeTcpRows listenRow rowC0 f.closedRow, generation := 2#u64, text_untimed := true }
  let hostC : AppVecTcpHost :=
    { hostC0 with rows := loopbackThreeTcpRows listenRow synSentRow f.closedRow }
  let eC1 : sockets.TcpEntry :=
    { loopbackNamedTcpEntry f.tag with
      opened := some 2#u64, listen := ⟨none, 0#u16⟩,
      icmp := none, abandoned := 0#u64, room := 0#usize, shown := 0#usize }
  let entriesC : alloc.vec.Vec sockets.TcpEntry :=
    alloc.vec.Vec.mk (entriesL.slice.set_opt 1#usize (some eC1))
  have hEntriesCVal : entriesC.slice.val = [eL0, eC1, sockets.TcpEntry.EMPTY] := by
    change (entriesL.slice.set_opt 1#usize (some eC1)).val = _
    rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some, hEntriesLVal]
    rfl
  let tsConnect : sockets.tcp.TcpSockets Unit (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_tcp.assemble.Run) (alloc.vec.Vec LoopbackTcpRow)
      (alloc.vec.Vec fictionet_layer_tcp.Owed) :=
    { tsListen with
      host := hostC, entries := entriesC, called := true,
      due_at := 0#u64, input := true, touched := true }
  let ssConnect : AppVecSockets := { ssListen with tcp := tsConnect }
  have hConnectCall : ownedTcpConnect ssListen f.client f.iface1
      ⟨loopbackIpv4Addr, serverPort⟩ ⟨some loopbackIpv4Addr, clientPort⟩ =
      ok (.Ok (), ssConnect, f.iface1) := by
    unfold ownedTcpConnect
    refine thenOk (a := (tsListen, fun tcp => { ssListen with tcp })) rfl ?_
    have hTcpConn : sockets.tcp_calls.TcpSockets.connect vecTcpSocketsMemory lm.mem im.mem tsListen f.client
        f.iface1 ⟨loopbackIpv4Addr, serverPort⟩ ⟨some loopbackIpv4Addr, clientPort⟩ =
        ok (.Ok (), tsConnect, f.iface1) := by
      unfold sockets.tcp_calls.TcpSockets.connect
      rw [hRowOfCListen, Std.bind_ok]; dsimp only
      rw [hStateAt1, Std.bind_ok]; dsimp only
      rw [Std.bind_ok, ite_eq_left rfl,
        loopback_active_ends f.iface1.cx f.addressing f.v4Len f.v4Head serverPort clientPort hS hC, Std.bind_ok]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
        Bool.false_eq_true, ↓reduceIte]
      change (do
        let (cx1, i) ← ok (f.iface1.cx, clientPort)
        _) = _
      rw [bind_tc_ok]
      change (do
        let i1 ← iface.context.Context.impl.device_ip_mtu f.iface1.cx
        _) = _
      have hCxMtu : iface.context.Context.impl.device_ip_mtu f.iface1.cx = ok 1500#u32 := by
        unfold iface.context.Context.impl.device_ip_mtu; rw [f.deviceMtu]
      have hSetMtu : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory hostL 1500#u32 = ok hostL := by
        unfold fictionet_layer_tcp.Tcp.set_device_mtu
        congr 1; rw [← hHostLMtu]
      rw [hCxMtu, bind_tc_ok, hMem, hSetMtu, Std.bind_ok]
      unfold sockets.tcp_calls.TcpSockets.open_active sockets.tcp_calls.TcpSockets.open_active_once
      rw [show tsListen.now = 0#u64 from rfl, hMem, hHostAct, Std.bind_ok, Std.uncurry_apply_pair]
      dsimp only
      rw [Std.bind_ok, Std.uncurry_apply_pair]; dsimp only
      rw [Std.bind_ok, Std.uncurry_apply_pair]; dsimp only
      have hDefLe : sockets.ListenEndpoint.Insts.CoreDefaultDefault.default = ok ⟨none, 0#u16⟩ := rfl
      rw [hDefLe, Std.bind_ok]
      unfold sockets.tcp.TcpSockets.finish_open
      have hSet1 : sockets.tcp.TcpSockets.settings_at vecTcpSocketsMemory
          { tsListen with host := hostC0, now := 0#u64 } 1#usize = ok sockets.tcp.Settings.NEW := by
        unfold sockets.tcp.TcpSockets.settings_at
        refine thenOk (vec_read entriesL) ?_
        simp only [core.slice.Slice.get, core.slice.index.Usize.get, Std.bind_ok]
        have hIdx1 : entriesL.slice[1#usize]? = some (loopbackNamedTcpEntry f.tag) := by
          show entriesL.slice.val[1]? = _; rw [hEntriesLVal]; rfl
        rw [hIdx1]; unfold loopbackNamedTcpEntry sockets.TcpEntry.EMPTY; rfl
      rw [hSet1, Std.bind_ok]
      dsimp only
      have hAsMut1 : vecTcpSocketsMemory.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut
          entriesL = ok (entriesL.slice, alloc.vec.Vec.mk) := rfl
      rw [hAsMut1, Std.bind_ok, Std.uncurry_apply_pair]
      have hMut1 : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry)
          entriesL.slice 1#usize =
          ok (some (loopbackNamedTcpEntry f.tag), fun v => entriesL.slice.set_opt 1#usize v) := by
        unfold core.slice.Slice.get_mut
        change ok (entriesL.slice.val[1]?, _) = _
        rw [hEntriesLVal]; rfl
      rw [hMut1, Std.bind_ok, Std.uncurry_apply_pair]
      dsimp only
      rw [Std.bind_ok, Std.uncurry_apply_pair]
      unfold sockets.tcp.TcpSockets.mark_input
      rw [Std.bind_ok]
      let tsC0 : sockets.tcp.TcpSockets Unit (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
          (alloc.vec.Vec fictionet_layer_tcp.assemble.Run) (alloc.vec.Vec LoopbackTcpRow)
          (alloc.vec.Vec fictionet_layer_tcp.Owed) :=
        { tsListen with
          host := hostC0, entries := entriesC, now := 0#u64,
          due_at := 0#u64, input := true, touched := true, called := true }
      have hGive := loopback_three_give_ack_delay_10 tsC0 listenRow rowC0 f.closedRow 1#usize 2#u64 rfl
        hHostLClk rfl (Or.inr rfl)
        (by simp [hRowC0State]) (by simp [hRowC0Gen]) (by simp [hRowC0Orph]) (by simp [hRowC0Now])
      dsimp only
      exact thenOk hGive rfl
    exact thenOk hTcpConn rfl
  have hRowOfSConn : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory tsConnect f.server =
      ok (.Ok 0#usize) := by
    unfold sockets.tcp.TcpSockets.row_of
    simp only [lift, Std.bind_ok]
    refine thenOk (vec_read entriesC) ?_
    simp only [core.slice.Slice.get, core.slice.index.Usize.get]
    rw [f.serverEq, hCast0]
    have hIdx : entriesC.slice[0#usize]? = some eL0 := by
      change entriesC.slice.val[0]? = _; rw [hEntriesCVal]; rfl
    rw [hIdx]; simp [eL0, loopbackNamedTcpEntry]
  have hRowOfCConn : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory tsConnect f.client =
      ok (.Ok 1#usize) := by
    unfold sockets.tcp.TcpSockets.row_of
    simp only [lift, Std.bind_ok]
    refine thenOk (vec_read entriesC) ?_
    simp only [core.slice.Slice.get, core.slice.index.Usize.get]
    rw [f.clientEq, hCast1]
    have hIdx : entriesC.slice[1#usize]? = some eC1 := by
      change entriesC.slice.val[1]? = _; rw [hEntriesCVal]; rfl
    rw [hIdx]; simp [eC1, loopbackNamedTcpEntry]
  exact ⟨{
    ssListen, ssConnect, listenRow, synSentRow,
    listenCall := hListenCall, connectCall := hConnectCall,
    rowsEq := rfl, tcpListenSet := f.tcpSet, tcpSet := f.tcpSet, udpEq := rfl, configGenEq := f.configGen,
    rowOfServer := hRowOfSConn, rowOfClient := hRowOfCConn,
    serverState := hRowL0State, serverPortEq := hRowL0Port,
    serverGen := hRowL0Gen, serverBound := hRowL0Bound, serverAckDelay := rfl,
    clientState := hRowC0State, clientEnds := hRowC0Ends, clientGen := hRowC0Gen,
    clientOwned := hRowC0Orph,
    clientIss := hRowC0Iss, clientNext := hRowC0Next, clientIsnDue := hRowC0Isn,
    clientOwes := hRowC0Owes, clientAckDelay := rfl,
    hostGen := rfl, hostClock := hHostLClk, hostOwedLen := hHostLOwed,
    hostPrepared := hHostLPrep,
    hostTurn := by change f.ss2.tcp.host.turn = 0#usize; rw [f.tcpHostEq, f.tcpTurn],
    hostKey := by change f.ss2.tcp.host.key = tcpKey; rw [f.tcpHostEq, f.tcpKeyEq],
    hostCookies := by change f.ss2.tcp.host.cookies = none; rw [f.tcpHostEq, f.tcpCookies],
    hostCookieSentAt := f.host_start.1, hostMicros := f.host_start.2,
    hostDeferredMask := by change f.ss2.tcp.host.deferred_mask = 0#u8; rw [f.tcpHostEq, f.tcpDeferredMask],
    hostReportsOwed := by change f.ss2.tcp.host.reports_owed = false; rw [f.tcpHostEq, f.tcpReportsOwed],
    hostDeviceMtu := hHostLMtu,
    tcpCount := f.tcpCount, tcpNow := rfl, tcpDueAt := rfl, tcpInput := rfl, tcpTouched := rfl,
    tcpCalled := rfl, tcpReported := f.tcpReported, tcpPending := f.tcpPending,
    tcpRoomGiven := f.tcpRoomGiven, tcpEntries := ⟨eL0, eC1, hEntriesCVal, rfl, rfl, rfl⟩,
    tcpEntryGenerations := by
      intro first second entries
      have same := entries.symm.trans hEntriesCVal
      rw [(List.cons.inj same).1, (List.cons.inj (List.cons.inj same).2).1]
      exact ⟨rfl, rfl⟩,
    noneShown := by
      intro entry inside
      rw [show ssConnect.tcp.entries.val = [eL0, eC1, sockets.TcpEntry.EMPTY] from hEntriesCVal] at inside
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl | rfl
      · rfl
      · rfl
      · unfold sockets.TcpEntry.EMPTY; rfl,
    alone := by
      intro entry inside
      rw [show ssConnect.tcp.entries.val = [eL0, eC1, sockets.TcpEntry.EMPTY] from hEntriesCVal] at inside
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl | rfl
      · unfold eL0 loopbackNamedTcpEntry sockets.TcpEntry.EMPTY; rfl
      · unfold eC1 loopbackNamedTcpEntry sockets.TcpEntry.EMPTY; rfl
      · unfold sockets.TcpEntry.EMPTY; rfl,
    tcpEntrySettings := by
      intro first second entries
      have same := entries.symm.trans hEntriesCVal
      have firstEq := (List.cons.inj same).1
      have secondEq := (List.cons.inj (List.cons.inj same).2).1
      rw [firstEq, secondEq]
      refine ⟨rfl, rfl, ?_, ?_, rfl⟩
      · unfold eL0 loopbackNamedTcpEntry sockets.TcpEntry.EMPTY
        rfl
      · unfold eC1 loopbackNamedTcpEntry sockets.TcpEntry.EMPTY
        rfl,
    openPassiveRow := ⟨rowL0, hOpenPass, rfl⟩,
    openActiveRow := ⟨rowC0, hOpenActCall, rfl⟩ }⟩

#print axioms BareIpLoopbackTcpThreeOpenedState
#print axioms bare_ip_loopback_tcp_open_three

end StackGlue.Poll
