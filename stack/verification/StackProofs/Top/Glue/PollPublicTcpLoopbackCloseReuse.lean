import StackProofs.Top.Glue.PollPublicTcpLoopbackCloseSpec
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoPolls

/-! # Constructive bare-IP loopback TCP graceful close, settling, reuse & refusals

Proves:
1. Statement 2 (`bare_ip_loopback_tcp_close_settle_reuse_from_echo`): from any
   pristine post-echo `LoopbackTcpEstablishedPairAnchor` (covering both the
   two-row `handoffFullUnarmed` and three-row `handoffWithRearm` fixtures),
   executes client `close`, the first two close polls, server `status` (`may_recv = false`,
   `send_queue = 0`), server `close` + `release_tcp` (immediate all-8 refusals
   and pre-settle `add_tcp = Err ()` in the two-row fixture), the remaining
   three close and settling polls (settling slot `0` to `Use.Free` preserving
   `generation` and clearing `pending := false`), and same-slot native `add_tcp`
   reuse on row `0` with fresh tag, preserved `hClient` (and live replenished
   `hFresh` in the three-row fixture), and post-reuse all-8 stale-handle refusals.
2. Combined headline (`bare_ip_loopback_tcp_echo_close_settle_reuse`): chains
   Statement 1 (Constructive Echo) directly into Statement 2 (Constructive
   Graceful Close, Settling, Same-Slot Reuse & Refusals). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)
local notation:max "wireBytes" l:max => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

private abbrev udpSockMem := vecUdpSocketsMemory .Off
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private theorem cast_u32_usize_0 : UScalar.cast .Usize (0#u32 : U32) = 0#usize :=
  UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)

private theorem cast_u32_usize_1 : UScalar.cast .Usize (1#u32 : U32) = 1#usize :=
  UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac))

private theorem cast_u32_usize_2 : UScalar.cast .Usize (2#u32 : U32) = 2#usize :=
  UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac))

private theorem usize_1_lt_max : (1#usize : Usize).val < Usize.max := by scalar_tac
private theorem usize_2_lt_max : (2#usize : Usize).val < Usize.max := by scalar_tac
private theorem usize_2_le_u32_max : (2#usize : Usize).val ≤ U32.max := by scalar_tac
private theorem usize_3_le_u32_max : (3#usize : Usize).val ≤ U32.max := by scalar_tac
private theorem sat_sub_2_1 : core.num.Usize.saturating_sub 2#usize 1#usize = 1#usize :=
  UScalar.eq_of_val_eq (by simp [Library.usize_saturating_sub_val])
private theorem sat_sub_3_1 : core.num.Usize.saturating_sub 3#usize 1#usize = 2#usize :=
  UScalar.eq_of_val_eq (by simp [Library.usize_saturating_sub_val])

private theorem count_after_release {serverPort : U16}
    (tail : LoopbackListenerReplenishTail serverPort) :
    core.num.Usize.saturating_sub (loopbackEntriesCount tail.extraEntry) 1#usize =
      (match tail with | .fullUnarmed => 1#usize | .withRearm .. => 2#usize) := by
  cases tail
  · exact sat_sub_2_1
  · exact sat_sub_3_1

private theorem released_count_nonzero {serverPort : U16}
    (tail : LoopbackListenerReplenishTail serverPort) :
    (match tail with | .fullUnarmed => 1#usize | .withRearm .. => 2#usize) ≠ 0#usize := by
  cases tail
  · change (1#usize : Usize) ≠ 0#usize
    decide
  · change (2#usize : Usize) ≠ 0#usize
    decide

private theorem anchor_entry_count {serverPort clientPort : U16}
    {tail : LoopbackListenerReplenishTail serverPort}
    (a : LoopbackTcpEstablishedPairAnchor serverPort clientPort tail) :
    a.ss0.tcp.count = loopbackEntriesCount tail.extraEntry := by
  rw [a.tcpCount]
  cases tail <;> rfl

private theorem release_entries_list
    (entries : Slice sockets.TcpEntry) (before : List sockets.TcpEntry)
    (old first second : sockets.TcpEntry) (extra : Option sockets.TcpEntry)
    (hBefore : before = loopbackEntriesList old second extra)
    (hLen : entries.val.length = before.length)
    (hFirst : entries[0#usize]? = some first)
    (hOther : ∀ i : Usize, i ≠ 0#usize → entries[i]? = before[i.val]?) :
    entries.val = loopbackEntriesList first second extra := by
  subst before
  apply List.ext_getElem?
  intro n
  cases extra <;> rcases n with _ | _ | _ | k <;>
    simp only [loopbackEntriesList] at hLen ⊢
  all_goals first
    | exact hFirst
    | exact hOther 1#usize (by decide)
    | exact hOther 2#usize (by decide)
    | rw [List.getElem?_eq_none (by simp at hLen; omega), List.getElem?_eq_none (by simp)]

private theorem tail_entry_not_leaving {serverPort : U16}
    (tail : LoopbackListenerReplenishTail serverPort) (e : sockets.TcpEntry)
    (h : tail.extraEntry = some e) : e.state ≠ .Leaving := by
  cases tail with
  | fullUnarmed => cases h
  | withRearm _ _ _ _ _ _ _ _ _ _ named _ _ _ =>
    cases Option.some.inj h
    rw [named]
    intro hEq
    cases hEq

private theorem released_count_lt_max {serverPort : U16}
    (tail : LoopbackListenerReplenishTail serverPort) :
    (match tail with | .fullUnarmed => 1#usize | .withRearm .. => 2#usize).val < Usize.max := by
  cases tail
  · exact usize_1_lt_max
  · exact usize_2_lt_max

private theorem entry_count_le_max {serverPort : U16}
    (tail : LoopbackListenerReplenishTail serverPort) :
    (loopbackEntriesCount tail.extraEntry).val ≤ U32.max := by
  cases tail
  · exact usize_2_le_u32_max
  · exact usize_3_le_u32_max

private theorem unsent_zero_of_empty (row : LoopbackTcpRow)
    (hEmpty : row.send_buffer.len = 0#usize) :
    conn.Conn.unsent vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
      vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
      vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
      vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst row = ok 0#u64 := by
  unfold conn.Conn.unsent seq.sub0
  rw [hEmpty]
  have hZero : UScalar.cast .U64 (0#usize : Usize) = 0#u64 :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; rfl)
  simp only [Std.bind_ok, lift, hZero]
  congr 1
  apply UScalar.eq_of_val_eq
  change (max 0 (0 - _)) % 2 ^ 64 = 0
  simp

private theorem first_entry (first second : sockets.TcpEntry) (extra : Option sockets.TcpEntry) :
    (loopbackEntriesList first second extra)[0]? = some first := by
  cases extra <;> rfl

private structure CloseFirstPolls {serverPort clientPort : U16}
    {tail : LoopbackListenerReplenishTail serverPort}
    (a : LoopbackTcpEstablishedPairAnchor serverPort clientPort tail)
    (w : LoopbackTcpCloseWireSteps a) where
  ssCliClose : AppVecSockets
  ss1 : AppVecSockets
  ss2 : AppVecSockets
  iface1 : iface.InterfaceOf R0 MB0
  iface2 : iface.InterfaceOf R0 MB0
  f1 : Slice U8
  f2 : Slice U8
  d1 : FictionetSpec.Ip.Ipv4Datagram
  d2 : FictionetSpec.Ip.Ipv4Datagram
  hCliClose : sockets.tcp_calls.TcpSockets.close vecTcpSocketsMemory a.ss0.tcp a.hClient =
    ok (.Ok (), ssCliClose.tcp)
  hPoll1 : iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
    a.iface0 loopbackZeroInstant ⟨[], none⟩ ssCliClose =
    ok (.SocketStateChanged, iface1, ⟨[f1], none⟩, ss1)
  hPoll2 : iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
    iface1 loopbackZeroInstant ⟨[f1], none⟩ ss1 =
    ok (.SocketStateChanged, iface2, ⟨[f2], none⟩, ss2)
  hEnc1 : FictionetSpec.Ip.Ipv4Encodes d1 (wireBytes f1.val)
  hEnc2 : FictionetSpec.Ip.Ipv4Encodes d2 (wireBytes f2.val)
  hQ2 : BareIpLoopbackStackQuiet iface2.stack
  hF2Len : f2.length = (40#usize).val
  hIhl2 : d2.header.ihl.toNat = 5
  hTot2 : d2.header.totalLength.toNat = (40#usize).val
  hTos2 : d2.header.tos.toNat = 0
  hMf2 : d2.header.mf = false
  hOff2 : d2.header.fragmentOffset.toNat = 0
  hPr2 : d2.header.protocol.toNat = 6
  hSrc2 : d2.header.src.toNat = bareIpLoopbackCidr.address.val
  hDst2 : d2.header.dst.toNat = bareIpLoopbackCidr.address.val
  hPay2 : d2.payload = w.serverFinAckSegBytes
  host : ss2.tcp.host = w.host2After
  entries : ss2.tcp.entries.val = loopbackEntriesList a.serverEntry0
    { a.clientEntry0 with room := 0#usize } tail.extraEntry
  count : ss2.tcp.count = a.ss0.tcp.count
  set : ss2.tcp.set = a.ss0.tcp.set
  now : ss2.tcp.now = 0#u64
  udp : ss2.udp = a.ss0.udp
  pending : ss2.tcp.pending = false
  room : ss2.tcp.room_given = false
  config : ss2.config_gen = a.ss0.config_gen
  ifaceNow : iface2.now = loopbackZeroInstant
  ifaceChanged : iface2.changed = false
  ifaceConfig : iface2.stack.config_gen = a.iface0.stack.config_gen

private theorem close_first_polls {serverPort clientPort : U16}
    {tail : LoopbackListenerReplenishTail serverPort}
    (a : LoopbackTcpEstablishedPairAnchor serverPort clientPort tail)
    (w : LoopbackTcpCloseWireSteps a) : Nonempty (CloseFirstPolls a w) := by
  have hVecEntLaw : Machines.Storage.SliceLawful vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      vecTcpSocketsMemory.coreconvertAsMutSelf_EntriesSliceTcpEntryInst :=
    fun v => ⟨v.slice, fun s => alloc.vec.Vec.mk s, rfl, rfl, fun _ _ => rfl⟩
  have hCountNz : a.ss0.tcp.count ≠ 0#usize := by rw [a.tcpCount]; cases tail <;> (intro h; cases h)
  -- 1. Client native TcpSockets.close (Established -> FinWait1)
  obtain ⟨tsCliClose, cliNext, hCliClose, hCliNextEq, hCliCloseRow1, _, _,
      hCliCloseSet, hCliCloseCnt, hCliCloseNow, hCliCloseDue, hCliCloseInp, hCliCloseTch,
      _, hCliCloseMeta⟩ :=
    tcpSockets_close_established_spec (tcp := vecTcpSocketsMemory) vecTcpStorageLaws hVecEntLaw
      a.lookupClient (by rw [a.hostRows]; exact loopbackTcpRowsOf_row1 _ _ _)
      a.clientEst.state a.clientEst.orphaned a.clientEst.sendFin a.clientEst.idle
      a.clientEst.sendBufLen (by rw [a.tcpNow, a.hostClock])
      (by rw [a.hostClock, a.clientEst.now])
  have hDropCli : sockets.tcp_calls.TcpSockets.drop_room vecTcpSocketsMemory a.ss0.tcp 1#usize =
      ok { a.ss0.tcp with entries := alloc.vec.Vec.mk (a.ss0.tcp.entries.slice.set_opt 1#usize
        (some { a.clientEntry0 with room := 0#usize })) } := by
    unfold sockets.tcp_calls.TcpSockets.drop_room
    rw [show vecTcpSocketsMemory.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut a.ss0.tcp.entries =
      ok (a.ss0.tcp.entries.slice, fun s => alloc.vec.Vec.mk s) from rfl,
      Std.bind_ok, Std.uncurry_apply_pair]
    have hAt1 : a.ss0.tcp.entries.val[1]? = some a.clientEntry0 := by rw [a.tcpEntries]; cases tail <;> rfl
    have hGm : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry)
        a.ss0.tcp.entries.slice 1#usize =
        ok (some a.clientEntry0, fun y => a.ss0.tcp.entries.slice.set_opt 1#usize y) := by
      unfold core.slice.Slice.get_mut core.slice.index.SliceIndexUsizeSlice
      change ok (a.ss0.tcp.entries.val[1]?, _) = _; rw [hAt1]
    rw [hGm, Std.bind_ok, Std.uncurry_apply_pair]
  have hCliCloseHost : tsCliClose.host =
      { a.ss0.tcp.host with rows := loopbackTcpRowsOf a.serverRow0 cliNext tail.extraRow } := by
    obtain ⟨put1, hMut1, hPut1⟩ := loopbackTcpRowsOf_row_mut1 a.serverRow0 a.clientRow0 tail.extraRow
    have hC2 := hCliClose
    unfold sockets.tcp_calls.TcpSockets.close at hC2
    rw [a.lookupClient, Std.bind_ok] at hC2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hC2
    rw [hDropCli, Std.bind_ok] at hC2
    obtain ⟨⟨rClose, hostC⟩, hCloseAt, hTail⟩ := Library.bind_ok_inv hC2
    have hHostEq : tsCliClose.host = hostC := by
      cases rClose with
      | none => simp at hTail; rw [← hTail]
      | some r => cases r with
        | Ok u => simp [sockets.tcp.TcpSockets.mark_input] at hTail; rw [← hTail]
        | Err e =>
          cases e <;> simp [sockets.tcp.TcpSockets.mark_input] at hTail <;> rw [← hTail]
    rw [hHostEq]
    change stream.Tcp.close_at vecTcpMemory a.ss0.tcp.host a.ss0.tcp.now 1#usize =
      ok (rClose, hostC) at hCloseAt
    unfold stream.Tcp.close_at at hCloseAt
    have hStepClk : Tcp.step_clock vecTcpMemory a.ss0.tcp.host a.ss0.tcp.now =
        ok (0#u64, a.ss0.tcp.host) := by
      rw [a.tcpNow]
      exact loopback_step_clock_zero a.ss0.tcp.host a.hostClock
    have hMut1' : tcpRows.row_mut
        (loopbackTcpRowsOf a.serverRow0 a.clientRow0 tail.extraRow) 1#usize = ok (some a.clientRow0, put1) := hMut1
    rw [hStepClk, Std.bind_ok, Std.uncurry_apply_pair, a.hostRows, hMut1', Std.bind_ok,
      Std.uncurry_apply_pair] at hCloseAt
    simp only [a.clientEst.state, Std.bind_ok, Std.uncurry_apply_pair, a.clientEst.orphaned,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte, a.clientEst.now,
      show ¬ ((0#u64 : U64) > 0#u64) by decide] at hCloseAt
    have hRepP : cliNext.reports.pending = false := by rw [hCliNextEq]; exact a.clientEst.reportsPending
    have hRowSelf : ({ a.clientRow0 with
        incarnation := { a.clientRow0.incarnation with state := conn.State.Established },
        orphaned := false, now := 0#u64 } : LoopbackTcpRow) = a.clientRow0 := by
      rw [← a.clientEst.state, ← a.clientEst.orphaned, ← a.clientEst.now]
    dsimp only at hRowSelf
    rw [hRowSelf] at hCloseAt
    have hUserCl : user.Conn.close
        vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
        vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
        vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
        vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
        a.clientRow0 = ok (.Ok (), cliNext) := by
      rw [hCliNextEq]
      unfold user.Conn.close user.Conn.close_refusal
      simp only [a.clientEst.sendFin, a.clientEst.state, ↓reduceIte, Std.bind_ok]
      unfold alive.Conn.idle_on
      simp only [a.clientEst.idle, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
      rw [unsent_zero_of_empty]
      swap
      · exact a.clientEst.sendBufLen
      rw [Std.bind_ok]
      simp only [↓reduceIte, lift, Std.bind_ok]
    rw [hUserCl, Std.bind_ok, Std.uncurry_apply_pair, hRepP] at hCloseAt
    simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok] at hCloseAt
    have hEqH := (Prod.mk.inj (Library.ok_inj hCloseAt)).2.symm
    rw [hEqH, hPut1]
  have hCliClosePendRoom : tsCliClose.pending = false ∧ tsCliClose.room_given = false ∧
      tsCliClose.entries.val = loopbackEntriesList a.serverEntry0 { a.clientEntry0 with room := 0#usize } tail.extraEntry := by
    have hC := hCliClose
    unfold sockets.tcp_calls.TcpSockets.close at hC
    rw [a.lookupClient, Std.bind_ok] at hC
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hC
    rw [hDropCli, Std.bind_ok] at hC
    obtain ⟨⟨rClose, hostC⟩, _, hTail⟩ := Library.bind_ok_inv hC
    have hTsPendRoomEnt : tsCliClose.pending = a.ss0.tcp.pending ∧ tsCliClose.room_given = a.ss0.tcp.room_given ∧
        tsCliClose.entries = alloc.vec.Vec.mk (a.ss0.tcp.entries.slice.set_opt 1#usize
          (some { a.clientEntry0 with room := 0#usize })) := by
      cases rClose with
      | none => simp at hTail; rw [← hTail]; exact ⟨rfl, rfl, rfl⟩
      | some r => cases r with
        | Err e =>
          cases e <;> simp [sockets.tcp.TcpSockets.mark_input] at hTail <;> rw [← hTail] <;>
            exact ⟨rfl, rfl, rfl⟩
        | Ok _ => simp [sockets.tcp.TcpSockets.mark_input] at hTail; rw [← hTail]; exact ⟨rfl, rfl, rfl⟩
    refine ⟨hTsPendRoomEnt.1.trans a.tcpPending, hTsPendRoomEnt.2.1.trans a.tcpRoomGiven, ?_⟩
    rw [hTsPendRoomEnt.2.2]
    show (a.ss0.tcp.entries.slice.set_opt 1#usize (some { a.clientEntry0 with room := 0#usize })).val = _
    rw [Slice.set_opt_val_eq, list_set_opt_some]
    change a.ss0.tcp.entries.val.set 1 { a.clientEntry0 with room := 0#usize } = _
    rw [a.tcpEntries]; cases tail <;> rfl
  let cliEnt1 : sockets.TcpEntry := { a.clientEntry0 with room := 0#usize }
  let ssCliClose : AppVecSockets := { a.ss0 with tcp := tsCliClose }
  -- 2. First close poll: client emits 40B FIN|ACK
  have hPull1 := bare_ip_loopback_pull_phase_quiet a.iface0 ssCliClose a.quiet0
    (by show tsCliClose.host.reports_owed = false; rw [hCliCloseHost]; exact a.hostReportsOwed)
    a.udpSendErr a.udpCount
  let ss1Pull : AppVecSockets := { ssCliClose with udp_quiet := true }
  let ss1 : AppVecSockets :=
    { ss1Pull with
      tcp := { ss1Pull.tcp with
        host := w.host1After, now := 0#u64, input := false,
        touched := false, called := false, reported := false }
      arrived_changed := false }
  have hFin1Poll := finish_egress_poll_no_pending
    { ss1Pull with tcp := { ss1Pull.tcp with host := w.host1After, now := 0#u64, input := false, touched := true } }
    rfl hCliClosePendRoom.2.1 hCliClosePendRoom.1
  obtain ⟨ip1, f1, d1, hFin1, hQ1, hF1Len, hEnc1, hIhl1, hTot1, hTos1, _, _, hMf1, hOff1, _, hPr1, hSrc1, hDst1, _, hPay1⟩ :=
    bare_ip_loopback_egress_one_tcp_frame_multi a.iface0 ss1Pull ss1
      w.host1Prep w.host1After a.serverRow0 w.clientRowFinSent tail.extraRow
      loopbackHdr20IpSend 20#usize 40#usize w.clientFinSegBytes false _
      a.quiet0 hCliCloseDue rfl rfl rfl rfl rfl (by decide) (by decide)
      (StackDifftest.usize_add_eq 20#usize 20#usize 40#usize rfl) (by decide)
      (w.poll1Prep tsCliClose.host (by rw [hCliCloseHost, hCliNextEq]))
      w.poll1Emit w.host1Rows w.host1Owed w.host1Def w.poll1Quiet hFin1Poll
  let iface1 : iface.InterfaceOf R0 MB0 := { a.iface0 with stack := { a.iface0.stack with ip := ip1, turn := .Second } }
  have hPull1b := bare_ip_loopback_pull_phase_quiet a.iface0 ss1Pull a.quiet0
    (by show tsCliClose.host.reports_owed = false; rw [hCliCloseHost]; exact a.hostReportsOwed) a.udpSendErr a.udpCount
  have hPoll1 := bare_ip_loopback_poll_synced a.iface0 a.iface0 a.iface0 iface1
    ⟨[], none⟩ ⟨[], none⟩ ⟨[f1], none⟩ ssCliClose ss1Pull ss1Pull ss1Pull ss1 false true .SocketStateChanged
    a.quiet0 a.iface0Now a.iface0Changed a.ss0ConfigGen
    hPull1 (bare_ip_loopback_receive_empty a.iface0 ss1Pull) hPull1b hFin1
  -- 3. Second close poll: server receives client FIN (Established -> CloseWait), emits 40B ACK
  have hRecv2 := bare_ip_loopback_receive_one_tcp_frame iface1 ss1 f1 d1 (.Row 0#usize) w.host2Rx hQ1
    (by show tsCliClose.count ≠ 0#usize; rw [hCliCloseCnt]; exact hCountNz)
    (by rw [hF1Len]; decide) (by rw [hF1Len]; decide)
    hEnc1 hIhl1 (by rw [hTot1, hF1Len]) hTos1 hMf1 hOff1 hPr1 hSrc1 hDst1
    (fun seg hVal => by
      rw [show ss1.tcp.host = w.host1After from rfl, w.host1Mtu]
      exact w.poll2Take seg (loopback_take_from_frame f1 d1 w.clientFinSegBytes hEnc1 hIhl1 hPay1 seg hVal))
  let ss2Rx : AppVecSockets :=
    { ss1 with
      tcp := { ss1.tcp with host := w.host2Rx, due_at := 0#u64, input := true, touched := true },
      arrived_changed := true }
  have hPull2 := bare_ip_loopback_pull_phase_quiet iface1 ss2Rx hQ1 w.host2RxRep a.udpSendErr a.udpCount
  let ss2Pull : AppVecSockets := { ss2Rx with udp_quiet := true }
  let ss2 : AppVecSockets :=
    { ss2Pull with
      tcp := { ss2Pull.tcp with
        host := w.host2After, now := 0#u64, input := false,
        touched := false, called := false, reported := false }
      arrived_changed := false }
  have hFin2Poll := finish_egress_poll_no_pending
    { ss2Pull with tcp := { ss2Pull.tcp with host := w.host2After, now := 0#u64, input := false, touched := true } }
    rfl hCliClosePendRoom.2.1 hCliClosePendRoom.1
  obtain ⟨ip2, f2, d2, hFin2, hQ2, hF2Len, hEnc2, hIhl2, hTot2, hTos2, _, _, hMf2, hOff2, _, hPr2, hSrc2, hDst2, _, hPay2⟩ :=
    bare_ip_loopback_egress_one_tcp_frame_multi iface1 ss2Pull ss2
      w.host2Prep w.host2After w.serverRowCw w.clientRowFinSent tail.extraRow
      loopbackHdr20IpSend 20#usize 40#usize w.serverFinAckSegBytes true _
      hQ1 rfl rfl rfl rfl rfl rfl (by decide) (by decide)
      (StackDifftest.usize_add_eq 20#usize 20#usize 40#usize rfl) (by decide)
      w.poll2Prep w.poll2Emit w.host2Rows w.host2Owed w.host2Def w.poll2Quiet hFin2Poll
  let iface2 : iface.InterfaceOf R0 MB0 := { iface1 with stack := { iface1.stack with ip := ip2, turn := .Second } }
  have hPrePull2 : iface.InterfaceOf.pull_phase vecTcpSocketsMemory udpSockMem iface1 ss1 = ok (true, iface1, ss1) :=
    bare_ip_loopback_pull_phase_quiet iface1 ss1 hQ1 w.host1Rep a.udpSendErr a.udpCount
  have hPoll2 := bare_ip_loopback_poll_synced iface1 iface1 iface1 iface2
    ⟨[f1], none⟩ ⟨[], none⟩ ⟨[f2], none⟩ ss1 ss1 ss2Rx ss2Pull ss2 true true .SocketStateChanged
    hQ1 a.iface0Now a.iface0Changed a.ss0ConfigGen hPrePull2 hRecv2 hPull2 hFin2
  exact ⟨{
    ssCliClose, ss1, ss2, iface1, iface2, f1, f2, d1, d2, hCliClose, hPoll1, hPoll2
    hEnc1, hEnc2, hQ2, hF2Len, hIhl2, hTot2, hTos2, hMf2, hOff2, hPr2, hSrc2, hDst2, hPay2
    host := rfl, entries := hCliClosePendRoom.2.2, count := hCliCloseCnt
    set := hCliCloseSet, now := rfl, udp := rfl, pending := hCliClosePendRoom.1
    room := hCliClosePendRoom.2.1, config := rfl, ifaceNow := a.iface0Now
    ifaceChanged := a.iface0Changed, ifaceConfig := rfl }⟩

/-- Statement 2 (Constructive Graceful Close, Settling, Reuse & Refusals):
from any reached post-echo `LoopbackTcpEstablishedPairAnchor` (two-row
`fullUnarmed` or three-row `withRearm`), constructively runs client `close`,
the first two close polls, server `status` (`may_recv = false`,
`send_queue = 0`), server `close` + `release_tcp` (immediate all-8 refusals
and pre-settle `Full` refusal in the two-row fixture), the remaining three
close and settling polls (settling slot `0` to `Use.Free`), and same-slot
`add_tcp` reuse on row `0` preserving `hClient` (and live replenished `hFresh`
in the three-row fixture) with post-reuse all-8 refusals. -/
theorem bare_ip_loopback_tcp_close_settle_reuse_from_echo
    {serverPort clientPort : U16} {tail : LoopbackListenerReplenishTail serverPort}
    (a : LoopbackTcpEstablishedPairAnchor serverPort clientPort tail)
    (w : LoopbackTcpCloseWireSteps a) :
    Nonempty (BareIpLoopbackTcpCloseReuseOutcome a) := by
  have hVecEntLaw : Machines.Storage.SliceLawful vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      vecTcpSocketsMemory.coreconvertAsMutSelf_EntriesSliceTcpEntryInst :=
    fun v => ⟨v.slice, fun s => alloc.vec.Vec.mk s, rfl, rfl, fun _ _ => rfl⟩
  have hCountEntry : a.ss0.tcp.count = loopbackEntriesCount tail.extraEntry :=
    anchor_entry_count a
  have hRowCntEq : ∀ r0 r1, tcpRows.count (loopbackTcpRowsOf r0 r1 tail.extraRow) =
      ok (loopbackEntriesCount tail.extraEntry) := by
    intro r0 r1; rw [loopbackTcpRowsOf_count]; cases tail <;> rfl
  obtain ⟨⟨ssCliClose, ss1, ss2, iface1, iface2, f1, f2, d1, d2, hCliClose, hPoll1, hPoll2,
    hEnc1, hEnc2, hQ2, hF2Len, hIhl2, hTot2, hTos2, hMf2, hOff2, hPr2, hSrc2, hDst2, hPay2,
    hHost2, hEntries2, hCount2, hSet2, hNow2, hUdp2, hPend2, hRoom2, hCfg2, hIfNow2,
    hIfChg2, hIfCfg2⟩⟩ := close_first_polls a w
  let cliEnt1 : sockets.TcpEntry := { a.clientEntry0 with room := 0#usize }
  -- 4. Server native status check: CloseWait, may_recv = false, send_queue = 0
  have hEnt2Val : ss2.tcp.entries.val = loopbackEntriesList a.serverEntry0 cliEnt1 tail.extraEntry :=
    hEntries2
  have hAt0_2 : ss2.tcp.entries.val[0]? = some a.serverEntry0 := by rw [hEnt2Val]; exact first_entry _ _ _
  have hLookAcc2 : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss2.tcp a.hAccepted = ok (.Ok 0#usize) :=
    row_of_at_entry (by rw [a.hAcceptedRow]; exact cast_u32_usize_0) hAt0_2 a.hAcceptedTag
  obtain ⟨srvStatusCw, hSrvSt, hStCw, hStMayRecv, hStSendQ, _⟩ :=
    tcpSockets_status_closeWait_empty hLookAcc2 hAt0_2 (by rw [w.srvCwGen]; exact a.serverEntryOpened)
      (by rw [hHost2, w.host2Rows]; exact loopbackTcpRowsOf_row0 _ _ _)
      w.srvCwState w.srvCwNotOrph w.srvCwSendEmpty w.srvCwRecvEmpty
  -- 5. Server native close (CloseWait, fin := Queued) + release_tcp (Use.Leaving, pending = true)
  obtain ⟨tsSrvClose, srvRowQueued, hSrvClose, hSrvQueuedEq, hSrvCloseRow0, _, _,
      hSrvCloseSet, hSrvCloseCnt, hSrvCloseNow, _, _, _, _, _⟩ :=
    tcpSockets_close_closeWait_spec (tcp := vecTcpSocketsMemory) vecTcpStorageLaws hVecEntLaw
      hLookAcc2 (by rw [hHost2, w.host2Rows]; exact loopbackTcpRowsOf_row0 _ _ _)
      w.srvCwState w.srvCwNotOrph w.srvCwNoFin w.srvCwSendEmpty
      (by rw [hNow2, hHost2, w.host2Clock])
      (by rw [hHost2, w.host2Clock, w.srvCwNow])
  have hSrvCloseDrop : sockets.tcp_calls.TcpSockets.drop_room vecTcpSocketsMemory ss2.tcp 0#usize =
      ok { ss2.tcp with entries := alloc.vec.Vec.mk (ss2.tcp.entries.slice.set_opt 0#usize
        (some { a.serverEntry0 with room := 0#usize })) } := by
    unfold sockets.tcp_calls.TcpSockets.drop_room
    rw [show vecTcpSocketsMemory.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut ss2.tcp.entries =
      ok (ss2.tcp.entries.slice, fun s => alloc.vec.Vec.mk s) from rfl,
      Std.bind_ok, Std.uncurry_apply_pair]
    have hGm : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry)
        ss2.tcp.entries.slice 0#usize =
        ok (some a.serverEntry0, fun y => ss2.tcp.entries.slice.set_opt 0#usize y) := by
      unfold core.slice.Slice.get_mut core.slice.index.SliceIndexUsizeSlice
      change ok (ss2.tcp.entries.val[0]?, _) = _; rw [hAt0_2]
    rw [hGm, Std.bind_ok, Std.uncurry_apply_pair]
  let srvEntDrop : sockets.TcpEntry := { a.serverEntry0 with room := 0#usize }
  have hSrvCloseExact : tsSrvClose.entries.val = loopbackEntriesList srvEntDrop cliEnt1 tail.extraEntry ∧
      tsSrvClose.room_given = false ∧ tsSrvClose.host =
        { w.host2After with rows := loopbackTcpRowsOf srvRowQueued w.clientRowFinSent tail.extraRow } := by
    have hC := hSrvClose
    unfold sockets.tcp_calls.TcpSockets.close at hC
    rw [hLookAcc2, Std.bind_ok] at hC
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hC
    rw [hSrvCloseDrop, Std.bind_ok] at hC
    obtain ⟨⟨rC, hostC⟩, hCloseAt, hTail⟩ := Library.bind_ok_inv hC
    have hH : tsSrvClose.host = hostC ∧ tsSrvClose.entries =
        alloc.vec.Vec.mk (ss2.tcp.entries.slice.set_opt 0#usize (some srvEntDrop)) ∧
        tsSrvClose.room_given = false := by
      cases rC with
      | none => simp at hTail; rw [← hTail]; exact ⟨rfl, rfl, hRoom2⟩
      | some r => cases r with
        | Err e =>
          cases e <;> simp [sockets.tcp.TcpSockets.mark_input] at hTail <;> rw [← hTail] <;>
            exact ⟨rfl, rfl, hRoom2⟩
        | Ok _ => simp [sockets.tcp.TcpSockets.mark_input] at hTail; rw [← hTail]; exact ⟨rfl, rfl, hRoom2⟩
    refine ⟨?_, hH.2.2, ?_⟩
    · rw [hH.2.1]; show (ss2.tcp.entries.slice.set_opt 0#usize (some srvEntDrop)).val = _
      rw [Slice.set_opt_val_eq, list_set_opt_some]
      change ss2.tcp.entries.val.set 0 srvEntDrop = _; rw [hEnt2Val]; cases tail <;> rfl
    · rw [hH.1]
      obtain ⟨put0, hMut0, hPut0⟩ := loopbackTcpRowsOf_row_mut0 w.serverRowCw w.clientRowFinSent tail.extraRow
      change stream.Tcp.close_at vecTcpMemory ss2.tcp.host ss2.tcp.now 0#usize =
        ok (rC, hostC) at hCloseAt
      rw [hHost2, hNow2] at hCloseAt
      unfold stream.Tcp.close_at at hCloseAt
      have hStepClk : Tcp.step_clock vecTcpMemory w.host2After 0#u64 =
          ok (0#u64, w.host2After) := by
        exact loopback_step_clock_zero w.host2After w.host2Clock
      have hMut0' : tcpRows.row_mut
          (loopbackTcpRowsOf w.serverRowCw w.clientRowFinSent tail.extraRow) 0#usize = ok (some w.serverRowCw, put0) := hMut0
      rw [hStepClk, Std.bind_ok, Std.uncurry_apply_pair, w.host2Rows, hMut0', Std.bind_ok,
        Std.uncurry_apply_pair] at hCloseAt
      simp only [w.srvCwState, Std.bind_ok, Std.uncurry_apply_pair, w.srvCwNotOrph,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte, w.srvCwNow,
        show ¬ ((0#u64 : U64) > 0#u64) by decide] at hCloseAt
      have hRowSelf : ({ w.serverRowCw with
          incarnation := { w.serverRowCw.incarnation with state := conn.State.CloseWait },
          orphaned := false, now := 0#u64 } : LoopbackTcpRow) = w.serverRowCw := by
        rw [← w.srvCwState, ← w.srvCwNotOrph, ← w.srvCwNow]
      dsimp only at hRowSelf; rw [hRowSelf] at hCloseAt
      have hUserCl : user.Conn.close
          vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
          vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
          vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
          vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
          w.serverRowCw = ok (.Ok (), srvRowQueued) := by
        rw [hSrvQueuedEq]; unfold user.Conn.close user.Conn.close_refusal
        simp only [w.srvCwNoFin, w.srvCwState, ↓reduceIte, Std.bind_ok]
        rw [unsent_zero_of_empty]
        swap
        · exact w.srvCwSendEmpty
        rw [Std.bind_ok]
        simp only [↓reduceIte, lift, Std.bind_ok]
      have hRepP : srvRowQueued.reports.pending = false := by rw [hSrvQueuedEq]; exact w.srvCwRepPending
      rw [hUserCl, Std.bind_ok, Std.uncurry_apply_pair, hRepP] at hCloseAt
      simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok] at hCloseAt
      rw [(Prod.mk.inj (Library.ok_inj hCloseAt)).2.symm, hPut0]
  let ssSrvClose : AppVecSockets := { ss2 with tcp := tsSrvClose }
  have hAt0SrvCl : ssSrvClose.tcp.entries.val[0]? = some srvEntDrop := by
    rw [show ssSrvClose.tcp.entries.val = tsSrvClose.entries.val from rfl, hSrvCloseExact.1]; exact first_entry _ _ _
  have hLookAccSrvCl : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ssSrvClose.tcp a.hAccepted = ok (.Ok 0#usize) :=
    row_of_at_entry (by rw [a.hAcceptedRow]; exact cast_u32_usize_0) hAt0SrvCl a.hAcceptedTag
  obtain ⟨ssRel, srvRowRel, esRel, hRelCall, hSrvRelEq, hRelRow0, _, _, hRelUdp, hRelSet, hRelCnt,
      hRelPend, _, _, hRelCfg0, hRelRoom0, hRelHostFn, hRelRef, hRelLen,
      ⟨e0Leav, hAt0Leav, hE0Tag0, hE0Leav, hE0Gen⟩, hOtherLeav, hRelRowErr, _⟩ :=
    socketSet_release_tcp_closeWait_queued_spec (tcp := vecTcpSocketsMemory) (udp := udpSockMem)
      vecTcpStorageLaws hVecEntLaw a.hAcceptedTagNz hLookAccSrvCl rfl
      (by show ssSrvClose.tcp.entries.val[0]? = _; exact hAt0SrvCl)
      (by show a.serverEntry0.opened = some srvRowQueued.generation
          rw [hSrvQueuedEq, w.srvCwGen]; exact a.serverEntryOpened)
      hSrvCloseRow0 (by rw [hSrvQueuedEq]; exact w.srvCwState) (by rw [hSrvQueuedEq]; exact w.srvCwNotOrph)
      (by rw [hSrvQueuedEq])
      (by rw [show ssSrvClose.tcp.now = tsSrvClose.now from rfl, hSrvCloseNow,
            show ssSrvClose.tcp.host = tsSrvClose.host from rfl, hSrvCloseExact.2.2, w.host2Clock, hNow2])
      (by rw [show ssSrvClose.tcp.host = tsSrvClose.host from rfl, hSrvCloseExact.2.2, w.host2Clock,
            hSrvQueuedEq, w.srvCwNow])
  have hRelEntEq : ssRel.tcp.entries.slice = esRel := Library.ok_inj hRelRef
  have hRelEntList : ssRel.tcp.entries.val = loopbackEntriesList e0Leav cliEnt1 tail.extraEntry := by
    have hVal : ssRel.tcp.entries.val = esRel.val := congrArg Slice.val hRelEntEq
    rw [hVal]
    exact release_entries_list esRel ssSrvClose.tcp.entries.val srvEntDrop e0Leav cliEnt1 tail.extraEntry
      hSrvCloseExact.1 hRelLen hAt0Leav hOtherLeav
  have hRelHostEq : ssRel.tcp.host =
      { w.host2After with rows := loopbackTcpRowsOf srvRowRel w.clientRowFinSent tail.extraRow } := by
    have hH := hRelHostFn (loopbackTcpRowsOf srvRowRel w.clientRowFinSent tail.extraRow) (by
      obtain ⟨put0, hMut0, hPut0⟩ := loopbackTcpRowsOf_row_mut0 srvRowQueued w.clientRowFinSent tail.extraRow
      refine ⟨put0, ?_, hPut0 _⟩
      show tcpRows.row_mut tsSrvClose.host.rows 0#usize = _; rw [hSrvCloseExact.2.2]; exact hMut0)
    rw [hH, show ssSrvClose.tcp.host = tsSrvClose.host from rfl, hSrvCloseExact.2.2,
      w.host2Rep, show srvRowRel.reports.pending = false by rw [hSrvRelEq, hSrvQueuedEq]; exact w.srvCwRepPending]
    simp [w.host2Rep]
  have hRelRoom : ssRel.tcp.room_given = false := hRelRoom0.trans hSrvCloseExact.2.1
  have hRelCntVal : ssRel.tcp.count = match tail with | .fullUnarmed => 1#usize | .withRearm .. => 2#usize := by
    rw [hRelCnt]; change core.num.Usize.saturating_sub tsSrvClose.count 1#usize = _
    rw [hSrvCloseCnt]
    rw [hCount2, hCountEntry]
    exact count_after_release tail
  have hRelCntNz : ssRel.tcp.count ≠ 0#usize := fun zero => released_count_nonzero tail (hRelCntVal.symm.trans zero)
  have hPreFull : tail = .fullUnarmed →
      sockets.SocketSet.add_tcp vecTcpSocketsMemory udpSockMem ssRel = ok (.Err (), ssRel) := by
    intro hT
    have noRow : tail.extraRow = none := congrArg LoopbackListenerReplenishTail.extraRow hT
    have noEntry : tail.extraEntry = none := congrArg LoopbackListenerReplenishTail.extraEntry hT
    exact add_tcp_full_two_row_leaving_named ssRel e0Leav cliEnt1
      (by rw [hRelHostEq, noRow]; exact loopbackTcpRowsOf_count _ _ none)
      (by rw [hRelEntList, noEntry]; rfl) hE0Leav a.clientEntryNamed
  -- 6. Third close poll: client receives server ACK (FinWait1 -> FinWait2), server emits FIN (CloseWait -> LastAck)
  have hPrePull3 := bare_ip_loopback_pull_phase_quiet iface2 ssRel hQ2
    (by rw [hRelHostEq]; exact w.host2Rep)
    (by rw [hRelUdp, show ssSrvClose.udp = ss2.udp from rfl, hUdp2]; exact a.udpSendErr)
    (by rw [hRelUdp, show ssSrvClose.udp = ss2.udp from rfl, hUdp2]; exact a.udpCount)
  have hRecv3 := bare_ip_loopback_receive_one_tcp_frame iface2 { ssRel with udp_quiet := true } f2 d2 (.Row 1#usize) w.host3Rx hQ2
    hRelCntNz (by rw [hF2Len]; decide) (by rw [hF2Len]; decide)
    hEnc2 hIhl2 (by rw [hTot2, hF2Len]) hTos2 hMf2 hOff2 hPr2 hSrc2 hDst2
    (fun seg hVal => by
      rw [show ssRel.tcp.host.device_mtu = 1500#u32 by rw [hRelHostEq]; exact w.host2Mtu]
      exact w.poll3Take ssRel.tcp.host (by rw [hRelHostEq, hSrvRelEq, hSrvQueuedEq]) seg
        (loopback_take_from_frame f2 d2 w.serverFinAckSegBytes hEnc2 hIhl2 hPay2 seg hVal))
  let ss3Rx : AppVecSockets :=
    { ssRel with
      tcp := { ssRel.tcp with host := w.host3Rx, due_at := 0#u64, input := true, touched := true },
      arrived_changed := true }
  have hPull3 := bare_ip_loopback_pull_phase_quiet iface2 { ss3Rx with udp_quiet := true } hQ2 w.host3RxRep
    (by rw [show ss3Rx.udp = ssRel.udp from rfl, hRelUdp, show ssSrvClose.udp = ss2.udp from rfl, hUdp2]; exact a.udpSendErr)
    (by rw [show ss3Rx.udp = ssRel.udp from rfl, hRelUdp, show ssSrvClose.udp = ss2.udp from rfl, hUdp2]; exact a.udpCount)
  let ss3Pull : AppVecSockets := { ss3Rx with udp_quiet := true }
  let ss3 : AppVecSockets :=
    { ss3Pull with
      tcp := { ss3Pull.tcp with
        host := w.host3After, now := 0#u64, input := false,
        touched := false, called := false, reported := false, pending := true }
      arrived_changed := false }
  have hCliNotLeav : cliEnt1.state ≠ .Leaving := by show a.clientEntry0.state ≠ .Leaving; rw [a.clientEntryNamed]; intro h; cases h
  have hSettle3 : Tcp.settle vecTcpMemory w.host3After 0#usize = ok (false, w.host3After) :=
    tcp_settle_not_closed (by rw [w.host3Rows]; exact loopbackTcpRowsOf_row0 _ _ _) (by rw [w.poll3NotClosed]; intro h; cases h)
  have hFin3Poll := finish_egress_poll_leaving_slot0_open
    { ss3Pull with tcp := { ss3Pull.tcp with host := w.host3After, now := 0#u64, input := false, touched := true } }
    e0Leav cliEnt1 tail.extraEntry rfl hRelRoom hRelPend w.host3Rep
    (by rw [w.host3Rows]; exact hRowCntEq _ _) hRelEntList hE0Leav hCliNotLeav (tail_entry_not_leaving tail) hSettle3
  obtain ⟨ip3, f3, d3, hFin3, hQ3, hF3Len, hEnc3, hIhl3, hTot3, hTos3, _, _, hMf3, hOff3, _, hPr3, hSrc3, hDst3, _, hPay3⟩ :=
    bare_ip_loopback_egress_one_tcp_frame_multi iface2 ss3Pull ss3
      w.host3Prep w.host3After w.serverRowLastAck w.clientRowFw2 tail.extraRow
      loopbackHdr20IpSend 20#usize 40#usize w.serverFinSegBytes true _
      hQ2 rfl rfl rfl rfl rfl rfl (by decide) (by decide)
      (StackDifftest.usize_add_eq 20#usize 20#usize 40#usize rfl) (by decide)
      w.poll3Prep w.poll3Emit w.host3Rows w.host3Owed w.host3Def w.poll3Quiet hFin3Poll
  let iface3 : iface.InterfaceOf R0 MB0 := { iface2 with stack := { iface2.stack with ip := ip3, turn := .Second } }
  have hRelCfg : ssRel.config_gen = iface2.stack.config_gen :=
    hRelCfg0.trans (hCfg2.trans (a.ss0ConfigGen.trans hIfCfg2.symm))
  have hPoll3 := bare_ip_loopback_poll_synced iface2 iface2 iface2 iface3
    ⟨[f2], none⟩ ⟨[], none⟩ ⟨[f3], none⟩ ssRel { ssRel with udp_quiet := true }
    { ss3Rx with udp_quiet := true } ss3Pull ss3 true true .SocketStateChanged
    hQ2 hIfNow2 hIfChg2 hRelCfg hPrePull3 hRecv3 hPull3 hFin3
  -- 7. Fourth close poll: client receives server FIN (FinWait2 -> TimeWait), emits 40B final ACK
  have hRecv4 := bare_ip_loopback_receive_one_tcp_frame iface3 ss3 f3 d3 (.Row 1#usize) w.host4Rx hQ3
    hRelCntNz (by rw [hF3Len]; decide) (by rw [hF3Len]; decide)
    hEnc3 hIhl3 (by rw [hTot3, hF3Len]) hTos3 hMf3 hOff3 hPr3 hSrc3 hDst3
    (fun seg hVal => by
      rw [show ss3.tcp.host = w.host3After from rfl, w.host3Mtu]
      exact w.poll4Take seg (loopback_take_from_frame f3 d3 w.serverFinSegBytes hEnc3 hIhl3 hPay3 seg hVal))
  let ss4Rx : AppVecSockets :=
    { ss3 with
      tcp := { ss3.tcp with host := w.host4Rx, due_at := 0#u64, input := true, touched := true },
      arrived_changed := true }
  have hPull4 := bare_ip_loopback_pull_phase_quiet iface3 ss4Rx hQ3 w.host4RxRep
    (by rw [show ss4Rx.udp = ssRel.udp from rfl, hRelUdp, show ssSrvClose.udp = ss2.udp from rfl, hUdp2]; exact a.udpSendErr)
    (by rw [show ss4Rx.udp = ssRel.udp from rfl, hRelUdp, show ssSrvClose.udp = ss2.udp from rfl, hUdp2]; exact a.udpCount)
  let ss4Pull : AppVecSockets := { ss4Rx with udp_quiet := true }
  let ss4 : AppVecSockets :=
    { ss4Pull with
      tcp := { ss4Pull.tcp with
        host := w.host4After, now := 0#u64, input := false,
        touched := false, called := false, reported := false, pending := true }
      arrived_changed := false }
  have hSettle4 : Tcp.settle vecTcpMemory w.host4After 0#usize = ok (false, w.host4After) :=
    tcp_settle_not_closed (by rw [w.host4Rows]; exact loopbackTcpRowsOf_row0 _ _ _) (by rw [w.poll3NotClosed]; intro h; cases h)
  have hFin4Poll := finish_egress_poll_leaving_slot0_open
    { ss4Pull with tcp := { ss4Pull.tcp with host := w.host4After, now := 0#u64, input := false, touched := true } }
    e0Leav cliEnt1 tail.extraEntry rfl hRelRoom rfl w.host4Rep
    (by rw [w.host4Rows]; exact hRowCntEq _ _) hRelEntList hE0Leav hCliNotLeav (tail_entry_not_leaving tail) hSettle4
  obtain ⟨ip4, f4, d4, hFin4, hQ4, hF4Len, hEnc4, hIhl4, hTot4, hTos4, _, _, hMf4, hOff4, _, hPr4, hSrc4, hDst4, _, hPay4⟩ :=
    bare_ip_loopback_egress_one_tcp_frame_multi iface3 ss4Pull ss4
      w.host4Prep w.host4After w.serverRowLastAck w.clientRowTw tail.extraRow
      loopbackHdr20IpSend 20#usize 40#usize w.clientFinalAckSegBytes true _
      hQ3 rfl rfl rfl rfl rfl rfl (by decide) (by decide)
      (StackDifftest.usize_add_eq 20#usize 20#usize 40#usize rfl) (by decide)
      w.poll4Prep w.poll4Emit w.host4Rows w.host4Owed w.host4Def w.poll4Quiet hFin4Poll
  let iface4 : iface.InterfaceOf R0 MB0 := { iface3 with stack := { iface3.stack with ip := ip4, turn := .Second } }
  have hPrePull4 : iface.InterfaceOf.pull_phase vecTcpSocketsMemory udpSockMem iface3 ss3 = ok (true, iface3, ss3) :=
    bare_ip_loopback_pull_phase_quiet iface3 ss3 hQ3 w.host3Rep
      (by rw [show ss3.udp = ssRel.udp from rfl, hRelUdp, show ssSrvClose.udp = ss2.udp from rfl, hUdp2]; exact a.udpSendErr)
      (by rw [show ss3.udp = ssRel.udp from rfl, hRelUdp, show ssSrvClose.udp = ss2.udp from rfl, hUdp2]; exact a.udpCount)
  have hPoll4 := bare_ip_loopback_poll_synced iface3 iface3 iface3 iface4
    ⟨[f3], none⟩ ⟨[], none⟩ ⟨[f4], none⟩ ss3 ss3 ss4Rx ss4Pull ss4 true true .SocketStateChanged
    hQ3 hIfNow2 hIfChg2 hRelCfg hPrePull4 hRecv4 hPull4 hFin4
  -- 8. Fifth close poll (settling poll): server receives final ACK (LastAck -> Closed), settles slot 0 -> Use.Free
  have hRecv5 := bare_ip_loopback_receive_one_tcp_frame iface4 ss4 f4 d4 (.Row 0#usize) w.host5Rx hQ4
    hRelCntNz (by rw [hF4Len]; decide) (by rw [hF4Len]; decide)
    hEnc4 hIhl4 (by rw [hTot4, hF4Len]) hTos4 hMf4 hOff4 hPr4 hSrc4 hDst4
    (fun seg hVal => by
      rw [show ss4.tcp.host = w.host4After from rfl, w.host4Mtu]
      exact w.poll5Take seg (loopback_take_from_frame f4 d4 w.clientFinalAckSegBytes hEnc4 hIhl4 hPay4 seg hVal))
  let ss5Rx : AppVecSockets :=
    { ss4 with
      tcp := { ss4.tcp with host := w.host5Rx, due_at := 0#u64, input := true, touched := true },
      arrived_changed := true }
  have hPull5 := bare_ip_loopback_pull_phase_quiet iface4 ss5Rx hQ4 w.host5RxRep
    (by rw [show ss5Rx.udp = ssRel.udp from rfl, hRelUdp, show ssSrvClose.udp = ss2.udp from rfl, hUdp2]; exact a.udpSendErr)
    (by rw [show ss5Rx.udp = ssRel.udp from rfl, hRelUdp, show ssSrvClose.udp = ss2.udp from rfl, hUdp2]; exact a.udpCount)
  let ss5Pull : AppVecSockets := { ss5Rx with udp_quiet := true }
  obtain ⟨hostReset, _, hSettle5, _, _, hResetSameCnt, _, _, _, _⟩ :=
    tcp_settle_closed_row_spec (tcp := vecTcpSocketsMemory) vecTcpStorageLaws
      (by rw [w.host5RxRows]; exact loopbackTcpRowsOf_row0 _ _ _)
      w.srvClosedState w.srvClosedNoRep w.srvClosedNoRst w.host5RxPrep
  have hRowCnt5 : tcpRows.count w.host5Rx.rows = ok (loopbackEntriesCount tail.extraEntry) := by
    rw [w.host5RxRows]; exact hRowCntEq _ _
  have hRowCntReset : tcpRows.count hostReset.rows = ok (loopbackEntriesCount tail.extraEntry) :=
    hResetSameCnt.trans hRowCnt5
  obtain ⟨hFin5Poll, hEntries5Val⟩ := finish_egress_poll_leaving_slot0_settles
    { ss5Pull with tcp := { ss5Pull.tcp with now := 0#u64, input := false, touched := true } }
    hostReset e0Leav cliEnt1 tail.extraEntry rfl hRelRoom rfl w.host5RxRep hRelCntNz
    hRowCnt5 hRowCntReset hRelEntList hE0Leav hCliNotLeav (tail_entry_not_leaving tail) hSettle5
  let e0Free : sockets.TcpEntry := { e0Leav with state := .Free }
  let entries5 : alloc.vec.Vec sockets.TcpEntry :=
    alloc.vec.Vec.mk (ssRel.tcp.entries.slice.set_opt 0#usize (some e0Free))
  let ss5 : AppVecSockets :=
    { ss5Pull with
      tcp := { ss5Pull.tcp with
        host := hostReset, entries := entries5,
        now := 0#u64, input := false, touched := false, called := false, reported := false, pending := false }
      arrived_changed := false }
  have hFin5 := bare_ip_loopback_egress_quiet_multi iface4 ss5Pull ss5 _ hQ4 rfl rfl w.poll5Quiet hFin5Poll
  have hPrePull5 : iface.InterfaceOf.pull_phase vecTcpSocketsMemory udpSockMem iface4 ss4 = ok (true, iface4, ss4) :=
    bare_ip_loopback_pull_phase_quiet iface4 ss4 hQ4 w.host4Rep
      (by rw [show ss4.udp = ssRel.udp from rfl, hRelUdp, show ssSrvClose.udp = ss2.udp from rfl, hUdp2]; exact a.udpSendErr)
      (by rw [show ss4.udp = ssRel.udp from rfl, hRelUdp, show ssSrvClose.udp = ss2.udp from rfl, hUdp2]; exact a.udpCount)
  have hPoll5 := bare_ip_loopback_poll_synced iface4 iface4 iface4 iface4
    ⟨[f4], none⟩ ⟨[], none⟩ ⟨[], none⟩ ss4 ss4 ss5Rx ss5Pull ss5 true true .SocketStateChanged
    hQ4 hIfNow2 hIfChg2 hRelCfg hPrePull5 hRecv5 hPull5 hFin5
  -- 9. Same-slot native add_tcp reuse on row 0 preserving hClient and optional replenished hFresh
  have hCnt5Lt : ss5.tcp.count.val < Usize.max := by
    show ssRel.tcp.count.val < Usize.max; rw [hRelCntVal]
    exact released_count_lt_max tail
  obtain ⟨hReuse, ssReused, hReuseAdd, hReuseRow0, hReusedSet, hReusedAt1, hReusedAt2⟩ :=
    add_tcp_reuses_free_slot0 ss5 e0Free cliEnt1 tail.extraEntry hRowCntReset hEntries5Val rfl
      (by show e0Leav.generation < core.num.U32.MAX; rw [hE0Gen]; exact a.serverEntryGenLt) hCnt5Lt
  have hSameRow : hReuse.row = a.hAccepted.row := hReuseRow0.trans a.hAcceptedRow.symm
  have hSet5Eq : ss5.tcp.set = a.ss0.tcp.set := by
    show ssRel.tcp.set = _; rw [hRelSet, show ssSrvClose.tcp.set = tsSrvClose.set from rfl, hSrvCloseSet]
    exact hSet2
  have hRowsLe5 : ∀ r, sockets.tcp.TcpSockets.rows vecTcpSocketsMemory ss5.tcp = ok r → r.val ≤ U32.max := by
    intro r hr
    have hR : sockets.tcp.TcpSockets.rows vecTcpSocketsMemory ss5.tcp = ok (loopbackEntriesCount tail.extraEntry) := by
      unfold sockets.tcp.TcpSockets.rows Tcp.memory; rw [Std.bind_ok]; exact hRowCntReset
    have hEq := Library.ok_inj (hr.symm.trans hR); subst hEq
    exact entry_count_le_max tail
  have hGenPres : ∀ e, ss5.tcp.entries.slice[UScalar.cast .Usize a.hAccepted.row]? = some e →
      e.generation = a.serverEntry0.generation := by
    intro e he
    have hAt0 : ss5.tcp.entries.slice[UScalar.cast .Usize a.hAccepted.row]? = some e0Free := by
      rw [a.hAcceptedRow, cast_u32_usize_0]; change entries5.val[0]? = some e0Free; rw [hEntries5Val]; exact first_entry _ _ _
    have hEq := Option.some.inj (he.symm.trans hAt0); subst hEq; exact hE0Gen
  obtain ⟨hFreshTag, hDistinct, hReuseLive0, hStalePostRow, _⟩ :=
    socketSet_add_tcp_same_slot_reuse_fresh hVecEntLaw (ss := ss5) (hOld := a.hAccepted)
      (gOld := a.serverEntry0.generation) rfl hRowsLe5 (by rw [hSet5Eq]; exact a.hAcceptedTagOf)
      hGenPres hReuseAdd hSameRow
  have hReuseLive : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ssReused.tcp hReuse = ok (.Ok 0#usize) := by
    simpa [hReuseRow0, cast_u32_usize_0] using hReuseLive0
  have hClientLive : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ssReused.tcp a.hClient = ok (.Ok 1#usize) :=
    row_of_at_entry (by rw [a.hClientRow]; exact cast_u32_usize_1) hReusedAt1 a.hClientTag
  have hFreshLive : ∀ r e hFresh h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11,
      tail = .withRearm r e hFresh h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 →
      sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ssReused.tcp hFresh = ok (.Ok 2#usize) := by
    intro r e hFresh h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hT
    have hExtra : tail.extraEntry = some e := congrArg LoopbackListenerReplenishTail.extraEntry hT
    exact row_of_at_entry (by rw [h9]; exact cast_u32_usize_2) (hReusedAt2 e hExtra) h10
  exact ⟨{
    ssCliClose, iface1, iface2, iface3, iface4, iface5 := iface4,
    ss1, ss2, ssSrvClose, ssRel, ss3, ss4, ss5, ssReused,
    clientFinFrame := f1, serverFinAckFrame := f2, serverFinFrame := f3, clientFinalAckFrame := f4,
    d1, d2, d3, d4, srvStatusCw, hReuse,
    clientCloseCall := hCliClose, poll1 := hPoll1, poll2 := hPoll2,
    serverStatusCall := hSrvSt, serverStatusState := hStCw,
    serverStatusMayRecvFalse := hStMayRecv, serverStatusSendQueueZero := hStSendQ,
    serverCloseCall := hSrvClose, serverReleaseCall := hRelCall,
    releasedPending := hRelPend,
    releasedRefusals := loopbackStaleHandleRefusals_of_row_of_err hRelRowErr,
    preSettleFullTwoRow := hPreFull,
    poll3 := hPoll3, poll4 := hPoll4, poll5Settle := hPoll5,
    settledPendingFalse := rfl,
    reuseAddCall := hReuseAdd, reuseSameRow := hSameRow, reuseRowZero := hReuseRow0,
    reuseFreshTag := hFreshTag, reuseDistinct := hDistinct,
    reuseLive := hReuseLive, clientStillLive := hClientLive,
    replenishedStillLive := hFreshLive,
    postReuseRefusals := loopbackStaleHandleRefusals_of_row_of_err hStalePostRow,
    frame1Enc := hEnc1, frame2Enc := hEnc2, frame3Enc := hEnc3, frame4Enc := hEnc4 }⟩

/-- Combined constructive headline chaining Statement 1 (5-poll native echo)
directly into Statement 2 (5-poll graceful close, settling, same-slot reuse,
and full executable stale-handle refusals) for both two-row (`fullUnarmed`)
and three-row (`withRearm`) fixtures. -/
theorem bare_ip_loopback_tcp_echo_close_settle_reuse
    {serverPort clientPort : U16} {tail : LoopbackListenerReplenishTail serverPort}
    (a : LoopbackTcpEstablishedPairAnchor serverPort clientPort tail)
    (wEcho : LoopbackTcpEchoWireSteps a)
    (scratch clientOut : Slice U8)
    (hScratchFits : 6 ≤ scratch.length) (hOutFits : 6 ≤ clientOut.length)
    (wClose : ∀ out : BareIpLoopbackTcpEchoOutcome a scratch clientOut,
      LoopbackTcpCloseWireSteps out.echoAnchor) :
    ∃ (echoOut : BareIpLoopbackTcpEchoOutcome a scratch clientOut),
      Nonempty (BareIpLoopbackTcpCloseReuseOutcome echoOut.echoAnchor) := by
  obtain ⟨echoOut⟩ := bare_ip_loopback_tcp_echo_from_established a wEcho scratch clientOut hScratchFits hOutFits
  exact ⟨echoOut, bare_ip_loopback_tcp_close_settle_reuse_from_echo echoOut.echoAnchor (wClose echoOut)⟩

#print axioms bare_ip_loopback_tcp_close_settle_reuse_from_echo
#print axioms bare_ip_loopback_tcp_echo_close_settle_reuse

end StackGlue.Poll
