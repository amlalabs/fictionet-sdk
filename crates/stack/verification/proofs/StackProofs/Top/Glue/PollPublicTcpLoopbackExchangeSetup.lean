import StackProofs.Top.Glue.PollBareIpLoopbackConfigure
import StackProofs.Top.Glue.PollConfiguredPublicApplications
import UdpLayer.Top.InUse
import TcpLayer.Top.Calls.Sizes
import UdpLayer.Top.New
import TcpLayer.Top.Calls.InUse
import StackProofs.Effect.Stack.SocketSetNew
import StackProofs.Top.Glue.PollNoUdpSocket
import StackProofs.Top.Glue.PollPublicTcpLoopbackAdd
import StackProofs.Lemmas.VecMemoryMatches

/-! # Constructive two-row owned TCP `SocketSet` and pair-addition fixture

Pairs `bare_ip_loopback_interface_configure` (`192.0.2.1/32`, MTU `1500`) with
`owned_tcp_two_row_constructor` and `owned_udp_two_row_constructor`, executes
`SocketSet.new` and two public `SocketSet.add_tcp` calls, and returns distinct
server (`row = 0`) and client (`row = 1`) handles with exact row and entry
readbacks and zero caller setup premises. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}
  {im : IpMemory} {ipArenas : im.Arenas}

namespace StackGlue.Poll

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private def vecOf {α : Type} (xs : List α) (bound : xs.length ≤ Usize.max) : alloc.vec.Vec α :=
  alloc.vec.Vec.from xs bound

private theorem vec_read {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.Insts.CoreConvertAsRefSlice α).as_ref v = ok v.slice := rfl

private theorem vec_write {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice α).as_mut v = ok (v.slice, alloc.vec.Vec.mk) := rfl

/-- Initial two-slot TCP entry table. -/
def loopbackTcpEntriesTwo : alloc.vec.Vec sockets.TcpEntry :=
  vecOf [sockets.TcpEntry.EMPTY, sockets.TcpEntry.EMPTY] (by scalar_tac)

/-- Initial two-slot UDP entry table. -/
def loopbackUdpEntriesTwo : alloc.vec.Vec sockets.UdpEntry :=
  vecOf [sockets.UdpEntry.EMPTY, sockets.UdpEntry.EMPTY] (by scalar_tac)

private theorem slice_update_id {α : Type} (s : Slice α) (i : Usize) (entry : α)
    (within : i.val < s.length) (same : s.val.set i.val entry = s.val) :
    Slice.update s i entry = ok s := by
  obtain ⟨updated, run, value⟩ := StackDifftest.ok_of_spec (Slice.update_spec s i entry within)
  have equal : updated = s := by
    rw [value]
    apply Slice.ext
    rwa [Slice.set_val_eq]
  rwa [equal] at run

private theorem tcp_entries_two_match :
    sockets.tcp.TcpSockets.entries_match_loop 2#usize loopbackTcpEntriesTwo.slice 0#usize =
      ok loopbackTcpEntriesTwo.slice := by
  have one : sockets.tcp.TcpSockets.entries_match_loop 2#usize loopbackTcpEntriesTwo.slice 1#usize =
      ok loopbackTcpEntriesTwo.slice := by
    rw [sockets.tcp.TcpSockets.entries_match_loop]
    simp only [show (1#usize : Usize) < 2#usize by decide, ↓reduceIte,
      slice_update_id loopbackTcpEntriesTwo.slice 1#usize sockets.TcpEntry.EMPTY (by decide) rfl,
      Std.bind_ok, StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl]
    rw [sockets.tcp.TcpSockets.entries_match_loop]
    simp
  rw [sockets.tcp.TcpSockets.entries_match_loop]
  simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte,
    slice_update_id loopbackTcpEntriesTwo.slice 0#usize sockets.TcpEntry.EMPTY (by decide) rfl,
    Std.bind_ok, StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, one]

private theorem udp_entries_two_match :
    sockets.udp.UdpSockets.entries_match_loop 2#usize loopbackUdpEntriesTwo.slice 0#usize =
      ok loopbackUdpEntriesTwo.slice := by
  have one : sockets.udp.UdpSockets.entries_match_loop 2#usize loopbackUdpEntriesTwo.slice 1#usize =
      ok loopbackUdpEntriesTwo.slice := by
    rw [sockets.udp.UdpSockets.entries_match_loop]
    simp only [show (1#usize : Usize) < 2#usize by decide, ↓reduceIte,
      slice_update_id loopbackUdpEntriesTwo.slice 1#usize sockets.UdpEntry.EMPTY (by decide) rfl,
      Std.bind_ok, StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl]
    rw [sockets.udp.UdpSockets.entries_match_loop]
    simp
  rw [sockets.udp.UdpSockets.entries_match_loop]
  simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte,
    slice_update_id loopbackUdpEntriesTwo.slice 0#usize sockets.UdpEntry.EMPTY (by decide) rfl,
    Std.bind_ok, StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, one]

private def replaceTcpEntry (v : alloc.vec.Vec sockets.TcpEntry) (n : Usize)
    (entry : sockets.TcpEntry) : alloc.vec.Vec sockets.TcpEntry :=
  alloc.vec.Vec.mk (v.slice.set_opt n (some entry))

/-- Constructive two-row owned `SocketSet` and configured bare-IP loopback
interface (`192.0.2.1/32`, MTU 1500), followed by two `add_tcp` calls producing
distinct server (`row = 0`) and client (`row = 1`) handles. -/
structure BareIpLoopbackTcpPairFixture (arenas : lm.Arenas) (ipArenas : im.Arenas)
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (stamp : fictionet_core.Time) (id : U32) (tcpKey udpKey : Array U8 32#usize) where
  waiting : 8 ≤ (_root_.Link.Calls.placesOf im.messagesRef ipArenas.messages).length
  iface0 : ifaceOn! lm im
  iface1 : ifaceOn! lm im
  closedRow : LoopbackTcpRow
  tcp0 : AppVecTcpHost
  tcp1 : AppVecTcpHost
  udp0 : AppVecUdpState
  ss0 : AppVecSockets
  ss1 : AppVecSockets
  ss2 : AppVecSockets
  server : sockets.TcpHandle
  client : sockets.TcpHandle
  tag : U64
  ifaceNew :
    iface.InterfaceOf.new lm.mem im.mem bareIpLoopbackDevice arenas ipArenas none sources ports ipv4Ids 1500#usize
      ⟨[], none⟩ stamp = ok (some iface0, ⟨[], none⟩)
  ifaceSetIpAddrs : iface.InterfaceOf.give_ip_addrs lm.mem im.mem iface0 bareIpLoopbackCidrs = ok (true, iface1)
  addressing : iface1.cx.asked = bareIpLoopbackAddressing
  deviceMtu : iface1.cx.device_ip_mtu = 1500#u32
  sources4 : iface1.stack.sources = (bareIpLoopbackCidr.address, 0#u128)
  mediumIp : iface1.stack.link.medium = .Ip
  v4Len : iface1.stack.ip.host.v4_len = 1#usize
  v4Head : iface1.stack.ip.host.v4.val[0]? = some bareIpLoopbackCidr
  addrHead : iface1.stack.addresses.v4.val[0]? = some bareIpLoopbackCidr.address
  stackSizes : iface1.stack.sizes = (1480#usize, 1460#usize)
  tcpNew : ∃ row,
    fictionet_layer_tcp.Tcp.new vecTcpMemory loopbackTcpConfig
      { rows := loopbackTwoTcpRows row row, owed := loopbackTcpOwed } tcpKey = ok (some tcp0)
  tcpMtu : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp0 1500#u32 = ok tcp1
  udpNew : fictionet_layer_udp.Udp.new (vecUdpMemory .Off) loopbackUdpConfig
      (loopbackUdpHostCfg udpKey) loopbackUdpArenas = ok (some udp0)
  sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
      id (tcp1, loopbackTcpEntriesTwo) (udp0, loopbackUdpEntriesTwo) =
        ok (.Ok ss0)
  addServer : sockets.SocketSet.add_tcp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss0 loopbackTcpBuffers =
      ok (.Ok server, ss1)
  addClient : sockets.SocketSet.add_tcp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss1 loopbackTcpBuffers =
      ok (.Ok client, ss2)
  tagEq : sockets.tag_of id 1#u32 = ok tag
  serverEq : server = ⟨tag, 0#u32⟩
  clientEq : client = ⟨tag, 1#u32⟩
  handlesNe : server ≠ client
  rowOfServer : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss2.tcp server = ok (.Ok 0#usize)
  rowOfClient : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss2.tcp client = ok (.Ok 1#usize)
  tcpHostEq : ss2.tcp.host = tcp1
  tcpRowsEq : tcp1.rows = loopbackTwoTcpRows closedRow closedRow
  tcpCount : ss2.tcp.count = 2#usize
  noUdp : NoUdpSocket ss2.udp
  configGen : ss2.config_gen = 0#u64
  tcpSet : ss2.tcp.set = id
  tcpNow : ss2.tcp.now = 0#u64
  tcpReported : ss2.tcp.reported = false
  tcpPending : ss2.tcp.pending = false
  tcpRoomGiven : ss2.tcp.room_given = false
  tcpGen : tcp1.generation = 0#u64
  tcpClock : tcp1.clock = 0#u64
  tcpOwedLen : tcp1.owed_len = 0#usize
  tcpPrepared : tcp1.prepared = .Nothing
  tcpTurn : tcp1.turn = 0#usize
  tcpKeyEq : tcp1.key = tcpKey
  tcpCookies : tcp1.cookies = none
  tcpDeferredMask : tcp1.deferred_mask = 0#u8
  tcpReportsOwed : tcp1.reports_owed = false
  tcpDeviceMtu : tcp1.device_mtu = 1500#u32
  tcpEntriesVal : ss2.tcp.entries.slice.val = [loopbackNamedTcpEntry tag, loopbackNamedTcpEntry tag]
  closedState : closedRow.incarnation.state = .Closed
  closedMask : closedRow.incarnation.cold_mask = 0#u8
  closedPending : closedRow.reports.pending = false
  closedReset : closedRow.reset = .None
  closedOrphaned : closedRow.orphaned = false
  closedOwes : closedRow.owes = false
  closedChanged : closedRow.changed = false
  closedGen : closedRow.generation = 0#u64
  closedNow : closedRow.now = 0#u64
  closedRxLen : closedRow.recv_buffer.len = 0#usize
  closedRecvBuf : closedRow.recv_buffer.storage = loopbackTcpBuf
  closedSendBuf : closedRow.send_buffer.storage = loopbackTcpBuf
  closedNextRtt : closedRow.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT
  closedResend : closedRow.incarnation.resend = .No
  udpSendErr : ss2.udp.udp.send_error = none
  udpDeferredAt : ss2.udp.udp.deferred_at = core.num.U64.MAX
  udpRowsEq : ss2.udp.udp.rows = loopbackUdpArenas.rows

/-- A new socket set takes a TCP table whose rows have the loopback buffers. -/
private theorem loopback_tcp_memory {table : sockets.tcp.TcpSockets Unit _ _ _ _ _} {closed : LoopbackTcpRow}
    (buffer : closed.send_buffer.storage = loopbackTcpBuf) (rows : ∀ row ∈ table.host.rows.slice.val, row = closed) :
    sockets.tcp.TcpSockets.memory_matches vecTcpSocketsMemory table = ok true :=
  SameVec.tcp_memory_matches fun i row read => by
    obtain rfl := rows row (List.mem_of_getElem? (Library.ok_inj ((SameVec.vec_row _ _).symm.trans read)))
    rw [buffer]
    exact (Nat.succ_pos _).trans_eq loopback_tcp_buf_len.symm

/-- And a UDP table on the loopback rows. -/
private theorem loopback_udp_memory {table : sockets.udp.UdpSockets Unit _ _ _ _ _}
    (rows : table.udp.rows = loopbackUdpArenas.rows) :
    sockets.udp.UdpSockets.memory_matches (vecUdpSocketsMemory .Off) table = ok true :=
  SameVec.udp_memory_matches fun row member => loopback_udp_places row (rows ▸ member)

/-- Constructive two-TCP-row owned `SocketSet` and configured bare-IP loopback
interface (`192.0.2.1/32`, MTU 1500) with both server and client handles added
and zero caller setup premises. -/
theorem bare_ip_loopback_tcp_pair_fixture (room : StackEffect.LinkRoom arenas) (ipRoom : StackDifftest.ArenasSuit ipArenas 1500)
    (waiting : 8 ≤ (_root_.Link.Calls.placesOf im.messagesRef ipArenas.messages).length)
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (stamp : fictionet_core.Time) (id : U32) (tcpKey udpKey : Array U8 32#usize) :
    Nonempty (BareIpLoopbackTcpPairFixture arenas ipArenas sources ports ipv4Ids stamp id tcpKey udpKey) := by
  obtain ⟨s0, s1, hNew, hCfg, hAddr, hMtu, hSrc4, hMed, hV4Len, hV4Head, hAddrHead, hSizes, _⟩ :=
    bare_ip_loopback_interface_configure room ipRoom sources ports ipv4Ids stamp
  obtain ⟨row, closedRow, tcp0, hTcpNew, hTcpCnt, hTcpRows, hGen, hClk, hOwed, hPrep,
    hTurn, hKey, hCook, hDefMask, hRepOwed,
    hSt, hPend, hRst, hOrph, hOwes, hChg, hRowGen, hRowNow, hRowRxLen, hRxBuf, hTxBuf, _, _, hNextRtt, hResend, hMask⟩ :=
    owned_tcp_two_row_constructor_and_mask tcpKey
  obtain ⟨udp0, hUdpNew, hUdpCnt, hUdpRows, hUdpErr, hUdpDef, _, _⟩ := owned_udp_two_row_constructor udpKey
  let tcp1 : AppVecTcpHost := { tcp0 with device_mtu := 1500#u32 }
  have hTcpMtu : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp0 1500#u32 = ok tcp1 := rfl
  have hTcpFree : fictionet_layer_tcp.stream.Tcp.in_use vecTcpMemory tcp1 = ok false :=
    (TcpLayerTopStart.set_device_mtu_in_use vecTcpMemory tcp0 1500#u32).trans
      (TcpLayerTopStart.tcp_new_not_in_use vecTcpMemory vecTcpStorageLaws.rows hTcpNew)
  have hUdpFree : fictionet_layer_udp.Udp.in_use (vecUdpMemory .Off) udp0 = ok false :=
    UdpLayerTop.udp_new_not_in_use (vecUdpMemory .Off) (vecUdpStorageLaws .Off).rows hUdpNew
  let t0 : sockets.tcp.TcpSockets Unit (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_tcp.assemble.Run) (alloc.vec.Vec LoopbackTcpRow)
      (alloc.vec.Vec fictionet_layer_tcp.Owed) := {
    set := id, host := tcp1, entries := loopbackTcpEntriesTwo, count := 0#usize,
    now := 0#u64, due_at := core.num.U64.MAX, input := false, touched := false, called := false,
    reported := false, pending := false, epoch := 0#u64, room_given := false }
  let u0 : sockets.udp.UdpSockets Unit (alloc.vec.Vec sockets.UdpEntry)
      (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)
      (alloc.vec.Vec (fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta)
        (alloc.vec.Vec U8))) UdpAddresses := {
    set := id, udp := udp0, entries := loopbackUdpEntriesTwo, count := 0#usize,
    leaving := 0#usize }
  let ss0 : AppVecSockets :=
    { tcp := t0, udp := u0, config_gen := 0#u64, arrived_changed := false, udp_quiet := false }
  have hTcpRowsCall : sockets.tcp.TcpSockets.rows vecTcpSocketsMemory t0 = ok 2#usize :=
    thenOk (a := tcp1.rows) rfl hTcpCnt
  have hUdpRowsCall : sockets.udp.UdpSockets.rows (vecUdpSocketsMemory .Off) u0 = ok 2#usize :=
    hUdpCnt
  have hTcpMatch : sockets.tcp.TcpSockets.entries_match vecTcpSocketsMemory t0 = ok (true, t0) := by
    unfold sockets.tcp.TcpSockets.entries_match
    apply thenOk hTcpRowsCall
    apply thenOk (vec_write loopbackTcpEntriesTwo)
    change (if loopbackTcpEntriesTwo.slice.len != 2#usize then _ else _) = _
    have hLen : loopbackTcpEntriesTwo.slice.len = 2#usize := rfl
    rw [hLen]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact thenOk tcp_entries_two_match rfl
  have hUdpMatch : sockets.udp.UdpSockets.entries_match (vecUdpSocketsMemory .Off) u0 =
      ok (true, u0) := by
    unfold sockets.udp.UdpSockets.entries_match
    apply thenOk hUdpRowsCall
    apply thenOk (vec_write loopbackUdpEntriesTwo)
    change (if loopbackUdpEntriesTwo.slice.len != 2#usize then _ else _) = _
    have hLen : loopbackUdpEntriesTwo.slice.len = 2#usize := rfl
    rw [hLen]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact thenOk udp_entries_two_match rfl
  have hSockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
      id (tcp1, loopbackTcpEntriesTwo) (udp0, loopbackUdpEntriesTwo) =
        ok (.Ok ss0) := by
    exact StackEffect.socketSet_new_ok_iff.mpr ⟨t0, u0, t0, u0, _, _, _, _, rfl, rfl, hTcpMatch, hUdpMatch,
      hTcpRowsCall, small_row_u32_two 2#usize (Or.inr (Or.inr rfl)),
      hUdpRowsCall, small_row_u32_two 2#usize (Or.inr (Or.inr rfl)), hTcpFree, hUdpFree,
      loopback_tcp_memory hTxBuf fun row (member : row ∈ t0.host.rows.slice.val) => by
        rw [show t0.host.rows = _ from hTcpRows] at member
        simpa using (show row ∈ [closedRow, closedRow] from member),
      loopback_udp_memory hUdpRows, rfl⟩
  obtain ⟨tag, hTag⟩ := tag_of_exists id 1#u32
  let e1 := replaceTcpEntry loopbackTcpEntriesTwo 0#usize (loopbackNamedTcpEntry tag)
  let e2 := replaceTcpEntry e1 1#usize (loopbackNamedTcpEntry tag)
  let hServer : sockets.TcpHandle := ⟨tag, 0#u32⟩
  let hClient : sockets.TcpHandle := ⟨tag, 1#u32⟩
  let ss1 : AppVecSockets := { ss0 with tcp := { ss0.tcp with entries := e1, count := 1#usize } }
  let ss2 : AppVecSockets := { ss1 with tcp := { ss1.tcp with entries := e2, count := 2#usize } }
  have hCastU32_0 : UScalar.cast .U32 0#usize = 0#u32 := UScalar.eq_of_val_eq (by scalar_tac)
  have hCastU32_1 : UScalar.cast .U32 1#usize = 1#u32 := UScalar.eq_of_val_eq (by scalar_tac)
  have hRowAt (i : Usize) (small : i.val ≤ 1) :
      vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row tcp1.rows i = ok (some closedRow) := by
    refine (SameVec.vec_row tcp1.rows i).trans (congrArg ok ?_)
    rw [show tcp1.rows = _ from hTcpRows]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp small with is | is <;> rw [is] <;> rfl
  have hRoom : LoopbackRoom closedRow :=
    ⟨by rw [hRxBuf]; exact loopback_tcp_buf_len, by rw [hTxBuf]; exact loopback_tcp_buf_len⟩
  have hAdd1 : sockets.SocketSet.add_tcp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss0 loopbackTcpBuffers =
      ok (.Ok hServer, ss1) := by
    have added := loopback_add_tcp (ss := ss0) (n := 0#usize) hTcpRowsCall (by decide) (hRowAt 0#usize (by decide)) hRoom
      (fun _ before => absurd before (Nat.not_lt_zero _)) rfl empty_entry_free (by decide) empty_entry_grown hTag
      (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl)
    rwa [hCastU32_0] at added
  have hE1Val : e1.slice.val = [loopbackNamedTcpEntry tag, sockets.TcpEntry.EMPTY] := rfl
  have hE2Val : e2.slice.val = [loopbackNamedTcpEntry tag, loopbackNamedTcpEntry tag] := rfl
  have hAdd2 : sockets.SocketSet.add_tcp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss1 loopbackTcpBuffers =
      ok (.Ok hClient, ss2) := by
    have added := loopback_add_tcp (ss := ss1) (n := 1#usize) hTcpRowsCall (by decide) (hRowAt 1#usize (by decide)) hRoom
      (fun i before => ⟨loopbackNamedTcpEntry tag, by
        obtain rfl : i = 0#usize := UScalar.eq_of_val_eq (Nat.lt_one_iff.mp before)
        rfl, nofun⟩) rfl empty_entry_free (by decide) empty_entry_grown hTag (StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl)
    rwa [hCastU32_1] at added
  have hRowOfS : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss2.tcp hServer = ok (.Ok 0#usize) := by
    unfold sockets.tcp.TcpSockets.row_of
    simp only [lift, Std.bind_ok]
    refine thenOk (vec_read e2) ?_
    simp only [core.slice.Slice.get, core.slice.index.Usize.get]
    have hCast : UScalar.cast .Usize 0#u32 = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
    dsimp only [hServer]
    rw [hCast]
    have hIdx : e2.slice[0#usize]? = some (loopbackNamedTcpEntry tag) := by
      change e2.slice.val[0]? = _; rw [hE2Val]; rfl
    rw [hIdx]; simp [loopbackNamedTcpEntry]
  have hRowOfC : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss2.tcp hClient = ok (.Ok 1#usize) := by
    unfold sockets.tcp.TcpSockets.row_of
    simp only [lift, Std.bind_ok]
    refine thenOk (vec_read e2) ?_
    simp only [core.slice.Slice.get, core.slice.index.Usize.get]
    have hCast : UScalar.cast .Usize 1#u32 = 1#usize := UScalar.eq_of_val_eq (by scalar_tac)
    dsimp only [hClient]
    rw [hCast]
    have hIdx : e2.slice[1#usize]? = some (loopbackNamedTcpEntry tag) := by
      change e2.slice.val[1]? = _; rw [hE2Val]; rfl
    rw [hIdx]; simp [loopbackNamedTcpEntry]
  have hNe : hServer ≠ hClient := by
    intro hEq
    have hR := congrArg sockets.TcpHandle.row hEq
    exact (by decide : (0#u32 : U32) ≠ 1#u32) hR
  exact ⟨{
    iface0 := s0, iface1 := s1, closedRow, tcp0, tcp1, udp0, ss0, ss1, ss2,
    server := hServer, client := hClient, tag,
    waiting, ifaceNew := hNew, ifaceSetIpAddrs := hCfg, addressing := hAddr, deviceMtu := hMtu,
    sources4 := hSrc4, mediumIp := hMed, v4Len := hV4Len, v4Head := hV4Head,
    addrHead := hAddrHead, stackSizes := hSizes,
    tcpNew := ⟨row, hTcpNew⟩, tcpMtu := hTcpMtu, udpNew := hUdpNew, sockNew := hSockNew,
    addServer := hAdd1, addClient := hAdd2, tagEq := hTag, serverEq := rfl, clientEq := rfl,
    handlesNe := hNe, rowOfServer := hRowOfS, rowOfClient := hRowOfC,
    tcpHostEq := rfl, tcpRowsEq := hTcpRows, tcpCount := rfl, noUdp := ⟨rfl, rfl⟩, configGen := rfl,
    tcpSet := rfl, tcpNow := rfl, tcpReported := rfl, tcpPending := rfl, tcpRoomGiven := rfl,
    tcpGen := hGen, tcpClock := hClk, tcpOwedLen := hOwed,
    tcpPrepared := hPrep, tcpTurn := hTurn, tcpKeyEq := hKey, tcpCookies := hCook,
    tcpDeferredMask := hDefMask, tcpReportsOwed := hRepOwed,
    tcpDeviceMtu := rfl, tcpEntriesVal := hE2Val,
    closedState := hSt, closedMask := hMask, closedPending := hPend, closedReset := hRst, closedOrphaned := hOrph,
    closedOwes := hOwes, closedChanged := hChg, closedGen := hRowGen,
    closedNow := hRowNow, closedRxLen := hRowRxLen, closedRecvBuf := hRxBuf, closedSendBuf := hTxBuf,
    closedNextRtt := hNextRtt, closedResend := hResend,
    udpSendErr := hUdpErr, udpDeferredAt := hUdpDef, udpRowsEq := hUdpRows }⟩

/-- Initial three-slot TCP entry table. -/
def loopbackTcpEntriesThree : alloc.vec.Vec sockets.TcpEntry :=
  vecOf [sockets.TcpEntry.EMPTY, sockets.TcpEntry.EMPTY, sockets.TcpEntry.EMPTY] (by scalar_tac)

private theorem tcp_entries_three_match :
    sockets.tcp.TcpSockets.entries_match_loop 3#usize loopbackTcpEntriesThree.slice 0#usize =
      ok loopbackTcpEntriesThree.slice := by
  have two : sockets.tcp.TcpSockets.entries_match_loop 3#usize loopbackTcpEntriesThree.slice 2#usize =
      ok loopbackTcpEntriesThree.slice := by
    rw [sockets.tcp.TcpSockets.entries_match_loop]
    simp only [show (2#usize : Usize) < 3#usize by decide, ↓reduceIte,
      slice_update_id loopbackTcpEntriesThree.slice 2#usize sockets.TcpEntry.EMPTY (by decide) rfl,
      Std.bind_ok, StackDifftest.usize_add_eq 2#usize 1#usize 3#usize rfl]
    rw [sockets.tcp.TcpSockets.entries_match_loop]
    simp
  have one : sockets.tcp.TcpSockets.entries_match_loop 3#usize loopbackTcpEntriesThree.slice 1#usize =
      ok loopbackTcpEntriesThree.slice := by
    rw [sockets.tcp.TcpSockets.entries_match_loop]
    simp only [show (1#usize : Usize) < 3#usize by decide, ↓reduceIte,
      slice_update_id loopbackTcpEntriesThree.slice 1#usize sockets.TcpEntry.EMPTY (by decide) rfl,
      Std.bind_ok, StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl, two]
  rw [sockets.tcp.TcpSockets.entries_match_loop]
  simp only [show (0#usize : Usize) < 3#usize by decide, ↓reduceIte,
    slice_update_id loopbackTcpEntriesThree.slice 0#usize sockets.TcpEntry.EMPTY (by decide) rfl,
    Std.bind_ok, StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, one]

private theorem row_u32_three :
    sockets.row_u32 3#usize = ok (some (UScalar.cast .U32 3#usize)) := by
  unfold sockets.row_u32
  simp [lift]
  decide

/-- Constructive three-row owned `SocketSet` and configured bare-IP loopback
interface (`192.0.2.1/32`, MTU 1500), followed by two `add_tcp` calls producing
distinct server (`row = 0`) and client (`row = 1`) handles. -/
structure BareIpLoopbackTcpThreeFixture (arenas : lm.Arenas) (ipArenas : im.Arenas)
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (stamp : fictionet_core.Time) (id : U32) (tcpKey udpKey : Array U8 32#usize) where
  waiting : 8 ≤ (_root_.Link.Calls.placesOf im.messagesRef ipArenas.messages).length
  iface0 : ifaceOn! lm im
  iface1 : ifaceOn! lm im
  closedRow : LoopbackTcpRow
  tcp0 : AppVecTcpHost
  tcp1 : AppVecTcpHost
  udp0 : AppVecUdpState
  ss0 : AppVecSockets
  ss1 : AppVecSockets
  ss2 : AppVecSockets
  server : sockets.TcpHandle
  client : sockets.TcpHandle
  tag : U64
  ifaceNew :
    iface.InterfaceOf.new lm.mem im.mem bareIpLoopbackDevice arenas ipArenas none sources ports ipv4Ids 1500#usize
      ⟨[], none⟩ stamp = ok (some iface0, ⟨[], none⟩)
  ifaceSetIpAddrs : iface.InterfaceOf.give_ip_addrs lm.mem im.mem iface0 bareIpLoopbackCidrs = ok (true, iface1)
  addressing : iface1.cx.asked = bareIpLoopbackAddressing
  deviceMtu : iface1.cx.device_ip_mtu = 1500#u32
  sources4 : iface1.stack.sources = (bareIpLoopbackCidr.address, 0#u128)
  mediumIp : iface1.stack.link.medium = .Ip
  v4Len : iface1.stack.ip.host.v4_len = 1#usize
  v4Head : iface1.stack.ip.host.v4.val[0]? = some bareIpLoopbackCidr
  addrHead : iface1.stack.addresses.v4.val[0]? = some bareIpLoopbackCidr.address
  stackSizes : iface1.stack.sizes = (1480#usize, 1460#usize)
  tcpNew : ∃ row,
    fictionet_layer_tcp.Tcp.new vecTcpMemory loopbackTcpThreeConfig
      { rows := loopbackThreeTcpRows row row row, owed := loopbackTcpOwed } tcpKey = ok (some tcp0)
  tcpMtu : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp0 1500#u32 = ok tcp1
  udpNew : fictionet_layer_udp.Udp.new (vecUdpMemory .Off) loopbackUdpConfig
      (loopbackUdpHostCfg udpKey) loopbackUdpArenas = ok (some udp0)
  sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
      id (tcp1, loopbackTcpEntriesThree) (udp0, loopbackUdpEntriesTwo) =
        ok (.Ok ss0)
  addServer : sockets.SocketSet.add_tcp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss0 loopbackTcpBuffers =
      ok (.Ok server, ss1)
  addClient : sockets.SocketSet.add_tcp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss1 loopbackTcpBuffers =
      ok (.Ok client, ss2)
  tagEq : sockets.tag_of id 1#u32 = ok tag
  serverEq : server = ⟨tag, 0#u32⟩
  clientEq : client = ⟨tag, 1#u32⟩
  handlesNe : server ≠ client
  rowOfServer : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss2.tcp server = ok (.Ok 0#usize)
  rowOfClient : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss2.tcp client = ok (.Ok 1#usize)
  tcpHostEq : ss2.tcp.host = tcp1
  tcpRowsEq : tcp1.rows = loopbackThreeTcpRows closedRow closedRow closedRow
  tcpHostCount : sockets.tcp.TcpSockets.rows vecTcpSocketsMemory ss2.tcp = ok 3#usize
  tcpCount : ss2.tcp.count = 2#usize
  noUdp : NoUdpSocket ss2.udp
  configGen : ss2.config_gen = 0#u64
  tcpSet : ss2.tcp.set = id
  tcpNow : ss2.tcp.now = 0#u64
  tcpReported : ss2.tcp.reported = false
  tcpPending : ss2.tcp.pending = false
  tcpRoomGiven : ss2.tcp.room_given = false
  tcpGen : tcp1.generation = 0#u64
  tcpClock : tcp1.clock = 0#u64
  tcpOwedLen : tcp1.owed_len = 0#usize
  tcpPrepared : tcp1.prepared = .Nothing
  tcpTurn : tcp1.turn = 0#usize
  tcpKeyEq : tcp1.key = tcpKey
  tcpCookies : tcp1.cookies = none
  tcpDeferredMask : tcp1.deferred_mask = 0#u8
  tcpReportsOwed : tcp1.reports_owed = false
  tcpDeviceMtu : tcp1.device_mtu = 1500#u32
  tcpEntriesVal : ss2.tcp.entries.slice.val = [loopbackNamedTcpEntry tag, loopbackNamedTcpEntry tag, sockets.TcpEntry.EMPTY]
  closedState : closedRow.incarnation.state = .Closed
  closedMask : closedRow.incarnation.cold_mask = 0#u8
  closedPending : closedRow.reports.pending = false
  closedReset : closedRow.reset = .None
  closedOrphaned : closedRow.orphaned = false
  closedOwes : closedRow.owes = false
  closedChanged : closedRow.changed = false
  closedGen : closedRow.generation = 0#u64
  closedNow : closedRow.now = 0#u64
  closedRxLen : closedRow.recv_buffer.len = 0#usize
  closedRecvBuf : closedRow.recv_buffer.storage = loopbackTcpBuf
  closedSendBuf : closedRow.send_buffer.storage = loopbackTcpBuf
  closedSendStart : closedRow.send_buffer.start = 0#usize
  closedSendLen : closedRow.send_buffer.len = 0#usize
  closedNextRtt : closedRow.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT
  closedResend : closedRow.incarnation.resend = .No
  udpSendErr : ss2.udp.udp.send_error = none
  udpDeferredAt : ss2.udp.udp.deferred_at = core.num.U64.MAX
  udpRowsEq : ss2.udp.udp.rows = loopbackUdpArenas.rows

/-- Constructive three-TCP-row owned `SocketSet` and configured bare-IP loopback
interface (`192.0.2.1/32`, MTU 1500) with server and client handles added.
The third TCP row is allocated and reset by `Tcp.new`, and its native socket
entry remains free after both `add_tcp` calls. -/
theorem bare_ip_loopback_tcp_three_fixture_with_wake (room : StackEffect.LinkRoom arenas) (ipRoom : StackDifftest.ArenasSuit ipArenas 1500)
    (waiting : 8 ≤ (_root_.Link.Calls.placesOf im.messagesRef ipArenas.messages).length)
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (stamp : fictionet_core.Time) (id : U32) (tcpKey udpKey : Array U8 32#usize) :
    ∃ f : BareIpLoopbackTcpThreeFixture arenas ipArenas sources ports ipv4Ids stamp id tcpKey udpKey,
      f.closedRow.incarnation.timers.wake = fictionet_layer_tcp.seq.FAR := by
  obtain ⟨s0, s1, hNew, hCfg, hAddr, hMtu, hSrc4, hMed, hV4Len, hV4Head, hAddrHead, hSizes, _⟩ :=
    bare_ip_loopback_interface_configure room ipRoom sources ports ipv4Ids stamp
  obtain ⟨row, closedRow, tcp0, hTcpNew, hTcpCnt, hTcpRows, hGen, hClk, hOwed, hPrep,
    hTurn, hKey, hCook, hDefMask, hRepOwed,
    hSt, hPend, hRst, hOrph, hOwes, hChg, hRowGen, hRowNow, hRowRxLen, hRxBuf, hTxBuf, _, _, hNextRtt, hResend, hSendStart, hSendLen, hWake, hMask⟩ :=
    owned_tcp_three_row_constructor_with_wake_and_mask tcpKey
  obtain ⟨udp0, hUdpNew, hUdpCnt, hUdpRows, hUdpErr, hUdpDef, _, _⟩ := owned_udp_two_row_constructor udpKey
  let tcp1 : AppVecTcpHost := { tcp0 with device_mtu := 1500#u32 }
  have hTcpMtu : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp0 1500#u32 = ok tcp1 := rfl
  have hTcpFree : fictionet_layer_tcp.stream.Tcp.in_use vecTcpMemory tcp1 = ok false :=
    (TcpLayerTopStart.set_device_mtu_in_use vecTcpMemory tcp0 1500#u32).trans
      (TcpLayerTopStart.tcp_new_not_in_use vecTcpMemory vecTcpStorageLaws.rows hTcpNew)
  have hUdpFree : fictionet_layer_udp.Udp.in_use (vecUdpMemory .Off) udp0 = ok false :=
    UdpLayerTop.udp_new_not_in_use (vecUdpMemory .Off) (vecUdpStorageLaws .Off).rows hUdpNew
  let t0 : sockets.tcp.TcpSockets Unit (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_tcp.assemble.Run) (alloc.vec.Vec LoopbackTcpRow)
      (alloc.vec.Vec fictionet_layer_tcp.Owed) := {
    set := id, host := tcp1, entries := loopbackTcpEntriesThree, count := 0#usize,
    now := 0#u64, due_at := core.num.U64.MAX, input := false, touched := false, called := false,
    reported := false, pending := false, epoch := 0#u64, room_given := false }
  let u0 : sockets.udp.UdpSockets Unit (alloc.vec.Vec sockets.UdpEntry)
      (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)
      (alloc.vec.Vec (fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta)
        (alloc.vec.Vec U8))) UdpAddresses := {
    set := id, udp := udp0, entries := loopbackUdpEntriesTwo, count := 0#usize,
    leaving := 0#usize }
  let ss0 : AppVecSockets :=
    { tcp := t0, udp := u0, config_gen := 0#u64, arrived_changed := false, udp_quiet := false }
  have hTcpRowsCall : sockets.tcp.TcpSockets.rows vecTcpSocketsMemory t0 = ok 3#usize :=
    thenOk (a := tcp1.rows) rfl hTcpCnt
  have hUdpRowsCall : sockets.udp.UdpSockets.rows (vecUdpSocketsMemory .Off) u0 = ok 2#usize :=
    hUdpCnt
  have hTcpMatch : sockets.tcp.TcpSockets.entries_match vecTcpSocketsMemory t0 = ok (true, t0) := by
    unfold sockets.tcp.TcpSockets.entries_match
    apply thenOk hTcpRowsCall
    apply thenOk (vec_write loopbackTcpEntriesThree)
    change (if loopbackTcpEntriesThree.slice.len != 3#usize then _ else _) = _
    have hLen : loopbackTcpEntriesThree.slice.len = 3#usize := rfl
    rw [hLen]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact thenOk tcp_entries_three_match rfl
  have hUdpMatch : sockets.udp.UdpSockets.entries_match (vecUdpSocketsMemory .Off) u0 =
      ok (true, u0) := by
    unfold sockets.udp.UdpSockets.entries_match
    apply thenOk hUdpRowsCall
    apply thenOk (vec_write loopbackUdpEntriesTwo)
    change (if loopbackUdpEntriesTwo.slice.len != 2#usize then _ else _) = _
    have hLen : loopbackUdpEntriesTwo.slice.len = 2#usize := rfl
    rw [hLen]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact thenOk udp_entries_two_match rfl
  have hSockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
      id (tcp1, loopbackTcpEntriesThree) (udp0, loopbackUdpEntriesTwo) =
        ok (.Ok ss0) := by
    exact StackEffect.socketSet_new_ok_iff.mpr ⟨t0, u0, t0, u0, _, _, _, _, rfl, rfl, hTcpMatch, hUdpMatch,
      hTcpRowsCall, row_u32_three, hUdpRowsCall, small_row_u32_two 2#usize (Or.inr (Or.inr rfl)), hTcpFree, hUdpFree,
      loopback_tcp_memory hTxBuf fun row (member : row ∈ t0.host.rows.slice.val) => by
        rw [show t0.host.rows = _ from hTcpRows] at member
        simpa using (show row ∈ [closedRow, closedRow, closedRow] from member),
      loopback_udp_memory hUdpRows, rfl⟩
  obtain ⟨tag, hTag⟩ := tag_of_exists id 1#u32
  let e1 := replaceTcpEntry loopbackTcpEntriesThree 0#usize (loopbackNamedTcpEntry tag)
  let e2 := replaceTcpEntry e1 1#usize (loopbackNamedTcpEntry tag)
  let hServer : sockets.TcpHandle := ⟨tag, 0#u32⟩
  let hClient : sockets.TcpHandle := ⟨tag, 1#u32⟩
  let ss1 : AppVecSockets := { ss0 with tcp := { ss0.tcp with entries := e1, count := 1#usize } }
  let ss2 : AppVecSockets := { ss1 with tcp := { ss1.tcp with entries := e2, count := 2#usize } }
  have hCastU32_0 : UScalar.cast .U32 0#usize = 0#u32 := UScalar.eq_of_val_eq (by scalar_tac)
  have hCastU32_1 : UScalar.cast .U32 1#usize = 1#u32 := UScalar.eq_of_val_eq (by scalar_tac)
  have hRowAt (i : Usize) (small : i.val ≤ 1) :
      vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row tcp1.rows i = ok (some closedRow) := by
    refine (SameVec.vec_row tcp1.rows i).trans (congrArg ok ?_)
    rw [show tcp1.rows = _ from hTcpRows]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp small with is | is <;> rw [is] <;> rfl
  have hRoom : LoopbackRoom closedRow :=
    ⟨by rw [hRxBuf]; exact loopback_tcp_buf_len, by rw [hTxBuf]; exact loopback_tcp_buf_len⟩
  have hAdd1 : sockets.SocketSet.add_tcp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss0 loopbackTcpBuffers =
      ok (.Ok hServer, ss1) := by
    have added := loopback_add_tcp (ss := ss0) (n := 0#usize) hTcpRowsCall (by decide) (hRowAt 0#usize (by decide)) hRoom
      (fun _ before => absurd before (Nat.not_lt_zero _)) rfl empty_entry_free (by decide) empty_entry_grown hTag
      (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl)
    rwa [hCastU32_0] at added
  have hE1Val : e1.slice.val = [loopbackNamedTcpEntry tag, sockets.TcpEntry.EMPTY, sockets.TcpEntry.EMPTY] := rfl
  have hE2Val : e2.slice.val = [loopbackNamedTcpEntry tag, loopbackNamedTcpEntry tag, sockets.TcpEntry.EMPTY] := rfl
  have hAdd2 : sockets.SocketSet.add_tcp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss1 loopbackTcpBuffers =
      ok (.Ok hClient, ss2) := by
    have added := loopback_add_tcp (ss := ss1) (n := 1#usize) hTcpRowsCall (by decide) (hRowAt 1#usize (by decide)) hRoom
      (fun i before => ⟨loopbackNamedTcpEntry tag, by
        obtain rfl : i = 0#usize := UScalar.eq_of_val_eq (Nat.lt_one_iff.mp before)
        rfl, nofun⟩) rfl empty_entry_free (by decide) empty_entry_grown hTag (StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl)
    rwa [hCastU32_1] at added
  have hRowOfS : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss2.tcp hServer = ok (.Ok 0#usize) := by
    unfold sockets.tcp.TcpSockets.row_of
    simp only [lift, Std.bind_ok]
    refine thenOk (vec_read e2) ?_
    simp only [core.slice.Slice.get, core.slice.index.Usize.get]
    have hCast : UScalar.cast .Usize 0#u32 = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
    dsimp only [hServer]
    rw [hCast]
    have hIdx : e2.slice[0#usize]? = some (loopbackNamedTcpEntry tag) := by
      change e2.slice.val[0]? = _; rw [hE2Val]; rfl
    rw [hIdx]; simp [loopbackNamedTcpEntry]
  have hRowOfC : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss2.tcp hClient = ok (.Ok 1#usize) := by
    unfold sockets.tcp.TcpSockets.row_of
    simp only [lift, Std.bind_ok]
    refine thenOk (vec_read e2) ?_
    simp only [core.slice.Slice.get, core.slice.index.Usize.get]
    have hCast : UScalar.cast .Usize 1#u32 = 1#usize := UScalar.eq_of_val_eq (by scalar_tac)
    dsimp only [hClient]
    rw [hCast]
    have hIdx : e2.slice[1#usize]? = some (loopbackNamedTcpEntry tag) := by
      change e2.slice.val[1]? = _; rw [hE2Val]; rfl
    rw [hIdx]; simp [loopbackNamedTcpEntry]
  have hNe : hServer ≠ hClient := by
    intro hEq
    have hR := congrArg sockets.TcpHandle.row hEq
    exact (by decide : (0#u32 : U32) ≠ 1#u32) hR
  exact ⟨{
    iface0 := s0, iface1 := s1, closedRow, tcp0, tcp1, udp0, ss0, ss1, ss2,
    server := hServer, client := hClient, tag,
    waiting, ifaceNew := hNew, ifaceSetIpAddrs := hCfg, addressing := hAddr, deviceMtu := hMtu,
    sources4 := hSrc4, mediumIp := hMed, v4Len := hV4Len, v4Head := hV4Head,
    addrHead := hAddrHead, stackSizes := hSizes,
    tcpNew := ⟨row, hTcpNew⟩, tcpMtu := hTcpMtu, udpNew := hUdpNew, sockNew := hSockNew,
    addServer := hAdd1, addClient := hAdd2, tagEq := hTag, serverEq := rfl, clientEq := rfl,
    handlesNe := hNe, rowOfServer := hRowOfS, rowOfClient := hRowOfC,
    tcpHostEq := rfl, tcpRowsEq := hTcpRows, tcpHostCount := hTcpRowsCall, tcpCount := rfl, noUdp := ⟨rfl, rfl⟩, configGen := rfl,
    tcpSet := rfl, tcpNow := rfl, tcpReported := rfl, tcpPending := rfl, tcpRoomGiven := rfl,
    tcpGen := hGen, tcpClock := hClk, tcpOwedLen := hOwed,
    tcpPrepared := hPrep, tcpTurn := hTurn, tcpKeyEq := hKey, tcpCookies := hCook,
    tcpDeferredMask := hDefMask, tcpReportsOwed := hRepOwed,
    tcpDeviceMtu := rfl, tcpEntriesVal := hE2Val,
    closedState := hSt, closedMask := hMask, closedPending := hPend, closedReset := hRst, closedOrphaned := hOrph,
    closedOwes := hOwes, closedChanged := hChg, closedGen := hRowGen,
    closedNow := hRowNow, closedRxLen := hRowRxLen, closedRecvBuf := hRxBuf, closedSendBuf := hTxBuf,
    closedSendStart := hSendStart, closedSendLen := hSendLen,
    closedNextRtt := hNextRtt, closedResend := hResend,
    udpSendErr := hUdpErr, udpDeferredAt := hUdpDef, udpRowsEq := hUdpRows }, hWake⟩


#print axioms loopbackTcpEntriesTwo
#print axioms loopbackUdpEntriesTwo
#print axioms loopbackNamedTcpEntry
#print axioms BareIpLoopbackTcpPairFixture
#print axioms bare_ip_loopback_tcp_pair_fixture
#print axioms bare_ip_loopback_tcp_three_fixture_with_wake

end StackGlue.Poll
