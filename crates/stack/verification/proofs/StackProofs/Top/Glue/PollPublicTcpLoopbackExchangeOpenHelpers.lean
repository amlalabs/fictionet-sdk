import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Sockets.TcpReadInto
import StackProofs.Top.Glue.PollTcpRowReads
import StackProofs.Top.Glue.PollTcpRecvNone
import TcpLayer.Top.Calls.Reads
import TcpLayer.Top.DeviceMtu.Write
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSetup
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Tcp.HostSet
import TcpLayer.Effect.Conn.ApplySetting

/-! # Helpers for public TCP `listen`, `connect`, and pre-poll checks on bare-IP loopback

Provides the `192.0.2.1` address helpers, public `ownedTcpListen` and
`ownedTcpConnect` wrappers, two-row `Vec` access lemmas, `give_changed` for
default `ack_delay_ms = 10`, loopback `active_ends`, and what `recv_slice`
answers before the connection is open. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

variable {R MB : Usize} {stack : stackOn! lm R MB}

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem vec_read {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.Insts.CoreConvertAsRefSlice α).as_ref v = ok v.slice := rfl

private theorem vec_write {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice α).as_mut v = ok (v.slice, alloc.vec.Vec.mk) := rfl

private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- A successful native owned TCP construction has no sent-cookie record and its
microseconds at zero. The ordinary device MTU write preserves both fields. -/
theorem loopback_native_tcp_new_start
    (config : fictionet_layer_tcp.memory.Config)
    (arenas : fictionet_layer_tcp.memory.Arenas Unit (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_tcp.assemble.Run) (alloc.vec.Vec LoopbackTcpRow)
      (alloc.vec.Vec fictionet_layer_tcp.Owed))
    (key : Array U8 32#usize) {tcp host : AppVecTcpHost}
    (created : fictionet_layer_tcp.Tcp.new vecTcpMemory config arenas key = ok (some tcp))
    (mtu : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp 1500#u32 = ok host) :
    host.cookie_sent_at = none ∧ host.micros = 0#u64 := by
  rw [TcpEffect.Tcp.new_eq] at created
  obtain ⟨_, _, created⟩ := Library.bind_ok_inv created
  split at created
  · cases Result.ok_injective created
  obtain ⟨_, _, created⟩ := Library.bind_ok_inv created
  obtain ⟨_, _, created⟩ := Library.bind_ok_inv created
  split at created
  · cases Result.ok_injective created
  obtain ⟨_, _, created⟩ := Library.bind_ok_inv created
  change (if _ then ok none else _) = _ at created
  split at created
  · cases Result.ok_injective created
  obtain ⟨_, _, created⟩ := Library.bind_ok_inv created
  split at created
  swap
  · cases Result.ok_injective created
  obtain ⟨_, _, returned⟩ := Library.bind_ok_inv created
  obtain rfl := Option.some.inj (Result.ok_injective returned)
  obtain rfl := TcpDeviceMtu.tcp_set_device_mtu_eq.mp mtu
  exact ⟨rfl, rfl⟩

theorem BareIpLoopbackTcpPairFixture.host_start
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    (fixture : BareIpLoopbackTcpPairFixture arenas sources ports ipv4Ids stamp id tcpKey udpKey) :
    fixture.ss2.tcp.host.cookie_sent_at = none ∧ fixture.ss2.tcp.host.micros = 0#u64 := by
  rw [fixture.tcpHostEq]
  obtain ⟨row, created⟩ := fixture.tcpNew
  exact loopback_native_tcp_new_start loopbackTcpConfig
    { rows := loopbackTwoTcpRows row row, owed := loopbackTcpOwed } tcpKey created fixture.tcpMtu

theorem BareIpLoopbackTcpThreeFixture.host_start
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    (fixture : BareIpLoopbackTcpThreeFixture arenas sources ports ipv4Ids stamp id tcpKey udpKey) :
    fixture.ss2.tcp.host.cookie_sent_at = none ∧ fixture.ss2.tcp.host.micros = 0#u64 := by
  rw [fixture.tcpHostEq]
  obtain ⟨row, created⟩ := fixture.tcpNew
  exact loopback_native_tcp_new_start loopbackTcpThreeConfig
    { rows := loopbackThreeTcpRows row row row, owed := loopbackTcpOwed } tcpKey created fixture.tcpMtu

/-- `192.0.2.1` as four network-order octets. -/
def loopbackIpv4Octets : Array U8 4#usize :=
  Array.make 4#usize [192#u8, 0#u8, 2#u8, 1#u8] (by decide)

/-- `192.0.2.1` as a `fictionet_core.addresses.Address`. -/
def loopbackIpv4Addr : addresses.Address :=
  .V4 loopbackIpv4Octets

/-- Public mutable-view wrapper for `TcpSockets.listen`. -/
def ownedTcpListen (ss : AppVecSockets) (h : sockets.TcpHandle)
    (ep : sockets.ListenEndpoint) :
    Result (core.result.Result Unit sockets.tcp.ListenError × AppVecSockets) := do
  let (tcp, put) ← sockets.SocketSet.tcp_mut vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss
  let (answer, next) ← sockets.tcp_calls.TcpSockets.listen vecTcpSocketsMemory tcp h ep
  ok (answer, put next)

/-- Public mutable-view wrapper for `TcpSockets.connect`. -/
def ownedTcpConnect (ss : AppVecSockets) (h : sockets.TcpHandle)
    (i : ifaceOn! lm R MB) (remote : addresses.Endpoint) (loc : sockets.ListenEndpoint) :
    Result (core.result.Result Unit sockets.tcp.ConnectError × AppVecSockets × ifaceOn! lm R MB) := do
  let (tcp, put) ← sockets.SocketSet.tcp_mut vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss
  let (answer, next, left) ←
    sockets.tcp_calls.TcpSockets.connect vecTcpSocketsMemory lm.mem tcp h i remote loc
  ok (answer, put next, left)

theorem loopback_ipv4_u32 :
    core.num.U32.from_be_bytes loopbackIpv4Octets = bareIpLoopbackCidr.address := by
  apply UScalar.eq_of_val_eq
  rw [CodecMeaning.u32_from_be_bytes]
  unfold loopbackIpv4Octets bareIpLoopbackCidr
  decide

theorem loopback_vec_row (rows : alloc.vec.Vec LoopbackTcpRow) (idx : Usize) :
    tcpRows.row rows idx =
      ok rows.slice.val[idx.val]? := by
  change layer.Rows.Blanket.row (alloc.vec.Vec.Insts.CoreConvertAsRefSlice LoopbackTcpRow)
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice LoopbackTcpRow)
    rows idx = _
  unfold layer.Rows.Blanket.row
  exact thenOk (vec_read _) rfl

theorem loopback_vec_row_mut (rows : alloc.vec.Vec LoopbackTcpRow) (idx : Usize) :
    tcpRows.row_mut rows idx =
      ok (rows.slice.val[idx.val]?,
          fun next => alloc.vec.Vec.mk (rows.slice.set_opt idx next)) := by
  change layer.Rows.Blanket.row_mut (alloc.vec.Vec.Insts.CoreConvertAsRefSlice LoopbackTcpRow)
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice LoopbackTcpRow)
    rows idx = _
  unfold layer.Rows.Blanket.row_mut
  refine thenOk (vec_write _) ?_
  change (do
    let (old, back) ← core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice LoopbackTcpRow)
      rows.slice idx
    ok (old, fun next => alloc.vec.Vec.mk (back next))) = _
  exact thenOk rfl rfl

theorem loopback_vec_count (rows : alloc.vec.Vec LoopbackTcpRow) : tcpRows.count rows = ok rows.slice.len := by
  change (do
    let s ← (alloc.vec.Vec.Insts.CoreConvertAsRefSlice LoopbackTcpRow).as_ref rows
    ok s.len) = _
  exact thenOk (vec_read _) rfl

theorem loopback_row_at (r0 r1 : LoopbackTcpRow) (idx : Usize) :
    tcpRows.row (loopbackTwoTcpRows r0 r1) idx =
      ok (loopbackTwoTcpRows r0 r1).slice.val[idx.val]? :=
  loopback_vec_row _ _

theorem loopback_row_mut (r0 r1 : LoopbackTcpRow) (idx : Usize) :
    tcpRows.row_mut (loopbackTwoTcpRows r0 r1) idx =
      ok ((loopbackTwoTcpRows r0 r1).slice.val[idx.val]?,
          fun next => alloc.vec.Vec.mk ((loopbackTwoTcpRows r0 r1).slice.set_opt idx next)) :=
  loopback_vec_row_mut _ _

theorem loopback_row_count (r0 r1 : LoopbackTcpRow) :
    tcpRows.count (loopbackTwoTcpRows r0 r1) = ok 2#usize :=
  (loopback_vec_count _).trans (congrArg ok (loopbackTwoTcpRows_len r0 r1))

theorem loopback_step_clock_zero (host : AppVecTcpHost) (hClk : host.clock = 0#u64) :
    fictionet_layer_tcp.Tcp.step_clock vecTcpMemory host 0#u64 = ok (0#u64, host) := by
  unfold fictionet_layer_tcp.Tcp.step_clock fictionet_layer_tcp.seq.clock_at
    fictionet_layer_tcp.seq.FAR
  rw [ite_eq_left (by decide), Std.bind_ok, hClk, ite_eq_right (by decide)]

theorem loopback_give_ack_delay_10_at (ts : sockets.tcp.TcpSockets Unit (alloc.vec.Vec sockets.TcpEntry)
    (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
    (alloc.vec.Vec LoopbackTcpRow) (alloc.vec.Vec fictionet_layer_tcp.Owed))
    (row : LoopbackTcpRow) (at_ : Usize) (gen : U64)
    (hNow : ts.now = 0#u64) (hClk : ts.host.clock = 0#u64)
    (hRow : ts.host.rows.slice.val[at_.val]? = some row)
    (hNonClosed : row.incarnation.state ≠ .Closed)
    (hGen : row.generation = gen)
    (hOrph : row.orphaned = false)
    (hRowNow : row.now = 0#u64) :
    sockets.tcp.TcpSockets.give_changed vecTcpSocketsMemory ts ⟨at_, gen⟩
      sockets.tcp.Settings.OPENED sockets.tcp.Settings.NEW =
      ok { ts with
        host := { ts.host with
          rows := alloc.vec.Vec.mk (ts.host.rows.slice.set_opt at_
            (some { row with settings.ack_delay_ms := 10#u64 })) }
        due_at := 0#u64, input := true, touched := true } := by
  have hSame : sockets.tcp.same_settings sockets.tcp.Settings.OPENED sockets.tcp.Settings.NEW =
      ok false := by
    unfold sockets.tcp.same_settings sockets.tcp.Settings.NEW sockets.tcp.Settings.OPENED
    unfold sockets.tcp.same_hop_limit sockets.tcp.same_algorithm sockets.tcp.is_cubic
    simp only [Std.bind_ok]; rfl
  have hHop : sockets.tcp.same_hop_limit sockets.tcp.Settings.NEW.hop_limit
      sockets.tcp.Settings.OPENED.hop_limit = ok true := by
    unfold sockets.tcp.same_hop_limit sockets.tcp.Settings.NEW sockets.tcp.Settings.OPENED; rfl
  have hAlg : sockets.tcp.same_algorithm sockets.tcp.Settings.NEW.algorithm
      sockets.tcp.Settings.OPENED.algorithm = ok true := by
    unfold sockets.tcp.same_algorithm sockets.tcp.Settings.NEW sockets.tcp.Settings.OPENED
      sockets.tcp.is_cubic
    simp only [Std.bind_ok]; rfl
  unfold sockets.tcp.TcpSockets.give_changed
  rw [hSame, Std.bind_ok, ite_eq_right (by decide)]
  unfold sockets.tcp.TcpSockets.give_each
  have hDiff : sockets.tcp.Settings.NEW.ack_delay_ms != sockets.tcp.Settings.OPENED.ack_delay_ms := by
    unfold sockets.tcp.Settings.NEW sockets.tcp.Settings.OPENED; decide
  have hTsEq : (sockets.tcp.Settings.NEW.timestamps != sockets.tcp.Settings.OPENED.timestamps) = false := by
    unfold sockets.tcp.Settings.NEW sockets.tcp.Settings.OPENED; decide
  have hNagEq : (sockets.tcp.Settings.NEW.nagle != sockets.tcp.Settings.OPENED.nagle) = false := by
    unfold sockets.tcp.Settings.NEW sockets.tcp.Settings.OPENED; decide
  have hTosEq : (sockets.tcp.Settings.NEW.tos != sockets.tcp.Settings.OPENED.tos) = false := by
    unfold sockets.tcp.Settings.NEW sockets.tcp.Settings.OPENED; decide
  have hUtEq : (sockets.tcp.Settings.NEW.user_timeout_us != sockets.tcp.Settings.OPENED.user_timeout_us) = false := by
    simp only [sockets.tcp.Settings.NEW, sockets.tcp.Settings.OPENED, bne_self_eq_false]
  have hKaEq : (sockets.tcp.Settings.NEW.keep_alive_ms != sockets.tcp.Settings.OPENED.keep_alive_ms) = false := by
    simp only [sockets.tcp.Settings.NEW, sockets.tcp.Settings.OPENED, bne_self_eq_false]
  have hAck10 : sockets.tcp.Settings.NEW.ack_delay_ms = 10#u64 := by
    unfold sockets.tcp.Settings.NEW; rfl
  rw [ite_eq_left hDiff, hAck10]
  have hGive : sockets.tcp.TcpSockets.give vecTcpSocketsMemory ts ⟨at_, gen⟩ (.AckDelayMs 10#u64) =
      ok { ts with
        host := { ts.host with
          rows := alloc.vec.Vec.mk (ts.host.rows.slice.set_opt at_
            (some { row with settings.ack_delay_ms := 10#u64 })) }
        due_at := 0#u64, input := true, touched := true } := by
    have hMut : tcpRows.row_mut ts.host.rows at_ =
        ok (some row, fun next => alloc.vec.Vec.mk (ts.host.rows.slice.set_opt at_ next)) := by
      rw [loopback_vec_row_mut, hRow]
    have hNm : fictionet_layer_tcp.conn.Conn.matches_name bRef bMut eRef eMut row gen = ok true := by
      rw [fictionet_layer_tcp.conn.Conn.matches_name_eq]
      congr 1; exact (TcpEffect.matchesName_iff row gen).mpr ⟨hGen, hOrph⟩
    have hNowEq : ({ row with now := 0#u64 } : LoopbackTcpRow) = row := by
      rw [← hRowNow]
    have hApp := (fictionet_layer_tcp.conn.Conn.apply_setting_effect bRef bMut eRef eMut row
      (.AckDelayMs 10#u64) _).mpr (.ackDelay 10#u64)
    simp only [show ¬ ((10#u64 : U64) > 200#u64) by decide, ↓reduceIte] at hApp
    have hMem : vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst = vecTcpMemory := rfl
    have hHostSet : fictionet_layer_tcp.Tcp.host_set vecTcpMemory ts.host 0#u64 ⟨at_, gen⟩
        (.AckDelayMs 10#u64) =
        ok (.Taken, { ts.host with
          rows := alloc.vec.Vec.mk (ts.host.rows.slice.set_opt at_
            (some { row with settings.ack_delay_ms := 10#u64 })) }) := by
      rw [TcpEffect.Tcp.host_set_eq, hMut, Std.bind_ok, Std.uncurry_apply_pair]
      dsimp only
      have hTsOff : fictionet_layer_tcp.conn.Conn.takes_ts_offset bRef bMut eRef eMut
          { row with settings.ack_delay_ms := 10#u64 } (.AckDelayMs 10#u64) = ok false := by
        rw [TcpLayerHostSet.takes_ts_offset_eq]; rfl
      cases hst : row.incarnation.state with
      | Closed => exact (hNonClosed hst).elim
      | Listen | SynSent | SynReceived | Established | FinWait1 | FinWait2
      | CloseWait | Closing | LastAck | TimeWait =>
        dsimp only
        rw [Std.bind_ok, hNm, Std.bind_ok, ite_eq_right (by decide), hRowNow,
          ite_eq_right (by decide), Std.bind_ok, hNowEq, hApp, Std.bind_ok, hTsOff,
          Std.bind_ok, ite_eq_right (by decide), hRowNow]
    unfold sockets.tcp.TcpSockets.give sockets.tcp.TcpSockets.mark_input
    rw [Std.bind_ok, hNow, hMem, TcpEffect.Tcp.host_call_eq, loopback_step_clock_zero ts.host hClk,
      Std.bind_ok, Std.uncurry_apply_pair]
    dsimp only
    rw [hHostSet, Std.bind_ok, Std.uncurry_apply_pair]
  rw [hGive, Std.bind_ok, hTsEq, ite_eq_right (by decide), Std.bind_ok,
    hNagEq, ite_eq_right (by decide), Std.bind_ok, hHop, Std.bind_ok, ite_eq_left rfl, Std.bind_ok,
    hTosEq, ite_eq_right (by decide), Std.bind_ok, hAlg, Std.bind_ok, ite_eq_left rfl, Std.bind_ok,
    hUtEq, ite_eq_right (by decide), Std.bind_ok, hKaEq, ite_eq_right (by decide)]

theorem loopback_give_ack_delay_10 (ts : sockets.tcp.TcpSockets Unit (alloc.vec.Vec sockets.TcpEntry)
    (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
    (alloc.vec.Vec LoopbackTcpRow) (alloc.vec.Vec fictionet_layer_tcp.Owed))
    (r0 r1 : LoopbackTcpRow) (at_ : Usize) (gen : U64)
    (hNow : ts.now = 0#u64) (hClk : ts.host.clock = 0#u64)
    (hRows : ts.host.rows = loopbackTwoTcpRows r0 r1)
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
            then loopbackTwoTcpRows { r0 with settings.ack_delay_ms := 10#u64 } r1
            else loopbackTwoTcpRows r0 { r1 with settings.ack_delay_ms := 10#u64 } }
        due_at := 0#u64, input := true, touched := true } := by
  have read : ts.host.rows.slice.val[at_.val]? = some (if at_ = 0#usize then r0 else r1) := by
    rw [hRows]
    rcases hSlot with rfl | rfl <;> rfl
  rw [loopback_give_ack_delay_10_at ts _ at_ gen hNow hClk read hNonClosed hGen hOrph hRowNow, hRows]
  rcases hSlot with rfl | rfl <;> rfl

/-- The address of the loopback network is on its link. -/
theorem loopback_is_direct4 (s : stackOn! lm R MB) (len : s.ip.host.v4_len = 1#usize)
    (head : s.ip.host.v4.val[0]? = some bareIpLoopbackCidr) :
    fictionet_layer_ip.Host.is_direct4 (StackEffect.Tx.ipMem R MB) s.ip.host bareIpLoopbackCidr.address
      bareIpLoopbackCidr.address = ok true := by
  unfold fictionet_layer_ip.Host.is_direct4
  obtain ⟨s16, hs16, hs16v, _⟩ := Library.ok_of_spec
    (U32.ShiftRight_IScalar_spec (x := bareIpLoopbackCidr.address) (y := 16#i32) (by decide) (by decide))
  obtain ⟨s28, hs28, hs28v, _⟩ := Library.ok_of_spec
    (U32.ShiftRight_IScalar_spec (x := bareIpLoopbackCidr.address) (y := 28#i32) (by decide) (by decide))
  have hS16 : s16 = 49152#u32 := UScalar.eq_of_val_eq (by simpa [bareIpLoopbackCidr] using hs16v)
  have hS28 : s28 = 12#u32 := UScalar.eq_of_val_eq (by simpa [bareIpLoopbackCidr] using hs28v)
  subst hS16; subst hS28
  simp only [hs16, hs28, Std.bind_ok]
  have hNotSpecial :
      ((decide (49152#u32 = 43518#u32) || decide (49152#u32 = 43518#u32) ||
        decide (bareIpLoopbackCidr.address = core.num.U32.MAX) ||
        decide (bareIpLoopbackCidr.address = 0#u32) || decide (12#u32 = 14#u32)) = false) := by
    unfold bareIpLoopbackCidr core.num.U32.MAX; decide
  rw [hNotSpecial]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine thenOk (a := s.ip.host.v4.to_slice) rfl ?_
  rw [fictionet_layer_ip.Host.is_direct4_loop, len]
  rw [show (decide ((0#usize : Usize) < 1#usize) && decide (¬false = true)) = true by decide]
  simp only [↓reduceIte]
  have hIdx : Slice.index_usize s.ip.host.v4.to_slice 0#usize = ok bareIpLoopbackCidr := by
    obtain ⟨c, hc, hcv⟩ := Library.ok_of_spec
      (Slice.index_usize_spec s.ip.host.v4.to_slice 0#usize (by simp [Slice.length, Array.val_to_slice]))
    have hC : c = bareIpLoopbackCidr := by
      simp only [Array.val_to_slice] at hcv
      have hGet := head
      rw [List.getElem?_eq_getElem (by simp)] at hGet
      exact hcv.trans (Option.some.inj hGet)
    rwa [hC] at hc
  rw [hIdx, Std.bind_ok]
  have hMask : fictionet_layer_ip.mask4 bareIpLoopbackCidr.prefix = ok 4294967295#u32 := by
    unfold bareIpLoopbackCidr fictionet_layer_ip.mask4
    simp [show core.num.U32.MAX = 4294967295#u32 from UScalar.eq_of_val_eq (by unfold core.num.U32.MAX U32.rMax; decide)]
  rw [hMask, Std.bind_ok]
  have hNotLt31 : ¬ (bareIpLoopbackCidr.prefix < 31#u8) := by unfold bareIpLoopbackCidr; decide
  simp only [hNotLt31, Std.bind_ok, lift, StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl,
    decide_false, decide_true, Bool.false_and, Bool.and_self, Bool.false_or, ↓reduceIte]
  have hEnd : fictionet_layer_ip.Host.is_direct4_loop 1#usize bareIpLoopbackCidr.address bareIpLoopbackCidr.address
      s.ip.host.v4.to_slice 1#usize true = ok true := by
    rw [fictionet_layer_ip.Host.is_direct4_loop]; simp
  refine thenOk hEnd ?_
  simp only [↓reduceIte]

theorem loopback_active_ends (cx : iface.context.Context)
    (hAddr : cx.addressing = bareIpLoopbackAddressing) (len : stack.ip.host.v4_len = 1#usize)
    (head : stack.ip.host.v4.val[0]? = some bareIpLoopbackCidr)
    (serverPort clientPort : U16) (hS : serverPort ≠ 0#u16) (hC : clientPort ≠ 0#u16) :
    sockets.tcp_calls.active_ends lm.mem cx stack ⟨loopbackIpv4Addr, serverPort⟩
      ⟨some loopbackIpv4Addr, clientPort⟩ = ok (.Ok (loopbackIpv4Addr, false)) := by
  have hDir : iface.context.Context.directed_broadcast cx bareIpLoopbackCidr.address = ok false := by
    unfold iface.context.Context.directed_broadcast
    rw [hAddr]
    have hLen : (Array.to_slice bareIpLoopbackAddressing.v4).len = 8#usize := rfl
    have hN4 : bareIpLoopbackAddressing.n4 = 1#usize := rfl
    simp only [lift, Std.bind_ok, hLen, hN4, show (1#usize : Usize) < 8#usize by decide, ↓reduceIte]
    rw [iface.context.Context.directed_broadcast_loop]
    simp only [show (0#usize : Usize) < 1#usize by decide, ↓reduceIte]
    have hIdx0 : Array.index_usize bareIpLoopbackAddressing.v4 0#usize = ok bareIpLoopbackCidr := by
      obtain ⟨c, hc, hval⟩ := Library.ok_of_spec
        (Array.index_usize_spec bareIpLoopbackAddressing.v4 0#usize (by decide))
      have hcEq : c = bareIpLoopbackCidr := by
        have h0 : bareIpLoopbackAddressing.v4.val[0]? = some bareIpLoopbackCidr := by
          unfold bareIpLoopbackAddressing; rfl
        have hget : bareIpLoopbackAddressing.v4.val[0]? = some c := by
          rw [List.getElem?_eq_getElem (by decide)]; exact congrArg some hval.symm
        exact Option.some.inj (hget.symm.trans h0)
      rwa [hcEq] at hc
    have hNotLt : ¬ (bareIpLoopbackCidr.prefix < 31#u8) := by unfold bareIpLoopbackCidr; decide
    rw [hIdx0, Std.bind_ok, ite_eq_right hNotLt,
      StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, Std.bind_ok]
    rw [iface.context.Context.directed_broadcast_loop]
    simp
  unfold sockets.tcp_calls.active_ends loopbackIpv4Addr
  simp only [lift, Std.bind_ok, loopback_ipv4_u32, hDir, Bool.false_eq_true, ↓reduceIte]
  have hUnspec : sockets.udp_calls.unspecified (.V4 loopbackIpv4Octets) = ok false := by
    unfold sockets.udp_calls.unspecified
    simp only [lift, Std.bind_ok, loopback_ipv4_u32]
    unfold bareIpLoopbackCidr; rfl
  have hBad : sockets.tcp_calls.bad_remote (.V4 loopbackIpv4Octets) = ok false := by
    unfold sockets.tcp_calls.bad_remote
    simp only [lift, Std.bind_ok, loopback_ipv4_u32]
    unfold bareIpLoopbackCidr; rfl
  rw [hUnspec, Std.bind_ok, ite_eq_right (by decide), hBad, Std.bind_ok]
  have way : Stack.reaches lm.mem stack (.V4 loopbackIpv4Octets) (.V4 loopbackIpv4Octets) = ok true := by
    simp only [Stack.reaches, lift, Std.bind_ok, loopback_ipv4_u32, fictionet_layer_ip.Host.reaches4]
    exact thenOk (loopback_is_direct4 stack len head) rfl
  simp [hS, hC, way]

/-- Before the connection is open `recv_slice` refuses a listening row, and a row in SYN-SENT has nothing
yet (RFC 9293 3.10.3). -/
theorem loopback_recv_slice_pre_established
    (ts : sockets.tcp.TcpSockets Unit (alloc.vec.Vec sockets.TcpEntry)
      (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
      (alloc.vec.Vec LoopbackTcpRow) (alloc.vec.Vec fictionet_layer_tcp.Owed))
    (r0 r1 : LoopbackTcpRow) (h : sockets.TcpHandle) (at_ : Usize) (buf : Slice U8)
    (answer : core.result.Result Usize sockets.tcp.RecvError)
    (hRowOf : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ts h = ok (.Ok at_))
    (hRows : ts.host.rows = loopbackTwoTcpRows r0 r1)
    (hSlot : at_ = 0#usize ∨ at_ = 1#usize)
    (hState : ((if at_ = 0#usize then r0 else r1).incarnation.state = .Listen ∧ answer = .Err .InvalidState) ∨
              ((if at_ = 0#usize then r0 else r1).incarnation.state = .SynSent ∧ answer = .Ok 0#usize))
    (hRxEmpty : (if at_ = 0#usize then r0 else r1).recv_buffer.len = 0#usize)
    (hNoFin : (if at_ = 0#usize then r0 else r1).incarnation.recv.fin = false)
    (hNoOrph : (if at_ = 0#usize then r0 else r1).orphaned = false) :
    sockets.tcp_data.TcpSockets.recv_slice vecTcpSocketsMemory ts h buf =
      ok (answer, ts, buf) := by
  let row := if at_ = 0#usize then r0 else r1
  have hStateRow : row.incarnation.state = .Listen ∨ row.incarnation.state = .SynSent :=
    hState.imp And.left And.left
  have hRxRow : row.recv_buffer.len = 0#usize := hRxEmpty
  have hFinRow : row.incarnation.recv.fin = false := hNoFin
  have hOrphRow : row.orphaned = false := hNoOrph
  have hRd : tcpRows.row ts.host.rows at_ = ok (some row) := by
    rw [hRows, loopback_row_at]; rcases hSlot with rfl | rfl <;> rfl
  have hReady : fictionet_layer_tcp.stream.Tcp.row_ready vecTcpMemory ts.host at_ = ok false := by
    rw [tcp_row_ready_eq hRd, hRxRow]; rfl
  have hMay : fictionet_layer_tcp.stream.Tcp.row_may_recv vecTcpMemory ts.host at_ = ok false := by
    unfold fictionet_layer_tcp.stream.Tcp.row_may_recv
    rw [hRd, Std.bind_ok]; dsimp only
    rcases hStateRow with hSt | hSt <;> rw [hSt] <;> simp [hRxRow]
  have hMut : tcpRows.row_mut ts.host.rows at_ =
      ok (some row, fun x => alloc.vec.Vec.mk ((loopbackTwoTcpRows r0 r1).slice.set_opt at_ x)) := by
    rw [hRows, loopback_row_mut]; rcases hSlot with rfl | rfl <;> rfl
  have hRestore : alloc.vec.Vec.mk ((loopbackTwoTcpRows r0 r1).slice.set_opt at_ (some row)) =
      ts.host.rows := by
    rw [hRows]; rcases hSlot with rfl | rfl <;> rfl
  have hReadAt (hSt : row.incarnation.state = .SynSent) :
      fictionet_layer_tcp.stream.Tcp.read_recv_at vecTcpMemory ts.host ts.now at_ buf =
      ok (.Ok (0#usize, false), ts.host, buf) := by
    rw [TcpTop.read_recv_at_nothing hMut hOrphRow hRxRow, hRestore,
      TcpTop.readEnd_before_open (.inr (.inl hSt)) hFinRow]
    rfl
  have hMem : vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst = vecTcpMemory := rfl
  unfold sockets.tcp_data.TcpSockets.recv_slice
  rw [hRowOf, Std.bind_ok]; dsimp only
  rw [hMem, hReady, Std.bind_ok, ite_eq_right (by decide), hMay, Std.bind_ok, ite_eq_right (by decide)]
  rcases hState with ⟨hSt, rfl⟩ | ⟨hSt, rfl⟩
  · rw [tcp_recv_none_eq buf (tcp_listens_true hRd hSt)]; rfl
  · have hOther : row.incarnation.state ≠ .Listen := by
      rw [show row.incarnation.state = .SynSent from hSt]; nofun
    rw [tcp_recv_none_eq buf (tcp_listens_false hRd hOther), ite_eq_right (by decide)]
    have hShowed := StackEffect.tcpSockets_shown_at_eq (tcp := vecTcpSocketsMemory) (slot := at_)
      (table := ts) (vec_read ts.entries)
    refine StackEffect.tcpSockets_read_into_effect.mpr (.given (hReadAt hSt) hShowed ?_)
    split
    · rename_i hPos
      cases hAt : ts.entries.slice[at_]? with
      | none =>
        rw [hAt] at hPos
        exact absurd hPos (by decide)
      | some e =>
        refine ⟨ts.entries.slice, alloc.vec.Vec.mk, vec_write ts.entries, ?_⟩
        have hSub : core.num.Usize.saturating_sub e.shown 0#usize = e.shown := by
          apply UScalar.eq_of_val_eq
          change (max 0 (e.shown.val - 0)) % 2 ^ UScalarTy.Usize.numBits = e.shown.val
          rw [Nat.sub_zero, Nat.zero_max, Nat.mod_eq_of_lt]
          have := e.shown.hmax
          scalar_tac
        have hVal : ts.entries.slice.val[at_.val]? = some e := hAt
        have hEq : ts.entries.slice.set_opt at_ (some e) = ts.entries.slice := by
          apply Slice.ext
          rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some]
          apply List.ext_getElem?
          intro i
          by_cases hi : i = at_.val
          · subst hi
            have hlt : at_.val < ts.entries.slice.val.length := (List.getElem?_eq_some_iff.mp hVal).1
            rw [List.getElem?_set_self hlt, hVal]
          · rw [List.getElem?_set_ne (Ne.symm hi)]
        have hMap : ts.entries.slice[at_]?.map (fun x : sockets.TcpEntry =>
            { x with shown := (core.num.Usize.saturating_sub ((Option.map (fun x => x.shown) (some e)).getD 0#usize) 0#usize) }) =
            some e := by
          rw [hAt]
          change some { e with shown := core.num.Usize.saturating_sub e.shown 0#usize } = some e
          rw [hSub]
        rw [hMap, hEq]
    · rfl

#print axioms loopback_native_tcp_new_start
#print axioms loopbackIpv4Octets
#print axioms loopbackIpv4Addr
#print axioms ownedTcpListen
#print axioms ownedTcpConnect
#print axioms loopback_ipv4_u32
#print axioms loopback_row_at
#print axioms loopback_row_mut
#print axioms loopback_row_count
#print axioms loopback_step_clock_zero
#print axioms loopback_give_ack_delay_10
#print axioms loopback_active_ends
#print axioms loopback_recv_slice_pre_established

end StackGlue.Poll
