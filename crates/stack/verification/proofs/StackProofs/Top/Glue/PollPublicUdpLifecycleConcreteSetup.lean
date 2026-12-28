import StackProofs.Top.Glue.PollConfiguredPublicApplications
import FictionetLayerUdp.Groups.Queue_front
import FictionetLayerUdp.Groups.Queue_data
import FictionetLayerUdp.Groups.Queue_pop_front
import UdpLayer.Top.InUse
import StackProofs.Top.Glue.PollRowsReadInjectiveVec
import UdpLayer.Top.NewOnClosed
import TcpLayer.Top.Calls.InUse
import TcpLayer.Top.Calls.Sizes
import StackProofs.Effect.Stack.SocketSetNew
import TcpLayer.Top.Calls.NewNoConnections
import StackProofs.Top.Glue.PollStandardArenas
import StackProofs.Top.Glue.PollPublicUdpLifecycleHandlesCore
import StackProofs.Lemmas.StandardMessages

/-! # Non-vacuous concrete UDP lifecycle setup and standard-arena constructor witness

Provides concrete, non-vacuous witnesses at the standard 1500-byte MTU IP
arenas (`R = 7172#usize`, `MB = standardMessages`):
1. Standard arena admission (`arena_mtu = 1500#usize` and actual `ip_layer`
   construction) paired with constructive `Tcp.new`, `Tcp.set_device_mtu`,
   `Udp.new` (at `MIN_RECEIVE_BUFFER = 1452`), and `SocketSet.new` successes
   on a 2-row borrowed-slice socket set, plus `UdpSocketTableInv`.
2. Symbolic-tail O(1) payload slices (`concretePayloadSlice`) and helper
   definitions shared by the concrete handle reuse and UDP exchange theorems. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

section ConcreteSocketWitness

local notation "R0" => (7172#usize)
local notation "MB0" => (standardMessages)

theorem usize_max_ge_6000 : 6000 ≤ Usize.max := by
  cases System.Platform.numBits_eq with
  | inl hnb => simp [Usize.max, Usize.numBits, hnb]
  | inr hnb => simp [Usize.max, Usize.numBits, hnb]

theorem usize_max_ge_1452 : 1452 ≤ Usize.max := by
  have := usize_max_ge_6000; omega

theorem usize_max_ge_4 : 4 ≤ Usize.max := by
  have := usize_max_ge_6000; omega

theorem usize_max_ge_2 : 2 ≤ Usize.max := by
  have := usize_max_ge_6000; omega

theorem usize_max_ge_1 : 1 ≤ Usize.max := by
  have := usize_max_ge_6000; omega

/-- Helper building a `Slice` from a short list (`l.length ≤ 1452`). -/
def mkSlice {α : Type} (l : List α) (h : l.length ≤ 1452) : Slice α :=
  Slice.from l (le_trans h usize_max_ge_1452)

theorem mkSlice_val {α : Type} (l : List α) (h : l.length ≤ 1452) :
    (mkSlice l h).val = l :=
  Slice.from_val l _

theorem mkSlice_length {α : Type} (l : List α) (h : l.length ≤ 1452) :
    (mkSlice l h).length = l.length := by
  rw [Slice.length, mkSlice_val]

theorem mkSlice_len {α : Type} (l : List α) (h : l.length ≤ 1452) (n : Usize) (hn : l.length = n.val) :
    (mkSlice l h).len = n := by
  apply UScalar.eq_of_val_eq
  rw [Slice.len_val, mkSlice_length, hn]

/-- Tail of 1,450 zero bytes kept symbolic for O(1) slice indexing while meeting
`MIN_RECEIVE_BUFFER = 1452#usize`. -/
def udpZeroTail1450 : List U8 := List.replicate 1450 0#u8

theorem udpZeroTail1450_length : udpZeroTail1450.length = 1450 :=
  List.length_replicate

/-- Concrete 1,452-byte payload slice with two leading bytes `b0, b1`. -/
def concretePayloadSlice (b0 b1 : U8) : Slice U8 :=
  mkSlice (b0 :: b1 :: udpZeroTail1450) (by simp [udpZeroTail1450_length])

theorem concretePayloadSlice_length (b0 b1 : U8) :
    (concretePayloadSlice b0 b1).length = 1452 := by
  simp [concretePayloadSlice, mkSlice_length, udpZeroTail1450_length]

/-- Concrete 2-slot metadata slice. -/
def concreteMetaSlice (m0 m1 : fictionet_layer_udp.Meta) : Slice fictionet_layer_udp.Meta :=
  mkSlice [m0, m1] (by simp)

/-- Concrete empty queue meeting `MIN_RECEIVE_BUFFER = 1452` and `entries = 2`. -/
def concreteEmptyQueue :
    fictionet_layer_udp.Queue (Slice fictionet_layer_udp.Meta) (Slice U8) :=
  { «meta» := concreteMetaSlice fictionet_layer_udp.Meta.EMPTY fictionet_layer_udp.Meta.EMPTY
    payload := concretePayloadSlice 0#u8 0#u8
    start := 0#usize
    len := 0#usize
    tail := 0#usize }

/-- Concrete unbound empty UDP socket row. -/
def concreteEmptySocket :
    fictionet_layer_udp.Socket (Slice fictionet_layer_udp.Meta) (Slice U8) :=
  { port := 0#u16
    deferred := false
    wait_v6 := fictionet_layer_udp.WaitV6.None
    address := none
    checked4 := fictionet_layer_udp.SourceCheck.Unchecked
    checked6 := fictionet_layer_udp.SourceCheck.Unchecked
    remote := none
    bootstrap := fictionet_layer_udp.Bootstrap.Off
    rx := concreteEmptyQueue
    tx := concreteEmptyQueue }

/-- Concrete IPv4 address `10.0.0.1` (`0x0a000001`). -/
def concreteAddrV4 : fictionet_core.addresses.Address :=
  .V4 (Array.make 4#usize [10#u8, 0#u8, 0#u8, 1#u8] (by decide))

/-- Concrete `UdpAddresses` holding unicast IPv4 host address `10.0.0.1`. -/
def concreteUdpAddresses : UdpAddresses :=
  { v4 := Array.make 4#usize [0x0a000001#u32, 0#u32, 0#u32, 0#u32] (by decide)
    v6 := Std.Array.repeat 4#usize 0#u128
    any_ip := false }

/-- Concrete 2-row UDP configuration (`sockets = 2`, `entries = 2`,
`payload_bytes = 1452 = MIN_RECEIVE_BUFFER`). -/
def concreteUdpCfg : fictionet_layer_udp.memory.Config :=
  { sockets := 2#usize, entries := 2#usize, payload_bytes := 1452#usize }

/-- Concrete UDP host configuration at MTU 1500 (`source4 = 10.0.0.1`). -/
def concreteUdpHost : fictionet_layer_udp.memory.HostConfig :=
  { source4 := 0x0a000001#u32
    source6 := 0#u128
    size4_max := 1472#usize
    size6_max := 1452#usize
    ephemeral_key := Std.Array.repeat 32#usize 0#u8 }

/-- Concrete 2-row borrowed UDP arenas. -/
def concreteUdpArenas : AppBorrowUdpArenas :=
  { rows := mkSlice [concreteEmptySocket, concreteEmptySocket] (by decide)
    addresses := concreteUdpAddresses }

/-- Concrete 0-connection, 1-reset TCP configuration and borrowed arenas. -/
def concreteTcpCfg : fictionet_layer_tcp.memory.Config :=
  { connections := 0#usize, receive_bytes := 0#usize, send_bytes := 0#usize,
    runs := 0#usize, early_runs := 0#usize, resets := 1#usize }

def concreteTcpOwed : fictionet_layer_tcp.Owed :=
  { ends :=
      { network := .V4 0#u32 0#u32
        local_port := 0#u16
        remote_port := 0#u16 }
    seq := 0#u32
    ack := 0#u32
    flags := 0#u8
    syn_mss := 0#u16
    tos := 0#u8
    hop_limit := none
    ts_present := false
    ts_val := 0#u32
    ts_ecr := 0#u32 }

def concreteTcpArenas : AppBorrowTcpArenas :=
  { rows := Slice.new _
    owed := mkSlice [concreteTcpOwed] (by decide) }

def concreteKey : Std.Array U8 32#usize := Std.Array.repeat 32#usize 0#u8

def concreteUdpEntries : Slice sockets.UdpEntry :=
  mkSlice [sockets.UdpEntry.EMPTY, sockets.UdpEntry.EMPTY] (by decide)

def concreteCapacities : sockets.Capacities :=
  { tcp_receive := 0#usize, tcp_send := 0#usize, udp_entries := 2#usize, udp_payload := 1452#usize }

private theorem concreteUdpArenas_rows_len : concreteUdpArenas.rows.len = 2#usize :=
  mkSlice_len [concreteEmptySocket, concreteEmptySocket] (by decide) 2#usize rfl

private theorem concreteUdpEntries_len : concreteUdpEntries.len = 2#usize :=
  mkSlice_len [sockets.UdpEntry.EMPTY, sockets.UdpEntry.EMPTY] (by decide) 2#usize rfl

private theorem concreteUdpEntries_length : concreteUdpEntries.length = 2 := by
  simp [concreteUdpEntries, mkSlice_length]

/-- `concreteUdpArenas` holds two rows. -/
theorem concrete_udp_rows_count :
    (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.count concreteUdpArenas.rows = ok 2#usize := by
  simp [borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.count,
    core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
    Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
    concreteUdpArenas_rows_len]

/-- Each of the two rows holds `concreteEmptySocket`. -/
theorem concrete_udp_row (i : Usize) (inside : i.val < 2) :
    (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.row concreteUdpArenas.rows i =
      ok (some concreteEmptySocket) := by
  obtain rfl | rfl : i = 0#usize ∨ i = 1#usize :=
    (show i.val = 0 ∨ i.val = 1 by omega).imp (UScalar.eq_of_val_eq ·) (UScalar.eq_of_val_eq ·) <;>
  · simp only [borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.row,
      core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
      Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
      core.slice.Slice.get, core.slice.index.Usize.get, Std.bind_ok,
      slice_getElem?_eq_val, concreteUdpArenas, mkSlice_val]
    rfl

/-- `concreteEmptySocket`'s queues have two entries and 1452 octets each. -/
theorem concrete_udp_socket_fits :
    UdpLayerSim.QueuesFit (borrowUdpMemory .Off).coreconvertAsRefSelf_MetaSliceMetaInst
      (borrowUdpMemory .Off).coreconvertAsRefSelf_PayloadSliceU8Inst concreteEmptySocket 2 1452 (Usize.max / 2)
      ⟨concreteEmptyQueue.meta, concreteEmptyQueue.payload, concreteEmptyQueue.meta, concreteEmptyQueue.payload⟩ := by
  have metas : concreteEmptyQueue.meta.length = 2 := mkSlice_length _ (by simp)
  have bytes : concreteEmptyQueue.payload.length = 1452 := concretePayloadSlice_length _ _
  have room := usize_max_ge_6000
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

/-- `Tcp::new` makes a host from `concreteTcpArenas`, which hold no row and one owed reset. -/
theorem concrete_tcp_new (key : Std.Array U8 32#usize) :
    ∃ host, fictionet_layer_tcp.Tcp.new borrowTcpMemory concreteTcpCfg concreteTcpArenas key =
        ok (some host) ∧
      host.rows = Slice.new _ ∧ host.device_mtu = 0#u32 ∧ host.owed_len = 0#usize ∧
      host.prepared = .Nothing ∧ host.too_big = none ∧ host.reports_owed = false ∧
      host.advice_owed = false ∧ host.deferred_mask = 0#u8 := by
  have one : concreteTcpArenas.owed.length = 1 := mkSlice_length [concreteTcpOwed] (by decide)
  have most := usize_max_ge_4
  have noRows : borrowTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
      concreteTcpArenas.rows = ok 0#usize := by
    simp only [borrowTcpMemory, concreteTcpArenas, layer.Places.Blanket, layer.Rows.Blanket,
      layer.Rows.Blanket.count, core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
      Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref, Std.bind_ok]
    exact congrArg ok (UScalar.eq_of_val_eq rfl)
  exact TcpLayerTopStart.tcp_new_no_connections (owed := concreteTcpArenas.owed) borrowTcpMemory key
    rfl (Nat.zero_le _) (Nat.zero_le _)
    noRows rfl (by omega) one.ge (by omega)

/-- Non-vacuous constructive witness at the standard 1500-byte MTU arenas
(`R = 7172#usize, MB = standardMessages`): proves `arena_mtu = 1500#usize`, actual
`ip_layer` construction, actual `Tcp.new` + `Tcp.set_device_mtu`, actual
`Udp.new` (at `MIN_RECEIVE_BUFFER = 1452`), actual `SocketSet.new`, and
`UdpSocketTableInv` on the resulting 2-row socket set. -/
theorem concrete_standard_arenas_and_socketSet_new_witness :
    arena_mtu R0 MB0 = ok 1500#usize ∧
    (∀ ipv4Key, ∃ ip, ip_layer R0 MB0 1500#usize ipv4Key = ok (some ip)) ∧
    ∃ tcp₀ tcpHost udpState ss,
      fictionet_layer_tcp.Tcp.new borrowTcpMemory concreteTcpCfg concreteTcpArenas concreteKey = ok (some tcp₀) ∧
      fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₀ 1500#u32 = ok tcpHost ∧
      fictionet_layer_udp.Udp.new (borrowUdpMemory .Off) concreteUdpCfg concreteUdpHost concreteUdpArenas =
        ok (some udpState) ∧
      sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off) 7#u32
        (tcpHost, Slice.new _) (udpState, concreteUdpEntries) concreteCapacities = ok (.Ok ss) ∧
      UdpSocketTableInv (borrowUdpSocketsMemory .Off) ss.udp := by
  obtain ⟨hArenaMtu, hIpLayer⟩ := compile_time_applications_standard_arenas
  -- 1. Construct `Tcp.new` and `Tcp.set_device_mtu` preserving `rows = Slice.new _`.
  obtain ⟨tcp₀, hTcp₀, hTcp₀Rows, -⟩ := concrete_tcp_new concreteKey
  have hTcpMtu : ∃ tcpHost, fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₀ 1500#u32 = ok tcpHost ∧
      tcpHost.rows = Slice.new _ := by
    unfold fictionet_layer_tcp.Tcp.set_device_mtu
    exact ⟨_, rfl, hTcp₀Rows⟩
  obtain ⟨tcpHost, hTcpHost, hTcpHostRows⟩ := hTcpMtu
  -- 2. Construct `Udp.new` preserving `rows = concreteUdpArenas.rows`.
  have hUdpNew : ∃ udpState,
      fictionet_layer_udp.Udp.new (borrowUdpMemory .Off) concreteUdpCfg concreteUdpHost concreteUdpArenas =
        ok (some udpState) ∧
      udpState.rows = concreteUdpArenas.rows := by
    have most := usize_max_ge_6000
    have reads : UdpEffect.ReadsAs (borrowUdpMemory .Off).AddressListInst concreteUdpAddresses
        ⟨concreteUdpAddresses.v4.to_slice, concreteUdpAddresses.v6.to_slice, false⟩ := ⟨rfl, rfl, rfl⟩
    exact ⟨_, UdpLayerTop.udp_new_on_closed (borrowUdpStorageLaws .Off).rows
      (sliceRows_injective _) rfl reads (config := concreteUdpCfg) (host := concreteUdpHost)
      ⟨by decide, by decide, show 2 * 2 * 2 < Usize.max by omega, show 2 * 2 * 1452 < Usize.max by omega,
        .inr rfl, .inl rfl, rfl, rfl, le_rfl⟩
      concrete_udp_rows_count fun i inside => ⟨_, _, _, _, _, concrete_udp_row i inside, concrete_udp_socket_fits⟩,
      rfl⟩
  obtain ⟨udpState, hUdpState, hUdpStateRows⟩ := hUdpNew
  -- 3. Construct `SocketSet.new` on `(tcpHost, Slice.new _)` and `(udpState, concreteUdpEntries)`.
  have hSockNew : ∃ ss,
      sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off) 7#u32
        (tcpHost, Slice.new _) (udpState, concreteUdpEntries) concreteCapacities = ok (.Ok ss) := by
    have hTcpFree : fictionet_layer_tcp.stream.Tcp.in_use borrowTcpMemory tcpHost = ok false :=
      by
        obtain rfl := Library.ok_inj hTcpHost
        exact (TcpLayerTopStart.set_device_mtu_in_use borrowTcpMemory tcp₀ _).trans
          (TcpLayerTopStart.tcp_new_not_in_use borrowTcpMemory borrowTcpStorageLaws.rows hTcp₀)
    have hTcpTold : fictionet_layer_tcp.Tcp.buffer_sizes borrowTcpMemory tcpHost =
        ok { receive_bytes := concreteTcpCfg.receive_bytes, send_bytes := concreteTcpCfg.send_bytes } := by
      obtain rfl := Library.ok_inj hTcpHost
      exact (TcpTop.set_device_mtu_buffer_sizes tcp₀ _).trans (TcpTop.new_buffer_sizes hTcp₀)
    have hUdpFree : fictionet_layer_udp.Udp.in_use (borrowUdpMemory .Off) udpState = ok false :=
      UdpLayerTop.udp_new_not_in_use (borrowUdpMemory .Off) (borrowUdpStorageLaws .Off).rows hUdpState
    have hTcpRows0 : borrowTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
        tcpHost.rows = ok 0#usize := by
      rw [hTcpHostRows]
      simp only [borrowTcpMemory, layer.Places.Blanket, layer.Rows.Blanket, layer.Rows.Blanket.count,
        core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
        Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
        Std.bind_ok]
      congr 1
    have hUdpRows2 : (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.count
        udpState.rows = ok 2#usize := by
      rw [hUdpStateRows]
      exact concrete_udp_rows_count
    let t : sockets.tcp.TcpSockets _ _ _ _ _ _ :=
      { set := 7#u32, host := tcpHost, entries := Slice.new sockets.TcpEntry, count := 0#usize,
        receive_bytes := concreteCapacities.tcp_receive, send_bytes := concreteCapacities.tcp_send,
        now := 0#u64, due_at := core.num.U64.MAX, input := false, touched := false, called := false,
        reported := false, pending := false, epoch := 0#u64, room_given := false }
    let u : sockets.udp.UdpSockets _ _ _ _ _ _ :=
      { set := 7#u32, udp := udpState, entries := concreteUdpEntries, count := 0#usize,
        queue_entries := concreteCapacities.udp_entries, queue_bytes := concreteCapacities.udp_payload }
    have hTcpEntLen : (Slice.new sockets.TcpEntry).len = 0#usize := by
      apply UScalar.eq_of_val_eq; rfl
    have hTcpMatch : sockets.tcp.TcpSockets.entries_match_loop 0#usize (Slice.new sockets.TcpEntry) 0#usize =
        ok (Slice.new sockets.TcpEntry) := by
      unfold sockets.tcp.TcpSockets.entries_match_loop
      simp
    have hUdpMatch : sockets.udp.UdpSockets.entries_match_loop 2#usize concreteUdpEntries 0#usize =
        ok concreteUdpEntries := by
      have h2 : sockets.udp.UdpSockets.entries_match_loop 2#usize concreteUdpEntries 2#usize =
          ok concreteUdpEntries := by
        unfold sockets.udp.UdpSockets.entries_match_loop
        simp
      have h1 : sockets.udp.UdpSockets.entries_match_loop 2#usize concreteUdpEntries 1#usize =
          ok concreteUdpEntries := by
        unfold sockets.udp.UdpSockets.entries_match_loop
        simp only [show (1#usize : Usize) < 2#usize by decide, ↓reduceIte]
        have hUpd : Slice.update concreteUdpEntries 1#usize sockets.UdpEntry.EMPTY = ok concreteUdpEntries := by
          obtain ⟨x, hx, hxeq⟩ := StackDifftest.ok_of_spec
            (Slice.update_spec concreteUdpEntries 1#usize sockets.UdpEntry.EMPTY
              (by rw [concreteUdpEntries_length]; decide))
          rw [hx, hxeq]; congr 1
        have hAdd : (1#usize : Usize) + 1#usize = ok 2#usize := StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl
        rw [hUpd, Std.bind_ok, hAdd, Std.bind_ok, h2]
      unfold sockets.udp.UdpSockets.entries_match_loop
      simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte]
      have hUpd : Slice.update concreteUdpEntries 0#usize sockets.UdpEntry.EMPTY = ok concreteUdpEntries := by
        obtain ⟨x, hx, hxeq⟩ := StackDifftest.ok_of_spec
          (Slice.update_spec concreteUdpEntries 0#usize sockets.UdpEntry.EMPTY
            (by rw [concreteUdpEntries_length]; decide))
        rw [hx, hxeq]; congr 1
      have hAdd : (0#usize : Usize) + 1#usize = ok 1#usize := StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl
      rw [hUpd, Std.bind_ok, hAdd, Std.bind_ok, h1]
    have hB32 : core.num.U32.MAX.val < 2 ^ UScalarTy.Usize.numBits := by
      have hM32 : core.num.U32.MAX.val = 2 ^ 32 - 1 := rfl
      rw [hM32]
      cases System.Platform.numBits_eq with
      | inl hnb => simp [UScalarTy.numBits, hnb]
      | inr hnb => simp [UScalarTy.numBits, hnb]
    have hCastMax : (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val = 2 ^ 32 - 1 := by
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt hB32]; rfl
    have hR0 : sockets.row_u32 0#usize = ok (some 0#u32) := by
      unfold sockets.row_u32; simp only [lift, Std.bind_ok]
      have hNG : ¬ ((0#usize : Usize) > UScalar.cast .Usize core.num.U32.MAX) := by
        intro h; have : (0#usize : Usize).val > (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val := h
        rw [hCastMax] at this; change 0 > 2 ^ 32 - 1 at this; omega
      simp only [hNG, ↓reduceIte]
      congr 2; apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; rfl
    have hR2 : sockets.row_u32 2#usize = ok (some 2#u32) := by
      unfold sockets.row_u32; simp only [lift, Std.bind_ok]
      have hNG : ¬ ((2#usize : Usize) > UScalar.cast .Usize core.num.U32.MAX) := by
        intro h; have : (2#usize : Usize).val > (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val := h
        rw [hCastMax] at this; change 2 > 2 ^ 32 - 1 at this; omega
      simp only [hNG, ↓reduceIte]
      congr 2; apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; rfl
    have rowsT : sockets.tcp.TcpSockets.rows borrowTcpSocketsMemory t = ok 0#usize := by
      unfold sockets.tcp.TcpSockets.rows fictionet_layer_tcp.Tcp.memory
      rw [Std.bind_ok]
      exact hTcpRows0
    have rowsU : sockets.udp.UdpSockets.rows (borrowUdpSocketsMemory .Off) u = ok 2#usize := hUdpRows2
    have matchT : sockets.tcp.TcpSockets.entries_match borrowTcpSocketsMemory t = ok (true, t) := by
      unfold sockets.tcp.TcpSockets.entries_match
      rw [rowsT, Std.bind_ok]
      simp only [t, borrowTcpSocketsMemory, core.convert.AsMutMut, core.convert.AsMutMut.as_mut,
        Slice.Insts.CoreConvertAsMutSlice, Slice.Insts.CoreConvertAsMutSlice.as_mut, Std.bind_ok,
        uncurry_apply_pair, hTcpEntLen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hTcpMatch]
    have matchU : sockets.udp.UdpSockets.entries_match (borrowUdpSocketsMemory .Off) u = ok (true, u) := by
      unfold sockets.udp.UdpSockets.entries_match
      rw [rowsU, Std.bind_ok]
      simp only [u, borrowUdpSocketsMemory, core.convert.AsMutMut, core.convert.AsMutMut.as_mut,
        Slice.Insts.CoreConvertAsMutSlice, Slice.Insts.CoreConvertAsMutSlice.as_mut, Std.bind_ok,
        uncurry_apply_pair, concreteUdpEntries_len, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hUdpMatch]
    exact ⟨_, StackEffect.socketSet_new_ok_iff.mpr ⟨t, u, t, u, _, _, _, _, rfl, rfl, matchT, matchU, rowsT, hR0,
      rowsU, hR2, hTcpFree, hUdpFree,
      ⟨_, _, hTcpTold, UdpLayerSim.udp_new_tells_config hUdpState, rfl⟩, rfl⟩⟩
  obtain ⟨ss, hSs⟩ := hSockNew
  have hInv := (udpSocketTableInv_of_new (borrowUdpStorageLaws .Off).rows
    (borrowUdpEntriesLawful .Off) hUdpState hSs).1
  exact ⟨hArenaMtu, hIpLayer, tcp₀, tcpHost, udpState, ss, hTcp₀, hTcpHost, hUdpState, hSs, hInv⟩

theorem tag_of_exists (set gen : U32) : ∃ t, sockets.tag_of set gen = ok t := by
  unfold sockets.tag_of; simp only [lift, Std.bind_ok]
  obtain ⟨sh, hsh, _⟩ := Library.ok_of_spec
    (U64.ShiftLeft_IScalar_spec (UScalar.cast .U64 set) 32#i32 (by scalar_tac) (by scalar_tac))
  rw [hsh, Std.bind_ok]; exact ⟨_, rfl⟩

theorem usize_max_ge_u32_max : core.num.U32.MAX.val < 2 ^ UScalarTy.Usize.numBits := by
  have hM32 : core.num.U32.MAX.val = 2 ^ 32 - 1 := rfl
  rw [hM32]
  cases System.Platform.numBits_eq with
  | inl hnb => simp [UScalarTy.numBits, hnb]
  | inr hnb => simp [UScalarTy.numBits, hnb]

theorem concrete_row_u32_zero : sockets.row_u32 0#usize = ok (some 0#u32) := by
  unfold sockets.row_u32; simp only [lift, Std.bind_ok]
  have hCastMax : (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val = 2 ^ 32 - 1 := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt usize_max_ge_u32_max]; rfl
  have hNG : ¬ ((0#usize : Usize) > UScalar.cast .Usize core.num.U32.MAX) := by
    intro h; have : (0#usize : Usize).val > (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val := h
    rw [hCastMax] at this; change 0 > 2 ^ 32 - 1 at this; omega
  simp only [hNG, ↓reduceIte]
  congr 2; apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; rfl

theorem concrete_cast_u32_0_usize :
    (UScalar.cast UScalarTy.Usize (0#u32 : U32) : Usize) = 0#usize := by
  apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; rfl

theorem concrete_cast_u32_1_usize :
    (UScalar.cast UScalarTy.Usize (1#u32 : U32) : Usize) = 1#usize := by
  apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]
  have hLt : 1 < 2 ^ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq with
    | inl hnb => simp [UScalarTy.numBits, hnb]
    | inr hnb => simp [UScalarTy.numBits, hnb]
  exact Nat.mod_eq_of_lt hLt

theorem concrete_cast_usize_1_u32 :
    (UScalar.cast UScalarTy.U32 (1#usize : Usize) : U32) = 1#u32 := by
  apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; rfl

theorem concrete_usize0_val : (0#usize : Usize).val = 0 := rfl
theorem concrete_usize1_val : (1#usize : Usize).val = 1 := rfl

theorem mkSlice2_set_opt_0 {α : Type} (a b a' : α) :
    (mkSlice [a, b] (by simp)).set_opt 0#usize (some a') = mkSlice [a', b] (by simp) := by
  apply Slice.ext; simp [Slice.set_opt_val_eq, list_set_opt_some, mkSlice_val]

theorem mkSlice2_set_opt_1 {α : Type} (a b b' : α) :
    (mkSlice [a, b] (by simp)).set_opt 1#usize (some b') = mkSlice [a, b'] (by simp) := by
  apply Slice.ext; simp [Slice.set_opt_val_eq, list_set_opt_some, mkSlice_val]

end ConcreteSocketWitness

#print axioms concrete_standard_arenas_and_socketSet_new_witness

end StackGlue.Poll
