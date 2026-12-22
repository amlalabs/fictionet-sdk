import StackProofs.Top.Glue.PollPublicUdpLifecycleHeadline
import StackProofs.Top.Glue.PollConfiguredPublicApplications
import FictionetLayerUdp.Groups.Queue_front
import FictionetLayerUdp.Groups.Queue_data
import FictionetLayerUdp.Groups.Queue_pop_front
import UdpLayer.Effect.AnyGroup
import UdpLayer.Effect.Source4Of
import UdpLayer.Top.InUse
import TcpLayer.Top.Calls.InUse
import StackProofs.Effect.Stack.SocketSetNew

/-! # Non-vacuous concrete UDP lifecycle setup and standard-arena constructor witness

Provides concrete, non-vacuous witnesses at the standard 1500-byte MTU IP
arenas (`R = 7172#usize`, `MB = 6000#usize`):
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
local notation "MB0" => (6000#usize)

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

private theorem half_usize_max_spec :
    ∃ half : Usize, (core.num.Usize.MAX / 2#usize : Result Usize) = ok half ∧ 3000 ≤ half.val := by
  obtain ⟨q, hq, hqv⟩ := StackDifftest.ok_of_spec (Usize.div_spec (x := core.num.Usize.MAX) (y := 2#usize) (by decide))
  refine ⟨q, hq, ?_⟩
  have hM : core.num.Usize.MAX.val = Usize.max := by simp [core.num.Usize.MAX, Usize.max]
  have h6000 := usize_max_ge_6000
  rw [hqv, hM]
  change 3000 ≤ Usize.max / 2
  omega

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

theorem concretePayloadSlice_len (b0 b1 : U8) :
    (concretePayloadSlice b0 b1).len = 1452#usize := by
  apply UScalar.eq_of_val_eq
  simpa [Slice.len_val] using concretePayloadSlice_length b0 b1

/-- Concrete 2-slot metadata slice. -/
def concreteMetaSlice (m0 m1 : fictionet_layer_udp.Meta) : Slice fictionet_layer_udp.Meta :=
  mkSlice [m0, m1] (by simp)

theorem concreteMetaSlice_len (m0 m1 : fictionet_layer_udp.Meta) :
    (concreteMetaSlice m0 m1).len = 2#usize :=
  mkSlice_len [m0, m1] (by simp) 2#usize rfl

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

private theorem concrete_udp_queues_fit :
    fictionet_layer_udp.memory.queues_fit
      (borrowUdpMemory .Off).coreconvertAsRefSelf_MetaSliceMetaInst
      (borrowUdpMemory .Off).coreconvertAsMutSelf_MetaSliceMetaInst
      (borrowUdpMemory .Off).coreconvertAsRefSelf_PayloadSliceU8Inst
      (borrowUdpMemory .Off).coreconvertAsMutSelf_PayloadSliceU8Inst
      (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst
      concreteUdpArenas.rows
      { rows := 2#usize, entries := 2#usize, payload_bytes := 1452#usize,
        entries_total := 8#usize, payload_total := 5808#usize } = ok true := by
  unfold fictionet_layer_udp.memory.queues_fit
  obtain ⟨half, hHalf, hHalfGe⟩ := half_usize_max_spec
  have hCnt : (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.count
      concreteUdpArenas.rows = ok 2#usize := by
    simp [borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.count,
      core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
      Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
      concreteUdpArenas_rows_len]
  rw [hHalf, Std.bind_ok, hCnt, Std.bind_ok]
  have hNot2Gt : ¬ ((2#usize : Usize) > half) := by
    intro h; have : (2#usize : Usize).val > half.val := h
    change 2 > half.val at this; omega
  have hNot1452Gt : ¬ ((1452#usize : Usize) > half) := by
    intro h; have : (1452#usize : Usize).val > half.val := h
    change 1452 > half.val at this; omega
  have h2 : fictionet_layer_udp.memory.queues_fit_loop
      (borrowUdpMemory .Off).coreconvertAsRefSelf_MetaSliceMetaInst
      (borrowUdpMemory .Off).coreconvertAsRefSelf_PayloadSliceU8Inst
      (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst
      concreteUdpArenas.rows
      { rows := 2#usize, entries := 2#usize, payload_bytes := 1452#usize,
        entries_total := 8#usize, payload_total := 5808#usize } half 2#usize 2#usize = ok true := by
    unfold fictionet_layer_udp.memory.queues_fit_loop
    simp
  have hAsMeta : ∀ s, (borrowUdpMemory .Off).coreconvertAsRefSelf_MetaSliceMetaInst.as_ref s = ok s :=
    fun _ => rfl
  have hAsPay : ∀ s, (borrowUdpMemory .Off).coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref s = ok s :=
    fun _ => rfl
  have h1 : fictionet_layer_udp.memory.queues_fit_loop
      (borrowUdpMemory .Off).coreconvertAsRefSelf_MetaSliceMetaInst
      (borrowUdpMemory .Off).coreconvertAsRefSelf_PayloadSliceU8Inst
      (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst
      concreteUdpArenas.rows
      { rows := 2#usize, entries := 2#usize, payload_bytes := 1452#usize,
        entries_total := 8#usize, payload_total := 5808#usize } half 2#usize 1#usize = ok true := by
    unfold fictionet_layer_udp.memory.queues_fit_loop
    simp only [show (1#usize : Usize) < 2#usize by decide, ↓reduceIte]
    have hR1 : (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.row
        concreteUdpArenas.rows 1#usize = ok (some concreteEmptySocket) := by
      simp only [borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.row,
        core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
        Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
        core.slice.Slice.get, core.slice.index.Usize.get, Std.bind_ok]
      rw [slice_getElem?_eq_val]
      simp [concreteUdpArenas, mkSlice_val]
    have hAdd : (1#usize : Usize) + 1#usize = ok 2#usize := StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl
    rw [hR1, Std.bind_ok]
    simp only [concreteEmptySocket, concreteEmptyQueue, hAsMeta, hAsPay, Std.bind_ok,
      concretePayloadSlice_len, concreteMetaSlice_len,
      show ¬ ((2#usize : Usize) < 2#usize) by decide,
      show ¬ ((1452#usize : Usize) < 1452#usize) by decide,
      hNot2Gt, hNot1452Gt, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hAdd, h2]
  unfold fictionet_layer_udp.memory.queues_fit_loop
  simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte]
  have hR0 : (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.row
      concreteUdpArenas.rows 0#usize = ok (some concreteEmptySocket) := by
    simp only [borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.row,
      core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
      Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
      core.slice.Slice.get, core.slice.index.Usize.get, Std.bind_ok]
    rw [slice_getElem?_eq_val]
    simp [concreteUdpArenas, mkSlice_val]
  have hAdd : (0#usize : Usize) + 1#usize = ok 1#usize := StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl
  rw [hR0, Std.bind_ok]
  simp only [concreteEmptySocket, concreteEmptyQueue, hAsMeta, hAsPay, Std.bind_ok,
    concretePayloadSlice_len, concreteMetaSlice_len,
    show ¬ ((2#usize : Usize) < 2#usize) by decide,
    show ¬ ((1452#usize : Usize) < 1452#usize) by decide,
    hNot2Gt, hNot1452Gt, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hAdd, h1]

/-- Non-vacuous constructive witness at the standard 1500-byte MTU arenas
(`R = 7172#usize, MB = 6000#usize`): proves `arena_mtu = 1500#usize`, actual
`ip_layer` construction, actual `Tcp.new` + `Tcp.set_device_mtu`, actual
`Udp.new` (at `MIN_RECEIVE_BUFFER = 1452`), actual `SocketSet.new`, and
`UdpSocketTableInv` on the resulting 2-row socket set. -/
theorem concrete_standard_arenas_and_socketSet_new_witness :
    arena_mtu R0 MB0 = ok 1500#usize ∧
    (∃ ip, ip_layer R0 MB0 1500#usize = ok (some ip)) ∧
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
  have hTcpNew : ∃ tcp₀,
      fictionet_layer_tcp.Tcp.new borrowTcpMemory concreteTcpCfg concreteTcpArenas concreteKey = ok (some tcp₀) ∧
      tcp₀.rows = Slice.new _ := by
    have hSat0 : ∀ b, fictionet_layer_tcp.memory.sat_mul_usize 0#usize b = ok 0#usize := by
      intro b; unfold fictionet_layer_tcp.memory.sat_mul_usize; simp
    unfold fictionet_layer_tcp.Tcp.new fictionet_layer_tcp.memory.MAX_HALF
      fictionet_layer_tcp.memory.layout
      fictionet_layer_tcp.memory.buffers_fit fictionet_layer_tcp.memory.reset_rows
    simp only [concreteTcpCfg, concreteTcpArenas, borrowTcpMemory, layer.Places.Blanket,
      layer.Rows.Blanket, layer.Rows.Blanket.count,
      core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
      core.convert.AsMutMut,
      Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
      Slice.Insts.CoreConvertAsMutSlice,
      lift, hSat0, Std.bind_ok]
    have hOwedLen : (mkSlice [concreteTcpOwed] (by decide)).len = 1#usize :=
      mkSlice_len [concreteTcpOwed] (by decide) 1#usize rfl
    have hRowsLen : (Slice.new (fictionet_layer_tcp.conn.Conn (Slice U8)
      (Slice fictionet_layer_tcp.assemble.Run))).len = 0#usize := by
      apply UScalar.eq_of_val_eq; rfl
    obtain ⟨halfMax, hMaxHalf, hHalfGe⟩ := half_usize_max_spec
    rw [hMaxHalf, Std.bind_ok]
    have hNot0Gt : ¬ ((0#usize : Usize) > halfMax) := by
      intro h; have : (0#usize : Usize).val > halfMax.val := h
      change 0 > halfMax.val at this; omega
    have hNot1Gt : ¬ ((1#usize : Usize) > halfMax) := by
      intro h; have : (1#usize : Usize).val > halfMax.val := h
      change 1 > halfMax.val at this; omega
    have hBufLoop : fictionet_layer_tcp.memory.buffers_fit_loop
        (core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice U8))
        (core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice U8))
        (core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice fictionet_layer_tcp.assemble.Run))
        (core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice fictionet_layer_tcp.assemble.Run))
        (layer.Rows.Blanket (core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice _))
          (core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice _)))
        (Slice.new _)
        { rows := 0#usize, receive_bytes := 0#usize, send_bytes := 0#usize, buffer_bytes := 0#usize,
          runs := 0#usize, early := 0#usize, run_places := 0#usize, owed := 1#usize }
        0#usize 0#usize = ok true := by
      unfold fictionet_layer_tcp.memory.buffers_fit_loop
      simp
    have hResetLoop : fictionet_layer_tcp.memory.reset_rows_loop
        (core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice U8))
        (core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice U8))
        (core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice fictionet_layer_tcp.assemble.Run))
        (core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice fictionet_layer_tcp.assemble.Run))
        (layer.Rows.Blanket (core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice _))
          (core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice _)))
        (Slice.new _) 0#usize 0#usize = ok (Slice.new _) := by
      unfold fictionet_layer_tcp.memory.reset_rows_loop
      simp
    simp only [hRowsLen, hOwedLen, hNot0Gt, hNot1Gt,
      show ¬ ((0#usize : Usize) < 0#usize) by decide,
      show ¬ ((1#usize : Usize) < 1#usize) by decide,
      show ¬ ((1#usize : Usize) = 0#usize) by decide,
      ↓reduceIte, hBufLoop, hResetLoop, Std.bind_ok]
    refine ⟨_, rfl, rfl⟩
  obtain ⟨tcp₀, hTcp₀, hTcp₀Rows⟩ := hTcpNew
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
    unfold fictionet_layer_udp.Udp.new
    have hMin : fictionet_layer_udp.MIN_RECEIVE_BUFFER = 1452#usize := by
      unfold fictionet_layer_udp.MIN_RECEIVE_BUFFER; rfl
    have hMul1 : (2#usize : Usize) * 2#usize = ok 4#usize := by
      obtain ⟨x, hx, hxv⟩ := StackDifftest.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 2#usize)
        (by have := usize_max_ge_6000; scalar_tac))
      rwa [show x = 4#usize from UScalar.eq_of_val_eq hxv] at hx
    have hMul2 : (4#usize : Usize) * 2#usize = ok 8#usize := by
      obtain ⟨x, hx, hxv⟩ := StackDifftest.ok_of_spec (Usize.mul_spec (x := 4#usize) (y := 2#usize)
        (by have := usize_max_ge_6000; scalar_tac))
      rwa [show x = 8#usize from UScalar.eq_of_val_eq hxv] at hx
    have hMul3 : (4#usize : Usize) * 1452#usize = ok 5808#usize := by
      obtain ⟨x, hx, hxv⟩ := StackDifftest.ok_of_spec (Usize.mul_spec (x := 4#usize) (y := 1452#usize)
        (by have := usize_max_ge_6000; scalar_tac))
      rwa [show x = 5808#usize from UScalar.eq_of_val_eq hxv] at hx
    have hLayoutUdp : fictionet_layer_udp.memory.layout concreteUdpCfg =
        ok { rows := 2#usize, entries := 2#usize, payload_bytes := 1452#usize,
             entries_total := 8#usize, payload_total := 5808#usize } := by
      unfold fictionet_layer_udp.memory.layout
      simp only [concreteUdpCfg, hMul1, hMul2, hMul3, Std.bind_ok]
    have hAddr : concreteUdpArenas.addresses = concreteUdpAddresses := rfl
    have hReads : UdpEffect.ReadsAs (borrowUdpMemory .Off).AddressListInst concreteUdpAddresses
        { v4 := concreteUdpAddresses.v4.to_slice
          v6 := concreteUdpAddresses.v6.to_slice
          any_ip := false } :=
      ⟨rfl, rfl, rfl⟩
    have hG4 : fictionet_layer_udp.group4 0x0a000001#u32 = ok false := by
      rw [UdpEffect.group4_eq]; congr 1
    have hG6 : fictionet_layer_udp.group6 0#u128 = ok false := by
      rw [UdpEffect.group6_eq]; congr 1
    have hAnyG : fictionet_layer_udp.any_group (borrowUdpMemory .Off).AddressListInst concreteUdpAddresses =
        ok false := by
      rw [UdpEffect.any_group_eq hReads]; congr 1
    have hAnyIp : (borrowUdpMemory .Off).AddressListInst.any_ip concreteUdpAddresses = ok false := rfl
    have hRowsCnt : (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.count
        concreteUdpArenas.rows = ok 2#usize := by
      simp [borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.count,
        core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
        Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
        concreteUdpArenas_rows_len]
    have hNewLoop : fictionet_layer_udp.Udp.new_loop (borrowUdpMemory .Off) 2#usize
        concreteUdpArenas.rows 0#usize = ok concreteUdpArenas.rows := by
      have h2 : fictionet_layer_udp.Udp.new_loop (borrowUdpMemory .Off) 2#usize
          concreteUdpArenas.rows 2#usize = ok concreteUdpArenas.rows := by
        unfold fictionet_layer_udp.Udp.new_loop
        simp
      have hCloseId : Socket.close
          (borrowUdpMemory .Off).coreconvertAsRefSelf_MetaSliceMetaInst
          (borrowUdpMemory .Off).coreconvertAsMutSelf_MetaSliceMetaInst
          (borrowUdpMemory .Off).coreconvertAsRefSelf_PayloadSliceU8Inst
          (borrowUdpMemory .Off).coreconvertAsMutSelf_PayloadSliceU8Inst
          concreteEmptySocket = ok concreteEmptySocket := by
        unfold Socket.close Queue.clear
        simp [concreteEmptySocket, concreteEmptyQueue]
      have hClrTx : Queue.clear
          (borrowUdpMemory .Off).coreconvertAsRefSelf_MetaSliceMetaInst
          (borrowUdpMemory .Off).coreconvertAsMutSelf_MetaSliceMetaInst
          (borrowUdpMemory .Off).coreconvertAsRefSelf_PayloadSliceU8Inst
          (borrowUdpMemory .Off).coreconvertAsMutSelf_PayloadSliceU8Inst
          concreteEmptySocket.tx = ok concreteEmptyQueue := rfl
      have hSockRec :
          { concreteEmptySocket with
            deferred := false, wait_v6 := fictionet_layer_udp.WaitV6.None, tx := concreteEmptyQueue } =
          concreteEmptySocket := rfl
      have h1 : fictionet_layer_udp.Udp.new_loop (borrowUdpMemory .Off) 2#usize
          concreteUdpArenas.rows 1#usize = ok concreteUdpArenas.rows := by
        unfold fictionet_layer_udp.Udp.new_loop
        simp only [show (1#usize : Usize) < 2#usize by decide, ↓reduceIte]
        have hMut1 : (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.row_mut
            concreteUdpArenas.rows 1#usize =
            ok (some concreteEmptySocket, fun o => concreteUdpArenas.rows.set_opt 1#usize o) := by
          simp only [borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.row_mut,
            core.convert.AsMutMut, core.convert.AsMutMut.as_mut,
            Slice.Insts.CoreConvertAsMutSlice, Slice.Insts.CoreConvertAsMutSlice.as_mut,
            core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair]
          rw [slice_getElem?_eq_val]
          simp [concreteUdpArenas, mkSlice_val]
        have hBack1 : concreteUdpArenas.rows.set_opt 1#usize (some concreteEmptySocket) =
            concreteUdpArenas.rows := by
          apply Slice.ext; simp [concreteUdpArenas, Slice.set_opt_val_eq, list_set_opt_some, mkSlice_val]
        have hAdd1 : (1#usize : Usize) + 1#usize = ok 2#usize :=
          StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl
        simp only [hMut1, Std.bind_ok, uncurry_apply_pair, hCloseId, hClrTx, hSockRec, hBack1, hAdd1, h2]
      unfold fictionet_layer_udp.Udp.new_loop
      simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte]
      have hMut0 : (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.row_mut
          concreteUdpArenas.rows 0#usize =
          ok (some concreteEmptySocket, fun o => concreteUdpArenas.rows.set_opt 0#usize o) := by
        simp only [borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.row_mut,
          core.convert.AsMutMut, core.convert.AsMutMut.as_mut,
          Slice.Insts.CoreConvertAsMutSlice, Slice.Insts.CoreConvertAsMutSlice.as_mut,
          core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair]
        rw [slice_getElem?_eq_val]
        simp [concreteUdpArenas, mkSlice_val]
      have hBack0 : concreteUdpArenas.rows.set_opt 0#usize (some concreteEmptySocket) =
          concreteUdpArenas.rows := by
        apply Slice.ext; simp [concreteUdpArenas, Slice.set_opt_val_eq, list_set_opt_some, mkSlice_val]
      have hAdd0 : (0#usize : Usize) + 1#usize = ok 1#usize :=
        StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl
      simp only [hMut0, Std.bind_ok, uncurry_apply_pair, hCloseId, hClrTx, hSockRec, hBack0, hAdd0, h1]
    have hSrc4 : fictionet_layer_udp.source4_of (borrowUdpMemory .Off).AddressListInst
        0x0a000001#u32 concreteUdpAddresses = ok 0x0a000001#u32 := by
      rw [UdpEffect.source4_of_eq hReads]; congr 1
    have hBoot : fictionet_layer_udp.BootstrapMode.configured (borrowUdpMemory .Off) =
        ok { mode := .Off, memory := () } := by
      unfold fictionet_layer_udp.BootstrapMode.configured borrowUdpMemory
      simp [Std.bind_ok]
    rw [hLayoutUdp]
    simp only [concreteUdpCfg, concreteUdpHost, hAddr, hMin,
      show ¬ ((2#usize : Usize) = 0#usize) by decide,
      show ¬ ((1452#usize : Usize) < 1452#usize) by decide,
      show ¬ ((2#usize : Usize) < 2#usize) by decide,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      hG4, hG6, hAnyG, hAnyIp, Bool.and_false, Std.bind_ok,
      hRowsCnt, concrete_udp_queues_fit, hNewLoop, hSrc4, hBoot]
    exact ⟨_, rfl, rfl⟩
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
      simp [borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.count,
        core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
        Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
        concreteUdpArenas_rows_len]
    let t : sockets.tcp.TcpSockets _ _ _ _ _ _ :=
      { set := 7#u32, host := tcpHost, entries := Slice.new sockets.TcpEntry, count := 0#usize,
        receive_bytes := concreteCapacities.tcp_receive, send_bytes := concreteCapacities.tcp_send,
        now := 0#u64, due_at := core.num.U64.MAX, input := false, touched := false, called := false,
        reported := false, pending := false, epoch := 0#u64, room_given := false }
    let u : sockets.udp.UdpSockets _ _ _ _ _ _ :=
      { set := 7#u32, udp := udpState, entries := concreteUdpEntries, count := 0#usize,
        queue_entries := concreteCapacities.udp_entries, queue_bytes := concreteCapacities.udp_payload,
        payload4_max := core.num.Usize.MAX, payload6_max := core.num.Usize.MAX }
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
      rowsU, hR2, hTcpFree, hUdpFree, rfl⟩⟩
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
