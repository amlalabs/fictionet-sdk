import StackProofs.Lemmas.SameVec
import StackProofs.Lemmas.StackStorageSliceVec
import UdpLayer.Top.New
import UdpLayer.Top.NoAddresses

/-! # UDP on the heap: a new row, and when `Udp::new` takes the rows -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open StackEffect.StorageSliceVec SameVec

set_option autoImplicit false

namespace StackEffect

/-- A UDP row on the heap. -/
abbrev VecUdpRow := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)

/-- An empty queue of the sizes `config` gives. -/
def emptyQueue (config : memory.Config) : Queue (alloc.vec.Vec Meta) (alloc.vec.Vec U8) :=
  { «meta» := same Meta.EMPTY config.entries, payload := same 0#u8 config.payload_bytes,
    start := 0#usize, len := 0#usize, tail := 0#usize }

/-- An unbound socket on two such queues. -/
def emptySocket (config : memory.Config) : VecUdpRow :=
  { port := 0#u16, waiting := 0#usize, address := none, checked4 := .Unchecked,
    checked6 := .Unchecked, remote := none, bootstrap := .Off, rx := emptyQueue config, tx := emptyQueue config }

/-- `usize::MAX` is odd, so an even total that fits a `usize` is below it. -/
private theorem even_below_max {a b : Nat} (fits : 2 * a * b ≤ Usize.max) : 2 * a * b < Usize.max := by
  have odd : Usize.max % 2 = 1 := by
    rw [Usize.max_def]
    cases System.Platform.numBits_eq <;> simp [Usize.numBits, *]
  rw [Nat.mul_assoc] at fits ⊢
  omega

/-- Both queues of such a socket have the sizes asked for. -/
theorem empty_socket_fits (config : memory.Config) {half : Nat} (entries : config.entries.val ≤ half)
    (payload : config.payload_bytes.val ≤ half) : UdpLayerSim.QueuesFit (alloc.vec.Vec.Insts.CoreConvertAsRefSlice Meta)
      (alloc.vec.Vec.Insts.CoreConvertAsRefSlice U8) (emptySocket config) config.entries.val config.payload_bytes.val half
      ⟨(same Meta.EMPTY config.entries).slice, (same 0#u8 config.payload_bytes).slice,
        (same Meta.EMPTY config.entries).slice, (same 0#u8 config.payload_bytes).slice⟩ := by
  have metaLen := same_length Meta.EMPTY config.entries
  have byteLen := same_length 0#u8 config.payload_bytes
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

/-- `Udp::new` on `config.sockets` unbound sockets, with no addresses yet, always answers when the queues'
totals fit `usize`: a host exactly when each queue has an entry and at least 1452 octets. The queues are vectors, and
the rows may be any table that reads as those sockets. -/
theorem udp_new_answers {UM Rows : Type} {mem : memory.Memory UM (alloc.vec.Vec Meta) (alloc.vec.Vec U8) Rows UdpAddresses}
    {boot : Bootstrap} (booted : mem.BOOTSTRAP = ok boot)
    (metaRef : mem.coreconvertAsRefSelf_MetaSliceMetaInst = alloc.vec.Vec.Insts.CoreConvertAsRefSlice Meta)
    (byteRef : mem.coreconvertAsRefSelf_PayloadSliceU8Inst = alloc.vec.Vec.Insts.CoreConvertAsRefSlice U8)
    (addresses : mem.AddressListInst = udpAddressListInst)
    (rowsOk : UdpLayerSim.RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (config : memory.Config) {rows : Rows}
    (counted : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count rows = ok config.sockets)
    (read : ∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i =
      ok (List.replicate config.sockets.val (emptySocket config))[i.val]?)
    (metas : 2 * config.sockets.val * config.entries.val ≤ Usize.max)
    (bytes : 2 * config.sockets.val * config.payload_bytes.val ≤ Usize.max) (key : Std.Array U8 32#usize) :
    ∃ made, Udp.new mem config { memory.HostConfig.ZERO with ephemeral_key := key }
        { rows, addresses := memory.AddressesArrayU324ArrayU1284.NONE } = ok made ∧
      (made.isSome ↔ config.entries.val ≠ 0 ∧ 1452 ≤ config.payload_bytes.val) ∧
      ∀ s, made = some s → mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok config.sockets := by
  obtain ⟨_, reads, no_group, no_any_ip⟩ := UdpLayerSim.no_addresses_read
  have empty {i sock} (is : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some sock)) :
      sock = emptySocket config :=
    (List.mem_replicate.mp (List.mem_of_getElem? (Library.ok_inj ((read i).symm.trans is)))).2
  obtain ⟨made, run, takes, rows⟩ := UdpLayerSim.udp_new_answers (mem := mem) rowsOk
    config { memory.HostConfig.ZERO with ephemeral_key := key }
    { rows, addresses := memory.AddressesArrayU324ArrayU1284.NONE } booted counted (by rw [addresses]; exact reads)
    (fun i sock below is => by
      rw [empty is, metaRef, byteRef]
      exact ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩)
  refine ⟨made, run, takes.trans ⟨fun ⟨t, _, _⟩ => ⟨t.entries, t.payload⟩, fun ⟨entries, payload⟩ =>
    ⟨⟨entries, payload, even_below_max metas, even_below_max bytes, .inl (by simp [memory.HostConfig.ZERO]),
      .inl (by simp [memory.HostConfig.ZERO]), no_group, no_any_ip, le_rfl⟩, fun i below => ⟨emptySocket config, ?_⟩,
      fun i sock below is => ?_⟩⟩, rows⟩
  · rw [read, List.getElem?_replicate, ite_eq_left below]
  · have entries : 2 * config.entries.val ≤ 2 * config.sockets.val * config.entries.val :=
      Nat.mul_le_mul_right _ (by omega)
    have payload : 2 * config.payload_bytes.val ≤ 2 * config.sockets.val * config.payload_bytes.val :=
      Nat.mul_le_mul_right _ (by omega)
    rw [empty is, metaRef, byteRef]
    exact ⟨_, empty_socket_fits config (by omega) (by omega)⟩

end StackEffect
