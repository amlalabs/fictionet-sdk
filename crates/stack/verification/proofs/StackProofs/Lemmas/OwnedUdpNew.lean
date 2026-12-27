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
  { port := 0#u16, deferred := false, wait_v6 := .None, address := none, checked4 := .Unchecked,
    checked6 := .Unchecked, remote := none, bootstrap := .Off, rx := emptyQueue config, tx := emptyQueue config }

/-- `usize::MAX` is odd, so an even total that fits a `usize` is below it. -/
private theorem even_below_max {a b : Nat} (fits : 2 * a * b ≤ Usize.max) : 2 * a * b < Usize.max := by
  have odd : Usize.max % 2 = 1 := by
    rw [Usize.max_def]
    cases System.Platform.numBits_eq <;> simp [Usize.numBits, *]
  rw [Nat.mul_assoc] at fits ⊢
  omega

/-- `Udp::new` on `config.sockets` unbound sockets, with no addresses yet, always answers when the queues'
totals fit `usize`: a host exactly when each queue has an entry and at least 1452 octets. -/
theorem vec_udp_new_answers (boot : Bootstrap) (config : memory.Config)
    (metas : 2 * config.sockets.val * config.entries.val ≤ Usize.max)
    (bytes : 2 * config.sockets.val * config.payload_bytes.val ≤ Usize.max) (key : Std.Array U8 32#usize) :
    ∃ made, Udp.new (vecUdpMemory boot) config { memory.HostConfig.ZERO with ephemeral_key := key }
        { rows := same (emptySocket config) config.sockets,
          addresses := memory.AddressesArrayU324ArrayU1284.NONE } = ok made ∧
      (made.isSome ↔ config.entries.val ≠ 0 ∧ 1452 ≤ config.payload_bytes.val) ∧
      ∀ s, made = some s → s.rows.slice.len = config.sockets := by
  obtain ⟨_, reads, no_group, no_any_ip⟩ := UdpLayerSim.no_addresses_read
  obtain ⟨made, run, takes, rows⟩ := UdpLayerSim.udp_new_answers (mem := vecUdpMemory boot) (vecUdpSimRowsOk boot)
    config { memory.HostConfig.ZERO with ephemeral_key := key }
    { rows := same (emptySocket config) config.sockets, addresses := memory.AddressesArrayU324ArrayU1284.NONE }
    (count := config.sockets) (boot := boot) rfl ((vec_count _).trans (congrArg ok (same_len _ _)))
    reads
    (fun i sock below read => by
      obtain rfl : sock = emptySocket config := same_row read
      exact ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩)
  have sized : ∀ (i : Usize) (sock : VecUdpRow), i.val < config.sockets.val →
      (vecUdpMemory boot).fictionet_corelayerRowsSelf_RowsSocketInst.row (same (emptySocket config) config.sockets) i =
        ok (some sock) →
      ∃ o, UdpLayerSim.QueuesFit (vecUdpMemory boot).coreconvertAsRefSelf_MetaSliceMetaInst
        (vecUdpMemory boot).coreconvertAsRefSelf_PayloadSliceU8Inst sock config.entries.val config.payload_bytes.val
        (Usize.max / 2) o := by
      intro i sock below read
      obtain rfl : sock = emptySocket config := same_row read
      have entries : 2 * config.entries.val ≤ 2 * config.sockets.val * config.entries.val :=
        Nat.mul_le_mul_right _ (by omega)
      have payload : 2 * config.payload_bytes.val ≤ 2 * config.sockets.val * config.payload_bytes.val :=
        Nat.mul_le_mul_right _ (by omega)
      have metaLen := same_length Meta.EMPTY config.entries
      have byteLen := same_length 0#u8 config.payload_bytes
      refine ⟨⟨(same Meta.EMPTY config.entries).slice, (same 0#u8 config.payload_bytes).slice,
        (same Meta.EMPTY config.entries).slice, (same 0#u8 config.payload_bytes).slice⟩,
        rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
  have populated : ∀ (i : Usize), i.val < config.sockets.val →
      ∃ sock, (vecUdpMemory boot).fictionet_corelayerRowsSelf_RowsSocketInst.row
        (same (emptySocket config) config.sockets) i = ok (some sock) := fun i below =>
    ⟨emptySocket config, by
      change (vecRows VecUdpRow).row (same (emptySocket config) config.sockets) i = ok (some (emptySocket config))
      rw [vec_row, same_val, List.getElem?_replicate, ite_eq_left below]⟩
  exact ⟨made, run, takes.trans ⟨fun ⟨t, _, _⟩ => ⟨t.entries, t.payload⟩, fun ⟨entries, payload⟩ =>
    ⟨⟨entries, payload, even_below_max metas, even_below_max bytes, .inl (by simp [memory.HostConfig.ZERO]),
      .inl (by simp [memory.HostConfig.ZERO]), no_group, no_any_ip, le_rfl⟩, populated, sized⟩⟩,
    fun s is => Library.ok_inj ((vec_count s.rows).symm.trans (rows s is))⟩

end StackEffect
