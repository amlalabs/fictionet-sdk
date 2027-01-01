import UdpLayer.Effect.CheckSource
import UdpLayer.Lemmas.QueueSizes
import UdpLayer.Top.QueuesFit

/-! # The sizes of a socket's queues, and what `queue_sizes` reads of them

`Udp::queue_sizes` answers with the sizes of the receive queue (`queue_sizes_iff`), which are those of both queues where
`HasSizes` holds. A step that keeps the memory of the socket keeps all of it (`HasSizes.same_`, `SameMemory.queue_sizes`),
and so do a datagram queued or taken and a check of the source (`SameMemory.pushed`, `.popped`, `.checked`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open fictionet_layer_udp.memory (QueueSizes)

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {row next : Socket M P} {sizes : QueueSizes}

local notation "refM" => mem.coreconvertAsRefSelf_MetaSliceMetaInst
local notation "refP" => mem.coreconvertAsRefSelf_PayloadSliceU8Inst
local notation "sizesOf" => Queue.sizes refM mem.coreconvertAsMutSelf_MetaSliceMetaInst refP
  mem.coreconvertAsMutSelf_PayloadSliceU8Inst

theorem HasSizes.of_fits {entries bytes half : Nat} {slices : QueueSlices}
    (fits : QueuesFit refM refP row entries bytes half slices) :
    HasSizes refM refP ⟨row.rx, row.tx⟩ entries bytes where
  places := by simpa using ⟨⟨_, fits.rx_meta, fits.rx_entries⟩, _, fits.tx_meta, fits.tx_entries⟩
  bytes := by simpa using ⟨⟨_, fits.rx_payload, fits.rx_bytes⟩, _, fits.tx_payload, fits.tx_bytes⟩

theorem HasSizes.same_ {entries bytes : Nat} (has : HasSizes refM refP ⟨row.rx, row.tx⟩ entries bytes)
    (same_ : SameMemory mem row next) : HasSizes refM refP ⟨next.rx, next.tx⟩ entries bytes := by
  obtain ⟨places, bytes⟩ := has
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at places bytes
  constructor <;> simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · obtain ⟨⟨_, rx, one⟩, _, tx, two⟩ := places
    exact ⟨(same_.rx.places.read rx).imp fun _ is => is.imp_right (·.trans one),
      (same_.tx.places.read tx).imp fun _ is => is.imp_right (·.trans two)⟩
  · obtain ⟨⟨_, rx, one⟩, _, tx, two⟩ := bytes
    exact ⟨(same_.rx.octets.read rx).imp fun _ is => is.imp_right (·.trans one),
      (same_.tx.octets.read tx).imp fun _ is => is.imp_right (·.trans two)⟩

/-- The receive queue has the sizes of both. -/
theorem HasSizes.receive (has : HasSizes refM refP ⟨row.rx, row.tx⟩ sizes.entries.val sizes.payload_bytes.val) :
    sizesOf row.rx = ok sizes := by
  obtain ⟨_, places, entries⟩ := has.places row.rx (by simp)
  obtain ⟨_, bytes, length⟩ := has.bytes row.rx (by simp)
  simp only [Queue.sizes, places, bytes, Std.bind_ok]
  rw [show Slice.len _ = sizes.entries from UScalar.eq_of_val_eq ((UdpLayerRfc.slice_len_val _).trans entries),
    show Slice.len _ = sizes.payload_bytes from UScalar.eq_of_val_eq ((UdpLayerRfc.slice_len_val _).trans length)]

/-- The octets that the send queue reads as. -/
theorem HasSizes.octets {entries bytes size : Nat} (has : HasSizes refM refP ⟨row.rx, row.tx⟩ entries bytes)
    (reads : ∃ list, (refP).as_ref row.tx.payload = ok list ∧ list.length = size) : size = bytes := by
  obtain ⟨_, read, rfl⟩ := reads
  obtain ⟨_, again, length⟩ := has.bytes row.tx (by simp)
  exact Library.ok_inj (read.symm.trans again) ▸ length

theorem SameMemory.receive (same_ : SameMemory mem row next) (was : sizesOf row.rx = ok sizes) :
    sizesOf next.rx = ok sizes := by
  unfold Queue.sizes at was ⊢
  obtain ⟨_, places, is⟩ := Library.bind_ok_inv was
  obtain ⟨_, bytes, is⟩ := Library.bind_ok_inv is
  obtain ⟨_, places, few⟩ := same_.rx.places.read places
  obtain ⟨_, bytes, many⟩ := same_.rx.octets.read bytes
  simp only [places, bytes, Std.bind_ok]
  rw [← is]
  congr 2 <;> exact UScalar.eq_of_val_eq (by simpa only [UdpLayerRfc.slice_len_val])

section
local notation "mutM" => mem.coreconvertAsMutSelf_MetaSliceMetaInst
local notation "mutP" => mem.coreconvertAsMutSelf_PayloadSliceU8Inst

/-- A datagram queued to be sent, or refused a place. -/
theorem SameMemory.pushed (metas : UdpLayerRfc.Lawful refM mutM) (payloads : UdpLayerRfc.Lawful refP mutP)
    {here there port entry options data taken tx}
    (ran : Queue.push refM mutM refP mutP row.tx here there port entry options data = ok (taken, tx)) :
    SameMemory mem row { row with tx } := { tx := UdpQueue.push_sizes metas payloads _ ran }

/-- The oldest datagram received, taken. -/
theorem SameMemory.popped {rx} (ran : Queue.pop refM mutM refP mutP row.rx = ok rx) :
    SameMemory mem row { row with rx } := { rx := UdpQueue.pop_sizes _ ran }

theorem SameMemory.checked (metas : UdpLayerRfc.Lawful refM mutM) {s4 s6 ad}
    (ran : Socket.check_source refM mutM refP mutP mem.AddressListInst row s4 s6 ad = ok next) : SameMemory mem row next := by
  obtain ⟨_, _, _, checks, rfl⟩ := UdpLayerSim.socket_check_source_writes ran
  exact { tx := UdpQueue.check_sources_sizes metas _ checks }

end

variable {s after : Udp X M P R AD} {slot : Usize}

/-- `queue_sizes` reads the receive queue of the socket. -/
theorem queue_sizes_iff : Udp.queue_sizes mem s slot = ok (some sizes) ↔
    ∃ row, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows slot = ok (some row) ∧
      sizesOf row.rx = ok sizes := by
  unfold Udp.queue_sizes
  constructor
  · intro ran
    obtain ⟨_ | row, read, ran⟩ := Library.bind_ok_inv ran
    · cases Library.ok_inj ran
    · obtain ⟨_, is, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran
      exact ⟨row, read, is⟩
  · rintro ⟨row, read, is⟩
    rw [read, Std.bind_ok]
    simp only [is, Std.bind_ok]

theorem SameMemory.queue_sizes (same_ : SameMemory mem row next)
    (was : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows slot = ok (some row))
    (now : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after.rows slot = ok (some next))
    (has : Udp.queue_sizes mem s slot = ok (some sizes)) : Udp.queue_sizes mem after slot = ok (some sizes) := by
  obtain ⟨_, again, is⟩ := queue_sizes_iff.mp has
  cases Library.ok_inj (was.symm.trans again)
  exact queue_sizes_iff.mpr ⟨next, now, same_.receive is⟩

end UdpLayerSim
