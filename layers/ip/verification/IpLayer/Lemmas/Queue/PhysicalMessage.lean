import IpLayer.Inv.Owes
import FictionetLayerIp.Groups.icmp_Icmp_message_bytes

/-! Reading a packet and updating a next hop in a physical ICMP ring slot. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerQueue

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Read the octets of an occupied physical ring place. -/
theorem message_bytes_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ms : Slice icmp.Message) (bs : Slice U8)
    (hms : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q.queue = ok ms)
    (hbs : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref q.bytes = ok bs)
    (messageRoom : q.count.val ≤ ms.length) (byteRoom : q.count.val * q.size.val ≤ bs.length)
    (arenaBound : q.count.val * q.size.val ≤ Usize.max)
    (at_ : Usize) (active : at_.val < q.count.val) (m : icmp.Message)
    (metadata : ms.val[at_.val]? = some m) (size : m.len.val ≤ q.size.val) :
    ∃ sl, icmp.Icmp.message_bytes mem q at_ = ok sl ∧
      wire sl.val = (frameAt m bs q.size.val at_.val).bytes := by
  have index : at_.val < ms.val.length := by
    have : at_.val < ms.length := by omega
    simpa only [Slice.length] using this
  obtain ⟨actual, read, exactMeta⟩ := ok_of_spec (Slice.index_usize_spec ms at_ (by omega))
  have present : actual = m := by
    rw [List.getElem?_eq_getElem index, Option.some.injEq] at metadata
    exact exactMeta.trans metadata
  have readMessage : Slice.index_usize ms at_ = ok m := read.trans (congrArg ok present)
  have fullPlace : (at_.val + 1) * q.size.val ≤ q.count.val * q.size.val :=
    Nat.mul_le_mul_right _ (by omega)
  have byteEnd : at_.val * q.size.val + q.size.val ≤ bs.length := by
    rw [Nat.add_mul, Nat.one_mul] at fullPlace
    omega
  have startFits : at_.val * q.size.val ≤ Usize.max := by
    exact le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt active)) arenaBound
  have run : icmp.Icmp.message_bytes mem q at_ ⦃ sl =>
      wire sl.val = (frameAt m bs q.size.val at_.val).bytes ⦄ := by
    unfold icmp.Icmp.message_bytes
    simp only [hms, bind_ok, readMessage]
    step as ⟨first, firstValue⟩
    simp only [hbs, bind_ok]
    step as ⟨last, lastValue⟩
    have ordered : first ≤ last := by show first.val ≤ last.val; omega
    have endFits : last.val ≤ bs.length := by omega
    step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      { start := first, «end» := last } bs ordered endFits as ⟨sl, output, _⟩
    rw [frameAt, output]
    simp only [List.slice, firstValue, lastValue, Nat.add_sub_cancel_left]
  exact ok_of_spec run

/-- What writing the next hop `hop` into place `place` leaves: the metadata arena reads back
as `arena'`, the arena with that place's message given hop `hop`. -/
structure WriteMessageHopPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (queue : Ms) (arena : Slice icmp.Message) (place : Usize) (message : icmp.Message)
    (hop : fictionet_core.addresses.Address) (queue' : Ms) (arena' : Slice icmp.Message) : Prop where
  run : (do
        let (writable, writeArena) ← mem.coreconvertAsMutSelf_MessagesSliceMessageInst.as_mut queue
        let (stored, writePlace) ← Slice.index_mut_usize writable place
        ok (writeArena (writePlace { stored with hop := hop }))) = ok queue'
  read_back : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref queue' = ok arena'
  same_length : arena'.length = arena.length
  slots_eq : arena'.val = arena.val.set place.val { message with hop := hop }

/-- Change only the next hop in the metadata of an occupied physical place. -/
theorem write_message_hop_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (queue : Ms) (arena : Slice icmp.Message)
    (arenaRead : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref queue = ok arena)
    (place : Usize) (inBounds : place.val < arena.length)
    (message : icmp.Message) (read : arena.val[place.val]? = some message)
    (hop : fictionet_core.addresses.Address) :
    ∃ queue' arena', WriteMessageHopPost mem queue arena place message hop queue' arena' := by
  obtain ⟨writeArena, mutableArena, readBack⟩ := laws.mutM queue arena arenaRead
  obtain ⟨⟨stored, writePlace⟩, mutablePlace, storedAt, back⟩ :=
    ok_of_spec (Slice.index_mut_usize_spec arena place inBounds)
  have index : place.val < arena.val.length := by simpa only [Slice.length] using inBounds
  have selected : stored = message := by
    rw [List.getElem?_eq_getElem index, Option.some.injEq] at read
    exact storedAt.trans read
  let updated := writePlace { message with hop := hop }
  have slots : updated.val = arena.val.set place.val { message with hop := hop } := by
    simp only [updated, back, Slice.set_val_eq]
  have sameLength : updated.length = arena.length := by
    simp only [Slice.length, slots, List.length_set]
  refine ⟨writeArena updated, updated,
    { run := ?_, read_back := readBack updated sameLength, same_length := sameLength,
      slots_eq := slots }⟩
  simp only [mutableArena, mutablePlace, selected, bind_ok, uncurry_apply_pair, updated]

end IpLayerQueue
