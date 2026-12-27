import IpLayer.Lemmas.Host.IsDirect4
import IpLayer.Lemmas.WireMut

/-! # `Owes`: the ICMP output ring holds the frames the RFC host owes

`Owes mem q fs` says the ring `q` holds exactly the frames `fs`, in order;
`OwesSlices` names its arenas and the frame of each active slot. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerQueue

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The frame stored in slot `k` of the ring, given message metadata `m` and
the flat byte arena `bs` with stride `size`. -/
def frameAt (m : icmp.Message) (bs : Slice U8) (size k : Nat) : StackBoundary.Frame :=
  ⟨addrOf m.hop, wire ((bs.val.drop (k * size)).take m.len.val), 0⟩

/-- The arenas `ms`, `bs` of the ring `q` and the frames `fs` its active slots hold (the last
part of `Owes`), by name. -/
structure OwesSlices
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (fs : List StackBoundary.Frame)
    (ms : Slice icmp.Message) (bs : Slice U8) : Prop where
  queue_ref : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q.queue = ok ms
  bytes_ref : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref q.bytes = ok bs
  message_room : q.count.val ≤ ms.length
  byte_room : q.count.val * q.size.val ≤ bs.length
  slots : ∀ (i : Nat) (hi : i < fs.length),
      ∃ m, ms.val[(q.start.val + i) % q.count.val]? = some m ∧
        m.len.val ≤ q.size.val ∧ fs[i] = frameAt m bs q.size.val ((q.start.val + i) % q.count.val)

/-- The ring `q` owes exactly the frames `fs`, in FIFO order, in memory `mem`:
* `count > 0`, `start < count`, `len ≤ count`, `count * size ≤ Usize.max`,
  `size ≤ U32.max`;
* the metadata arena has length `≥ count` and the byte arena has length
  `≥ count * size`;
* each of the `len` active slots holds a message of length `≤ size` whose
  frame is `fs[i]`. -/
structure Owes
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (fs : List StackBoundary.Frame) : Prop where
  count_pos : 0 < q.count.val
  start_lt : q.start.val < q.count.val
  len_le : q.len.val ≤ q.count.val
  arena_bound : q.count.val * q.size.val ≤ Usize.max
  size_le : q.size.val ≤ U32.max
  frames_len : fs.length = q.len.val
  slices : ∃ (ms : Slice icmp.Message) (bs : Slice U8), OwesSlices mem q fs ms bs

end IpLayerQueue
