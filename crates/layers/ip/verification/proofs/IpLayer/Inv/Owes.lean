import IpLayer.Lemmas.Host.IsDirect4
import IpLayer.Lemmas.WireMut
import IpLayer.Lemmas.Queue.Frames

/-! # `Owes`: the ICMP output ring holds the frames the RFC host owes

`Holds mem q held` says the places of the ring `q` hold exactly the messages `held`, in order; `HoldsSlices` names its
arenas and the message of each place. `Owes mem q fs` says the frames those messages leave in are exactly `fs`. -/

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

/-- The message in place `k`, with how it leaves. -/
def messageAt (m : icmp.Message) (bs : Slice U8) (size k : Nat) : OwedMessage :=
  { frameAt m bs size k with piece := m.piece.val, gone := m.gone.val, identification := m.identification.val }

/-- The arenas `ms`, `bs` of the ring `q` and the messages `held` its places hold (the last part of `Holds`), by name. -/
structure HoldsSlices
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (held : List OwedMessage)
    (ms : Slice icmp.Message) (bs : Slice U8) : Prop where
  queue_ref : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q.queue = ok ms
  bytes_ref : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref q.bytes = ok bs
  message_room : q.count.val ≤ ms.length
  byte_room : q.count.val * q.size.val ≤ bs.length
  slots : ∀ (i : Nat) (hi : i < held.length),
      ∃ m, ms.val[(q.start.val + i) % q.count.val]? = some m ∧
        m.len.val ≤ q.size.val ∧ held[i] = messageAt m bs q.size.val ((q.start.val + i) % q.count.val)

/-- The ring `q` holds exactly the messages `held`, in FIFO order, in memory `mem`:
* `count > 0`, `start < count`, `len ≤ count`, `count * size ≤ Usize.max`,
  `40 ≤ size ≤ 65576`, from an IPv6 header alone to the longest reply in whole blocks of eight octets;
* the metadata arena has length `≥ count` and the byte arena has length
  `≥ count * size`;
* each of the `len` active slots holds a message of length `≤ size`, which is
  `held[i]`, and leaves whole or in fragments (`Sound`);
* only the first may have begun to leave. -/
structure Holds
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (held : List OwedMessage) : Prop where
  count_pos : 0 < q.count.val
  start_lt : q.start.val < q.count.val
  len_le : q.len.val ≤ q.count.val
  arena_bound : q.count.val * q.size.val ≤ Usize.max
  size_ge : 40 ≤ q.size.val
  size_le : q.size.val ≤ 65576
  held_len : held.length = q.len.val
  sound : ∀ m ∈ held, m.Sound
  begun : ∀ m ∈ held.tail, m.gone = 0
  slices : ∃ (ms : Slice icmp.Message) (bs : Slice U8), HoldsSlices mem q held ms bs

/-- The ring `q` owes exactly the frames `fs`, in FIFO order: those its messages leave in. -/
def Owes
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (fs : List StackBoundary.Frame) : Prop :=
  ∃ held, Holds mem q held ∧ fs = held.flatMap OwedMessage.frames

section
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {fs : List StackBoundary.Frame}

theorem Owes.count_pos (owes : Owes mem q fs) : 0 < q.count.val := have ⟨_, holds, _⟩ := owes; holds.count_pos

theorem Owes.start_lt (owes : Owes mem q fs) : q.start.val < q.count.val := have ⟨_, holds, _⟩ := owes; holds.start_lt

theorem Owes.len_le (owes : Owes mem q fs) : q.len.val ≤ q.count.val := have ⟨_, holds, _⟩ := owes; holds.len_le

theorem Owes.arena_bound (owes : Owes mem q fs) : q.count.val * q.size.val ≤ Usize.max :=
  have ⟨_, holds, _⟩ := owes; holds.arena_bound

theorem Owes.size_le (owes : Owes mem q fs) : q.size.val ≤ 65576 := have ⟨_, holds, _⟩ := owes; holds.size_le

/-- Twice the number of places is still a machine word, so a place counted from `start` can be added up. -/
theorem Owes.count_twice (owes : Owes mem q fs) : q.count.val + q.count.val ≤ Usize.max := by
  obtain ⟨_, holds, _⟩ := owes
  have := Nat.mul_le_mul_left q.count.val holds.size_ge
  have := holds.arena_bound
  omega

/-- The ring counts messages. -/
theorem Owes.messages (owes : Owes mem q fs) : (fs.filter Host.Whole.endsMessage).length = q.len.val := by
  obtain ⟨held, holds, rfl⟩ := owes
  rw [← holds.held_len, List.filter_flatMap, List.length_flatMap,
    List.map_congr_left fun m there => (holds.sound m there).ends, List.map_const', List.sum_replicate, smul_eq_mul,
    mul_one]

/-- It owes a frame exactly when it holds a message. -/
theorem Owes.nil_iff (owes : Owes mem q fs) : fs = [] ↔ q.len.val = 0 := by
  obtain ⟨held, holds, rfl⟩ := owes
  rw [← holds.held_len, List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
  constructor
  · intro none_
    refine List.eq_nil_iff_forall_not_mem.mpr fun m there => ?_
    simpa [none_ m there] using m.frames_cons
  · rintro rfl
    simp

end

end IpLayerQueue
