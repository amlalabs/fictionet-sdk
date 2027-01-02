import IpLayer.Lemmas.Host.IsDirect4
import IpLayer.Lemmas.WireMut
import IpLayer.Lemmas.Queue.Frames
import IpLayer.Inv.Packed
import IpLayer.Inv.Row
import IpLayer.Lemmas.MessageBytes

/-! # `Owes`: the ICMP output ring holds the frames the RFC host owes

`Holds mem q held` says the places of the ring `q` hold exactly the messages `held`, in order; `HoldsSlices` names its
arenas and the message of each place. `Owes mem q fs` says the frames those messages leave in are exactly `fs`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerQueue

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The arenas `ms`, `bs` of the ring `q` and the messages `held` its places hold, their octets one behind the other from
`front` to the queue's `tail`. -/
structure HoldsSlices
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (held : List OwedMessage)
    (ms : Slice icmp.Message) (bs : Slice U8) (front : Nat) : Prop where
  queue_ref : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q.queue = ok ms
  bytes_ref : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref q.bytes = ok bs
  message_room : q.count.val ≤ ms.length
  row : Row ms bs q.start.val q.count.val 0 front held
  tail : q.tail.val = front + octets held
  empty : held = [] → front = 0

/-- The last message ends inside the octets. -/
theorem HoldsSlices.tail_le {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {held : List OwedMessage} {ms : Slice icmp.Message} {bs : Slice U8}
    {front : Nat} (slices : HoldsSlices mem q held ms bs front) : q.tail.val ≤ bs.length := by
  rw [slices.tail]
  refine slices.row.inside ?_
  cases held with
  | nil => simp [slices.empty rfl]
  | cons => obtain ⟨_, _, _, fits, _⟩ := slices.row; omega

/-- The octets of the longest reply. -/
abbrev longest (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Nat := (q.limit.val - q.kept.val) / q.most.val

/-- What the ring holds: its messages in FIFO order, from place `start` on.
* `count > 0`, `start < count`, `len ≤ count`, and twice `count` is a machine word;
* the octets of the messages lie one behind the other;
* each message leaves whole or in fragments (`Sound`), and only the first may have begun to leave;
* the messages left the octets of the Time Exceeded messages free (`Packed`), and none is longer than an IP packet can be. -/
structure Holds
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (held : List OwedMessage) : Prop where
  start_lt : q.start.val < q.count.val
  len_le : q.len.val ≤ q.count.val
  count_twice : q.count.val + q.count.val ≤ Usize.max
  held_len : held.length = q.len.val
  sound : ∀ m ∈ held, m.Sound
  begun : ∀ m ∈ held.tail, m.gone = 0
  slices : ∃ ms bs front, HoldsSlices mem q held ms bs front
  packed : Packed q.most.val (q.count.val - q.most.val) (longest q) (size mem q.bytes) (held.map (·.bytes.length))
  longest_le : longest q ≤ 65576

/-- `q'` is the queue `q` with other messages, after its memory refused the requests `no`: it has the same places, and as much
may be asked for. -/
structure SameQueue (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (no : List Machines.Storage.Refusal)
    (q q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  count_eq : q'.count = q.count
  most_eq : q'.most = q.most
  kept_eq : q'.kept = q.kept
  limit_eq : q'.limit = q.limit
  later : Later mem no q.bytes q'.bytes

/-- One more message of `n` octets still leaves the octets of the Time Exceeded messages free. -/
def Takes (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (held : List OwedMessage) (n : Nat) : Prop :=
  Packed q.most.val (q.count.val - q.most.val) (longest q) (size mem q.bytes) (held.map (·.bytes.length) ++ [n])

/-- The ring `q` owes exactly the frames `fs`, in FIFO order: those its messages leave in. -/
def Owes
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (fs : List StackBoundary.Frame) : Prop :=
  ∃ held, Holds mem q held ∧ fs = held.flatMap OwedMessage.frames

/-- The ring owes `fs`, and it has a place and the octets for one more message of `n` octets. -/
def HasRoom (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (fs : List StackBoundary.Frame) (n : Nat) : Prop :=
  ∃ held, Holds mem q held ∧ fs = held.flatMap OwedMessage.frames ∧ q.len.val < q.count.val ∧
    octets held + n ≤ size mem q.bytes ∧ Takes mem q held n

section
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {fs : List StackBoundary.Frame}

theorem HasRoom.owes {n : Nat} : HasRoom mem q fs n → Owes mem q fs
  | ⟨held, holds, same, _⟩ => ⟨held, holds, same⟩

theorem SameQueue.rfl : SameQueue mem [] q q := ⟨Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _, Written.rfl.later⟩

theorem SameQueue.trans {no no₂ : List Machines.Storage.Refusal} {q' q₂ : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (first : SameQueue mem no q q') (then_ : SameQueue mem no₂ q' q₂) : SameQueue mem (no ++ no₂) q q₂ :=
  ⟨then_.count_eq.trans first.count_eq, then_.most_eq.trans first.most_eq, then_.kept_eq.trans first.kept_eq,
    then_.limit_eq.trans first.limit_eq, first.later.trans then_.later⟩

theorem Holds.some_ {m : OwedMessage} {held : List OwedMessage} (holds : Holds mem q (m :: held)) : q.len ≠ 0#usize := fun none_ => by
  simpa [none_] using holds.held_len

theorem Owes.start_lt (owes : Owes mem q fs) : q.start.val < q.count.val := have ⟨_, holds, _⟩ := owes; holds.start_lt

theorem Owes.count_pos (owes : Owes mem q fs) : 0 < q.count.val := Nat.zero_lt_of_lt owes.start_lt

theorem Owes.len_le (owes : Owes mem q fs) : q.len.val ≤ q.count.val := have ⟨_, holds, _⟩ := owes; holds.len_le

/-- Twice the number of places is still a machine word, so a place counted from `start` can be added up. -/
theorem Owes.count_twice (owes : Owes mem q fs) : q.count.val + q.count.val ≤ Usize.max :=
  have ⟨_, holds, _⟩ := owes; holds.count_twice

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
