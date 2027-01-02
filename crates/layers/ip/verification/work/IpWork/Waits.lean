import IpLayer.Lemmas.Wire
import FictionetLayerIpCounted.icmp_Icmp_keep
import FictionetLayerIpCounted.icmp_Icmp_message_bytes
import FictionetLayerIpCounted.icmp_Icmp_move_message_loop
import IpWork.Loops.MoveMessage

/-! # The messages that wait in the ring

`Waits mem q`: the memory keeps the places that are written, the ring `q` has one for each of its messages, and no message is longer
than an IP datagram. The bounds on the work of moving messages rest on it, and every call that writes the ring keeps it. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted.icmp.Icmp

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {q next last : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- The most octets of an IP datagram: an IPv6 header and the largest Payload Length (RFC 8200 section 3). -/
def messageMax : Nat := 65575

structure Waits (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  law : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MessagesSliceMessageInst mem.coreconvertAsMutSelf_MessagesSliceMessageInst
  fits : q.len.val ≤ q.count.val
  short {s : Slice icmp.Message} : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q.queue = ok s →
    ∀ m ∈ s.val, m.len.val ≤ messageMax

/-- A call that leaves the ring `next` of `q`, with the places it had. -/
structure Kept (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q next : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  count : next.count = q.count
  waits : Waits mem q → Waits mem next

theorem Kept.refl : Kept mem q q := ⟨rfl, id⟩

theorem Kept.trans (one : Kept mem q next) (two : Kept mem next last) : Kept mem q last :=
  ⟨two.count.trans one.count, two.waits ∘ one.waits⟩

/-- A call that writes no place and adds no message. -/
theorem Kept.of_queue (queue : next.queue = q.queue) (count : next.count = q.count) (fewer : next.len.val ≤ q.len.val) :
    Kept mem q next :=
  ⟨count, fun waits => ⟨waits.law, by rw [count]; exact fewer.trans waits.fits, by rw [queue]; exact waits.short⟩⟩

private theorem mem_of_index {s : Slice icmp.Message} {i : Usize} {m : icmp.Message} (read : s.index_usize i = ok m) :
    m ∈ s.val := by
  unfold Slice.index_usize at read
  split at read
  · simp at read
  · rename_i found
    exact Library.ok_inj read ▸ List.mem_of_getElem? found

/-- The message in a place that is read is short. -/
theorem Waits.read (waits : Waits mem q) {s : Slice icmp.Message} {i : Usize} {m : icmp.Message}
    (held : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q.queue = ok s) (at_ : s.index_usize i = ok m) :
    m.len.val ≤ messageMax :=
  waits.short held m (mem_of_index at_)

/-- One place is written with a message that is short enough. -/
theorem Waits.write (waits : Waits mem q) {s wrote : Slice icmp.Message} {m : icmp.Message} {i : Nat} {back}
    (lent : mem.coreconvertAsMutSelf_MessagesSliceMessageInst.as_mut q.queue = ok (s, back))
    (put : wrote.val = s.val.set i m) (short : m.len.val ≤ messageMax) (queue : next.queue = back wrote)
    (fits : next.len.val ≤ next.count.val) : Waits mem next := by
  obtain ⟨_, _, held, lent', again⟩ := waits.law q.queue
  cases Library.ok_inj (lent.symm.trans lent')
  refine ⟨waits.law, fits, fun read m' inside => ?_⟩
  rw [queue, again _ (by simp [Slice.length, put])] at read
  cases Library.ok_inj read
  rw [put] at inside
  rcases List.mem_or_eq_of_mem_set inside with before | rfl
  · exact waits.short held m' before
  · exact short

private theorem set_of_index_mut {s : Slice icmp.Message} {i : Usize} {old m : icmp.Message} {put}
    (at_ : s.index_mut_usize i = ok (old, put)) : (put m).val = s.val.set i.val m := by
  unfold Slice.index_mut_usize at at_
  obtain ⟨_, _, at_⟩ := Library.bind_ok_inv at_
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj at_
  simp

/-- The message of one place is changed and keeps its length. -/
theorem Waits.rewrite (waits : Waits mem q) {s : Slice icmp.Message} {i : Usize} {old m : icmp.Message} {back put}
    (lent : mem.coreconvertAsMutSelf_MessagesSliceMessageInst.as_mut q.queue = ok (s, back))
    (at_ : s.index_mut_usize i = ok (old, put)) (same : m.len = old.len) : Waits mem { q with queue := back (put m) } := by
  obtain ⟨_, _, held, lent', -⟩ := waits.law q.queue
  cases Library.ok_inj (lent.symm.trans lent')
  have read : s.index_usize i = ok old := by
    unfold Slice.index_mut_usize at at_
    obtain ⟨_, read, at_⟩ := Library.bind_ok_inv at_
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj at_
    exact read
  exact waits.write lent (set_of_index_mut at_) (same ▸ waits.read held read) rfl waits.fits

/-- The octets of a message that waits are no more than those of an IP datagram. -/
theorem message_bytes_length (waits : Waits mem q) {at_ : Usize} {out : Slice U8} {cost : Nat}
    (run : (message_bytes mem q at_).run = ok (out, cost)) : out.length ≤ messageMax := by
  unfold message_bytes at run
  run_walk run
  have short := waits.read (by assumption) (by assumption)
  have ends := Counted.uscalar_add_ok (by assumption : _ + _ = ok _)
  have length := Counted.len_index_range (Counted.run_lift_ok run)
  dsimp only at length
  omega

theorem set_of_update {s wrote : Slice icmp.Message} {i : Usize} {m : icmp.Message} (put : s.update i m = ok wrote) :
    wrote.val = s.val.set i.val m := by
  unfold Slice.update at put
  split at put
  · simp at put
  · rw [← Library.ok_inj put]; simp

theorem keep_keeps {kept tail : Usize} {cost : Nat} (run : (keep mem q kept tail).run = ok (next, cost)) :
    next = { q with len := kept, tail := next.tail } := by
  unfold keep at run
  run_walk run
  all_goals
    rw [(Counted.run_pure_value_ok run).1]

/-- The most work of moving one message. -/
def moveWork : Nat := 4 + 3 * messageMax

theorem move_message.work (waits : Waits mem q) (source target at_ : Usize) :
    Bounded (move_message mem q source target at_) moveWork := by
  have copy := move_message_loop_rounds_le mem
  unfold move_message moveWork
  bound_walk_split
  all_goals
    try have := waits.read (by assumption) (by assumption)
    omega

/-- A message that moves keeps its length, and the ring its fields but the storage. -/
theorem move_message_keeps {source target at_ after : Usize} {cost : Nat}
    (run : (move_message mem q source target at_).run = ok ((after, next), cost)) :
    next = { q with queue := next.queue, bytes := next.bytes } ∧ (Waits mem q → Waits mem next) := by
  unfold move_message at run
  run_walk run
  all_goals
    cases (Counted.run_pure_value_ok run).1
    refine ⟨rfl, fun waits => waits.write (by assumption) (set_of_index_mut (by assumption)) ?_ (by rfl) waits.fits⟩
    have short := waits.read (by assumption) (by assumption)
    exact short

end fictionet_layer_ip.Counted.icmp.Icmp
