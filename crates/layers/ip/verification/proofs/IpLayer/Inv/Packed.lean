import Aeneas

/-! # Room for the ICMP messages owed

Replies, and errors about packets, may take `ring` places, and each is `long` octets at most. They leave the octets of `slots`
Time Exceeded messages free (`errorLong` each) and as many places. `Packed` says this of the lengths of the messages owed in
memory of `size` octets. So a message with a place fits the whole memory (`Packed.reply_fits`, `Packed.timeout_fits`), and a Time
Exceeded behind fewer than `slots` messages needs no more than there is (`Packed.timeout_early`). -/

set_option autoImplicit false

namespace IpLayerQueue

/-- The octets of the longest Time Exceeded, where the longest reply has `long`. -/
def errorLong (long : Nat) : Nat := min long 1280

structure Packed (ring slots long size : Nat) (lengths : List Nat) : Prop where
  longest : ∀ n ∈ lengths, n ≤ long
  /-- What is longer than a Time Exceeded has a place of the ring. -/
  few : lengths.countP (errorLong long < ·) ≤ ring
  /-- Behind the last one that left the octets of the slots free, there are only messages as short as a Time Exceeded. -/
  behind : ∃ before after, lengths = before ++ after ∧ before.sum + slots * errorLong long ≤ size ∧
    ∀ n ∈ after, n ≤ errorLong long

variable {ring slots long size : Nat} {lengths : List Nat}

theorem sum_le_of_short {bound : Nat} (short : ∀ n ∈ lengths, n ≤ bound) : lengths.sum ≤ lengths.length * bound := by
  induction lengths with
  | nil => simp
  | cons n rest ih =>
    have := ih fun m there => short m (.tail _ there)
    have := short n (.head _)
    rw [List.sum_cons, List.length_cons, Nat.add_mul]
    omega

private theorem sum_le_of_sublist {fewer : List Nat} (kept : fewer.Sublist lengths) : fewer.sum ≤ lengths.sum := by
  induction kept <;> simp <;> omega

/-- The octets, when those longer than a Time Exceeded are counted. -/
theorem sum_le (longest : ∀ n ∈ lengths, n ≤ long) : lengths.sum ≤
    lengths.countP (errorLong long < ·) * long + (lengths.length - lengths.countP (errorLong long < ·)) * errorLong long := by
  induction lengths with
  | nil => simp
  | cons n rest ih =>
    have ih := ih fun m there => longest m (.tail _ there)
    have here := longest n (.head _)
    have most : rest.countP (errorLong long < ·) ≤ rest.length := List.countP_le_length
    by_cases more : errorLong long < n
    · rw [List.sum_cons, List.countP_cons_of_pos (by simpa using more), List.length_cons, Nat.add_sub_add_right, Nat.add_mul]
      omega
    · rw [List.sum_cons, List.countP_cons_of_neg (by simpa using more), List.length_cons, Nat.sub_add_comm most, Nat.add_mul]
      omega

namespace Packed

theorem nil (size_ : slots * errorLong long ≤ size) : Packed ring slots long size [] where
  longest := by simp
  few := by simp
  behind := ⟨[], [], rfl, by simpa using size_, by simp⟩

/-- Messages go. -/
theorem sub (packed : Packed ring slots long size lengths) {fewer : List Nat} (kept : fewer.Sublist lengths) :
    Packed ring slots long size fewer := by
  obtain ⟨before, after, rfl, fits, short⟩ := packed.behind
  obtain ⟨before', after', rfl, first, last⟩ := List.sublist_append_iff.mp kept
  exact ⟨fun n there => packed.longest n (kept.subset there), kept.countP_le.trans packed.few,
    before', after', rfl, (Nat.add_le_add_right (sum_le_of_sublist first) _).trans fits,
    fun n there => short n (last.subset there)⟩

/-- The memory grows. -/
theorem grown (packed : Packed ring slots long size lengths) {more : Nat} (larger : size ≤ more) :
    Packed ring slots long more lengths :=
  have ⟨before, after, eq, fits, short⟩ := packed.behind
  ⟨packed.longest, packed.few, before, after, eq, fits.trans larger, short⟩

/-- A reply that leaves the octets of the slots free is one more. -/
theorem reply (packed : Packed ring slots long size lengths) {n : Nat} (place : lengths.length < ring) (short : n ≤ long)
    (room : slots * errorLong long + lengths.sum + n ≤ size) : Packed ring slots long size (lengths ++ [n]) where
  longest := by simpa [or_imp, forall_and] using ⟨packed.longest, short⟩
  few := List.countP_le_length.trans (by simpa using Nat.succ_le_of_lt place)
  behind := ⟨lengths ++ [n], [], by simp, by simp; omega, by simp⟩

/-- A Time Exceeded is one more. -/
theorem timeout (packed : Packed ring slots long size lengths) {n : Nat} (short : n ≤ errorLong long) :
    Packed ring slots long size (lengths ++ [n]) :=
  have ⟨before, after, eq, fits, last⟩ := packed.behind
  { longest := by simpa [or_imp, forall_and] using ⟨packed.longest, short.trans (Nat.min_le_left _ _)⟩
    few := by simpa [List.countP_append, List.countP_cons, Nat.not_lt.mpr short] using packed.few
    behind := ⟨before, after ++ [n], by simp [eq], fits, by simpa [or_imp, forall_and] using ⟨last, short⟩⟩ }

/-- A reply with a place fits beside the octets of the slots, when all octets there can be are there. -/
theorem reply_fits (packed : Packed ring slots long size lengths) {n : Nat} (place : lengths.length < ring) (short : n ≤ long) :
    slots * errorLong long + lengths.sum + n ≤ ring * long + slots * errorLong long := by
  have := sum_le_of_short packed.longest
  have : (lengths.length + 1) * long ≤ ring * long := Nat.mul_le_mul_right _ place
  rw [Nat.add_mul] at this
  omega

/-- A Time Exceeded with a place fits, when all octets there can be are there. -/
theorem timeout_fits (packed : Packed ring slots long size lengths) {n : Nat} (place : lengths.length < ring + slots)
    (short : n ≤ errorLong long) : lengths.sum + n ≤ ring * long + slots * errorLong long := by
  have most := sum_le packed.longest
  have : lengths.countP (errorLong long < ·) ≤ lengths.length := List.countP_le_length
  obtain ⟨open_, eq⟩ := Nat.exists_eq_add_of_le packed.few
  have : (lengths.length - lengths.countP (errorLong long < ·) + 1) * errorLong long ≤ (open_ + slots) * errorLong long :=
    Nat.mul_le_mul_right _ (by omega)
  have : open_ * errorLong long ≤ open_ * long := Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  rw [eq]
  simp only [Nat.add_mul] at *
  omega

/-- Behind fewer messages than slots a Time Exceeded fits the octets there are. -/
theorem timeout_early (packed : Packed ring slots long size lengths) {n : Nat} (early : lengths.length < slots)
    (short : n ≤ errorLong long) : lengths.sum + n ≤ size := by
  obtain ⟨before, after, rfl, fits, last⟩ := packed.behind
  have := sum_le_of_short last
  have : (after.length + 1) * errorLong long ≤ slots * errorLong long :=
    Nat.mul_le_mul_right _ (by simp at early; omega)
  rw [Nat.add_mul] at this
  rw [List.sum_append]
  omega

end Packed

end IpLayerQueue
