import CoreProofs.Lemmas.CountedLength
import FictionetCore.Groups.byte_ring_ByteRing_keep
import FictionetCore.Groups.byte_ring_ByteRing_new
import FictionetCore.Groups.byte_ring_ByteRing_push
import FictionetCore.Groups.byte_ring_ByteRing_read_loop_body
import SshEngine.Effect.Ring

/-! # How many octets a channel's storage holds -/

open Aeneas Aeneas.Std Result
open fictionet_core.byte_ring
open ReceiveBufferProofs (bind_ok_inv)

set_option autoImplicit false

namespace SshEngine.Window.Storage

abbrev Bytes := ByteRing (alloc.vec.Vec U8)

variable {r r' : Bytes}
local notation "ref" => alloc.vec.Vec.Insts.CoreConvertAsRefSlice U8
local notation "mut" => alloc.vec.Vec.Insts.CoreConvertAsMutSlice U8

/-- How many octets the storage has place for. -/
def room (r : Bytes) : Nat := r.bytes.val.length

theorem zeros {count : Usize} {bytes : alloc.vec.Vec U8}
    (make : alloc.vec.from_elem core.clone.CloneU8 0#u8 count = ok bytes)
    (run : ByteRing.new ref mut bytes = ok r) : r.len.val = 0 ∧ room r = count.val := by
  obtain ⟨_, made, -, length⟩ := TableProofs.ok_of_spec (alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 count rfl)
  cases Result.ok.injEq.mp (make.symm.trans made)
  cases Result.ok.injEq.mp run
  exact ⟨rfl, length⟩

theorem keep {count : Usize} (run : ByteRing.keep ref mut r count = ok r') :
    room r' = room r ∧ r'.len.val = min count.val r.len.val := by
  rw [ByteRing.keep] at run
  obtain ⟨_, least, run⟩ := bind_ok_inv run
  split at least <;> cases Result.ok.injEq.mp least <;> split at run <;>
    cases Result.ok.injEq.mp run <;> exact ⟨rfl, by dsimp only; scalar_tac⟩

theorem pop {count : Usize} (run : ByteRing.pop ref mut r count = ok r') :
    room r' = room r ∧ r'.len.val = r.len.val - count.val := by
  rw [ByteRing.pop] at run
  split at run
  · obtain ⟨_, -, run⟩ := bind_ok_inv run
    obtain ⟨_, sub, run⟩ := bind_ok_inv run
    cases Result.ok.injEq.mp run
    have := Counted.uscalar_sub_ok sub
    exact ⟨rfl, by dsimp only; omega⟩
  · have := keep run
    exact ⟨this.1, by rw [this.2]; scalar_tac⟩

theorem read {out out' : Slice U8} {count : Usize}
    (run : ByteRing.read ref mut r out = ok (count, r', out')) :
    room r' = room r ∧ r'.len.val ≤ r.len.val := by
  rw [ByteRing.read] at run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, drop, run⟩ := bind_ok_inv run
  cases Result.ok.injEq.mp run
  have := pop drop
  exact ⟨this.1, by omega⟩

/-- What fits is taken. -/
theorem push {data : Slice U8} {taken : Bool} (run : ByteRing.push ref mut r data = ok (taken, r'))
    (fits : r.len.val + data.length ≤ room r) :
    taken = true ∧ room r' = room r ∧ r'.len.val = r.len.val + data.length := by
  rw [ByteRing.push] at run
  simp only [alloc.vec.Vec.Insts.CoreConvertAsRefSlice.as_ref, core.slice.Slice.is_empty,
    alloc.vec.Vec.Insts.CoreConvertAsMutSlice.as_mut, bind_ok, Aeneas.Std.uncurry] at run
  unfold room at *
  change r.len.val + data.length ≤ r.bytes.slice.length at fits
  obtain ⟨left, sub, run⟩ := bind_ok_inv run
  have := Counted.uscalar_sub_ok sub
  split at run
  · scalar_tac
  split at run
  · cases Result.ok.injEq.mp run
    simp_all
  obtain ⟨at_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨bytes, written, run⟩ := bind_ok_inv run
  obtain ⟨_, add, run⟩ := bind_ok_inv run
  cases Result.ok.injEq.mp run
  refine ⟨rfl, ?_, Counted.uscalar_add_ok add⟩
  change bytes.slice.length = r.bytes.slice.length
  split at written
  · obtain ⟨_, -, written⟩ := bind_ok_inv written
    obtain ⟨⟨_, _⟩, cut, written⟩ := bind_ok_inv written
    obtain ⟨_, -, written⟩ := bind_ok_inv written
    cases Result.ok.injEq.mp written
    exact (Counted.len_index_mut_range cut).2.2 _
  · obtain ⟨⟨_, _⟩, one, written⟩ := bind_ok_inv written
    obtain ⟨_, -, written⟩ := bind_ok_inv written
    obtain ⟨_, -, written⟩ := bind_ok_inv written
    obtain ⟨_, -, written⟩ := bind_ok_inv written
    obtain ⟨⟨_, _⟩, two, written⟩ := bind_ok_inv written
    obtain ⟨_, -, written⟩ := bind_ok_inv written
    obtain ⟨_, -, written⟩ := bind_ok_inv written
    cases Result.ok.injEq.mp written
    exact ((Counted.len_index_mut_range_to two).2.2 _).trans ((Counted.len_index_mut_range one).2.2 _)

end SshEngine.Window.Storage
