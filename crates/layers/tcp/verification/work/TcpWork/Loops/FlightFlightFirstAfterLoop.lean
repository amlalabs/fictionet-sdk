import FictionetLayerTcpCounted.flight_Flight_group
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import FictionetLayerTcpCounted.flight_Flight_first_after_loop

/-! # Rounds of `flight.Flight.first_after_loop`

A binary search over the groups `[low, high1)`: each round at least halves
the range, so a range below `2 ^ k` takes at most `k` rounds, of at most `5`
steps each (the step and `flight.Flight.group`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.Flight.first_after_loop_rounds_pow {E : Type _}
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)) (o : Option E)
    (i : Std.Usize) (i1 : Std.Usize) (high : Std.Usize) (pr : flight.PacketRun) (i2 : Std.U64)
    (i3 : Std.U64) (i4 : Std.U64) (i5 : Std.U64) (b b1 : Bool) (position : Std.U64) (k : Nat) :
    ∀ (low high1 : Std.Usize), high1.val - low.val < 2 ^ k →
      Bounded (flight.Flight.first_after_loop coreconvertAsRefESliceRunInst
        coreconvertAsMutESliceRunInst o i i1 high pr i2 i3 i4 i5 b b1 position low high1) (k * 5) := by
  induction k with
  | zero =>
    intro low high1 hd
    simp only [Nat.pow_zero] at hd
    rw [flight.Flight.first_after_loop]
    bound_done
  | succ k ih =>
    intro low high1 hd
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have IH1 : ∀ i6 i7 mid low1, high1 - low = ok i6 → i6 / 2#usize = ok i7 → low + i7 = ok mid →
        mid + 1#usize = ok low1 → Bounded (flight.Flight.first_after_loop
          coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst o i i1 high pr i2 i3 i4 i5 b b1
          position low1 high1) (k * 5) := by
      intro i6 i7 mid low1 h6 h7 hm hl
      apply ih
      have e6 := Counted.uscalar_sub_ok h6
      obtain ⟨q, hq, hqv⟩ := Library.ok_of_spec (Usize.div_spec i6 (y := 2#usize) (by simp))
      rw [hq] at h7
      simp only [ok.injEq] at h7
      subst h7
      have em := Counted.uscalar_add_ok hm
      have el := Counted.uscalar_add_ok hl
      scalar_tac
    have IH2 : ∀ i6 i7 mid, high1 - low = ok i6 → i6 / 2#usize = ok i7 → low + i7 = ok mid →
        Bounded (flight.Flight.first_after_loop coreconvertAsRefESliceRunInst
          coreconvertAsMutESliceRunInst o i i1 high pr i2 i3 i4 i5 b b1 position low mid) (k * 5) := by
      intro i6 i7 mid h6 h7 hm
      apply ih
      have e6 := Counted.uscalar_sub_ok h6
      obtain ⟨q, hq, hqv⟩ := Library.ok_of_spec (Usize.div_spec i6 (y := 2#usize) (by simp))
      rw [hq] at h7
      simp only [ok.injEq] at h7
      subst h7
      have em := Counted.uscalar_add_ok hm
      scalar_tac
    clear ih
    rw [flight.Flight.first_after_loop]
    bound_done

/-- The rounds of the search over `[low, high1)`: at most `log2 (high1 - low) + 1`. -/
theorem flight.Flight.first_after_loop_rounds_le {E : Type _}
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)) (o : Option E)
    (i : Std.Usize) (i1 : Std.Usize) (high : Std.Usize) (pr : flight.PacketRun) (i2 : Std.U64)
    (i3 : Std.U64) (i4 : Std.U64) (i5 : Std.U64) (b b1 : Bool) (position : Std.U64)
    (low : Std.Usize) (high1 : Std.Usize) :
    Bounded (flight.Flight.first_after_loop coreconvertAsRefESliceRunInst
      coreconvertAsMutESliceRunInst o i i1 high pr i2 i3 i4 i5 b b1 position low high1)
      ((Nat.log2 (high1.val - low.val) + 1) * 5) :=
  flight.Flight.first_after_loop_rounds_pow coreconvertAsRefESliceRunInst
    coreconvertAsMutESliceRunInst o i i1 high pr i2 i3 i4 i5 b b1 position _ low high1
    Nat.lt_log2_self

end fictionet_layer_tcp.Counted
