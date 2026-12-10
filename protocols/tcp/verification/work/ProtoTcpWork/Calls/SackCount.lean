import CoreProofs.Lemmas.CountedBound

/-! # The SACK block count of a summary

A summary's `sack_len` is an octet: the count of blocks it gives is at most
`255`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_tcp.Counted

theorem segment.sack_count_le (x : Std.U8) (count : Std.Usize)
    (h : Std.lift (UScalar.cast .Usize x) = ok count) : count.val ≤ 255 := by
  simp only [Std.lift, ok.injEq] at h
  subst h
  scalar_tac

end fictionet_proto_tcp.Counted
