import CoreProofs.Lemmas.CountedBound

/-! # An empty slice is empty

The writers pass an empty slice as the bytes after the header (`extra`): its
length is `0`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem empty_slice_length {α : Type} {s : Slice α}
    (h : Std.lift (Std.Array.to_slice (Std.Array.empty α)) = ok s) : s.length = 0 := by
  simp only [Std.lift, ok.injEq] at h
  subst h
  scalar_tac

end fictionet_layer_tcp.Counted
