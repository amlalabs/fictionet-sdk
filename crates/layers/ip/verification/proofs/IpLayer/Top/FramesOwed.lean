import IpLayer.Inv.Owes

/-! # How many frames the queue owes

The arenas say what the queue owes (`Owes.unique`), so the number of frames is a number of the queue alone
(`framesOwed`), whatever the state of the rules. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire

set_option autoImplicit false

namespace IpLayerQueue

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {fs gs : List StackBoundary.Frame}

/-- A queue owes one list of frames. -/
theorem Owes.unique (one : Owes mem q fs) (two : Owes mem q gs) : fs = gs := by
  obtain ⟨held, holds, rfl⟩ := one
  obtain ⟨held', holds', rfl⟩ := two
  obtain ⟨ms, bs, slices⟩ := holds.slices
  obtain ⟨ms', bs', slices'⟩ := holds'.slices
  obtain rfl := Library.ok_inj (slices.queue_ref.symm.trans slices'.queue_ref)
  obtain rfl := Library.ok_inj (slices.bytes_ref.symm.trans slices'.bytes_ref)
  refine congrArg (·.flatMap OwedMessage.frames)
    (List.ext_getElem (holds.held_len.trans holds'.held_len.symm) fun i low low' => ?_)
  obtain ⟨m, read, _, same⟩ := slices.slots i low
  obtain ⟨m', read', _, same'⟩ := slices'.slots i low'
  obtain rfl := Option.some.inj (read.symm.trans read')
  exact same.trans same'.symm

open scoped Classical in
/-- The number of frames the queue owes. -/
noncomputable def framesOwed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Nat :=
  if owes : ∃ fs, Owes mem q fs then owes.choose.length else 0

theorem Owes.framesOwed (owes : Owes mem q fs) : framesOwed mem q = fs.length := by
  have some_ : ∃ fs, Owes mem q fs := ⟨fs, owes⟩
  rw [IpLayerQueue.framesOwed, dite_eq_left some_, some_.choose_spec.unique owes]

end IpLayerQueue
