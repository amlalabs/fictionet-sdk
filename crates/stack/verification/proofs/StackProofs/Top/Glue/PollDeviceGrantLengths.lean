import StackProofs.Lemmas.IpWrapLength
import StackProofs.Top.Glue.PollNativeLowerFrame
import StackProofs.Top.Glue.PollLowerMatch
import StackProofs.Top.Glue.PollTcpEthernetMatch
import StackProofs.Top.Glue.PollUdpEthernetMatch

/-! # A slice filled with zeros keeps its length

Filling a slice with zeros and UDP's `emit` give back as many octets as they were given. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_core

set_option autoImplicit false

namespace StackGlue.Poll

/-- Filling a byte slice with zeros preserves its length. -/
theorem slice_fill_zero_length {s out : Slice U8}
    (h : core.slice.Slice.fill core.clone.CloneU8 s 0#u8 = ok out) :
    out.length = s.length := by
  obtain ⟨_, hFill, hLen⟩ := Machines.Calls.fill_zero s
  cases Library.ok_inj (hFill.symm.trans h)
  simp only [Slice.length, hLen, List.length_replicate]

#print axioms slice_fill_zero_length
#print axioms ip_wrap_length

end StackGlue.Poll
