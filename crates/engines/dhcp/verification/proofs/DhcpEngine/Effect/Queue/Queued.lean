import FictionetEngineDhcp.Groups.Memory
import FictionetEngineDhcp.Groups.SendType
import CoreProofs.Effect.Ring

/-! # The client's output queue

`Queued inst N q xs`: the memory of the outputs is lawful, and the queue `q` in
it has `N` slots and holds `xs`, oldest first. Core's `RingProofs` say what the
calls of the queue do to it. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace fictionet_engine_dhcp

variable {B M O Q V W S : Type}

/-- The queue `q` has `N` slots of a lawful memory and holds `xs`. -/
def Queued (inst : Memory M B O Q V W S) (N : Nat) (q : fictionet_core.queue.Ring (Output B) Q)
    (xs : List (Output B)) : Prop :=
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_OutputsSliceOptionOutputInst
      inst.coreconvertAsMutSelf_OutputsSliceOptionOutputInst ∧
    RingProofs.Holds inst.coreconvertAsRefSelf_OutputsSliceOptionOutputInst N q xs

end fictionet_engine_dhcp
