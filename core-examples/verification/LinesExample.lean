module
public import FictionetCoreExamples
public import InPlace
@[expose] public section

/-! The `Line` under a `Keep` of `core-examples/src/stack.rs`: the machine
above reads the octets the machine below keeps, through the stack, where
they sit, and copies them into its own bytes. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines.Example

/-- A full `Line` shows the bytes it keeps beside its item, in one piece. -/
theorem line_octets (s : fictionet_core_examples.stack.Line) (n : stack.Up Usize) (full : s.full = some n)
    (fits : s.len.val ≤ 4) :
    ∃ bytes, fictionet_core_examples.stack.Line.Insts.Fictionet_coreSourceUpUsize.octets s =
        ok (bytes, noOctets.2) ∧ bytes.val = s.bytes.val.slice 0 s.len.val := by
  have length : s.bytes.val.length = 4 := s.bytes.property
  simp [fictionet_core_examples.stack.Line.Insts.Fictionet_coreSourceUpUsize.octets, full, noOctets,
    core.slice.Slice.get, lift,
    core.slice.index.SliceIndexRangeToUsizeSlice.get, Array.to_slice, Slice.length, length, fits]

/-- A `Line` that shows nothing shows no octets. -/
theorem line_no_octets (s : fictionet_core_examples.stack.Line) (empty : s.full = none) :
    fictionet_core_examples.stack.Line.Insts.Fictionet_coreSourceUpUsize.octets s = ok noOctets := by
  simp [fictionet_core_examples.stack.Line.Insts.Fictionet_coreSourceUpUsize.octets, empty, noOctets, lift]

/-- The machine above a `Line` in a stack reads, through the stack's join,
the very octets the `Line` keeps. -/
theorem lines_join_octets {Ad X' Y' : Type} (ad : stack.Adapter Ad Usize X' Y' U8)
    (s : stack.Side fictionet_core_examples.stack.Line Ad) :
    (stack.Side.Insts.Fictionet_coreSourceUp ad
        fictionet_core_examples.stack.Line.Insts.Fictionet_coreSourceUpUsize).octets s =
      fictionet_core_examples.stack.Line.Insts.Fictionet_coreSourceUpUsize.octets s.machine :=
  side_up_octets _ s

#print axioms line_octets
#print axioms line_no_octets
#print axioms lines_join_octets

end Machines.Example
