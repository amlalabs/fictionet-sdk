import StackProofs.Top.Glue.BareIngress
import LinkLayer.Effect.Advance
import AddressOctets
import FictionetStack.Groups.Stack_deliver_frame_eth

/-! # The Ethernet ingress uses the general stack arrival

The Ethernet fast path and Link use the same unicast IPv4 test. Both
advance Link's clock before delivering the payload after the Ethernet
header. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_link

set_option autoImplicit false

namespace StackGlue

variable {R MB : Usize}

private theorem u16_from_be_bytes_inj {a b : Std.Array U8 2#usize}
    (equal : core.num.U16.from_be_bytes a = core.num.U16.from_be_bytes b) : a = b := by
  apply AddressOctets.bytes_eq
  have numbers := congrArg (fun x : U16 => x.bv.toNat) equal
  unfold core.num.U16.from_be_bytes at numbers
  exact numbers

private theorem octet_at (s : Slice U8) (i : Usize) (within : i.val < s.length) :
    Slice.index_usize s i = ok s.val[i.val]! := by
  obtain ⟨byte, read, rfl⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s i within)
  simpa only [getElem!_pos s.val i.val within] using read

private theorem address_at (a : Std.Array U8 6#usize) (i : Usize) (within : i.val < 6) :
    Array.index_usize a i = ok a.val[i.val]! := by
  have bound : i.val < a.val.length := by rw [a.property]; exact within
  obtain ⟨byte, read, rfl⟩ := LinkStationSend.ok_of_spec
    (Array.index_usize_spec a i (by simpa [Array.length] using within))
  simpa only [getElem!_pos a.val i.val bound] using read

/-- The Ethernet entrance returns exactly the same stack and upper state as
the general arrival on an Ethernet medium. -/
theorem deliver_frame_eth_eq {U : Type} (upper : Upper U) (s : Stack R MB) (u : U)
    (frame : Slice U8) (medium : s.link.medium = .Ethernet) :
    Stack.deliver_frame_eth upper s u frame = Stack.deliver_frame upper s u frame := by
  unfold Stack.deliver_frame_eth
  by_cases minimum : MIN_FRAME ≤ frame.len
  swap
  · simp only [minimum, ↓reduceIte, Stack.deliver_frame_slow]
  by_cases envelope : frame.len ≤ ENVELOPE
  swap
  · simp only [minimum, envelope, ↓reduceIte, Stack.deliver_frame_slow]
  have receiveLimit : Link.impl.receive_limit StackEffect.Tx.linkMem s.link =
      ok s.link.receive_limit := rfl
  by_cases fits : frame.len ≤ s.link.receive_limit
  swap
  · simp only [minimum, envelope, receiveLimit, fits, bind_ok, ↓reduceIte, Stack.deliver_frame_slow]
  have length : 60 ≤ frame.length := by simpa [MIN_FRAME] using minimum
  have index (i : Usize) (small : i.val < 14) :=
    octet_at frame i (by omega)
  simp (disch := decide) only [minimum, envelope, receiveLimit, fits, ↓reduceIte,
    index, address_at, lift, bind_ok]
  split
  swap
  · rfl
  rename_i here
  let next := LinkEffect.advancedLink s.link s.last_now
  have advance : Link.advance StackEffect.Tx.linkMem s.link s.last_now = ok next :=
    LinkEffect.advance_eq _ _ _
  have address : next.address = s.link.address := rfl
  have recognized : Link.unicast4_here StackEffect.Tx.linkMem next frame = ok true := by
    unfold Link.unicast4_here
    simp (disch := decide) only [minimum, envelope, ↓reduceIte, index, address_at, address,
      lift, bind_ok]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at here
    obtain ⟨⟨⟨kind, unicast⟩, first⟩, last⟩ := here
    have kindEq : core.num.U16.from_be_bytes (Array.make 2#usize [8#u8, 0#u8] (by decide)) =
        2048#u16 := by decide
    have kindBytes := congrArg Array.val (u16_from_be_bytes_inj (kind.trans kindEq.symm))
    have firstBytes := congrArg Array.val (AddressOctets.u32_from_be_bytes_inj _ _ first)
    have lastBytes := congrArg Array.val (u16_from_be_bytes_inj last)
    simp only [Array.make_val, List.cons.injEq, and_true] at kindBytes firstBytes lastBytes
    rw [kindBytes.1, kindBytes.2, unicast, firstBytes.1, firstBytes.2.1,
      firstBytes.2.2.1, firstBytes.2.2.2, lastBytes.1, lastBytes.2]
    simp
  have atCallTime :
      Link.advance StackEffect.Tx.linkMem { s.link with medium := .Ethernet } (Machines.callNow s.last_now) =
        ok next := by
    rw [← medium, LinkEffect.advance_eq]
    simp only [next, LinkEffect.advancedLink, LinkEffect.advancedNow, Machines.callNow_callNow]
  obtain ⟨payload, slice, _, _⟩ := LinkStationSend.ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
      ({ start := HEADER } : core.ops.range.RangeFrom Usize) frame (by
        have hHeader : HEADER.val = 14 := by simp [HEADER]
        rw [hHeader]
        omega))
  have linkRun := LinkEffect.arrive_of_run StackEffect.Tx.linkMem s.link s.last_now { bytes := frame } _
    (LinkEffect.ArriveRun.fast4 (below := { bytes := frame })
      (Machines.call_time_eq s.last_now) medium atCallTime (not_lt_of_ge fits) recognized slice)
  change Link.advance
    memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
    s.link s.last_now = _ at advance
  change core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
    frame { start := HEADER } = _ at slice
  unfold Stack.deliver_frame
  simp only [advance, slice, linkRun, bind_ok, uncurry_apply_pair, Std.bind_assoc]
  congr 1

#print axioms deliver_frame_eth_eq

end StackGlue
