import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.Stack_ip_refused
import FictionetStack.Groups.is_error
import StackProofs.Effect.Tx.LinkIpChain
import StackProofs.Lemmas.EffectSupport
import LinkLayer.Top.ArriveReads
import FictionetStack.Groups.Stack_deliver_frame
import FictionetStack.Groups.Stack_deliver_frame_ip
import FictionetStack.Groups.Stack_deliver_frame_slow

/-! # Bare-IP ingress uses the general stack arrival

On an IP medium, the fast IPv4 entrance passes up exactly the packet
`Link::arrive` would return, with the link state intact. Every other input
uses the general entrance directly. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue

variable {im : IpMemory}

/-- The bare-IP entrance returns exactly the same stack and upper state as
the general arrival, including for empty, oversized and non-IPv4 input. -/
theorem deliver_frame_ip_eq {U : Type} (upper : Upper U) (s : stackOn! lm im) (u : U)
    (frame : Slice U8) (medium : s.link.medium = .Ip) :
    Stack.deliver_frame_ip lm.mem im.mem upper s u frame = Stack.deliver_frame lm.mem im.mem upper s u frame := by
  unfold Stack.deliver_frame_ip
  cases bytes : frame.val with
  | nil =>
    have empty : core.slice.Slice.is_empty frame = ok true := by
      simp [core.slice.Slice.is_empty, Slice.length, bytes]
    simp only [empty, bind_ok, ↓reduceIte, Stack.deliver_frame_slow]
  | cons first rest =>
    have nonempty : core.slice.Slice.is_empty frame = ok false := by
      simp [core.slice.Slice.is_empty, Slice.length, bytes]
    have byte : Slice.index_usize frame 0#usize = ok first := by
      simp [Slice.index_usize, Slice.getElem?_Usize_eq, bytes]
    have limit : fictionet_layer_link.Link.impl.receive_limit lm.mem s.link =
        ok s.link.receive_limit := rfl
    simp only [nonempty, bind_ok, Bool.false_eq_true, ↓reduceIte, limit]
    by_cases fits : Slice.len frame ≤ s.link.receive_limit
    · simp only [fits, ↓reduceIte, byte, bind_ok]
      obtain ⟨version, shift, value, _⟩ := StackDifftest.ok_of_spec
        (U8.ShiftRight_IScalar_spec (x := first) (y := 4#i32) (by decide) (by decide))
      rw [shift, bind_ok]
      by_cases ipv4 : version = 4#u8
      · subst version
        simp only [↓reduceIte]
        have nibble : (4#u8).val = first.val / 16 := by
          simpa [Nat.shiftRight_eq_div_pow] using value
        have linkRun := LinkLayerTop.arrive_bare_ipv4 medium fits
          ⟨first, by simp [bytes], nibble.symm⟩ s.last_now
        change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
          _ _ _ _ = _ at linkRun
        unfold Stack.deliver_frame
        simp only [linkRun, bind_ok, uncurry_apply_pair, Std.bind_assoc]
        congr 1
      · simp only [ipv4, ↓reduceIte, Stack.deliver_frame_slow]
    · simp only [fits, ↓reduceIte, Stack.deliver_frame_slow]

end StackGlue
