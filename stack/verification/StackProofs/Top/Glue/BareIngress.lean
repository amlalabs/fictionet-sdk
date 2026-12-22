import FictionetStack.Groups.Stack_ip_refused
import FictionetStack.Groups.is_error
import StackProofs.Effect.Tx.LinkIpChain
import LinkLayer.Effect.Arrive
import LinkLayer.Lemmas.StationSend
import CallTime
import FictionetStack.Groups.Stack_deliver_frame
import FictionetStack.Groups.Stack_deliver_frame_ip
import FictionetStack.Groups.Stack_deliver_frame_slow

/-! # Bare-IP ingress uses the general stack arrival

On an IP medium, the fast IPv4 entrance passes up exactly the packet
`Link::arrive` would return, with the link state intact. Every other input
uses the general entrance directly. -/

open Aeneas Aeneas.Std Result WP
open fictionet_stack

set_option autoImplicit false

namespace StackGlue

variable {R MB : Usize}

/-- The bare-IP entrance returns exactly the same stack and upper state as
the general arrival, including for empty, oversized and non-IPv4 input. -/
theorem deliver_frame_ip_eq {U : Type} (upper : Upper U) (s : Stack R MB) (u : U)
    (frame : Slice U8) (medium : s.link.medium = .Ip) :
    Stack.deliver_frame_ip upper s u frame = Stack.deliver_frame upper s u frame := by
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
    have limit : fictionet_layer_link.Link.impl.receive_limit StackEffect.Tx.linkMem s.link =
        ok s.link.receive_limit := rfl
    simp only [nonempty, bind_ok, Bool.false_eq_true, ↓reduceIte, limit]
    by_cases fits : Slice.len frame ≤ s.link.receive_limit
    · simp only [fits, ↓reduceIte, byte, bind_ok]
      obtain ⟨version, shift, _⟩ := LinkStationSend.ok_of_spec
        (U8.ShiftRight_IScalar_spec (x := first) (y := 4#i32) (by decide) (by decide))
      rw [shift, bind_ok]
      by_cases ipv4 : version = 4#u8
      · subst version
        simp only [↓reduceIte]
        have unchanged : ({ s.link with medium := .Ip } : _) = s.link := by
          rw [← medium]
        have linkRun :
            fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
              StackEffect.Tx.linkMem s.link s.last_now { bytes := frame } =
            ok (.Up (.Packet (.Ipv4 frame .Unicast)), s.link) := by
          rw [LinkEffect.arrive_ip_eq StackEffect.Tx.linkMem s.link s.last_now
            (Machines.callNow s.last_now) { bytes := frame } (Machines.call_time_eq _)
            medium (not_lt_of_ge fits), unchanged]
          simp only [fictionet_layer_link.arrive_ip, nonempty, byte, shift, bind_ok,
            Bool.false_eq_true, ↓reduceIte]
          split
          · simp only [fictionet_layer_link.input_of, ↓reduceIte, bind_ok]
          · rename_i wrong
            exact False.elim ((by decide : (4#u8 : U8) ≠ 6#u8) wrong)
          · rename_i _ different _
            exact False.elim (different rfl)
        unfold Stack.deliver_frame
        simp only [linkRun, bind_ok, uncurry_apply_pair, Std.bind_assoc]
        congr 1
      · simp only [ipv4, ↓reduceIte, Stack.deliver_frame_slow]
    · simp only [fits, ↓reduceIte, Stack.deliver_frame_slow]

#print axioms deliver_frame_ip_eq

end StackGlue
