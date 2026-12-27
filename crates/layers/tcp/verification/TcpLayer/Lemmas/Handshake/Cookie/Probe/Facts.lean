import FictionetLayerTcp
import RfcFormTcp
import TcpLayer.Effect.Arrive.Constants

/-!
# Small facts the probe's arrival reads

* `u32_ne_add_two`: a sequence number is not two past itself (mod 2^32).
* `syn_of_synAck_mask`: flags whose SYN and ACK bits are both set carry SYN.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerCookieProbe

theorem u32_ne_add_two (q : UInt32) : q ≠ q + 1 + 1 := by
  intro h
  have := congrArg UInt32.toNat h
  rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_one] at this
  have hq := q.toNat_lt
  rw [show (2:Nat)^32 = 4294967296 from rfl] at this
  omega

theorem syn_of_synAck_mask (flags : U8)
    (mask : flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK)) :
    (TcpProtoSpec.Flags.ofNat flags.val).syn = true := by
  have bits := congrArg UScalar.val mask
  have both : (arrive.SYN ||| arrive.ACK).val = 18 := by
    simp [UScalar.val_or, arrive.SYN_eq, arrive.ACK_eq]
  rw [UScalar.val_and, both] at bits
  have same := congrArg (fun (n : Nat) => n.testBit 1) bits
  have h : flags.val.testBit 1 = true := by
    simpa only [Nat.testBit_and, show (18 : Nat).testBit 1 = true from rfl, Bool.and_true] using same
  exact h

#print axioms u32_ne_add_two
#print axioms syn_of_synAck_mask

end TcpLayerCookieProbe
