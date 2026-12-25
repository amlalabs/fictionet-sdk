import StackProofs.Top.Glue.PollUdpColdWildcardState

/-! # The size limit native code reads for one queued packet

`fits_family` tests a packet against two numbers: the largest UDP length of its
IP version and the host's size limit for that version. The public report carries
neither. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp

set_option autoImplicit false

namespace StackGlue.Poll

/-- The host's size limit for the IP version of `remote`, from the pair
`(size4_max, size6_max)`. It counts the 8 octets of the UDP header. -/
def udpFamilyLimit (limits : Usize × Usize) : addresses.Address → Usize
  | .V4 _ => limits.1
  | .V6 _ => limits.2

/-- The largest UDP length, header included, that native code sends to `remote`. -/
def udpFamilyLength : addresses.Address → Nat
  | .V4 _ => 65515
  | .V6 _ => 65535

/-- What a failed size test says, in numbers. -/
theorem fits_family_false_iff (remote : addresses.Address) (len : Usize) (limits : Usize × Usize) :
    fits_family remote len limits.1 limits.2 = ok false ↔
      udpFamilyLength remote < 8 + len.val ∨ (udpFamilyLimit limits remote).val < 8 + len.val := by
  have test : ∃ b, fits_family remote len limits.1 limits.2 = ok b ∧ (b = true ↔
      len.val + 8 ≤ udpFamilyLength remote ∧ len.val + 8 ≤ (udpFamilyLimit limits remote).val) := by
    unfold fits_family
    cases remote with
    | V4 _ =>
      have := UdpLayerSend.fits_spec len LENGTH4_MAX limits.1 (by rw [UdpLayerTop.length4_max_val]; omega)
      rwa [UdpLayerTop.length4_max_val] at this
    | V6 _ =>
      have := UdpLayerSend.fits_spec len LENGTH6_MAX limits.2 (by rw [UdpLayerTop.length6_max_val]; omega)
      rwa [UdpLayerTop.length6_max_val] at this
  obtain ⟨b, run, reads⟩ := test
  rw [run]
  cases b <;> simp at reads ⊢ <;> omega

#print axioms fits_family_false_iff

end StackGlue.Poll
