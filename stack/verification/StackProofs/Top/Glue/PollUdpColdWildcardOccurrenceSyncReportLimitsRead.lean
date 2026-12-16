import StackProofs.Top.Glue.PollUdpColdWildcardManySizeDrops

/-! # The size limit native code reads for one queued packet

`fits_family` tests a packet against two numbers: the largest UDP length of its
IP version and the host's size limit for that version. `Udp.drop_unfit` puts only
the second in the report slot, as a `U32`. The public report does not carry it. -/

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

/-- The number native code keeps in the report slot for a packet to `remote`
dropped at `limits`: the size limit as a `U32`, or the largest `U32` when the
limit is larger. -/
def udpSlotLimit (limits : Usize × Usize) (remote : addresses.Address) : U32 :=
  if udpFamilyLimit limits remote > UScalar.cast .Usize core.num.U32.MAX then core.num.U32.MAX
  else UScalar.cast .U32 (udpFamilyLimit limits remote)

theorem udpSlotLimit_read (limits : Usize × Usize) (remote : addresses.Address) :
    fictionet_interface_datagrams.length (udpFamilyLimit limits remote) =
      ok (udpSlotLimit limits remote) := by
  unfold fictionet_interface_datagrams.length udpSlotLimit
  simp only [lift, Std.bind_ok]
  split <;> rfl

theorem udpSlotLimit_val (limits : Usize × Usize) (remote : addresses.Address) :
    (udpSlotLimit limits remote).val = min (udpFamilyLimit limits remote).val 4294967295 := by
  have top : (UScalar.cast .Usize core.num.U32.MAX).val = 4294967295 := by
    rw [U32.cast_Usize_val_eq]; rfl
  unfold udpSlotLimit
  split
  · rename_i over
    have : (UScalar.cast .Usize core.num.U32.MAX).val < (udpFamilyLimit limits remote).val := over
    rw [show core.num.U32.MAX.val = 4294967295 from rfl]; omega
  · rename_i under
    have : ¬ (UScalar.cast .Usize core.num.U32.MAX).val < (udpFamilyLimit limits remote).val := under
    simp only [UScalar.cast, UScalar.val, UScalarTy.numBits, BitVec.zeroExtend, BitVec.toNat_setWidth] at this top ⊢
    rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- What a failed size test says, in numbers. -/
theorem fits_family_false_iff (remote : addresses.Address) (len : Usize) (limits : Usize × Usize) :
    fits_family remote len limits.1 limits.2 = ok false ↔
      udpFamilyLength remote < 8 + len.val ∨ (udpFamilyLimit limits remote).val < 8 + len.val := by
  have test : ∃ b, fits_family remote len limits.1 limits.2 = ok b ∧ (b = true ↔
      len.val + 8 ≤ udpFamilyLength remote ∧ len.val + 8 ≤ (udpFamilyLimit limits remote).val) := by
    unfold fits_family
    cases remote with
    | V4 _ =>
      have := UdpLayerSend.fits_spec len LENGTH4_MAX limits.1 (by rw [UdpLayerSend.length4_val]; omega)
      rwa [UdpLayerSend.length4_val] at this
    | V6 _ =>
      have := UdpLayerSend.fits_spec len LENGTH6_MAX limits.2 (by rw [UdpLayerSend.length6_val]; omega)
      rwa [UdpLayerSend.length6_val] at this
  obtain ⟨b, run, reads⟩ := test
  rw [run]
  cases b <;> simp at reads ⊢ <;> omega

#print axioms udpSlotLimit_read
#print axioms udpSlotLimit_val
#print axioms fits_family_false_iff

end StackGlue.Poll
