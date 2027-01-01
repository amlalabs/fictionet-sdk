import UdpLayer.Lemmas.Rfc.Checksum
import UdpLayer.Top.Limits
import UdpLayer.Lemmas.Rfc.ReceiveQueue
import UdpLayer.Effect.Octet
import UdpLayer.Effect.OptionsIn
import UdpLayer.Effect.Acquiring
import UdpLayer.Effect.Checksummed

/-! # Receive: the checksum flag

`checksummed_spec` and `parseHeader_take` read whether a received datagram carried a
checksum and its header. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp fictionet_interface_datagrams

set_option autoImplicit false

namespace UdpLayerRfc

theorem octet0_spec (p : Slice U8) : octet p 0#usize = ok (p.val.headD 0#u8) := by
  by_cases h : (0#usize) < Slice.len p
  · have h' : 0 < p.length := by have : (0#usize).val < (Slice.len p).val := h; simpa using this
    obtain ⟨v, hv, hvv⟩ := ok_of_spec' (Slice.index_usize_spec p 0#usize h')
    have hh : ∀ (l : List U8) (hl : 0 < l.length), l[0] = l.headD 0#u8 := by
      intro l hl; cases l with
      | nil => simp at hl
      | cons x xs => rfl
    rw [UdpEffect.octet_of_run (.in_bounds h hv), hvv]
    exact congrArg ok (hh p.val h')
  · have h0 : p.length = 0 := by
      have h1 : ¬ (0#usize).val < (Slice.len p).val := h
      rw [slice_len_val] at h1
      have : (0#usize).val = 0 := rfl
      omega
    have heq : p.val = [] := List.eq_nil_of_length_eq_zero h0
    rw [UdpEffect.octet_of_run (.out_of_bounds h), heq]
    rfl

theorem shr4 (n : U8) : ∃ z : U8, n >>> 4#i32 = ok z ∧ z.val = n.val / 16 := by
  obtain ⟨z, hz, hzv, -⟩ := ok_of_spec' (U8.ShiftRight_IScalar_spec n 4#i32 (by decide) (by decide))
  rw [show (4#i32).toNat = 4 from rfl, Nat.shiftRight_eq_div_pow] at hzv
  exact ⟨z, hz, hzv⟩

/-- Whether IP took a datagram only for the host's address acquisition. -/
theorem acquiring_false {x : fictionet_interface_datagrams.Specific} (h : x ≠ .Acquiring) :
    acquiring x = ok false :=
  UdpEffect.acquiring_ne h

/-- A header read from a prefix of at least eight octets is the header of
the whole. -/
theorem parseHeader_take (l : List UInt8) (n : Nat) (h : 8 ≤ n) :
    Udp.parseHeader (l.take n) = Udp.parseHeader l := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
  refine match l with
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => ?_
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] => ?_
  all_goals simp [Udp.parseHeader, List.take_succ_cons, show k + 8 = (k + 7) + 1 by omega,
      show k + 7 = (k + 6) + 1 by omega, show k + 6 = (k + 5) + 1 by omega,
      show k + 5 = (k + 4) + 1 by omega, show k + 4 = (k + 3) + 1 by omega,
      show k + 3 = (k + 2) + 1 by omega, show k + 2 = (k + 1) + 1 by omega]

/-- `checksummed` reads the Checksum field the header parse reads: `Checked`
exactly when it is not zero. -/
theorem checksummed_spec (o : Slice U8) (H : Udp.Header)
    (hp : Udp.parseHeader (octs o.val) = some H) :
    ∃ c, checksummed o = ok c ∧ (c = .Checked ↔ H.checksum ≠ 0) := by
  obtain ⟨b6, b7, hco⟩ := checksum_octets o H hp
  have hb := hco.field
  by_cases hz : b6 = 0#u8 ∧ b7 = 0#u8
  · obtain ⟨h6, h7⟩ := hz
    have hzero : ((b6 = 0#u8) && (b7 = 0#u8)) = true := by simp [h6, h7]
    refine ⟨.Absent, UdpEffect.checksummed_of_run (.absent hco.at6 hco.at7 hzero), ?_⟩
    rw [hb, h6, h7]
    simp
  · have hnz : ((b6 = 0#u8) && (b7 = 0#u8)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      tauto
    refine ⟨.Checked, UdpEffect.checksummed_of_run (.checked hco.at6 hco.at7 hnz), ?_⟩
    simp only [hb, true_iff]
    intro e
    apply hz
    have h6 : b6.val = 0 := by omega
    have h7 : b7.val = 0 := by omega
    exact ⟨UScalar.eq_of_val_eq h6, UScalar.eq_of_val_eq h7⟩

end UdpLayerRfc
