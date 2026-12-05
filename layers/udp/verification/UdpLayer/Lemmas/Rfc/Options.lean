import UdpLayer.Lemmas.Rfc.Notation
import UdpLayer.Lemmas.Rfc.ReceiveQueue

/-! # Receive: options and the checksum flag

`options_in_spec`: `options_in` reads the IP options in front of a received
datagram; `checksummed_spec` and `parseHeader_take` read whether it carried a
checksum and its header. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerRfc

theorem octet0_spec (p : Slice U8) : octet p 0#usize = ok (p.val.headD 0#u8) := by
  unfold octet
  by_cases h : (0#usize) < Slice.len p
  · simp only [h, ↓reduceIte]
    have h' : 0 < p.length := by have : (0#usize).val < (Slice.len p).val := h; simpa using this
    obtain ⟨v, hv, hvv⟩ := ok_of_spec' (Slice.index_usize_spec p 0#usize h')
    rw [hv, hvv]
    have hh : ∀ (l : List U8) (hl : 0 < l.length), l[0] = l.headD 0#u8 := by
      intro l hl; cases l with
      | nil => simp at hl
      | cons x xs => rfl
    exact congrArg ok (hh p.val h')
  · simp only [h, ↓reduceIte]
    have h0 : p.length = 0 := by
      have h1 : ¬ (0#usize).val < (Slice.len p).val := h
      rw [slice_len_val] at h1
      have : (0#usize).val = 0 := rfl
      omega
    have : p.val = [] := List.eq_nil_of_length_eq_zero h0
    rw [this]; rfl

theorem shr4 (n : U8) : ∃ z : U8, n >>> 4#i32 = ok z ∧ z.val = n.val / 16 := by
  obtain ⟨z, hz, hzv, -⟩ := ok_of_spec' (U8.ShiftRight_IScalar_spec n 4#i32 (by decide) (by decide))
  rw [show (4#i32).toNat = 4 from rfl, Nat.shiftRight_eq_div_pow] at hzv
  exact ⟨z, hz, hzv⟩

/-- `options_in` reads the IP options IP handed up with the datagram
(`optionsOf`). -/
theorem options_in_spec (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ o : Slice U8, options_in dg = ok o ∧ octs o.val = (optionsOf dg) := by
  obtain ⟨z, hz, hzv⟩ := shr4 (dg.packet.val.headD 0#u8)
  have hst : (UScalar.cast .Usize dg.start).val = dg.start.val := U32.cast_Usize_val_eq _
  have hen : (UScalar.cast .Usize dg.end).val = dg.end.val := U32.cast_Usize_val_eq _
  set fixed : Usize := if z = 6#u8 then 40#usize else 20#usize with hfixed
  have hfv : fixed.val = (if (dg.packet.val.headD 0#u8).val / 16 = 6 then 40 else 20) := by
    rw [hfixed]
    by_cases h6 : z = 6#u8
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h6), ite_eq_left_of_eq_true _ _ (eq_true (by rw [← hzv, h6]; rfl))]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h6), ite_eq_right_of_eq_false _ _ (eq_false (by intro e; exact h6 (UScalar.eq_of_val_eq (by rw [hzv, e]; rfl))))]; rfl
  have hfx : (if z = 6#u8 then ok 40#usize else ok 20#usize : Result Usize) = ok fixed := by
    rw [hfixed]; split <;> rfl
  have hpl := slice_len_val dg.packet
  have hL6 : LENGTH6_MAX.val = 65535 := by unfold LENGTH6_MAX; rfl
  by_cases h1 : fixed.val ≤ dg.start.val ∧ dg.start.val ≤ dg.end.val ∧ dg.end.val ≤ dg.packet.length
  · have hc1 : (((fixed > UScalar.cast .Usize dg.start) ||
        (UScalar.cast .Usize dg.start > UScalar.cast .Usize dg.end)) ||
        (UScalar.cast .Usize dg.end > Slice.len dg.packet)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show ¬ (UScalar.cast .Usize dg.start).val < fixed.val; rw [hst]; omega
      · show ¬ (UScalar.cast .Usize dg.end).val < (UScalar.cast .Usize dg.start).val; rw [hst, hen]; omega
      · show ¬ (Slice.len dg.packet).val < (UScalar.cast .Usize dg.end).val; rw [hen, hpl]; omega
    obtain ⟨d, hd, hdv, -⟩ := ok_of_spec'
      (Usize.sub_spec (x := UScalar.cast .Usize dg.end) (y := fixed) (by rw [hen]; omega))
    rw [hen] at hdv
    by_cases h2 : dg.end.val - fixed.val ≤ 65535
    · have hc2 : ¬ (d > LENGTH6_MAX) := by
        simp only [gt_iff_lt, not_lt]; show d.val ≤ LENGTH6_MAX.val; omega
      obtain ⟨o, ho, hov, -⟩ := ok_of_spec'
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
          ({ start := fixed, «end» := UScalar.cast .Usize dg.start } : core.ops.range.Range Usize)
          dg.packet (by show fixed.val ≤ _; rw [hst]; exact h1.1)
          (by show _ ≤ dg.packet.length; rw [hst]; omega))
      refine ⟨o, ?_, ?_⟩
      · unfold options_in
        rw [octet0_spec, bind_ok, hz, bind_ok, hfx, bind_ok]
        simp only [lift, bind_ok, hc1, Bool.false_eq_true, ↓reduceIte, hd, hc2]
        exact ho
      · rw [hov]
        simp only []
        rw [← hfv]
        simp only [h1.1, h1.2.1, h1.2.2, h2, and_self, ↓reduceIte, List.slice, hst]
    · have hc2 : d > LENGTH6_MAX := by
        show LENGTH6_MAX.val < d.val; omega
      obtain ⟨o, ho, hov, -⟩ := ok_of_spec'
        (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
          ({ «end» := 0#usize } : core.ops.range.RangeTo Usize) dg.packet (by simp))
      refine ⟨o, ?_, ?_⟩
      · unfold options_in
        rw [octet0_spec, bind_ok, hz, bind_ok, hfx, bind_ok]
        simp only [lift, bind_ok, hc1, Bool.false_eq_true, ↓reduceIte, hd, hc2]
        exact ho
      · rw [hov]
        simp only []
        rw [← hfv]
        simp only [h2, and_false, ↓reduceIte]
        simp [List.slice]
  · have hc1 : (((fixed > UScalar.cast .Usize dg.start) ||
        (UScalar.cast .Usize dg.start > UScalar.cast .Usize dg.end)) ||
        (UScalar.cast .Usize dg.end > Slice.len dg.packet)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      by_contra hn
      simp only [not_or] at hn
      apply h1
      have ha : ¬ (UScalar.cast .Usize dg.start).val < fixed.val := hn.1.1
      have hb : ¬ (UScalar.cast .Usize dg.end).val < (UScalar.cast .Usize dg.start).val := hn.1.2
      have hc : ¬ (Slice.len dg.packet).val < (UScalar.cast .Usize dg.end).val := hn.2
      rw [hst] at ha hb; rw [hen] at hb hc; rw [hpl] at hc; omega
    obtain ⟨o, ho, hov, -⟩ := ok_of_spec'
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        ({ «end» := 0#usize } : core.ops.range.RangeTo Usize) dg.packet (by simp))
    refine ⟨o, ?_, ?_⟩
    · unfold options_in
      rw [octet0_spec, bind_ok, hz, bind_ok, hfx, bind_ok]
      simp only [lift, bind_ok, hc1, ↓reduceIte]
      exact ho
    · rw [hov]
      simp only []
      rw [← hfv]
      have hnot : ¬ (fixed.val ≤ dg.start.val ∧ dg.start.val ≤ dg.end.val ∧
          dg.end.val ≤ dg.packet.length ∧ dg.end.val - fixed.val ≤ 65535) :=
        fun ⟨a, b, c, _⟩ => h1 ⟨a, b, c⟩
      simp only [hnot, ↓reduceIte]
      simp [List.slice]

/-- Whether IP took a datagram only for the host's address acquisition. -/
theorem acquiring_false {x : fictionet_interface_datagrams.Specific} (h : x ≠ .Acquiring) :
    acquiring x = ok false := by
  cases x <;> first | rfl | exact absurd rfl h

/-- A header read from a prefix of at least eight octets is the header of
the whole. -/
theorem parseHeader_take (l : List UInt8) (n : Nat) (h : 8 ≤ n) :
    Udp.parseHeader (l.take n) = Udp.parseHeader l := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
  rcases l with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [Udp.parseHeader, List.take_succ_cons, show k + 8 = (k + 7) + 1 by omega,
      show k + 7 = (k + 6) + 1 by omega, show k + 6 = (k + 5) + 1 by omega,
      show k + 5 = (k + 4) + 1 by omega, show k + 4 = (k + 3) + 1 by omega,
      show k + 3 = (k + 2) + 1 by omega, show k + 2 = (k + 1) + 1 by omega]

/-- `checksummed` reads the Checksum field the header parse reads: `Checked`
exactly when it is not zero. -/
theorem checksummed_spec (o : Slice U8) (H : Udp.Header)
    (hp : Udp.parseHeader (octs o.val) = some H) :
    ∃ c, checksummed o = ok c ∧ (c = .Checked ↔ H.checksum ≠ 0) := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, ho⟩ :
      ∃ b0 b1 b2 b3 b4 b5 b6 b7 rest, o.val = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest := by
    rcases hv : o.val with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ |
      ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩ <;> rw [hv] at hp <;> simp [Udp.parseHeader] at hp
    exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  rw [ho] at hp
  · simp only [List.map_cons, Udp.parseHeader, Option.some.injEq] at hp
    subst hp
    have hl : 7 < o.length := by
      show 7 < o.val.length
      rw [ho]; simp
    obtain ⟨x6, hx6, hx6v⟩ := ok_of_spec' (Slice.index_usize_spec o 6#usize (by scalar_tac))
    obtain ⟨x7, hx7, hx7v⟩ := ok_of_spec' (Slice.index_usize_spec o 7#usize (by scalar_tac))
    simp [ho] at hx6v hx7v
    rw [hx6v] at hx6
    rw [hx7v] at hx7
    have hb : Udp.be16 ⟨b6.bv⟩ ⟨b7.bv⟩ = b6.val * 256 + b7.val := be16_val b6 b7
    unfold checksummed
    simp only [hx6, hx7, bind_ok]
    by_cases hz : b6 = 0#u8 ∧ b7 = 0#u8
    · obtain ⟨h6, h7⟩ := hz
      refine ⟨.Absent, by simp [h6, h7], ?_⟩
      show Checksummed.Absent = .Checked ↔ Udp.be16 ⟨b6.bv⟩ ⟨b7.bv⟩ ≠ 0
      rw [hb, h6, h7]
      simp
    · refine ⟨.Checked, by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hz)], ?_⟩
      simp only [hb, true_iff]
      intro e
      apply hz
      have h6 : b6.val = 0 := by omega
      have h7 : b7.val = 0 := by omega
      exact ⟨UScalar.eq_of_val_eq h6, UScalar.eq_of_val_eq h7⟩

end UdpLayerRfc
