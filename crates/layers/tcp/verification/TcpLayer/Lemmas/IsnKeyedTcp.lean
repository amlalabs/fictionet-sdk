import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff

/-!
# The ISN rules of `tcpLocalConfigOf`

RFC 9293 §3.4.1: the ISN generator is a clock M that counts 250 per
millisecond (MUST-8) plus F(), a keyed function of the connection's
identifying parameters (MUST-9). For `tcpLocalConfigOf`:

* `isnClockOk_tcp`: its clock `fun t => 250 * t` meets `IsnClockOk`;
* `isnKeyedOk_tcp`: its F() (`tcpIsnOffset`, SipHash-2-4 of the 4-tuple
  under the secret key) meets `IsnKeyedOk`: the clock does not read the key,
  and F() changes with the key and with the 4-tuple.

Moved here from the timer emit files so that other steps read them without
importing those proofs.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitActive

private theorem key_word_oneKey_zero :
    fictionet_core.siphash.key_word oneKey 0#usize = ok 1#u64 := by
  have hnb : 32 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
  have h0u : (0#usize : Usize).val = 0 := rfl
  have h1u : (1#usize : Usize).val = 1 := rfl
  have h2u : (2#usize : Usize).val = 2 := rfl
  have h3u : (3#usize : Usize).val = 3 := rfl
  have h4u : (4#usize : Usize).val = 4 := rfl
  have h5u : (5#usize : Usize).val = 5 := rfl
  have h6u : (6#usize : Usize).val = 6 := rfl
  have h7u : (7#usize : Usize).val = 7 := rfl
  have hone_el : ∀ k : Fin 32, 1 ≤ k.val → oneKey.val[k.val]'(by show k.val < 32; exact k.isLt) = 0#u8 := by decide
  have hidx0 : Array.index_usize oneKey 0#usize = ok 1#u8 := by
    obtain ⟨v, hv, hveq⟩ := ok_of_spec (Array.index_usize_spec oneKey 0#usize (by decide))
    rw [hv, hveq]; rfl
  have hidx_pos : ∀ (i : Usize), 1 ≤ i.val → i.val < 32 → Array.index_usize oneKey i = ok 0#u8 := by
    intro i h1 h2
    obtain ⟨v, hv, hveq⟩ := ok_of_spec (Array.index_usize_spec oneKey i (by simpa using h2))
    rw [hv, hveq]
    exact congrArg ok (hone_el ⟨i.val, h2⟩ h1)
  have hstep : ∀ (k : Usize), 1 ≤ k.val → k.val ≤ 7 → ∃ i : Usize, 0#usize + k = ok i ∧ i.val = k.val := by
    intro k hk1 hk7
    obtain ⟨i, hi, _⟩ := ok_of_spec (UScalar.add_spec (x := 0#usize) (y := k) (by
      simp only [UScalar.max, UScalarTy.numBits]; omega))
    have hiv := add_ok 0#usize k i hi
    exact ⟨i, hi, by simpa using hiv⟩
  unfold fictionet_core.siphash.key_word
  rw [hidx0, bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := hstep 1#usize (by decide) (by decide)
  rw [hi1, bind_ok, hidx_pos i1 (by omega) (by omega), bind_ok]
  obtain ⟨i3, hi3, hi3v⟩ := hstep 2#usize (by decide) (by decide)
  rw [hi3, bind_ok, hidx_pos i3 (by omega) (by omega), bind_ok]
  obtain ⟨i5, hi5, hi5v⟩ := hstep 3#usize (by decide) (by decide)
  rw [hi5, bind_ok, hidx_pos i5 (by omega) (by omega), bind_ok]
  obtain ⟨i7, hi7, hi7v⟩ := hstep 4#usize (by decide) (by decide)
  rw [hi7, bind_ok, hidx_pos i7 (by omega) (by omega), bind_ok]
  obtain ⟨i9, hi9, hi9v⟩ := hstep 5#usize (by decide) (by decide)
  rw [hi9, bind_ok, hidx_pos i9 (by omega) (by omega), bind_ok]
  obtain ⟨i11, hi11, hi11v⟩ := hstep 6#usize (by decide) (by decide)
  rw [hi11, bind_ok, hidx_pos i11 (by omega) (by omega), bind_ok]
  obtain ⟨i13, hi13, hi13v⟩ := hstep 7#usize (by decide) (by decide)
  rw [hi13, bind_ok, hidx_pos i13 (by omega) (by omega), bind_ok]
  rfl

private theorem fold_key_oneKey : fictionet_core.siphash.fold_key oneKey = ok (1#u64, 0#u64) := by
  unfold fictionet_core.siphash.fold_key
  rw [key_word_oneKey_zero, bind_ok,
    key_word_oneKey_pos 8#usize (by decide) (by decide), bind_ok,
    key_word_oneKey_pos 16#usize (by decide) (by decide), bind_ok,
    key_word_oneKey_pos 24#usize (by decide) (by decide), bind_ok]
  simp only [lift, bind_ok]
  rfl

private theorem isn_hash_v4_zero_eval (key : Std.Array U8 32#usize) (k0 k1 : U64)
    (hfold : fictionet_core.siphash.fold_key key = ok (k0, k1))
    (lp : U16) {lpLo lpHi8 : U8} {lpHi : U16}
    (hlp_lo : UScalar.cast .U8 lp = lpLo) (hlp_hi : lp >>> 8#i32 = ok lpHi)
    (hhi_cast : UScalar.cast .U8 lpHi = lpHi8) :
    let z4 : Std.Array U8 4#usize := Std.Array.make 4#usize [0#u8, 0#u8, 0#u8, 0#u8]
    let a0 : fictionet_core.addresses.Address := .V4 z4
    let m0 := core.num.U64.from_le_bytes
      (Std.Array.make 8#usize [fictionet_core.endpoints.DOMAIN_ISN, 4#u8, 0#u8, 0#u8, 0#u8, 0#u8, lpLo, lpHi8])
    let m1 := core.num.U64.from_le_bytes
      (Std.Array.make 8#usize [4#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 15#u8])
    fictionet_core.endpoints.isn_hash key a0 lp a0 0#u16 =
      ok (UScalar.cast .U32 (sipHash24_2blocksPure k0 k1 m0 m1)) := by
  dsimp only
  unfold fictionet_core.endpoints.isn_hash fictionet_core.endpoints.endpoint_4tuple_hash
  rw [hfold, bind_ok]
  have hz4 : ∀ k : Fin 4, (Std.Array.make 4#usize [0#u8, 0#u8, 0#u8, 0#u8]).val[k.val]'(by show k.val < 4; exact k.isLt) = 0#u8 := by decide
  have hidx4 : ∀ (i : Usize), i.val < 4 →
      Array.index_usize (Std.Array.make 4#usize [0#u8, 0#u8, 0#u8, 0#u8]) i = ok 0#u8 := by
    intro i hi
    obtain ⟨v, hv, hveq⟩ := ok_of_spec
      (Array.index_usize_spec (Std.Array.make 4#usize [0#u8, 0#u8, 0#u8, 0#u8]) i (by simpa using hi))
    rw [hv, hveq]
    exact congrArg ok (hz4 ⟨i.val, hi⟩)
  have hshr0 : (0#u16 >>> 8#i32) = ok 0#u16 := rfl
  simp only [hidx4 0#usize (by decide), hidx4 1#usize (by decide),
    hidx4 2#usize (by decide), hidx4 3#usize (by decide),
    hlp_lo, hlp_hi, hhi_cast, hshr0, lift, bind_ok, siphash24_2blocks_eq]
  rfl

/-- **100% unconditional `IsnKeyedOk` for `tcpLocalConfigOf`** (RFC 9293 §3.4.1 / RFC 6528):
the ISN clock `fun t => 250 * t` is key-independent, and SipHash-2-4 ISN offsets depend
nontrivially on both the 32-byte secret key and the connection 4-tuple. -/
theorem isnKeyedOk_tcp (receiveBytes : Usize) :
    IsnKeyedOk (tcpLocalConfigOf receiveBytes deviceMtu) := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · refine ⟨zeroKey, oneKey, .ipv4 0#32 0#32, 0, 0, ?_⟩
    have h0 := isn_hash_v4_zero_eval zeroKey 0#u64 0#u64 fold_key_zeroKey 0#u16 (lpLo := 0#u8) (lpHi := 0#u16) (lpHi8 := 0#u8) rfl rfl rfl
    have h1 := isn_hash_v4_zero_eval oneKey 1#u64 0#u64 fold_key_oneKey 0#u16 (lpLo := 0#u8) (lpHi := 0#u16) (lpHi8 := 0#u8) rfl rfl rfl
    dsimp only at h0 h1
    rw [← tcpCoreAddrOf_v4_zero] at h0 h1
    have he0 := tcpIsnOffset_eq_of_ok zeroKey 0 _ h0
    have he1 := tcpIsnOffset_eq_of_ok oneKey 0 _ h1
    change tcpIsnOffset zeroKey (.ipv4 0#32 0#32) 0 0 ≠ tcpIsnOffset oneKey (.ipv4 0#32 0#32) 0 0
    rw [he0, he1]
    intro hval
    have hbv : (UScalar.cast .U32 (sipHash24_2blocksPure 0#u64 0#u64 _ _)).bv =
        (UScalar.cast .U32 (sipHash24_2blocksPure 1#u64 0#u64 _ _)).bv :=
      congrArg UScalar.bv (UScalar.eq_of_val_eq hval)
    change (sipHash24_2blocksPure 0#u64 0#u64 _ _).bv.setWidth 32 =
      (sipHash24_2blocksPure 1#u64 0#u64 _ _).bv.setWidth 32 at hbv
    rw [sipHash24_2blocksPure_bv, sipHash24_2blocksPure_bv, m0_bv_eq, m1_bv_eq] at hbv
    exact siphash_isn_key_ne hbv
  · refine ⟨zeroKey, .ipv4 0#32 0#32, .ipv4 0#32 0#32, 0, 0, 1, 0, by decide, ?_⟩
    have h0 := isn_hash_v4_zero_eval zeroKey 0#u64 0#u64 fold_key_zeroKey 0#u16 (lpLo := 0#u8) (lpHi := 0#u16) (lpHi8 := 0#u8) rfl rfl rfl
    have h1 := isn_hash_v4_zero_eval zeroKey 0#u64 0#u64 fold_key_zeroKey 1#u16 (lpLo := 1#u8) (lpHi := 0#u16) (lpHi8 := 0#u8) rfl rfl rfl
    dsimp only at h0 h1
    rw [← tcpCoreAddrOf_v4_zero] at h0 h1
    have he0 := tcpIsnOffset_eq_of_ok zeroKey 0 _ h0
    have he1 := tcpIsnOffset_eq_of_ok zeroKey 1 _ h1
    change tcpIsnOffset zeroKey (.ipv4 0#32 0#32) 0 0 ≠ tcpIsnOffset zeroKey (.ipv4 0#32 0#32) 1 0
    rw [he0, he1]
    intro hval
    have hbv : (UScalar.cast .U32 (sipHash24_2blocksPure 0#u64 0#u64 _ _)).bv =
        (UScalar.cast .U32 (sipHash24_2blocksPure 0#u64 0#u64 _ _)).bv :=
      congrArg UScalar.bv (UScalar.eq_of_val_eq hval)
    change (sipHash24_2blocksPure 0#u64 0#u64 _ _).bv.setWidth 32 =
      (sipHash24_2blocksPure 0#u64 0#u64 _ _).bv.setWidth 32 at hbv
    rw [sipHash24_2blocksPure_bv, sipHash24_2blocksPure_bv, m0_bv_eq, m0'_bv_eq, m1_bv_eq] at hbv
    exact siphash_isn_port_ne hbv

#print axioms isnKeyedOk_tcp

end TcpLayerTopTimersRowEmitActive

namespace TcpLayerTopTimersRowEmitResidual

/-- **100% unconditional `IsnClockOk`** for `tcpLocalConfigOf`'s 250 counts/ms ISN clock. -/
theorem isnClockOk_tcp (rb : Usize) (key : Std.Array U8 32#usize) :
    IsnClockOk (tcpLocalConfigOf rb deviceMtu key).isnClock 0 := by
  refine ⟨by decide, fun t₁ t₂ h => ?_, fun t₁ t₂ h => ?_⟩
  · change 250 * t₁ < 250 * t₂; omega
  · change let counts := 250 * t₂ - 250 * t₁
      let ideal := isnCountsPerMs * (t₂ - t₁)
      counts * 1000000 ≤ ideal * 1000000 + 1000000 + 0 * ideal ∧
      ideal * 1000000 ≤ counts * 1000000 + 1000000 + 0 * ideal
    have hrate : isnCountsPerMs = 250 := rfl
    have heq : 250 * t₂ - 250 * t₁ = 250 * (t₂ - t₁) := by omega
    rw [hrate]; dsimp only; rw [heq]; omega

#print axioms isnClockOk_tcp

end TcpLayerTopTimersRowEmitResidual
