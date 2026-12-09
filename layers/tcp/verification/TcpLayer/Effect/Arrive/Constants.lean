import FictionetLayerTcp
import Library

/-! # The constants of `arrive.rs`: the TCP header flag bits, the timestamp option length and the
timestamp idle limit

Each constant has two lemmas: `C_eq` states its value as the translation
writes it, and `C_val` its value as a number. These are the only proofs that
unfold the constants; a change to a value in the Rust code changes this file
and the proofs that use the number.
-/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace fictionet_layer_tcp

/-- Testing a single TCP flag mask reads its bit in the native flags byte. -/
theorem arrive.flag_mask_testBit (f mask : U8) (k : Nat)
    (hm : mask.val = 2 ^ k) :
    ((f &&& mask) != 0#u8) = f.val.testBit k := by
  have hval : (f &&& mask).val = if f.val.testBit k then 2 ^ k else 0 := by
    rw [UScalar.val_and, hm, Nat.and_two_pow]
    cases f.val.testBit k <;> simp
  cases hb : f.val.testBit k with
  | true =>
    rw [hb] at hval
    simp only [↓reduceIte] at hval
    apply bne_iff_ne.mpr
    intro heq
    have hv := congrArg UScalar.val heq
    rw [hval] at hv
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    change 2 ^ k = 0 at hv
    omega
  | false =>
    rw [hb] at hval
    simp only [Bool.false_eq_true, ↓reduceIte] at hval
    apply bne_eq_false_iff_eq.mpr
    exact UScalar.eq_of_val_eq hval

theorem arrive.FIN_eq : arrive.FIN = 1#u8 := by unfold arrive.FIN; rfl

theorem arrive.FIN_val : arrive.FIN.val = 1 := by rw [arrive.FIN_eq]; rfl

theorem arrive.SYN_eq : arrive.SYN = 2#u8 := by unfold arrive.SYN; rfl

theorem arrive.SYN_val : arrive.SYN.val = 2 := by rw [arrive.SYN_eq]; rfl

theorem arrive.RST_eq : arrive.RST = 4#u8 := by unfold arrive.RST; rfl

theorem arrive.RST_val : arrive.RST.val = 4 := by rw [arrive.RST_eq]; rfl

theorem arrive.PSH_eq : arrive.PSH = 8#u8 := by unfold arrive.PSH; rfl

theorem arrive.PSH_val : arrive.PSH.val = 8 := by rw [arrive.PSH_eq]; rfl

theorem arrive.ACK_eq : arrive.ACK = 16#u8 := by unfold arrive.ACK; rfl

theorem arrive.ACK_val : arrive.ACK.val = 16 := by rw [arrive.ACK_eq]; rfl

theorem arrive.URG_eq : arrive.URG = 32#u8 := by unfold arrive.URG; rfl

theorem arrive.URG_val : arrive.URG.val = 32 := by rw [arrive.URG_eq]; rfl

theorem arrive.ECE_eq : arrive.ECE = 64#u8 := by unfold arrive.ECE; rfl

theorem arrive.ECE_val : arrive.ECE.val = 64 := by rw [arrive.ECE_eq]; rfl

theorem arrive.CWR_eq : arrive.CWR = 128#u8 := by unfold arrive.CWR; rfl

theorem arrive.CWR_val : arrive.CWR.val = 128 := by rw [arrive.CWR_eq]; rfl

theorem arrive.TIMESTAMPS_LEN_eq : arrive.TIMESTAMPS_LEN = 12#u64 := by unfold arrive.TIMESTAMPS_LEN; rfl

theorem arrive.TIMESTAMPS_LEN_val : arrive.TIMESTAMPS_LEN.val = 12 := by rw [arrive.TIMESTAMPS_LEN_eq]; rfl

/-- The idle time after which TS.Recent may be replaced by an older TSval
(RFC 7323 section 5.5): 24 days in milliseconds. -/
theorem arrive.TS_IDLE_LIMIT_MS_eq : arrive.TS_IDLE_LIMIT_MS = Result.ok 2073600000#u64 := by
  unfold arrive.TS_IDLE_LIMIT_MS
  have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  obtain ⟨a, ha, hav⟩ :=
    Library.ok_of_spec (UScalar.mul_spec (x := 24#u64) (y := 24#u64) (by rw [hmax]; decide))
  have ha_eq : a = 576#u64 := UScalar.eq_of_val_eq (by rw [hav]; decide)
  subst ha_eq
  obtain ⟨b, hb, hbv⟩ :=
    Library.ok_of_spec (UScalar.mul_spec (x := 576#u64) (y := 60#u64) (by rw [hmax]; decide))
  have hb_eq : b = 34560#u64 := UScalar.eq_of_val_eq (by rw [hbv]; decide)
  subst hb_eq
  obtain ⟨c, hc, hcv⟩ :=
    Library.ok_of_spec (UScalar.mul_spec (x := 34560#u64) (y := 60#u64) (by rw [hmax]; decide))
  have hc_eq : c = 2073600#u64 := UScalar.eq_of_val_eq (by rw [hcv]; decide)
  subst hc_eq
  obtain ⟨d, hd, hdv⟩ :=
    Library.ok_of_spec (UScalar.mul_spec (x := 2073600#u64) (y := 1000#u64) (by rw [hmax]; decide))
  have hd_eq : d = 2073600000#u64 := UScalar.eq_of_val_eq (by rw [hdv]; decide)
  subst hd_eq
  rw [ha, bind_ok, hb, bind_ok, hc, bind_ok, hd]

theorem arrive.TS_IDLE_LIMIT_MS_val (lim : U64) (h : arrive.TS_IDLE_LIMIT_MS = Result.ok lim) :
    lim.val = 2073600000 := by
  rw [arrive.TS_IDLE_LIMIT_MS_eq] at h
  rw [← Library.ok_inj h]; rfl

theorem arrive.ack_mask_iff (f : U8) : (f &&& arrive.ACK) ≠ 0#u8 ↔ f.val.testBit 4 = true := by
  rw [← bne_iff_ne, arrive.flag_mask_testBit f arrive.ACK 4 (by simp [arrive.ACK_eq])]

end fictionet_layer_tcp
