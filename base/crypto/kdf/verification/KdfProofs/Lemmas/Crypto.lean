module

public import KdfProofs.Lemmas.Crypto.HmacAndHkdf
import all FictionetKdf.Groups.SshKeyUse_letter
import all FictionetKdf.Groups.TLS13_PREFIX
import all FictionetKdf.Groups.expand_label
import all FictionetKdf.Groups.octet
import all FictionetKdf.Groups.ssh_key_loop_body
import all FictionetKdf.Groups.xor_nonce_loop_body

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core

namespace CryptoProofs

open CryptoSpec
variable {Hty σ : Type}

/-! ## HKDF-Expand-Label -/

section ExpandLabel

variable {inst : fictionet_kdf.IncrementalHash Hty σ} {I : CryptoSpec.IncrementalHash σ} {H : HashFn}

theorem set_after (P : List U8) (m a : Nat) (ha : P.length = a) (hm : 0 < m) (x : U8) :
    (P ++ List.replicate m 0#u8).set a x = (P ++ [x]) ++ List.replicate (m - 1) 0#u8 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [List.set_append_right _ _ (by omega), ha, Nat.sub_self, List.replicate_succ,
    List.set_cons_zero]
  simp

theorem put_after (P src : List U8) (m a : Nat) (ha : P.length = a) :
    (P ++ List.replicate m 0#u8).take a ++ src ++
        (P ++ List.replicate m 0#u8).drop (a + src.length) =
      (P ++ src) ++ List.replicate (m - src.length) 0#u8 := by
  rw [← ha, List.take_left' rfl, drop_after, List.drop_replicate]

theorem tls13_prefix_val : fictionet_kdf.TLS13_PREFIX.val = tls13Prefix := by
  simp [fictionet_kdf.TLS13_PREFIX, tls13Prefix]; decide

theorem byte_shift (n : Nat) : Wire.byte (n >>> 8) = Wire.byte (n / 256) := by
  rw [Nat.shiftRight_eq_div_pow]

/-- `expand_label`: HKDF-Expand-Label(Secret, Label, Context, Length) with
Length the output's (RFC 8446 7.1), refused outside HkdfLabel's bounds and
HKDF-Expand's. -/
theorem expand_label_spec (h : HashHyp inst I H) (secret label context out : Slice U8)
    (hs : secret.val.length ≤ sliceMax) :
    fictionet_kdf.expand_label inst secret label context out ⦃ r =>
      Answers (ExpandLabelOk H label.val context.val out.val.length)
        (expandLabel H secret.val label.val context.val out.val.length) r ⦄ := by
  have hbits : 8 < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> decide
  unfold fictionet_kdf.expand_label
  step*
  · simp only [Answers, ExpandLabelOk, HkdfLabelOk]; scalar_tac
  · simp only [Answers, ExpandLabelOk, HkdfLabelOk]; scalar_tac
  · simp only [Answers, ExpandLabelOk, HkdfLabelOk]; scalar_tac
  · simp only [Answers, ExpandLabelOk, HkdfLabelOk]; scalar_tac
  · have := sliceMax_ge
    scalar_tac
  · rename_i hne h249 h255 h65535 _
    have hl1 : 1 ≤ label.val.length := by scalar_tac
    have hl2 : label.val.length ≤ 249 := by scalar_tac
    have hc : context.val.length ≤ 255 := by scalar_tac
    have hn : out.val.length < 2 ^ 16 := by scalar_tac
    have hlabel : HkdfLabelOk label.val context.val out.val.length := ⟨hl1, hl2, hc, hn⟩
    have hpre := tls13_prefix_val
    have hplen : tls13Prefix.length = 6 := rfl
    have e1 : info1.val = [i5] ++ List.replicate 513 0#u8 := by
      rw [info1_post, Array.set_val_eq, Array.repeat_val]
      have := set_after [] 514 0 rfl (by decide) i5
      rw [List.nil_append, List.nil_append] at this
      exact this
    have e2 : info2.val = [i5, i7] ++ List.replicate 512 0#u8 := by
      rw [info2_post, Array.set_val_eq, e1]
      exact set_after [i5] 513 1 rfl (by decide) i7
    have e3 : info3.val = [i5, i7, i11] ++ List.replicate 511 0#u8 := by
      rw [info3_post, Array.set_val_eq, e2]
      exact set_after [i5, i7] 512 2 rfl (by decide) i11
    have hs2v : s2.val = tls13Prefix := by rw [s2_post, Array.val_to_slice, hpre]
    have e4 : s3.val = ([i5, i7, i11] ++ tls13Prefix) ++ List.replicate 505 0#u8 := by
      rw [s3_post, s1_post, e3, hs2v, put_after _ _ _ 3 rfl, hplen]
    have e5 : s4.val = ([i5, i7, i11] ++ tls13Prefix) ++ List.replicate 505 0#u8 := by
      rw [s4_post, to_slice_mut_back_post, Array.from_slice_val _ _ (by
        rw [e4]; simp only [List.length_append, List.length_replicate, List.length_cons,
          List.length_nil, hplen]; rfl), e4]
    have e6 : s5.val = ([i5, i7, i11] ++ tls13Prefix ++ label.val) ++
        List.replicate (505 - label.val.length) 0#u8 := by
      rw [s5_post, e5, put_after _ _ _ 9 (by
        simp only [List.length_append, List.length_cons, List.length_nil, hplen])]
    have e7 : info6.val = ([i5, i7, i11] ++ tls13Prefix ++ label.val ++ [i14]) ++
        List.replicate (505 - label.val.length - 1) 0#u8 := by
      rw [info6_post, Array.set_val_eq, to_slice_mut_back1_post,
        Array.from_slice_val _ _ (by
          rw [e6]; simp only [List.length_append, List.length_replicate, List.length_cons,
            List.length_nil, hplen]; scalar_tac), e6]
      exact set_after _ _ _ (by
        simp only [List.length_append, List.length_cons, List.length_nil, hplen, at_post,
          Slice.len_val, Slice.length]) (by omega) i14
    have e8 : s7.val = ([i5, i7, i11] ++ tls13Prefix ++ label.val ++ [i14] ++ context.val) ++
        List.replicate (505 - label.val.length - 1 - context.val.length) 0#u8 := by
      rw [s7_post, s6_post, e7, put_after _ _ _ _ (by
        simp only [List.length_append, List.length_cons, List.length_nil, hplen, i15_post,
          at_post, Slice.len_val, Slice.length])]
    have e9 : s8.val = [i5, i7, i11] ++ tls13Prefix ++ label.val ++ [i14] ++ context.val := by
      rw [s8_post, Array.val_to_slice, to_slice_mut_back2_post,
        Array.from_slice_val _ _ (by
          rw [e8]; simp only [List.length_append, List.length_replicate, List.length_cons,
            List.length_nil, hplen]; scalar_tac), e8, slice_zero]
      exact List.take_left' (by
        simp only [List.length_append, List.length_cons, List.length_nil, hplen, i17_post,
          i15_post, at_post, Slice.len_val, Slice.length])
    have hlab : s8.val = hkdfLabel label.val context.val out.val.length := by
      rw [e9, i5_post, i7_post, i11_post, i14_post, cast_u8, cast_u8, cast_u8, cast_u8, i4_post,
        i10_post]
      simp only [hkdfLabel, Slice.len_val, Slice.length, hplen, Wire.beBytes, s_post,
        Array.length_to_slice]
      rw [byte_shift]
      simp [List.append_assoc]
    obtain ⟨hr1, hr2⟩ := r_post
    rw [hlab] at hr1
    refine ⟨fun hok => ?_, fun hnok => hr2 (fun hx => hnok ⟨hlabel, hx⟩)⟩
    obtain ⟨a, b⟩ := hr1 hok.2
    exact ⟨a, by rw [b]; rfl⟩

end ExpandLabel

attribute [step] expand_label_spec

/-! ## The nonce -/

theorem xorNonce_getElem (iv : Wire.Bytes) (n i : Nat) (h : i < iv.length) :
    (xorNonce iv n)[i]'(by simp [length_xorNonce, h]) =
      iv[i] ^^^ Wire.byte (n / 256 ^ (iv.length - 1 - i)) := by
  have hb : (Wire.beBytes iv.length n)[i]'(by simp [h]) =
      Wire.byte (n / 256 ^ (iv.length - 1 - i)) := by
    have := Wire.beBytes_getElem? iv.length n i h
    rw [List.getElem?_eq_getElem (by simp [h])] at this
    exact Option.some.inj this
  have hx : ∀ (a b : Wire.Bytes) (i : Nat) (ha : i < a.length) (hb : i < b.length),
      (xorBytes a b)[i]'(by simp; omega) = a[i] ^^^ b[i] := by
    intro a b
    induction a generalizing b with
    | nil => intro i ha; simp at ha
    | cons x xs ih =>
      intro i ha hb
      cases b with
      | nil => simp at hb
      | cons y ys =>
        cases i with
        | zero => simp [xorBytes, byte_xor]
        | succ i =>
          simp only [xorBytes, List.getElem_cons_succ]
          exact ih ys i (by simpa using ha) (by simpa using hb)
  simp only [xorNonce]
  rw [hx _ _ i (by simp [h]) h, hb]
  apply UScalar.eq_of_val_eq
  simp [Nat.xor_comm]

/-- The octet of `n` at `from_right` octets from the right: zero past the
eighth. -/
theorem octet_eq (n : U64) (k : Nat) (hk : 8 ≤ k) : Wire.byte (n.val / 256 ^ k) = 0#u8 := by
  have : n.val / 256 ^ k = 0 := by
    apply Nat.div_eq_of_lt
    have h1 : n.val < 2 ^ 64 := by scalar_tac
    have h2 : 2 ^ 64 ≤ 256 ^ k := by
      calc 2 ^ 64 = 256 ^ 8 := by norm_num
        _ ≤ 256 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  rw [this]; decide

theorem cast_u8_of {ty : UScalarTy} (x : UScalar ty) : UScalar.cast .U8 x = Wire.byte x.val := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, Wire.byte_val]
  simp

theorem shift_div (x k : Nat) : x >>> (8 * k) = x / 256 ^ k := by
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]

/-- Writing element `i` of `X` over a list whose first `i` elements are
already `X`'s. -/
theorem set_take_step {α : Type} (X Y : List α) (i : Nat) (hX : i < X.length)
    (hY : i < Y.length) :
    (X.take i ++ Y.drop i).set i X[i] = X.take (i + 1) ++ Y.drop (i + 1) := by
  have hl : (X.take i).length = i := by simp; omega
  rw [List.set_append_right _ _ (by omega), hl, Nat.sub_self,
    List.drop_eq_getElem_cons hY, List.set_cons_zero, List.take_succ_eq_append_getElem hX]
  simp only [List.append_assoc, List.singleton_append]

/-- `octet`: the octet of `n` that is `from_right` octets from the right. -/
theorem octet_spec (n : U64) (fr : Usize) :
    fictionet_kdf.octet n fr ⦃ o => o = Wire.byte (n.val / 256 ^ fr.val) ⦄ := by
  unfold fictionet_kdf.octet
  split
  · rename_i h8
    have h8' : fr.val < 8 := (UScalar.lt_equiv _ _).mp h8
    step as ⟨s, hs⟩
    step as ⟨x, hx, hx'⟩
    simp only [cast_u8_of, hx, hs, shift_div]
  · rename_i h8
    have h8' : ¬ fr.val < 8 := fun x => h8 ((UScalar.lt_equiv _ _).mpr x)
    simp only [WP.spec_ok]
    exact (octet_eq n _ (by omega)).symm

attribute [step] octet_spec

/-- `xor_nonce`'s loop. -/
theorem xor_nonce_loop_spec (iv : Slice U8) (n : U64) (out0 : List U8)
    (hlen : out0.length = iv.val.length) (p : Slice U8 × Usize)
    (hp : p.2.val ≤ iv.val.length ∧
      p.1.val = (xorNonce iv.val n.val).take p.2.val ++ out0.drop p.2.val) :
    fictionet_kdf.xor_nonce_loop iv n p.1 p.2 ⦃ r => r.val = xorNonce iv.val n.val ⦄ := by
  unfold fictionet_kdf.xor_nonce_loop
  apply loop.spec_decr_nat (fun p => iv.val.length - p.2.val)
    (fun p => p.2.val ≤ iv.val.length ∧
      p.1.val = (xorNonce iv.val n.val).take p.2.val ++ out0.drop p.2.val) _ _ _ ?_ hp
  rintro ⟨out, i⟩ ⟨hi, hout⟩
  dsimp only at hi hout ⊢
  have hxl : (xorNonce iv.val n.val).length = iv.val.length := length_xorNonce _ _
  have hol : out.val.length = iv.val.length := by rw [hout]; simp [hxl]; omega
  simp only [fictionet_kdf.xor_nonce_loop.body]
  split
  · rename_i hlt
    have hlt' : i.val < iv.val.length := by scalar_tac
    have hn := xorNonce_getElem iv.val n.val i.val hlt'
    step* by scalar_tac
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    have hyv : i7 = (xorNonce iv.val n.val)[i.val]'(by omega) := by
      apply UScalar.eq_of_val_eq
      rw [i7_post, hn, i6_post, i2_post, i5_post, i4_post]
      simp
    rw [s_post, Slice.set_val_eq, hout, hyv, i8_post,
      set_take_step _ _ _ (by omega) (by omega)]
  · have hi' : i.val = iv.val.length := by scalar_tac
    simp only [WP.spec_ok]
    rw [hout, hi', List.take_of_length_le (by simp [length_xorNonce]), ← hlen, List.drop_length,
      List.append_nil]

/-- `xor_nonce`: the nonce of `n` and `iv` (RFC 8446 5.3, RFC 9001 5.3). -/
theorem xor_nonce_spec (iv : Slice U8) (n : U64) (out : Slice U8)
    (hlen : out.val.length = iv.val.length) :
    fictionet_kdf.xor_nonce iv n out ⦃ r => r.val = xorNonce iv.val n.val ⦄ := by
  unfold fictionet_kdf.xor_nonce
  exact xor_nonce_loop_spec iv n out.val hlen (out, 0#usize) ⟨by simp, by simp⟩

/-! ## SSH key derivation -/

/-- The spec's name for each derived value. -/
def useOf : fictionet_kdf.SshKeyUse → SshKeyUse
  | .IvClientToServer => .ivClientToServer
  | .IvServerToClient => .ivServerToClient
  | .EncClientToServer => .encClientToServer
  | .EncServerToClient => .encServerToClient
  | .MacClientToServer => .macClientToServer
  | .MacServerToClient => .macServerToClient

/-- `letter`: "A" to "F" (RFC 4253 7.2). -/
theorem letter_spec (u : fictionet_kdf.SshKeyUse) :
    fictionet_kdf.SshKeyUse.letter u ⦃ x => x = (useOf u).letter ⦄ := by
  cases u <;> simp only [fictionet_kdf.SshKeyUse.letter, useOf, SshKeyUse.letter, WP.spec_ok] <;> decide

attribute [step] letter_spec

section Ssh

variable {inst : fictionet_kdf.IncrementalHash Hty σ} {I : CryptoSpec.IncrementalHash σ} {H : HashFn}

/-- K1 | ... | Kj (RFC 4253 7.2), none for `j = 0`. -/
def sshSoFar (H : HashFn) (k h first : Wire.Bytes) (j : Nat) : Wire.Bytes :=
  if j = 0 then [] else sshExtend H k h (j - 1) (H.digest first)

theorem sshSoFar_succ (H : HashFn) (k h first : Wire.Bytes) (j : Nat) :
    sshSoFar H k h first (j + 1) = sshSoFar H k h first j ++
      H.digest (if j = 0 then first else k ++ h ++ sshSoFar H k h first j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [sshSoFar, sshExtend]
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    simp only [sshSoFar, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact sshExtend_succ H k h m _

theorem length_sshSoFar {H : HashFn} (hv : H.Valid) (k h first : Wire.Bytes) (j : Nat) :
    (sshSoFar H k h first j).length = j * H.outLen := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [sshSoFar]
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    simp only [sshSoFar, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      length_sshExtend hv, hv.length_digest, Nat.succ_mul]
    omega

/-- The first `need` octets of K1 | ... | Kj are the key, once `j` blocks
cover it (RFC 4253 7.2). -/
theorem sshKey_soFar {H : HashFn} (hv : H.Valid) (k h : Wire.Bytes) (use : SshKeyUse)
    (sid : Wire.Bytes) (need j : Nat) (hj : need ≤ j * H.outLen) :
    (sshSoFar H k h (k ++ h ++ [use.letter] ++ sid) j).take need = sshKey H k h use sid need := by
  rcases Nat.eq_zero_or_pos need with rfl | hn
  · simp [sshKey]
  · have hj0 : j ≠ 0 := by rintro rfl; simp at hj; omega
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    simp only [sshSoFar, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, sshKey]
    have hl1 : need ≤ (sshExtend H k h m (H.digest (k ++ h ++ [use.letter] ++ sid))).length := by
      rw [length_sshExtend hv, hv.length_digest]; rw [Nat.succ_mul] at hj; omega
    have hl2 : need ≤ (sshExtend H k h (hkdfBlockCount H need - 1)
        (H.digest (k ++ h ++ [use.letter] ++ sid))).length := by
      rw [length_sshExtend hv, hv.length_digest]; exact need_le_sshRounds hv need
    rcases Nat.le_total m (hkdfBlockCount H need - 1) with hm | hm
    · exact prefix_take (sshExtend_prefix H k h _ hm) hl1
    · exact (prefix_take (sshExtend_prefix H k h _ hm) hl2).symm

/-- `ssh_key`'s loop: from `j` blocks of the key to the whole key. -/
theorem ssh_key_loop_spec (hh : HashHyp inst I H) (k h : Slice U8) (u : fictionet_kdf.SshKeyUse)
    (sid : Slice U8) (hk : k.val.length ≤ sliceMax) (hhl : h.val.length ≤ sliceMax)
    (hsid : sid.val.length ≤ sliceMax) (out0 : Wire.Bytes) (hn : out0.length ≤ sliceMax)
    (p : Slice U8 × Array U8 128#usize × Usize)
    (hp : ∃ j, p.2.2.val = min (j * H.outLen) out0.length ∧
      p.1.val = (sshSoFar H k.val h.val (k.val ++ h.val ++ [(useOf u).letter] ++ sid.val) j).take
        p.2.2.val ++ out0.drop p.2.2.val) :
    fictionet_kdf.ssh_key_loop inst k h u sid p.1 p.2.1 p.2.2 ⦃ r =>
      r.val = sshKey H k.val h.val (useOf u) sid.val out0.length ⦄ := by
  have ho := hh.out_spec
  have hs := hh.start_spec'
  have hu := hh.update_spec'
  have hf := hh.finish_spec'
  have hle := hh.out_le
  have hbl := hh.blockLen_le_128
  have hpos := hh.out_pos
  have hlen := hh.valid.length_digest
  set first := k.val ++ h.val ++ [(useOf u).letter] ++ sid.val with hfirst
  unfold fictionet_kdf.ssh_key_loop
  apply loop.spec_decr_nat (fun p => out0.length - p.2.2.val)
    (fun p => ∃ j, p.2.2.val = min (j * H.outLen) out0.length ∧
      p.1.val = (sshSoFar H k.val h.val first j).take p.2.2.val ++ out0.drop p.2.2.val) _ _ _ ?_ hp
  rintro ⟨out, t, done⟩ ⟨j, hdone, hout⟩
  dsimp only at hdone hout ⊢
  have hlenS := length_sshSoFar hh.valid k.val h.val first j
  have houtlen : out.val.length = out0.length := by rw [hout]; simp [hlenS]; omega
  simp only [fictionet_kdf.ssh_key_loop.body]
  split
  · rename_i hlt
    have hlt' : done.val < out0.length := by scalar_tac
    have hjd : done.val = j * H.outLen := by rw [hdone]; exact Nat.min_eq_left (by omega)
    step as ⟨left, hleft⟩
    have hleftv : left.val = out0.length - done.val := by
      rw [hleft, Slice.len_val, Slice.length, houtlen]
    step as ⟨o, hov⟩
    have hmin : ∃ tk : Usize, (if left < o then ok left else ok o : Result Usize) = ok tk ∧
        tk.val = min (out0.length - done.val) H.outLen := by
      split
      · rename_i hc
        have hc' : left.val < o.val := (UScalar.lt_equiv _ _).mp hc
        exact ⟨left, rfl, by omega⟩
      · rename_i hc
        have hc' : ¬ left.val < o.val := fun x => hc ((UScalar.lt_equiv _ _).mpr x)
        exact ⟨o, rfl, by omega⟩
    obtain ⟨tk, htk, htkv⟩ := hmin
    rw [htk]
    simp only [bind_ok]
    step as ⟨st, hst⟩
    step as ⟨st1, hst1⟩
    step as ⟨st2, hst2⟩
    have hS : (sshSoFar H k.val h.val first j).length ≤ sliceMax := by rw [hlenS]; omega
    -- The state after the third part: the letter and session id, or the key so far.
    have hthird : (if done = 0#usize then do
          let i3 ← fictionet_kdf.SshKeyUse.letter u
          let s ← lift (Array.to_slice (Array.make 1#usize [ i3 ]))
          let state4 ← inst.update st2 s
          inst.update state4 sid
        else do
          let s ← core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := done } out
          inst.update st2 s : Result σ) ⦃ st3 =>
        I.finish st3 = H.digest (if j = 0 then first else
          k.val ++ h.val ++ sshSoFar H k.val h.val first j) ⦄ := by
      split
      · rename_i hz
        have hj0 : j = 0 := by
          have : done.val = 0 := by rw [hz]; rfl
          rcases Nat.eq_zero_or_pos j with h0 | h0
          · exact h0
          · have : H.outLen ≤ j * H.outLen := Nat.le_mul_of_pos_left _ h0
            omega
        step as ⟨l, hl⟩
        step as ⟨s, hs⟩
        step as ⟨st4, hst4⟩
        step as ⟨st5, hst5⟩
        have hfits : Fits [k.val, h.val, [(useOf u).letter], sid.val] := by
          intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with hq | hq | hq | hq <;> rw [hq]
          · exact hk
          · exact hhl
          · exact fits_short (by simp)
          · exact hsid
        rw [hst5, hst4, hst2, hst1, hst, hs, Array.val_to_slice, Array.make_val, hl, hfirst]
        simp only [hj0, ↓reduceIte]
        simpa [absorbed, List.append_assoc] using hh.finish_absorbed hfits
      · rename_i hz
        have hj0 : j ≠ 0 := by
          intro h0
          apply hz
          apply UScalar.eq_of_val_eq
          rw [hjd, h0]; simp
        step as ⟨s, hs, hs1⟩
        step as ⟨st4, hst4⟩
        have hsv : s.val = sshSoFar H k.val h.val first j := by
          rw [hs, slice_zero, hout, List.take_left' (by simp [hlenS]; omega)]
          exact List.take_of_length_le (by omega)
        have hfits : Fits [k.val, h.val, sshSoFar H k.val h.val first j] := by
          intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with hq | hq | hq <;> rw [hq]
          · exact hk
          · exact hhl
          · exact hS
        rw [hst4, hst2, hst1, hst, hsv]
        simp only [hj0, ↓reduceIte]
        simpa [absorbed, List.append_assoc] using hh.finish_absorbed hfits
    step with hthird as ⟨st3, hst3⟩
    step as ⟨s, back, hs, hs1, hback⟩
    step with hf st3 s (by have := hs1; simp only [Slice.length] at this; omega) as ⟨s1, hs1v⟩
    set d := H.digest (if j = 0 then first else k.val ++ h.val ++ sshSoFar H k.val h.val first j)
      with hd
    have hdl : d.length = H.outLen := hlen _
    have hs1d : s1.val = d := by rw [hs1v, hst3]; exact List.take_of_length_le (le_of_eq hdl)
    have hback1 : (back s1).val = d ++ t.val.drop H.outLen := by
      rw [hback, setSlice_eq _ _ _ (by simp [hs1d, hdl]; omega), hs1d]; simp [hdl]
    step as ⟨s2, hs2, hs2l⟩
    have hs2v : s2.val = d.take tk.val := by
      rw [hs2, Array.val_to_slice, slice_zero, hback1, List.take_append_of_le_length (by omega)]
    step as ⟨out1, hout1⟩
    step as ⟨done2, hdone2⟩
    have hs2len : s2.val.length = tk.val := by rw [hs2v]; simp [hdl]; omega
    refine ⟨⟨j + 1, ?_, ?_⟩, ?_⟩
    · show done2.val = _; rw [hdone2, htkv, Nat.succ_mul]; omega
    · show out1.val = _
      have hA : List.take done.val (sshSoFar H k.val h.val first j) = sshSoFar H k.val h.val first j :=
        List.take_of_length_le (by omega)
      have hT : (sshSoFar H k.val h.val first j).length = done.val := by omega
      rw [hout1, hs2len, hs2v, hdone2, hout, hA, sshSoFar_succ, ← hT, take_after, drop_after,
        List.take_left', List.drop_drop]
      simp
    · show out0.length - done2.val < out0.length - done.val
      rw [hdone2]; omega
  · have hge : out0.length ≤ done.val := by scalar_tac
    have hd : done.val = out0.length := by omega
    have hjn : out0.length ≤ j * H.outLen := by omega
    simp only [WP.spec_ok]
    rw [hout, hd, List.drop_length, List.append_nil, hfirst]
    exact sshKey_soFar hh.valid _ _ _ _ _ j hjn

/-- `ssh_key`: the key for `u`, `out.len()` octets (RFC 4253 7.2). -/
theorem ssh_key_spec (hh : HashHyp inst I H) (k h : Slice U8) (u : fictionet_kdf.SshKeyUse)
    (sid out : Slice U8) (hk : k.val.length ≤ sliceMax) (hhl : h.val.length ≤ sliceMax)
    (hsid : sid.val.length ≤ sliceMax) (hn : out.val.length ≤ sliceMax) :
    fictionet_kdf.ssh_key inst k h u sid out ⦃ r =>
      r.val = sshKey H k.val h.val (useOf u) sid.val out.val.length ⦄ := by
  unfold fictionet_kdf.ssh_key
  exact ssh_key_loop_spec hh k h u sid hk hhl hsid out.val hn
    (out, Array.repeat 128#usize 0#u8, 0#usize) ⟨0, by simp, by simp [sshSoFar]⟩

end Ssh

end CryptoProofs
