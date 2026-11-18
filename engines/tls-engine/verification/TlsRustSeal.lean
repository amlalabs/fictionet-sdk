import TlsRustRecord
import TlsRustSequence
import Table

open Aeneas Aeneas.Std Result
open fictionet_engine_tls record
open TableProofs (ok_of_spec)

namespace TlsRust.Seal

private theorem platform_shift : 8 < System.Platform.numBits := by
  cases System.Platform.numBits_eq <;> simp [*]

/-- The translated in-place IV XOR implements the RFC 8446 section 5.3
nonce for a 12-octet IV. -/
theorem nonce_agrees (iv : Array U8 12#usize) (seq : U64) :
    record.nonce iv seq ⦃ out =>
      out.val.map byte = Tls.recordNonce (iv.val.map byte) seq.val ⦄ := by
  unfold record.nonce
  step*
  apply List.ext_getElem
  · simp [Tls.recordNonce, Tls.be, iv.property]
  · intro i hi hj
    have bound : i < 12 := by simpa using hi
    have casesIndex : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
        i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases casesIndex with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [Tls.recordNonce, Tls.be, List.range_succ, Nat.shiftRight_eq_div_pow,
        List.getElem_zipWith, UInt8.toNat_xor, ← UInt8.toNat_inj]

/-- The transmitted header encodes the type, version, and length in network
order and leaves all subsequent octets intact. -/
theorem header_agrees (wire : Slice U8) (kind : U8) (version : U16) (length : Usize)
    (room : 5 ≤ wire.length) :
    record.write_header wire kind version length ⦃ out =>
      bytes out = [byte kind] ++ Tls.u16 (UInt16.ofNat version.val) ++ Tls.be 2 length.val ++
        (bytes wire).drop 5 ⦄ := by
  obtain ⟨k, v₁, v₂, l₁, l₂, tail, splitWire⟩ :
      ∃ k v₁ v₂ l₁ l₂ tail, wire.val = k :: v₁ :: v₂ :: l₁ :: l₂ :: tail := by
    cases hs : wire.val with
    | nil => simp_all [Slice.length]
    | cons k rest =>
      rcases rest with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> simp_all [Slice.length]
  unfold record.write_header
  step* <;> simp_all [platform_shift, bytes, byte, Tls.u16, Tls.be, List.range_succ,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt version.lt_succ_max]

/-- Contract for the cryptographic operation of one installed key. The
translated engine supplies the nonce, header, and inner plaintext. -/
def Seals {A : Type} (inst : Aead A) (key : A) (expansion : Nat)
    (encrypt : Tls.Bytes → Tls.Bytes → Tls.Bytes → Tls.Bytes) : Prop :=
  ∀ nonce wire inner, wire.length = 5 + inner.val + expansion →
    inst.«seal» key nonce wire inner ⦃ out =>
      out.length = wire.length ∧ bytes out = (bytes wire).take 5 ++
        encrypt (nonce.val.map byte) ((bytes wire).take 5) (((bytes wire).drop 5).take inner.val) ⦄

private theorem zero_empty (wire : Slice U8) (offset : Usize) :
    record.zero wire offset offset = ok wire := by
  simp [record.zero, record.zero_loop]

private theorem install_type (wire : Slice U8) (kind : U8) (atByte : Usize)
    (bound : atByte.val < wire.length) :
    wire.update atByte kind ⦃ out => bytes out = (bytes wire).take atByte.val ++
        [byte kind] ++ (bytes wire).drop (atByte.val + 1) ∧ out.length = wire.length ⦄ := by
  step
  simp_all [bytes, List.set_eq_take_append_cons_drop, List.append_assoc]
  omega

private theorem available {A : Type} (inst : Aead A) (traffic : Traffic A) (kind : U8)
    (permits : Sequence.permits traffic kind) : Traffic.write_available inst traffic kind = ok true := by
  have result := Sequence.write_available_agrees inst traffic kind
  obtain ⟨value, ran, iff⟩ := ok_of_spec result
  rw [ran, iff.mpr permits]

/-- Sealing a record with zero padding writes the exact RFC header and
inner plaintext, calls only the installed cipher, and consumes one nonce. -/
theorem unpadded {A : Type} (inst : Aead A) (traffic : Traffic A)
    (encrypt : Tls.Bytes → Tls.Bytes → Tls.Bytes → Tls.Bytes)
    (crypto : Seals inst traffic.aead traffic.expansion.val encrypt)
    (kind : U8) (wire : Slice U8) (content : Usize)
    (validKind : kind = 23#u8 ∨ kind = 21#u8 ∧ content.val = 2 ∨ kind = 22#u8 ∧ 0 < content.val)
    (small : content.val ≤ 16384) (expansion : traffic.expansion.val ≤ 255)
    (room : 6 + content.val + traffic.expansion.val ≤ wire.length)
    (permit : Sequence.permits traffic kind) :
    Traffic.seal inst traffic kind wire content 0#usize ⦃ result =>
      ∃ total, result.1 = .Ok total ∧ total.val = 6 + content.val + traffic.expansion.val ∧
        result.2.2.length = wire.length ∧
        Sequence.count result.2.1 = Sequence.count traffic + 1 ∧
        result.2.1.aead = traffic.aead ∧ result.2.1.iv = traffic.iv ∧
        result.2.1.write_limit = traffic.write_limit ∧ result.2.1.expansion = traffic.expansion ∧
        let header : Tls.Bytes := [23, 3, 3] ++ Tls.be 2 (content.val + 1 + traffic.expansion.val)
        let inner := ((bytes wire).drop 5).take content.val ++ [byte kind]
        (bytes result.2.2).take total.val = header ++
          encrypt (Tls.recordNonce (traffic.iv.val.map byte) (Sequence.count traffic)) header inner ⦄ := by
  have active : traffic.exhausted = false := by
    have lim : Sequence.limit traffic.write_limit ≤ 2 ^ 64 := by
      cases traffic.write_limit with
      | Records n => exact Nat.le_of_lt (by simpa [Sequence.limit] using n.lt_succ_max)
      | SequenceSpace => rfl
    cases h : traffic.exhausted
    · rfl
    · have := permit.1
      simp [Sequence.count, h] at this
      omega
  have good : record.content_ok kind content = ok true := by
    rcases validKind with rfl | ⟨rfl, eq⟩ | ⟨rfl, pos⟩
    · rfl
    · change ok (decide (content = 2#usize)) = ok true
      simp [UScalar.eq_equiv, eq]
    · change ok (content != 0#usize) = ok true
      simp [UScalar.eq_equiv]; omega
  unfold Traffic.seal
  simp only [available inst traffic kind permit, good, bind_ok, ite_true, record.PLAINTEXT_LIMIT,
    record.HEADER]
  have contentFits : ¬ 16384#usize < content := by scalar_tac
  rw [ite_eq_right contentFits]
  step as ⟨free, freeVal⟩
  simp only [show ¬ free < 0#usize by scalar_tac, ite_false]
  step as ⟨inner, innerVal⟩
  step as ⟨inner', inner'Val⟩
  step as ⟨endInner, endInnerVal⟩
  step as ⟨total, totalVal⟩
  have enough : ¬ Slice.len wire < total := by scalar_tac
  rw [ite_eq_right enough]
  step as ⟨length, lengthVal⟩
  step with header_agrees as ⟨headed, headBytes⟩
  step as ⟨kindOffset, kindOffsetVal⟩
  have headedLen : headed.length = wire.length := by
    have eq := congrArg List.length headBytes
    simp [bytes, Slice.length, Tls.u16, Tls.be] at eq ⊢
    change 6 + content.val + traffic.expansion.val ≤ wire.val.length at room
    omega
  step with install_type as ⟨tagged, taggedBytes, taggedLen⟩
  step as ⟨startPadding, startPaddingVal⟩
  have same : startPadding = endInner := by scalar_tac
  rw [same, zero_empty, bind_ok]
  step with nonce_agrees as ⟨nonceBytes, nonceVal⟩
  step as ⟨prepared, back, prefixVal, prefixLength, backVal⟩
  have prefixLen : prepared.length = 5 + inner'.val + traffic.expansion.val := by
    simp only [prefixLength]
    omega
  step with crypto _ _ _ prefixLen as ⟨sealed, sealedLen, sealedBytes⟩
  step with Sequence.advance_agrees inst traffic active as ⟨next, count, key, iv, limit, width⟩
  let header : Tls.Bytes := [23, 3, 3] ++ Tls.be 2 (content.val + 1 + traffic.expansion.val)
  have headLen : header.length = 5 := by simp [header, Tls.be]
  have headEq : bytes headed = header ++ (bytes wire).drop 5 := by
    simp [headBytes, header, Tls.u16, Tls.be, List.range_succ, lengthVal, inner'Val, innerVal,
      byte]
  have off : kindOffset.val = 5 + content.val := kindOffsetVal
  have original : (bytes tagged).take (5 + inner'.val) =
      header ++ ((bytes wire).drop 5).take content.val ++ [byte kind] := by
    have dataFits : content.val ≤ ((bytes wire).drop 5).length := by
      simp [bytes, Slice.length] at room ⊢
      omega
    let prepared := header ++ ((bytes wire).drop 5).take content.val
    have prefixSize : prepared.length = 5 + content.val := by
      simpa [prepared, headLen] using dataFits
    rw [taggedBytes, headEq, off, ← headLen, List.take_length_add_append]
    change (prepared ++ [byte kind] ++ _).take (header.length + inner'.val) = prepared ++ [byte kind]
    rw [show header.length + inner'.val = (prepared ++ [byte kind]).length by
      simp [headLen, prefixSize, inner'Val, innerVal]; omega, List.take_append_length]
  have prefixBytes : bytes prepared = (bytes tagged).take total.val := by
    simp [bytes, prefixVal, List.slice, List.map_take]
  have prefixInner : (bytes prepared).take (5 + inner'.val) =
      header ++ ((bytes wire).drop 5).take content.val ++ [byte kind] := by
    rwa [prefixBytes, List.take_take, Nat.min_eq_left (by omega)]
  have aad : (bytes prepared).take 5 = header := by
    have eq := congrArg (List.take 5) prefixInner
    simpa [List.take_take, List.take_append, headLen] using eq
  have payload : ((bytes prepared).drop 5).take inner'.val =
      ((bytes wire).drop 5).take content.val ++ [byte kind] := by
    have eq := congrArg (List.drop 5) prefixInner
    simpa [List.drop_take, List.drop_append, headLen] using eq
  have bounds : total.val ≤ tagged.val.length := by
    rw [← show tagged.length = tagged.val.length by rfl, taggedLen, headedLen]
    omega
  have put : (back sealed).val = sealed.val ++ tagged.val.drop total.val := by
    have len : sealed.val.length = total.val := by simp [Slice.length] at prefixLen sealedLen; omega
    rw [backVal, List.setSlice!, len]
    simp [Nat.min_eq_left bounds, len]
  refine ⟨total, rfl, by omega, ?_, count, key, iv, limit, width, ?_⟩
  · simp only [Slice.length] at prefixLen sealedLen taggedLen headedLen ⊢
    rw [put, List.length_append, List.length_drop]
    omega
  · have len : (bytes sealed).length = total.val := by
      simp [bytes, Slice.length] at prefixLen sealedLen ⊢
      omega
    have seen : bytes (back sealed) = bytes sealed ++ (bytes tagged).drop total.val := by
      simp [bytes, put, List.map_drop]
    rw [seen, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega :
      (bytes sealed).length ≤ total.val), sealedBytes, nonceVal, aad, payload]
    simp [Sequence.count, active, header]

/-- The translated protected alert takes the two alert octets through the
same sealing path as an ordinary record. -/
theorem protected_alert {A : Type} (inst : Aead A) (traffic : Traffic A)
    (encrypt : Tls.Bytes → Tls.Bytes → Tls.Bytes → Tls.Bytes)
    (crypto : Seals inst traffic.aead traffic.expansion.val encrypt)
    (expansion : traffic.expansion.val ≤ 255) (permit : Sequence.permits traffic 21#u8)
    (level code : U8) :
    ∃ wire next, Traffic.protect_alert inst traffic level code = ok (some (.Protected wire), next) ∧
      Sequence.count next = Sequence.count traffic + 1 ∧
      next.aead = traffic.aead ∧ next.iv = traffic.iv ∧
      next.write_limit = traffic.write_limit ∧ next.expansion = traffic.expansion ∧
      let header : Tls.Bytes := [23, 3, 3] ++ Tls.be 2 (3 + traffic.expansion.val)
      wire.val.map byte = header ++ encrypt
        (Tls.recordNonce (traffic.iv.val.map byte) (Sequence.count traffic)) header [byte level, byte code, 21] := by
  have ran : Traffic.protect_alert inst traffic level code ⦃ result =>
      ∃ wire, result.1 = some (.Protected wire) ∧
        Sequence.count result.2 = Sequence.count traffic + 1 ∧
        result.2.aead = traffic.aead ∧ result.2.iv = traffic.iv ∧
        result.2.write_limit = traffic.write_limit ∧ result.2.expansion = traffic.expansion ∧
        let header : Tls.Bytes := [23, 3, 3] ++ Tls.be 2 (3 + traffic.expansion.val)
        wire.val.map byte = header ++ encrypt
          (Tls.recordNonce (traffic.iv.val.map byte) (Sequence.count traffic)) header [byte level, byte code, 21] ⦄ := by
    unfold Traffic.protect_alert
    simp only [available inst traffic 21#u8 permit, bind_ok, reduceIte, record.HEADER]
    step as ⟨base, baseVal⟩
    step as ⟨size, sizeVal⟩
    step as ⟨wire, zeros, wireLen⟩
    step as ⟨_, putLevel, _, levelVal⟩
    step as ⟨offset, offsetVal⟩
    step as ⟨_, putCode, _, codeVal⟩
    · simp [levelVal, wireLen]; omega
    simp only [lift, alloc.vec.Vec.deref_mut, bind_ok]
    let input := (putCode code).slice
    have len : input.length = 8 + traffic.expansion.val := by
      change (putCode code).length = _
      simp [codeVal, levelVal, wireLen, sizeVal, baseVal]
    have content : ((bytes input).drop 5).take 2 = [byte level, byte code] := by
      change (((putCode code).val.map byte).drop 5).take 2 = _
      rw [show size.val = 5 + (3 + traffic.expansion.val) by omega] at zeros
      simp [codeVal, levelVal, zeros, offsetVal, List.replicate_add]
    step with unpadded inst traffic encrypt crypto 21#u8 input 2#usize
      (by decide) (by decide) expansion (by simpa using len.ge) permit
        as ⟨result, next, sealed, total, good, totalVal, sealedLen, count, key, iv, limit, width, sealedBytes⟩
    simp only [good, WP.spec_ok]
    refine ⟨{ slice := sealed }, rfl, count, key, iv, limit, width, ?_⟩
    have takeAll : (bytes sealed).take total.val = bytes sealed := by
      apply List.take_of_length_le
      have size : sealed.length = input.length := sealedLen
      simp only [bytes, List.length_map]
      change sealed.length ≤ total.val
      omega
    change (bytes sealed) = _
    change (bytes sealed).take total.val = _ at sealedBytes
    have e : ((bytes (putCode code).slice).drop 5).take 2 = [byte level, byte code] := content
    simpa [takeAll, e, byte] using sealedBytes
  obtain ⟨⟨out, next⟩, ran, wire, rfl, facts⟩ := ok_of_spec ran
  exact ⟨wire, next, ran, facts⟩

end TlsRust.Seal
