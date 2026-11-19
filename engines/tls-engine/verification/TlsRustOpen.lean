import TlsRustSeal

open Aeneas Aeneas.Std Result
open fictionet_engine_tls record
open TableProofs (ok_of_spec)

namespace TlsRust.Open

/-- Bytes in the half-open range inside the received record. -/
def segment (wire : Slice U8) (lo hi : Nat) : Tls.Bytes :=
  ((bytes wire).drop lo).take (hi - lo)

private theorem byte_ne_zero (b : U8) : byte b ≠ 0 ↔ b ≠ 0#u8 := by
  constructor
  · rintro nonzero rfl
    exact nonzero rfl
  · intro nonzero zero
    apply nonzero
    have h := congrArg UInt8.toNat zero
    simp only [byte_toNat] at h
    exact UScalar.eq_of_val_eq h

private theorem push_segment (wire : Slice U8) {lo hi : Nat}
    (ordered : lo ≤ hi) (bound : hi < wire.val.length) :
    segment wire lo (hi + 1) = segment wire lo hi ++ [byte wire.val[hi]] := by
  unfold segment
  have lt : hi - lo < ((bytes wire).drop lo).length := by simp [bytes]; omega
  rw [show hi + 1 - lo = hi - lo + 1 by omega, List.take_succ_eq_append_getElem lt]
  simp only [bytes, List.getElem_drop, List.getElem_map, show lo + (hi - lo) = hi by omega]

/-- Over the translated backwards scan, trimming trailing zero octets
keeps exactly the bytes ending at the returned position. -/
theorem content_end_agrees (wire : Slice U8) (lo hi : Usize)
    (ordered : lo.val ≤ hi.val) (bound : hi.val ≤ wire.val.length) :
    record.content_end wire lo hi ⦃ endPos =>
      lo.val ≤ endPos.val ∧ endPos.val ≤ hi.val ∧
      (segment wire lo.val hi.val).reverse.dropWhile (· == 0) =
        (segment wire lo.val endPos.val).reverse ⦄ := by
  unfold record.content_end
  generalize eq : hi.val = n
  induction n using Nat.strong_induction_on generalizing hi with
  | _ n ih =>
    subst n
    unfold record.content_end_loop
    split
    · rename_i more
      have lt : lo.val < hi.val := by scalar_tac
      step as ⟨prev, prevVal⟩
      step as ⟨last, lastByte⟩
      have size : hi.val = prev.val + 1 := by omega
      have extend : segment wire lo.val hi.val = segment wire lo.val prev.val ++ [byte last] := by
        rw [size, push_segment wire (by omega) (by omega)]
        simp [lastByte]
      by_cases real : last = 0#u8
      · simp only [real, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_mono (ih prev.val (by omega) prev (by omega) (by omega) rfl)
        intro endPos ⟨low, high, agrees⟩
        refine ⟨low, by omega, ?_⟩
        simpa [extend, List.reverse_append, real, byte] using agrees
      · have nz := (byte_ne_zero last).mpr real
        simp [real, WP.spec_ok, ordered, extend, List.reverse_append, nz]
    · have eq : hi.val = lo.val := by scalar_tac
      simp [segment, eq]

/-- Bind a keyed implementation's in-place opening to authenticated decryption
on the exact received header and ciphertext. A failed open may leave any
bytes of the same length: the engine discards such a record (RFC 8446
sections 4.2.10 and 5.2). Sealing a successfully opened record under the same
key and nonce restores the received record: AES-GCM, AES-CCM and
ChaCha20-Poly1305 (RFC 8446 appendix B.4) encrypt in counter mode and compute
the tag from key, nonce, additional data and ciphertext alone (RFC 5116
sections 5.1 and 5.3, RFC 8439 section 2.8). -/
structure Opens {A : Type} (inst : Aead A) (key : A) (expansion : Nat)
    (decrypt : Tls.Bytes → Tls.Bytes → Tls.Bytes → Option Tls.Bytes) : Prop where
  open_bytes : ∀ nonce wire inner, wire.length = 5 + inner.val + expansion →
    inst.«open» key nonce wire inner ⦃ out =>
      match decrypt (nonce.val.map byte) ((bytes wire).take 5) ((bytes wire).drop 5) with
      | none => out.1 = false ∧ out.2.length = wire.length
      | some clear => out.1 = true ∧ out.2.length = wire.length ∧
          segment out.2 5 (5 + inner.val) = clear ⦄
  clear_length : ∀ nonce header cipher clear, decrypt nonce header cipher = some clear →
    cipher.length = clear.length + expansion
  reseal : ∀ nonce wire inner out, wire.length = 5 + inner.val + expansion →
    inst.«open» key nonce wire inner = ok (true, out) → inst.«seal» key nonce out inner = ok wire

private theorem split_at_kind (wire : Slice U8) (endPos kindAt : Usize)
    (clear : Tls.Bytes) (located : 5 < endPos.val) (span : endPos.val = kindAt.val + 1)
    (bound : kindAt.val < wire.val.length)
    (trimmed : clear.reverse.dropWhile (· == 0) = (segment wire 5 endPos.val).reverse) :
    TlsEngine.splitInner clear = some (byte wire.val[kindAt.val], segment wire 5 kindAt.val) := by
  have extend : segment wire 5 endPos.val = segment wire 5 kindAt.val ++ [byte wire.val[kindAt.val]] := by
    rw [span, push_segment wire (by omega) bound]
  simp [TlsEngine.splitInner, trimmed, extend, List.reverse_append]

/-- Resealing a record opened at the current sequence restores the received
record exactly, so a delivery that waits keeps the caller's bytes. -/
theorem reseal_opened {A : Type} (inst : Aead A) (traffic : Traffic A)
    (decrypt : Tls.Bytes → Tls.Bytes → Tls.Bytes → Option Tls.Bytes)
    (crypto : Opens inst traffic.aead traffic.expansion.val decrypt)
    (wire : Slice U8) (innerBytes : Usize)
    (size : wire.length = 5 + innerBytes.val + traffic.expansion.val)
    (iv : Array U8 12#usize) (nonceRun : record.nonce traffic.iv traffic.sequence = ok iv)
    (out : Slice U8) (ran : inst.«open» traffic.aead iv wire innerBytes = ok (true, out))
    (sameLength : out.length = wire.length) :
    Traffic.reseal inst traffic out = ok wire := by
  unfold Traffic.reseal
  have lenOut : (Slice.len out).val = 5 + innerBytes.val + traffic.expansion.val := by
    simp only [Slice.len_val]; omega
  have hdr : record.HEADER.val = 5 := by simp [record.HEADER]
  obtain ⟨front, frontRun, frontVal, _⟩ := ok_of_spec
    (Usize.sub_spec (x := Slice.len out) (y := record.HEADER) (by rw [hdr, lenOut]; omega))
  rw [hdr, lenOut] at frontVal
  obtain ⟨inner, innerRun, innerVal, _⟩ := ok_of_spec
    (Usize.sub_spec (x := front) (y := traffic.expansion) (by rw [frontVal]; omega))
  have same : inner = innerBytes := by
    apply UScalar.eq_of_val_eq
    rw [innerVal, frontVal]
    omega
  subst same
  simp only [frontRun, innerRun, nonceRun, bind_ok]
  exact crypto.reseal iv wire inner out size ran

/-- Exact result of authenticating a framed ciphertext before committing
its sequence. A failed authentication leaves bytes of the same length, which
the engine discards; a successful one can be resealed to the received record. -/
theorem inspect_ciphertext {A : Type} (inst : Aead A) (traffic : Traffic A)
    (decrypt : Tls.Bytes → Tls.Bytes → Tls.Bytes → Option Tls.Bytes)
    (crypto : Opens inst traffic.aead traffic.expansion.val decrypt)
    (wire : Slice U8) (fragmentBytes : Usize) (extent : fragmentBytes.val + 5 = wire.length) :
    let cleartext := decrypt (Tls.recordNonce (traffic.iv.val.map byte) traffic.sequence.val)
      ((bytes wire).take 5) ((bytes wire).drop 5)
    Traffic.inspect_ciphertext inst traffic wire fragmentBytes ⦃ result =>
      if traffic.exhausted then result = (.Err .SequenceLimit, wire) else
      match cleartext with
      | none => result.1 = .Err .BadMac ∧ result.2.length = wire.length
      | some clear =>
        result.2.length = wire.length ∧ segment result.2 5 (5 + clear.length) = clear ∧
        if 16385 < clear.length then result.1 = .Err .Overflow else
        match TlsEngine.splitInner clear with
        | none => result.1 = .Err .AllZero
        | some (kind, content) => ∃ opened, result.1 = .Ok opened ∧
          byte opened.kind = kind ∧ opened.content.val = content.length ∧
          segment result.2 5 (5 + opened.content.val) = content ∧
          Traffic.reseal inst traffic result.2 = ok wire ⦄ := by
  dsimp only
  unfold Traffic.inspect_ciphertext
  cases exhausted : traffic.exhausted
  case true => simp
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    let staticNonce := Tls.recordNonce (traffic.iv.val.map byte) traffic.sequence.val
    let aad := (bytes wire).take 5
    let cipher := (bytes wire).drop 5
    change _ ⦃ (result : core.result.Result record.Opened record.ProtectError × Slice U8) =>
      match decrypt staticNonce aad cipher with
      | none => result.1 = _ ∧ result.2.length = wire.length
      | some clear => _ ⦄
    have cipherLength : cipher.length = fragmentBytes.val := by
      simp [cipher, bytes, Slice.length] at extent ⊢
      omega
    by_cases short : fragmentBytes.val < traffic.expansion.val
    · have missing : decrypt staticNonce aad cipher = none := by
        cases fetched : decrypt staticNonce aad cipher with
        | none => rfl
        | some clear =>
          have len := crypto.clear_length _ _ _ _ fetched
          omega
      simp [UScalar.lt_equiv, short, missing]
    · simp only [UScalar.lt_equiv, short, ↓reduceIte]
      step as ⟨innerBytes, innerVal⟩
      obtain ⟨iv, nonceRun, nonceEq⟩ := ok_of_spec (Seal.nonce_agrees traffic.iv traffic.sequence)
      rw [nonceRun, bind_ok]
      have size : wire.length = 5 + innerBytes.val + traffic.expansion.val := by omega
      obtain ⟨⟨authenticated, openedWire⟩, ran, opens⟩ :=
        ok_of_spec (crypto.open_bytes iv wire innerBytes size)
      rw [nonceEq] at opens
      change (match decrypt staticNonce aad cipher with
        | none => authenticated = false ∧ openedWire.length = wire.length
        | some clear => authenticated = true ∧ openedWire.length = wire.length ∧
            segment openedWire 5 (5 + innerBytes.val) = clear) at opens
      rw [ran]
      cases plain : decrypt staticNonce aad cipher with
      | none =>
        simp only [plain] at opens
        simp [opens.1, opens.2]
      | some clear =>
        obtain ⟨auth, sameLength, clearBytes⟩ := by simpa [plain] using opens
        have resealed := reseal_opened inst traffic decrypt crypto wire innerBytes size iv nonceRun
          openedWire (by rw [ran, auth]) sameLength
        have clearLen : clear.length = innerBytes.val := by
          have len := crypto.clear_length _ _ _ _ plain
          omega
        simp only [bind_ok, auth, INNER_LIMIT, ← clearLen]
        have openedBytes : segment openedWire 5 (5 + clear.length) = clear := by
          rw [clearLen, clearBytes]
        by_cases overflow : 16385 < clear.length
        · simp [overflow, sameLength, openedBytes]
        · simp [overflow, record.HEADER]
          have dataBound : 5 + innerBytes.val ≤ openedWire.val.length := by
            simp only [Slice.length] at size
            omega
          have addBound : 5 + innerBytes.val ≤ Usize.max := dataBound.trans openedWire.length_ineq
          step with Usize.add_spec (x := 5#usize) (y := innerBytes) addBound as ⟨bound, boundVal⟩
          step with content_end_agrees openedWire 5#usize bound (by scalar_tac) (by scalar_tac)
            as ⟨endPos, lower, upper, trimmed⟩
          have data : segment openedWire 5 bound.val = clear := by
            have eq : bound.val = 5 + innerBytes.val := by scalar_tac
            rw [eq, clearBytes]
          rw [data] at trimmed
          by_cases empty : endPos = 5#usize
          · have none : TlsEngine.splitInner clear = none := by
              simp [TlsEngine.splitInner, trimmed, empty, segment]
            simp [empty, none, sameLength, openedBytes]
          · rw [ite_eq_right empty]
            step as ⟨kindAt, kindPos⟩
            step as ⟨tag, tagByte⟩
            step as ⟨length, lengthVal⟩
            have present := split_at_kind openedWire endPos kindAt clear (by scalar_tac)
              (by scalar_tac) (by scalar_tac) trimmed
            rw [← tagByte] at present
            have segmentEnd : 5 + length.val = kindAt.val := by scalar_tac
            have sizeContent : (segment openedWire 5 kindAt.val).length = length.val := by
              simp [segment, bytes] at dataBound ⊢
              omega
            simp [sameLength, openedBytes, present, segmentEnd, sizeContent, resealed]

/-- Every successful inspection can be resealed to its input. -/
theorem inspect_ciphertext_reseal {A : Type} (inst : Aead A) (traffic : Traffic A)
    (decrypt : Tls.Bytes → Tls.Bytes → Tls.Bytes → Option Tls.Bytes)
    (crypto : Opens inst traffic.aead traffic.expansion.val decrypt)
    (wire : Slice U8) (fragmentBytes : Usize) (extent : fragmentBytes.val + 5 = wire.length)
    (opened : Opened) (out : Slice U8)
    (ran : Traffic.inspect_ciphertext inst traffic wire fragmentBytes = ok (.Ok opened, out)) :
    Traffic.reseal inst traffic out = ok wire ∧ out.length = wire.length := by
  have spec := inspect_ciphertext inst traffic decrypt crypto wire fragmentBytes extent
  rw [ran, WP.spec_ok] at spec
  dsimp only at spec
  cases exhausted : traffic.exhausted
  · simp only [exhausted, Bool.false_eq_true, ↓reduceIte] at spec
    split at spec
    · cases spec.1
    · obtain ⟨sized, _, rest⟩ := spec
      split at rest
      · cases rest
      · split at rest
        · cases rest
        · obtain ⟨_, _, _, _, _, resealed⟩ := rest
          exact ⟨resealed, sized⟩
  · simp only [exhausted, ↓reduceIte, Prod.mk.injEq] at spec
    cases spec.1

/-- Given a decoded ciphertext envelope, the translated in-place open uses
the received header as AAD and the current sequence as the nonce input. Its
result matches authentication, inner-size and padding checks. Only a
successfully opened inner record advances the sequence. -/
theorem open_ciphertext {A : Type} (inst : Aead A) (traffic : Traffic A)
    (decrypt : Tls.Bytes → Tls.Bytes → Tls.Bytes → Option Tls.Bytes)
    (crypto : Opens inst traffic.aead traffic.expansion.val decrypt)
    (wire : Slice U8) (header : Header)
    (parsed : record.decode wire = ok (.Ok header)) (kind : header.kind = 23#u8)
    (extent : header.length.val + 5 = wire.length) :
    let cleartext := decrypt (Tls.recordNonce (traffic.iv.val.map byte) traffic.sequence.val)
      ((bytes wire).take 5) ((bytes wire).drop 5)
    Traffic.open inst traffic wire ⦃ result =>
      if traffic.exhausted then result = (.Err .SequenceLimit, traffic, wire) else
      match cleartext with
      | none => result.1 = .Err .BadMac ∧ result.2.1 = traffic ∧ result.2.2.length = wire.length
      | some clear =>
        result.2.2.length = wire.length ∧ segment result.2.2 5 (5 + clear.length) = clear ∧
        if 16385 < clear.length then result.1 = .Err .Overflow ∧ result.2.1 = traffic else
        match TlsEngine.splitInner clear with
        | none => result.1 = .Err .AllZero ∧ result.2.1 = traffic
        | some (kind, content) => ∃ opened, result.1 = .Ok opened ∧
          byte opened.kind = kind ∧ opened.content.val = content.length ∧
          segment result.2.2 5 (5 + opened.content.val) = content ∧
          Sequence.count result.2.1 = Sequence.count traffic + 1 ∧
          result.2.1.aead = traffic.aead ∧ result.2.1.iv = traffic.iv ∧
          result.2.1.write_limit = traffic.write_limit ∧ result.2.1.expansion = traffic.expansion ⦄ := by
  dsimp only
  unfold Traffic.open
  rw [parsed]
  simp only [bind_ok, kind, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨⟨verdict, edited⟩, inspected, agrees⟩ :=
    TableProofs.ok_of_spec (inspect_ciphertext inst traffic decrypt crypto wire header.length extent)
  rw [inspected, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  cases exhausted : traffic.exhausted
  case true =>
    simp only [exhausted, ↓reduceIte, Prod.mk.injEq] at agrees ⊢
    obtain ⟨rfl, rfl⟩ := agrees
    simp
  case false =>
    simp only [exhausted, Bool.false_eq_true, ↓reduceIte] at agrees ⊢
    cases openedBy : decrypt (Tls.recordNonce (traffic.iv.val.map byte) traffic.sequence.val)
        ((bytes wire).take 5) ((bytes wire).drop 5) with
    | none =>
      simp only [openedBy] at agrees
      obtain ⟨rfl, sized⟩ := agrees
      simp [sized]
    | some clear =>
      simp only [openedBy] at agrees
      obtain ⟨size, body, meaning⟩ := agrees
      by_cases long : 16385 < clear.length
      · simp only [long, ↓reduceIte] at meaning ⊢
        subst verdict
        simp [size, body]
      · simp only [long, ↓reduceIte] at meaning ⊢
        cases inner : TlsEngine.splitInner clear with
        | none =>
          rw [inner] at meaning
          subst verdict
          simp [size, body]
        | some content =>
          rcases content with ⟨tag, octets⟩
          rw [inner] at meaning
          obtain ⟨opened, rfl, kindEq, lengthEq, payload, _⟩ := meaning
          step with Sequence.advance_agrees inst traffic exhausted
            as ⟨next, advance, sameKey, sameIv, sameLimit, sameWidth⟩
          rw [lengthEq] at payload
          simp [size, body, kindEq, lengthEq, payload, advance, sameKey, sameIv, sameLimit, sameWidth]

end TlsRust.Open
