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

/-- The bytes of `lo..hi` are those of `lo..mid` then `mid..hi`. -/
private theorem segment_append (wire : Slice U8) {lo mid hi : Nat}
    (low : lo ≤ mid) (high : mid ≤ hi) :
    segment wire lo hi = segment wire lo mid ++ segment wire mid hi := by
  unfold segment
  rw [show hi - lo = (mid - lo) + (hi - mid) by omega, List.take_add, List.drop_drop,
    show lo + (mid - lo) = mid by omega]

/-- Eight octets of the record, as the spec reads them. -/
private theorem segment_eight (wire : Slice U8) (start : Nat)
    (fits : start + 8 ≤ wire.val.length) :
    segment wire start (start + 8) = (List.range 8).map fun k => byte wire.val[start + k]! := by
  apply List.ext_getElem
  · simp [segment, bytes]
    omega
  · intro i h1 h2
    have hi : i < 8 := by simpa using h2
    have hin : start + i < wire.val.length := by omega
    simp [segment, bytes, List.getElem_take, List.getElem_drop, List.getElem_map,
      List.getElem?_eq_getElem hin]

/-- Zero octets after the content leave the trimmed content unchanged. -/
private theorem drop_zero_suffix (xs zs : Tls.Bytes) (zero : ∀ x ∈ zs, x = 0) :
    (xs ++ zs).reverse.dropWhile (· == 0) = xs.reverse.dropWhile (· == 0) := by
  rw [List.reverse_append, List.dropWhile_append_of_pos]
  intro a ha
  simp [zero a (List.mem_reverse.mp ha)]

/-- The word test reads the eight octets from `start`, as one range, and
says whether they are all zero. -/
private theorem zero_word_spec (wire : Slice U8) (start : Usize)
    (fits : start.val + 8 ≤ wire.val.length) :
    record.zero_word wire start ⦃ b =>
      b = true → ∀ x ∈ segment wire start.val (start.val + 8), x = 0 ⦄ := by
  unfold record.zero_word
  step*
  all_goals
    intro hzero x hx
    rw [segment_eight wire start.val fits] at hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    have hk8 : k < 8 := by simpa using hk
    have hin : start.val + k < wire.val.length := by omega
    rw [getElem!_pos wire.val (start.val + k) hin]
    simp only [byte]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

/-- The word loop: whole words of zero padding at the end are skipped, and
the trimmed content is unchanged. -/
private theorem content_end_words (wire : Slice U8) (lo hi : Usize)
    (ordered : lo.val ≤ hi.val) (bound : hi.val ≤ wire.val.length) :
    record.content_end_loop0 wire lo hi ⦃ at_ =>
      lo.val ≤ at_.val ∧ at_.val ≤ hi.val ∧ at_.val ≤ wire.val.length ∧
      (segment wire lo.val hi.val).reverse.dropWhile (· == 0) =
        (segment wire lo.val at_.val).reverse.dropWhile (· == 0) ⦄ := by
  generalize eq : hi.val = n
  induction n using Nat.strong_induction_on generalizing hi with
  | _ n ih =>
    subst n
    unfold record.content_end_loop0
    step as ⟨gap, hgap⟩
    split
    · rename_i wide
      have wide' : 8 ≤ hi.val - lo.val := by scalar_tac
      step as ⟨prev, hprev⟩
      step with zero_word_spec wire prev (by omega) as ⟨b, hb⟩
      split
      · rename_i zeros
        apply WP.spec_mono (ih prev.val (by omega) prev (by omega) (by omega) rfl)
        intro at_ ⟨low, high, inside, agrees⟩
        refine ⟨low, by omega, inside, ?_⟩
        rw [segment_append wire (show lo.val ≤ prev.val by omega) (show prev.val ≤ hi.val by omega),
          show hi.val = prev.val + 8 by omega,
          drop_zero_suffix _ _ (hb zeros), agrees]
      · simp [WP.spec_ok, ordered, bound]
    · simp [WP.spec_ok, ordered, bound]

/-- The octet loop, from where the word loop stopped. -/
private theorem content_end_octets (wire : Slice U8) (lo hi : Usize)
    (ordered : lo.val ≤ hi.val) (bound : hi.val ≤ wire.val.length) :
    record.content_end_loop1 wire lo hi ⦃ endPos =>
      lo.val ≤ endPos.val ∧ endPos.val ≤ hi.val ∧
      (segment wire lo.val hi.val).reverse.dropWhile (· == 0) =
        (segment wire lo.val endPos.val).reverse ⦄ := by
  generalize eq : hi.val = n
  induction n using Nat.strong_induction_on generalizing hi with
  | _ n ih =>
    subst n
    unfold record.content_end_loop1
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

/-- Over the translated scans, word by word and then octet by octet,
trimming trailing zero octets keeps exactly the bytes ending at the
returned position. -/
theorem content_end_agrees (wire : Slice U8) (lo hi : Usize)
    (ordered : lo.val ≤ hi.val) (bound : hi.val ≤ wire.val.length) :
    record.content_end wire lo hi ⦃ endPos =>
      lo.val ≤ endPos.val ∧ endPos.val ≤ hi.val ∧
      (segment wire lo.val hi.val).reverse.dropWhile (· == 0) =
        (segment wire lo.val endPos.val).reverse ⦄ := by
  unfold record.content_end
  step with content_end_words wire lo hi ordered bound as ⟨at_, low, high, inside, words⟩
  apply WP.spec_mono (content_end_octets wire lo at_ low inside)
  intro endPos ⟨low', high', octets⟩
  exact ⟨low', by omega, words.trans octets⟩

/-- Bind a keyed implementation's in-place opening to authenticated decryption
on the exact received header and ciphertext. A failed open may leave any
bytes of the same length (RFC 8446 sections 4.2.10 and 5.2). -/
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

private theorem split_at_kind (wire : Slice U8) (endPos kindAt : Usize)
    (clear : Tls.Bytes) (located : 5 < endPos.val) (span : endPos.val = kindAt.val + 1)
    (bound : kindAt.val < wire.val.length)
    (trimmed : clear.reverse.dropWhile (· == 0) = (segment wire 5 endPos.val).reverse) :
    TlsEngine.splitInner clear = some (byte wire.val[kindAt.val], segment wire 5 kindAt.val) := by
  have extend : segment wire 5 endPos.val = segment wire 5 kindAt.val ++ [byte wire.val[kindAt.val]] := by
    rw [span, push_segment wire (by omega) bound]
  simp [TlsEngine.splitInner, trimmed, extend, List.reverse_append]

/-- Exact result of authenticating a framed ciphertext before committing
its sequence. Authentication preserves the record's length. -/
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
          segment result.2 5 (5 + opened.content.val) = content ⦄ := by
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
            simp [sameLength, openedBytes, present, segmentEnd, sizeContent]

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
          obtain ⟨opened, rfl, kindEq, lengthEq, payload⟩ := meaning
          step with Sequence.advance_agrees inst traffic exhausted
            as ⟨next, advance, sameKey, sameIv, sameLimit, sameWidth⟩
          rw [lengthEq] at payload
          simp [size, body, kindEq, lengthEq, payload, advance, sameKey, sameIv, sameLimit, sameWidth]

end TlsRust.Open
