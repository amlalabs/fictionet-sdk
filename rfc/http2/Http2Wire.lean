import Http2ProtoSpec

set_option autoImplicit false

/-!
# Properties of the HTTP/2 frame layer (RFC 9113 §4.1, §4.2, §6)

What is proved here about the frame rules of `Http2ProtoSpec`, from those
rules alone:

* Wire format. A frame whose fields fit their wire widths (`Frame.WellFormed`)
  is split off the octet stream with its header and payload, whatever
  follows it (`splitFrame_encode`), and decodes back to itself
  (`decodeFrame_encode`). A frame header in range, with the reserved bit
  unset, reads back as itself (`parseHeader_encodeHeader`). The decoder is a
  function, so a frame has one meaning; it accepts exactly the structurally
  valid frames by definition (`decodeFrame`).
* Satisfiable, receiving and sending frames. `refRead` makes a report
  `ReadAllowed` permits on every input (`refRead_allowed`): it reads every
  complete frame, and decodes it or reports a violation with the scope §4.2
  requires. `refWrite` writes `encode f` (`refWrite_sound`) for every frame
  that decodes back from its own encoding (`refWrite_complete`). A receiver
  that only waits is refused: an empty SETTINGS frame is complete
  (`wait_refused`).
-/

namespace Http2.Properties

open Http2

/-! ## Big-endian numbers -/

theorem foldl_be (acc : Nat) (l : Bytes) :
    l.foldl (fun acc b => acc * 256 + b.toNat) acc = acc * 256 ^ l.length + beNat l := by
  induction l generalizing acc with
  | nil => simp [beNat]
  | cons b l ih =>
    have e : beNat (b :: l) = List.foldl (fun acc b => acc * 256 + b.toNat) (0 * 256 + b.toNat) l := rfl
    rw [List.foldl_cons, e, ih, ih (0 * 256 + b.toNat), List.length_cons, Nat.pow_succ]
    have : (acc * 256 + b.toNat) * 256 ^ l.length =
        acc * (256 ^ l.length * 256) + b.toNat * 256 ^ l.length := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 256]
    simp only [Nat.zero_mul, Nat.zero_add]
    omega

theorem beNat_cons (b : UInt8) (l : Bytes) : beNat (b :: l) = b.toNat * 256 ^ l.length + beNat l := by
  rw [beNat, List.foldl_cons, foldl_be]
  simp

theorem beNat_lt (l : Bytes) : beNat l < 256 ^ l.length := by
  induction l with
  | nil => simp [beNat]
  | cons b l ih =>
    rw [beNat_cons, List.length_cons, Nat.pow_succ]
    have hb := b.toNat_lt
    have h1 : b.toNat * 256 ^ l.length + beNat l < (b.toNat + 1) * 256 ^ l.length := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (b.toNat + 1) * 256 ^ l.length ≤ 256 * 256 ^ l.length :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_comm (256 ^ l.length) 256]
    omega

@[simp] theorem length_beBytes (n k : Nat) : (beBytes n k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [beBytes, ih]

theorem beNat_beBytes (n k : Nat) : beNat (beBytes n k) = n % 256 ^ k := by
  induction k with
  | zero => simp [beBytes, beNat, Nat.mod_one]
  | succ k ih =>
    rw [beBytes, beNat_cons, length_beBytes, ih, UInt8.toNat_ofNat']
    have h : n % (256 ^ k * 256) = n % 256 ^ k + 256 ^ k * (n / 256 ^ k % 256) := Nat.mod_mul
    rw [show (2 : Nat) ^ 8 = 256 from rfl, show 256 ^ (k + 1) = 256 ^ k * 256 from Nat.pow_succ 256 k, h,
      Nat.mul_comm (256 ^ k)]
    omega

theorem beBytes_of_lt {n k : Nat} (h : n < 256 ^ k) : beNat (beBytes n k) = n := by
  rw [beNat_beBytes, Nat.mod_eq_of_lt h]

/-! ## The frame header -/

theorem three_of_length {l : Bytes} (h : l.length = 3) : ∃ a b c, l = [a, b, c] := by
  match l, h with
  | [a, b, c], _ => exact ⟨a, b, c, rfl⟩

theorem four_of_length {l : Bytes} (h : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
  match l, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

/-- §4.1: a header in range with the reserved bit unset reads back as itself,
whatever follows it. -/
theorem parseHeader_encodeHeader (h : FrameHeader) (hr : h.inRange = true)
    (hres : h.reserved = false) (rest : Bytes) :
    parseHeader (encodeHeader h ++ rest) = some (h, rest) := by
  obtain ⟨len, t, fl, res, sid⟩ := h
  simp only at hres
  subst hres
  simp only [FrameHeader.inRange, Bool.and_eq_true, decide_eq_true_eq] at hr
  simp only [maxStreamId] at hr
  obtain ⟨⟨⟨hl, ht⟩, hf⟩, hs⟩ := hr
  simp only [Nat.reducePow, Nat.reduceSub] at hl hs
  obtain ⟨a, b, c, habc⟩ := three_of_length (length_beBytes len 3)
  obtain ⟨s0, s1, s2, s3, hsid⟩ := four_of_length (length_beBytes ((if false = true then 2 ^ 31 else 0) + sid) 4)
  have hlen : beNat [a, b, c] = len := by
    rw [← habc, beBytes_of_lt (by simpa using hl)]
  have hsv : beNat [s0, s1, s2, s3] = sid := by
    have hlt : (if false = true then 2 ^ 31 else 0) + sid < 256 ^ 4 := by
      simp only [Bool.false_eq_true, ite_false, Nat.zero_add, Nat.reducePow]
      omega
    rw [← hsid, beBytes_of_lt hlt]
    simp
  have h0 : s0.toNat < 128 := by
    have e1 := beNat_cons s0 [s1, s2, s3]
    have e2 := beNat_lt [s1, s2, s3]
    simp only [List.length_cons, List.length_nil, Nat.reducePow, Nat.reduceAdd] at e1 e2
    omega
  simp only [encodeHeader, habc, hsid, List.cons_append, List.nil_append, parseHeader]
  congr 2
  simp only [FrameHeader.mk.injEq]
  refine ⟨hlen, ?_, ?_, ?_, ?_⟩
  · simp only [UInt8.toNat_ofNat']; omega
  · simp only [UInt8.toNat_ofNat']; omega
  · simp only [ge_iff_le, decide_eq_false_iff_not, Nat.not_le]; exact h0
  · rw [hsv]; omega

/-! ## Frames whose fields fit their wire widths -/

/-- Padding that fits the 8-bit Pad Length field (§6.1, §6.2, §6.6). -/
def PadOk : Option Bytes → Prop
  | none => True
  | some p => p.length < 256

/-- §6.2, §6.3: a priority whose fields fit their widths: a 31-bit stream
dependency and an 8-bit weight. -/
def PriOk (p : Priority) : Prop := p.dependency < 2 ^ 31 ∧ p.weight < 256

/-- A frame whose fields fit their wire widths (§4.1, §6): 31-bit stream
identifiers, 8-bit Pad Length and weight, 16-bit setting identifiers and
32-bit values, 32-bit error codes with `unknown` only for values RFC 9113
does not define, an 8-octet PING payload, an empty SETTINGS ACK, and an
unknown frame type of an undefined 8-bit code. -/
def WellFormed : Frame → Prop
  | .data s _ pad _ => s < 2 ^ 31 ∧ PadOk pad
  | .headers s _ _ pad pri _ => s < 2 ^ 31 ∧ PadOk pad ∧ ∀ p, pri = some p → PriOk p
  | .priority s p => s < 2 ^ 31 ∧ PriOk p
  | .rstStream s c => s < 2 ^ 31 ∧ c.valid = true
  | .settings ack ps => (ack = true → ps = []) ∧ ∀ p ∈ ps, p.id < 2 ^ 16 ∧ p.value < 2 ^ 32
  | .pushPromise s _ pad promised _ => s < 2 ^ 31 ∧ PadOk pad ∧ promised < 2 ^ 31
  | .ping _ d => d.length = 8
  | .goaway last c _ => last < 2 ^ 31 ∧ c.valid = true
  | .windowUpdate s inc => s < 2 ^ 31 ∧ inc < 2 ^ 31
  | .continuation s _ _ => s < 2 ^ 31
  | .unknown t fl s _ => 10 ≤ t ∧ t < 256 ∧ fl < 256 ∧ s < 2 ^ 31

theorem errorCode_roundtrip (c : ErrorCode) (h : c.valid = true) :
    ErrorCode.ofNat c.toNat = c ∧ c.toNat < 2 ^ 32 := by
  cases c with
  | unknown n =>
    simp only [ErrorCode.valid, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨?_, h.2⟩
    simp only [ErrorCode.toNat]
    unfold ErrorCode.ofNat
    split <;> first | omega | rfl
  | _ => exact ⟨rfl, by decide⟩

theorem frameType_ofNat_unknown {t : Nat} (h : 10 ≤ t) : FrameType.ofNat t = .unknown t := by
  unfold FrameType.ofNat
  split <;> first | omega | rfl

/-- The header a well-formed frame's encoding carries is in range. -/
theorem header_inRange (f : Frame) (hw : WellFormed f) (hl : f.payload.length < 2 ^ 24) :
    f.header.inRange = true := by
  have ht : f.frameType.toNat < 256 := by
    cases f with
    | unknown t _ _ _ => exact hw.2.1
    | _ => simp [Frame.frameType, FrameType.toNat]
  have hf : f.flagBits < 256 := by
    cases f with
    | unknown _ fl _ _ => exact hw.2.2.1
    | _ =>
      simp only [Frame.flagBits, flagIf, flagPadded, flagEndStream, flagEndHeaders, flagPriority,
        flagAck]
      repeat' split
      all_goals omega
  have hs : f.streamId < 2 ^ 31 := by
    cases f <;> simp only [Frame.streamId, WellFormed] at hw ⊢ <;> omega
  show (decide (f.payload.length < 2 ^ 24) && decide (f.frameType.toNat < 256) &&
    decide (f.flagBits < 256) && decide (f.streamId ≤ maxStreamId)) = true
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  simp only [maxStreamId]
  omega

/-! ## Encode, then split and decode -/

/-- §4.1: a well-formed frame is split off the octet stream with its header and
payload, whatever follows. -/
theorem splitFrame_encode (f : Frame) (hw : WellFormed f) (hl : f.payload.length < 2 ^ 24)
    (rest : Bytes) : splitFrame (encode f ++ rest) = some (f.header, f.payload, rest) := by
  unfold splitFrame encode
  rw [List.append_assoc, parseHeader_encodeHeader f.header (header_inRange f hw hl) rfl]
  simp [Frame.header]

theorem beNat_single (x : UInt8) : beNat [x] = x.toNat := by
  rw [beNat_cons]
  simp [beNat]

theorem two_of_length {l : Bytes} (h : l.length = 2) : ∃ a b, l = [a, b] := by
  match l, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩

theorem splitPadded_enc (pad : Option Bytes) (body : Bytes) (hp : PadOk pad) :
    splitPadded pad.isSome (padPrefix pad ++ body ++ padSuffix pad) = (body, pad) := by
  cases pad with
  | none => simp [splitPadded, padPrefix, padSuffix]
  | some p =>
    simp only [PadOk] at hp
    have hx : (UInt8.ofNat p.length).toNat = p.length := by
      simp only [UInt8.toNat_ofNat']; omega
    simp only [splitPadded, padPrefix, padSuffix, padLengthOf, Option.isSome_some, ite_true,
      List.cons_append, List.headD_cons, hx, List.drop_succ_cons,
      List.drop_zero, List.length_append]
    simp

theorem padViolations_ok (t : FrameType) (s fixed : Nat) (pad : Option Bytes) (body : Bytes)
    (hp : PadOk pad) (hf : fixed ≤ body.length) :
    (padViolations t s pad.isSome fixed (padPrefix pad ++ body ++ padSuffix pad)).all
      (fun v => !v.mandatory) = true := by
  cases pad with
  | none =>
    simp only [padViolations, Option.isSome_none, padPrefix, padSuffix, List.nil_append,
      List.append_nil, Bool.false_eq_true, ite_false]
    rw [ite_eq_right (by omega)]
    rfl
  | some p =>
    simp only [PadOk] at hp
    have hx : (UInt8.ofNat p.length).toNat = p.length := by
      simp only [UInt8.toNat_ofNat']; omega
    simp only [padViolations, Option.isSome_some, ite_true, padPrefix, padSuffix, padLengthOf,
      List.cons_append, List.headD_cons, hx, List.length_cons,
      List.length_append]
    rw [ite_eq_right (by simp), ite_eq_right (by omega), ite_eq_right (by omega)]
    split <;> rfl

theorem decodePriority_encode (p : Priority) (hp : PriOk p) (rest : Bytes) :
    decodePriority (encodePriority p ++ rest) = p ∧ (encodePriority p).length = 5 := by
  obtain ⟨hd, hwt⟩ := hp
  have hv : (if p.exclusive then 2 ^ 31 else 0) + p.dependency < 256 ^ 4 := by
    split <;> simp only [Nat.reducePow] at hd ⊢ <;> omega
  refine ⟨?_, by simp [encodePriority]⟩
  have h4 : (encodePriority p ++ rest).take 4 = beBytes ((if p.exclusive then 2 ^ 31 else 0) + p.dependency) 4 := by
    simp [encodePriority]
  have h1 : ((encodePriority p ++ rest).drop 4).take 1 = [UInt8.ofNat p.weight] := by
    simp [encodePriority]
  obtain ⟨e, dep, w⟩ := p
  simp only [decodePriority, h4, h1, beBytes_of_lt hv, beNat_single, UInt8.toNat_ofNat']
  simp only at hd hwt
  cases e <;> simp <;> omega

theorem decodeSettings_encode : ∀ ps : List Setting,
    (∀ p ∈ ps, p.id < 2 ^ 16 ∧ p.value < 2 ^ 32) →
      decodeSettings (ps.flatMap (fun p => beBytes p.id 2 ++ beBytes p.value 4)) = ps ∧
      (ps.flatMap (fun p => beBytes p.id 2 ++ beBytes p.value 4)).length = 6 * ps.length
  | [], _ => ⟨rfl, rfl⟩
  | p :: ps, h => by
    obtain ⟨hi, hv⟩ := h p (by simp)
    obtain ⟨ih, hl⟩ := decodeSettings_encode ps (fun q hq => h q (by simp [hq]))
    obtain ⟨i0, i1, hi2⟩ := two_of_length (length_beBytes p.id 2)
    obtain ⟨v0, v1, v2, v3, hv4⟩ := four_of_length (length_beBytes p.value 4)
    have hid : beNat [i0, i1] = p.id := by rw [← hi2, beBytes_of_lt (by simpa using hi)]
    have hval : beNat [v0, v1, v2, v3] = p.value := by rw [← hv4, beBytes_of_lt (by simpa using hv)]
    simp only [List.flatMap_cons, hi2, hv4, List.cons_append, List.nil_append, decodeSettings]
    refine ⟨?_, ?_⟩
    · rw [ih, hid, hval]
    · simp only [List.length_cons]
      omega

theorem bits_data (a b : Bool) :
    bit (flagIf a flagPadded + flagIf b flagEndStream) 3 = a ∧
      bit (flagIf a flagPadded + flagIf b flagEndStream) 0 = b := by
  cases a <;> cases b <;> decide

theorem bits_headers (a b c d : Bool) :
    bit (flagIf a flagPriority + flagIf b flagPadded + flagIf c flagEndHeaders + flagIf d flagEndStream) 5 = a ∧
    bit (flagIf a flagPriority + flagIf b flagPadded + flagIf c flagEndHeaders + flagIf d flagEndStream) 3 = b ∧
    bit (flagIf a flagPriority + flagIf b flagPadded + flagIf c flagEndHeaders + flagIf d flagEndStream) 2 = c ∧
    bit (flagIf a flagPriority + flagIf b flagPadded + flagIf c flagEndHeaders + flagIf d flagEndStream) 0 = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem bits_push (a b : Bool) :
    bit (flagIf a flagPadded + flagIf b flagEndHeaders) 3 = a ∧
      bit (flagIf a flagPadded + flagIf b flagEndHeaders) 2 = b := by
  cases a <;> cases b <;> decide

/-- Wire format, §4.1 and §6: a well-formed frame decodes back to itself. -/
theorem decodeFrame_encode (f : Frame) (hw : WellFormed f) :
    decodeFrame f.header f.payload = some f := by
  cases f with
  | data s es pad d =>
    obtain ⟨-, hp⟩ := hw
    obtain ⟨hb3, hb0⟩ := bits_data pad.isSome es
    simp only [decodeFrame, structurallyValid, structuralViolations, decodeBody, Frame.header,
      Frame.payload, Frame.flagBits, Frame.frameType, FrameType.toNat, Frame.streamId,
      FrameHeader.padded, FrameHeader.endStream, FrameType.ofNat, hb3, hb0,
      padViolations_ok _ _ 0 pad d hp (Nat.zero_le _), splitPadded_enc pad d hp, ite_true]
  | headers s es eh pad pri frag =>
    obtain ⟨-, hp, hpri⟩ := hw
    cases pri with
    | none =>
      obtain ⟨hb5, hb3, hb2, hb0⟩ := bits_headers false pad.isSome eh es
      have hpv := padViolations_ok .headers s 0 pad ([] ++ frag) hp (Nat.zero_le _)
      have hsp := splitPadded_enc pad ([] ++ frag) hp
      simp only [List.nil_append] at hpv hsp
      simp only [decodeFrame, structurallyValid, structuralViolations, decodeBody, Frame.header,
        Frame.payload, Frame.flagBits, Frame.frameType, FrameType.toNat, Frame.streamId,
        FrameHeader.padded, FrameHeader.endStream, FrameHeader.endHeaders,
        FrameHeader.priorityFlag, FrameType.ofNat, hb3, hb5, hb2, hb0, Option.isSome_none,
        Bool.false_eq_true, ite_false, List.append_nil, hpv, hsp, ite_true]
    | some pr =>
      obtain ⟨hb5, hb3, hb2, hb0⟩ := bits_headers true pad.isSome eh es
      obtain ⟨hdec, hlen⟩ := decodePriority_encode pr (hpri pr rfl) frag
      have hpv := padViolations_ok .headers s 5 pad (encodePriority pr ++ frag) hp
        (by simp [hlen])
      have hsp := splitPadded_enc pad (encodePriority pr ++ frag) hp
      simp only [← List.append_assoc] at hpv hsp
      have ht : (encodePriority pr ++ frag).take 5 = encodePriority pr := by simp [← hlen]
      have hd : (encodePriority pr ++ frag).drop 5 = frag := by simp [← hlen]
      have hdec' := (decodePriority_encode pr (hpri pr rfl) []).1
      simp only [List.append_nil] at hdec'
      simp only [decodeFrame, structurallyValid, structuralViolations, decodeBody, Frame.header,
        Frame.payload, Frame.flagBits, Frame.frameType, FrameType.toNat, Frame.streamId,
        FrameHeader.padded, FrameHeader.endStream, FrameHeader.endHeaders,
        FrameHeader.priorityFlag, FrameType.ofNat, hb3, hb5, hb2, hb0, Option.isSome_some,
        ite_true, hpv, hsp, ht, hd, hdec']
  | priority s p =>
    obtain ⟨-, hp⟩ := hw
    have hd := (decodePriority_encode p hp []).1
    have hl := (decodePriority_encode p hp []).2
    simp only [List.append_nil] at hd
    simp only [decodeFrame, structurallyValid, structuralViolations, decodeBody, Frame.header,
      Frame.payload, Frame.frameType, FrameType.toNat, Frame.streamId, FrameType.ofNat, hl, hd]
    rfl
  | rstStream s c =>
    obtain ⟨-, hc⟩ := hw
    obtain ⟨h1, h2⟩ := errorCode_roundtrip c hc
    simp only [decodeFrame, structurallyValid, structuralViolations, decodeBody, Frame.header,
      Frame.payload, Frame.frameType, FrameType.toNat, Frame.streamId, FrameType.ofNat,
      length_beBytes, beBytes_of_lt (show c.toNat < 256 ^ 4 by simpa using h2), h1]
    rfl
  | settings ack ps =>
    obtain ⟨hack, hps⟩ := hw
    obtain ⟨hd, hl⟩ := decodeSettings_encode ps hps
    have hb0 : bit (flagIf ack flagAck) 0 = ack := by cases ack <;> decide
    have hsv : structurallyValid (Frame.settings ack ps).header
        (Frame.settings ack ps).payload = true := by
      cases ack with
      | false =>
        simp only [structurallyValid, structuralViolations, Frame.header, Frame.payload,
          Frame.frameType, FrameType.toNat, FrameType.ofNat, FrameHeader.ack, Frame.flagBits, hb0, hl]
        simp
      | true =>
        rw [hack rfl]
        decide
    unfold decodeFrame
    rw [hsv]
    simp only [↓reduceIte, decodeBody, Frame.header, Frame.payload, Frame.flagBits, Frame.frameType,
      FrameType.toNat, Frame.streamId, FrameType.ofNat, FrameHeader.ack, hb0, hd]
  | pushPromise s eh pad promised frag =>
    obtain ⟨-, hp, hpr⟩ := hw
    obtain ⟨hb3, hb2⟩ := bits_push pad.isSome eh
    have hpv := padViolations_ok .pushPromise s 4 pad (beBytes promised 4 ++ frag) hp (by simp)
    have hsp := splitPadded_enc pad (beBytes promised 4 ++ frag) hp
    simp only [← List.append_assoc] at hpv hsp
    have ht : (beBytes promised 4 ++ frag).take 4 = beBytes promised 4 := by simp
    have hd : (beBytes promised 4 ++ frag).drop 4 = frag := by simp
    have hv : beNat (beBytes promised 4) % 2 ^ 31 = promised := by
      rw [beBytes_of_lt (by simp only [Nat.reducePow] at hpr ⊢; omega)]
      exact Nat.mod_eq_of_lt hpr
    simp only [decodeFrame, structurallyValid, structuralViolations, decodeBody, Frame.header,
      Frame.payload, Frame.flagBits, Frame.frameType, FrameType.toNat, Frame.streamId,
      FrameHeader.padded, FrameHeader.endHeaders, FrameType.ofNat, hb3, hb2, hpv, hsp, ht, hd,
      hv, ite_true]
  | ping ack d =>
    have hb0 : bit (flagIf ack flagAck) 0 = ack := by cases ack <;> decide
    simp only [WellFormed] at hw
    simp only [decodeFrame, structurallyValid, structuralViolations, decodeBody, Frame.header,
      Frame.payload, Frame.flagBits, Frame.frameType, FrameType.toNat, Frame.streamId,
      FrameType.ofNat, FrameHeader.ack, hb0, hw]
    rfl
  | goaway last c dbg =>
    obtain ⟨hl, hc⟩ := hw
    obtain ⟨h1, h2⟩ := errorCode_roundtrip c hc
    have hlen : (beBytes last 4 ++ beBytes c.toNat 4).length = 8 := by simp
    have ht : (beBytes last 4 ++ beBytes c.toNat 4 ++ dbg).take 4 = beBytes last 4 := by simp
    have ht2 : ((beBytes last 4 ++ beBytes c.toNat 4 ++ dbg).drop 4).take 4 = beBytes c.toNat 4 := by
      simp
    have hd : (beBytes last 4 ++ beBytes c.toNat 4 ++ dbg).drop 8 = dbg := List.drop_left' hlen
    have hv : beNat (beBytes last 4) % 2 ^ 31 = last := by
      rw [beBytes_of_lt (by simp only [Nat.reducePow] at hl ⊢; omega)]
      exact Nat.mod_eq_of_lt hl
    have hsv : structurallyValid (Frame.goaway last c dbg).header
        (Frame.goaway last c dbg).payload = true := by
      have h8 : ¬ (beBytes last 4 ++ beBytes c.toNat 4 ++ dbg).length < 8 := by
        rw [List.length_append, hlen]; omega
      simp only [structurallyValid, structuralViolations, Frame.header, Frame.payload,
        Frame.frameType, FrameType.toNat, FrameType.ofNat, h8, ite_false]
      rfl
    unfold decodeFrame
    rw [hsv]
    simp only [↓reduceIte, decodeBody, Frame.header, Frame.payload, Frame.frameType, FrameType.toNat,
      Frame.streamId, FrameType.ofNat, ht, ht2, hd, hv,
      beBytes_of_lt (show c.toNat < 256 ^ 4 by simpa using h2), h1]
  | windowUpdate s inc =>
    obtain ⟨-, hi⟩ := hw
    have hv : beNat (beBytes inc 4) % 2 ^ 31 = inc := by
      rw [beBytes_of_lt (by simp only [Nat.reducePow] at hi ⊢; omega)]
      exact Nat.mod_eq_of_lt hi
    simp only [decodeFrame, structurallyValid, structuralViolations, decodeBody, Frame.header,
      Frame.payload, Frame.frameType, FrameType.toNat, Frame.streamId, FrameType.ofNat, hv,
      length_beBytes]
    rfl
  | continuation s eh frag =>
    have hb2 : bit (flagIf eh flagEndHeaders) 2 = eh := by cases eh <;> decide
    simp only [decodeFrame, structurallyValid, structuralViolations, decodeBody, Frame.header,
      Frame.payload, Frame.flagBits, Frame.frameType, FrameType.toNat, Frame.streamId,
      FrameType.ofNat, FrameHeader.endHeaders, hb2]
    rfl
  | unknown t fl s p =>
    obtain ⟨ht, -, -, -⟩ := hw
    simp only [decodeFrame, structurallyValid, structuralViolations, decodeBody, Frame.header,
      Frame.payload, Frame.flagBits, Frame.frameType, FrameType.toNat, Frame.streamId,
      frameType_ofNat_unknown ht]
    rfl

/-! ## Satisfiable: receiving and sending frames -/

/-- The violation to report: a required connection error if there is one
(§4.2, §5.4: a stream error must not narrow a required connection error),
otherwise the first. -/
def pickViolation (vs : List Violation) : Option Violation :=
  match vs.find? (fun w => w.mandatory && w.scope == .connection) with
  | some v => some v
  | none => vs.head?

theorem pickViolation_allowed {vs : List Violation} {v : Violation} (h : pickViolation vs = some v) :
    v ∈ vs ∧ (v.scope ≠ .connection → ∀ w ∈ vs, w.mandatory = true → w.scope ≠ .connection) := by
  unfold pickViolation at h
  cases hf : vs.find? (fun w => w.mandatory && w.scope == .connection) with
  | some v' =>
    rw [hf] at h
    simp only [Option.some.injEq] at h
    subst h
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨hm, fun hs => absurd hp.2 hs⟩
  | none =>
    rw [hf] at h
    refine ⟨List.mem_of_mem_head? h, fun _ w hw hm hs => ?_⟩
    have := List.find?_eq_none.mp hf w hw
    simp [hm, hs] at this

theorem pickViolation_some {vs : List Violation} (h : vs ≠ []) : ∃ v, pickViolation vs = some v := by
  unfold pickViolation
  cases vs.find? (fun w => w.mandatory && w.scope == .connection) with
  | some v => exact ⟨v, rfl⟩
  | none =>
    cases vs with
    | nil => exact absurd rfl h
    | cons v _ => exact ⟨v, rfl⟩

/-- What the reference reader reports for a complete frame. -/
def readFrame (m : Nat) (h : FrameHeader) (p : Bytes) : Except Violation Frame :=
  match decodeFrame h p with
  | some f => if h.length ≤ m then .ok f else
      match pickViolation (frameViolations m h p) with
      | some v => .error v
      | none => .ok f
  | none =>
      match pickViolation (frameViolations m h p) with
      | some v => .error v
      | none => .ok (decodeBody h p)

theorem frameViolations_ne_nil_of_none {m : Nat} {h : FrameHeader} {p : Bytes}
    (hd : decodeFrame h p = none) : frameViolations m h p ≠ [] := by
  unfold decodeFrame at hd
  split at hd
  · cases hd
  · rename_i hs
    intro he
    unfold frameViolations at he
    rw [List.append_eq_nil_iff] at he
    apply hs
    unfold structurallyValid
    rw [he.2]
    rfl

theorem frameViolations_ne_nil_of_large {m : Nat} {h : FrameHeader} {p : Bytes}
    (hl : ¬ h.length ≤ m) : frameViolations m h p ≠ [] := by
  unfold frameViolations
  rw [ite_eq_left (by omega)]
  simp

theorem readFrame_allowed (m : Nat) (h : FrameHeader) (p : Bytes) :
    DecodeAllowed m h p (readFrame m h p) := by
  unfold readFrame
  cases hd : decodeFrame h p with
  | some f =>
    simp only
    by_cases hl : h.length ≤ m
    · rw [ite_eq_left hl]
      exact ⟨hl, hd⟩
    · rw [ite_eq_right hl]
      obtain ⟨v, hv⟩ := pickViolation_some (frameViolations_ne_nil_of_large (p := p) hl)
      rw [hv]
      exact pickViolation_allowed hv
  | none =>
    simp only
    obtain ⟨v, hv⟩ := pickViolation_some (frameViolations_ne_nil_of_none (m := m) hd)
    rw [hv]
    exact pickViolation_allowed hv

/-- The reference reader: wait while no complete frame starts the octets,
else split one off and decode it. -/
def refRead (m : Nat) (bs : Bytes) : ReadResult :=
  match splitFrame bs with
  | none => .more
  | some (h, p, rest) => .frame h p (readFrame m h p) rest

/-- The reference writer: `encode f` for every frame with its header in range
that decodes back to itself. -/
def refWrite (f : Frame) : Option Bytes :=
  if f.header.inRange = true ∧ decodeFrame f.header f.payload = some f then some (encode f) else none

/-- Satisfiable, receiving: every report of `refRead` is one `ReadAllowed`
permits. -/
theorem refRead_allowed (m : Nat) (bs : Bytes) : ReadAllowed m bs (refRead m bs) := by
  unfold refRead
  cases hs : splitFrame bs with
  | none => exact hs
  | some t =>
    obtain ⟨h, p, rest⟩ := t
    exact ⟨hs, readFrame_allowed m h p⟩

/-- Satisfiable, sending: every frame written is `encode f` (§4.1, §6:
reserved bits and unused flags unset). -/
theorem refWrite_sound (f : Frame) (bs : Bytes) (h : refWrite f = some bs) : bs = encode f := by
  simp only [refWrite] at h
  split at h
  · simp only [Option.some.injEq] at h
    exact h.symm
  · cases h

/-- Every frame with its header fields in range that `decodeFrame` gives back
from its own encoding is written. -/
theorem refWrite_complete (f : Frame) (hr : f.header.inRange = true)
    (hd : decodeFrame f.header f.payload = some f) : (refWrite f).isSome = true := by
  simp [refWrite, hr, hd]

/-- The witness does real work: a PING with data 1..8 is written, and read
back as that PING with nothing left over. -/
example : splitFrame (encode (.ping false [1, 2, 3, 4, 5, 6, 7, 8])) =
      some (⟨8, 6, 0, false, 0⟩, [1, 2, 3, 4, 5, 6, 7, 8], []) ∧
    readFrame minMaxFrameSize ⟨8, 6, 0, false, 0⟩ [1, 2, 3, 4, 5, 6, 7, 8] =
      .ok (.ping false [1, 2, 3, 4, 5, 6, 7, 8]) := ⟨by decide +kernel, rfl⟩

/-- The receiver that only waits is refused: an empty SETTINGS frame is
complete, so waiting on its octets is not a report `ReadAllowed` permits. -/
theorem wait_refused : ¬ ReadAllowed minMaxFrameSize (encode (.settings false [])) .more := by
  have hs : splitFrame (encode (.settings false [])) = some (⟨0, 4, 0, false, 0⟩, [], []) := by
    decide +kernel
  intro hr
  simp only [ReadAllowed] at hr
  rw [hs] at hr
  cases hr

end Http2.Properties
