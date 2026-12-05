import Http2Proofs.Lemmas.Read
import Http2Proofs.Lemmas.Send

/-! # The translated frame reader, octet by octet, against RFC 9113

`frame_reader_rfc`: the translated `FrameParser`, fed octet by octet from a
fresh parser with the receiver's SETTINGS_MAX_FRAME_SIZE, waits exactly
while no complete frame starts the octets (`Http2.splitFrame`), gives a
complete frame as `Http2.ReadAllowed` allows, and refuses only as the RFC
allows (`Permitted`), whatever octets complete the frame. -/

open Aeneas Aeneas.Std Result fictionet_proto_http2

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace ProtoHttp2

set_option quotPrecheck false in
/-- The spec's octets for translated octets. -/
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

/-! ## The states the reader reaches -/

/-- What every state the reader reaches from a fresh parser keeps: its
numbers fit their fields, and the header parser has read at most eight
octets while the header is read. -/
def Inv (c : Cfg) : Prop := c.Fits ∧ (c.state = .Header → c.hp.read.val ≤ 8)

theorem inv_c0 (mx : U32) : Inv (c0 mx) := ⟨fits_c0 mx, fun _ => by simp [c0, hp0]⟩

theorem inv_refusal (mx : U32) (e : http2.Error) : Inv (refusal mx e) :=
  ⟨fits_refusal mx e, fun h => by simp [refusal, c0] at h⟩

theorem inv_advance {c c' : Cfg} (h : advanceC c = .ok c') (hc : c.Fits) (hs : c.state ≠ .Header) :
    Inv c' := by
  refine ⟨advanceC_fits hc h, fun hh => ?_⟩
  exact absurd (advanceC_header h hh).1 hs

theorem inv_byte (c : Cfg) (hi : Inv c) (b : U8) : Inv (byteC c b) := by
  obtain ⟨hc, hh⟩ := hi
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := hc
  have hmb := max_big
  unfold byteC
  split
  · exact ⟨⟨f1, f2, f3, f4, f5, f6, f7, f8⟩, hh⟩
  cases ha : advByteC c b with
  | error e => exact inv_refusal _ e
  | ok c' =>
    simp only [settleC]
    unfold advByteC at ha
    by_cases hr : Usize.max < c.read + 1
    · rw [ite_t _ _ hr] at ha; cases ha
    rw [ite_f _ _ hr] at ha
    split at ha
    · -- the header
      rename_i hs
      have hk := hh hs
      split at ha
      · rename_i hout
        have hk8 : c.hp.read.val ≠ 8 := by
          intro h8
          simp [hpStep, h8] at hout
        refine ⟨advanceC_fits (c := { c with hp := { hpStep c.hp b with out := none }, read := c.read + 1 })
          ⟨f1, f2, f3, f4, by simp; omega, f6, f7, f8⟩ ha, fun h' => ?_⟩
        obtain ⟨-, rfl⟩ := advanceC_header ha h'
        simp only [hpStep, hk8, ↓reduceIte]
        simp [u8_val]
        all_goals omega
      · cases ha
      · split at ha
        · cases ha
        · rename_i w hw
          have hw8 := fieldsN_le hw
          exact inv_advance ha ⟨f1, f2, f3, f4, by simp; omega, by simp; omega, f7, f8⟩ (by simp)
    · -- the fixed fields
      rename_i hs
      split at ha
      · split at ha
        · cases ha
        · split at ha
          · cases ha
          · rename_i hfr
            exact inv_advance ha ⟨f1, by simp; omega, f3, f4, by simp; omega, f6, f7,
              by simp; have := u8_lt b; omega⟩ (by simp [hs])
      · split at ha
        · cases ha
        · rename_i hfr
          exact inv_advance ha ⟨by simp; omega, by simp; omega, f3, f4, by simp; omega, f6, f7, f8⟩ (by simp [hs])
    · -- the content
      rename_i hs
      split at ha
      · split at ha
        · split at ha
          · cases ha
          · split at ha
            · cases ha
            · exact inv_advance ha ⟨f1, f2, by simp, by simp, by simp; omega, f6, by simp; omega, f8⟩ (by simp [hs])
        · split at ha
          · cases ha
          · exact inv_advance ha ⟨f1, f2, by simp; omega, by simp, by simp; omega, f6,
              by simp; omega, f8⟩ (by simp [hs])
      · split at ha
        · cases ha
        · exact inv_advance ha ⟨f1, f2, f3, f4, by simp; omega, f6, by simp; omega, f8⟩ (by simp [hs])
    · -- the padding
      rename_i hs
      split at ha
      · cases ha
      · split at ha
        · cases ha
        · exact inv_advance ha ⟨f1, f2, f3, f4, by simp; omega, f6, f7, by simp; omega⟩ (by simp [hs])
    · -- given
      rename_i hs
      exact inv_advance ha ⟨f1, f2, f3, f4, by simp; omega, f6, f7, f8⟩ (by simp [hs])

theorem inv_feed (c : Cfg) (hi : Inv c) (l : List U8) : Inv (feedC c l).1 := by
  induction l generalizing c with
  | nil => exact hi
  | cons b l ih =>
    by_cases hf : fullC c = true
    · rw [feedC_full _ _ hf]; exact hi
    · rw [feedC_open _ _ _ (by simpa using hf)]
      exact ih _ (inv_byte c hi b)

/-! ## The translated reader is the reader on numbers -/

/-- The translated `Bytewise::byte` of the frame reader. -/
local notation "byteT" => http2.FrameParser.Insts.Fictionet_codecParseBytewise.byte

theorem byteC_full (c : Cfg) (b : U8) (hf : fullC c = true) : byteC c b = c := by
  simp [byteC, hf]

/-- The translated reader given octets one at a time (`List.foldlM`, which
goes on past the end of a frame, where `byte` changes nothing) ends where
`feedC` ends. -/
theorem fold_eq (c : Cfg) (hi : Inv c) (l : List U8) :
    l.foldlM byteT c.toP = ok (feedC c l).1.toP := by
  induction l generalizing c with
  | nil => rfl
  | cons b l ih =>
    simp only [List.foldlM_cons, byte_eq c hi.1 hi.2 b, bind_tc_ok]
    rw [ih _ (inv_byte c hi b)]
    by_cases hf : fullC c = true
    · rw [byteC_full c b hf, feedC_full _ _ hf, feedC_full _ _ hf]
    · rw [feedC_open _ _ _ (by simpa using hf)]

theorem stop_eq (c : Cfg) (hc : c.Fits) :
    http2.FrameParser.Insts.Fictionet_codecParseParseFrameError.end c.toP =
      ok ((if c.read = 0 then .Ok () else if stEq c.state .Given then .Ok () else .Err .Cut), c.toP) := by
  unfold http2.FrameParser.Insts.Fictionet_codecParseParseFrameError.end
  have hr : (c.toP.read = 0#usize) ↔ c.read = 0 := uz_zero_iff _ hc.read
  by_cases h0 : c.read = 0
  · have h' : c.toP.read = 0#usize := hr.mpr h0
    simp only [h', ↓reduceIte, h0]
  · have : ¬ c.toP.read = 0#usize := fun h => h0 (hr.mp h)
    simp only [this, ↓reduceIte, h0, toP_state, state_eq, bind_ok]
    cases stEq c.state .Given <;> rfl

/-! ## The octets the reader has taken -/

theorem tailC_read (c : Cfg) : (tailC c).read = c.read := by
  unfold tailC
  split
  · split
    · split <;> rfl
    · rfl
  · split <;> rfl
  · rfl

theorem tailC_mx (c : Cfg) : (tailC c).mx = c.mx := by
  unfold tailC
  split
  · split
    · split <;> rfl
    · rfl
  · split <;> rfl
  · rfl

theorem advanceC_mx {c c' : Cfg} (h : advanceC c = .ok c') : c'.mx = c.mx := by
  unfold advanceC at h
  split at h
  · split at h
    · cases hb : beginBodyC c with
      | error e => rw [hb] at h; cases h
      | ok c1 =>
        rw [hb] at h
        cases h
        obtain ⟨pl, rfl, -, -⟩ := beginBodyC_spec hb
        rw [tailC_mx]
    · cases h; rfl
  · cases h; exact tailC_mx c

/-- One octet keeps the reader's limit. -/
theorem byteC_mx (c : Cfg) (b : U8) : (byteC c b).mx = c.mx := by
  unfold byteC
  split
  · rfl
  cases ha : advByteC c b with
  | error e => rfl
  | ok c' =>
    simp only [settleC]
    unfold advByteC at ha
    split at ha
    · cases ha
    split at ha
    · split at ha
      · rw [advanceC_mx ha]
      · cases ha
      · split at ha
        · cases ha
        · rw [advanceC_mx ha]
    · split at ha
      · split at ha
        · cases ha
        · split at ha
          · cases ha
          · rw [advanceC_mx ha]
      · split at ha
        · cases ha
        · rw [advanceC_mx ha]
    · split at ha
      · split at ha
        · split at ha
          · cases ha
          · split at ha
            · cases ha
            · rw [advanceC_mx ha]
        · split at ha
          · cases ha
          · rw [advanceC_mx ha]
      · split at ha
        · cases ha
        · rw [advanceC_mx ha]
    · split at ha
      · cases ha
      · split at ha
        · cases ha
        · rw [advanceC_mx ha]
    · rw [advanceC_mx ha]

theorem advanceC_read {c c' : Cfg} (h : advanceC c = .ok c') : c'.read = c.read := by
  unfold advanceC at h
  split at h
  · split at h
    · cases hb : beginBodyC c with
      | error e => rw [hb] at h; cases h
      | ok c1 =>
        rw [hb] at h
        cases h
        obtain ⟨pl, rfl, -, -⟩ := beginBodyC_spec hb
        rw [tailC_read]
    · cases h; rfl
  · cases h; exact tailC_read c

/-- One octet either refuses the frame or is counted. -/
theorem byte_count (c : Cfg) (b : U8) (hf : fullC c = false) :
    (∃ e, byteC c b = refusal c.mx e) ∨ (byteC c b).read = c.read + 1 := by
  unfold byteC
  rw [hf]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases ha : advByteC c b with
  | error e => exact Or.inl ⟨e, rfl⟩
  | ok c' =>
    refine Or.inr ?_
    simp only [settleC]
    unfold advByteC at ha
    split at ha
    · cases ha
    split at ha
    · split at ha
      · rw [advanceC_read ha]
      · cases ha
      · split at ha
        · cases ha
        · rw [advanceC_read ha]
    · split at ha
      · split at ha
        · cases ha
        · split at ha
          · cases ha
          · rw [advanceC_read ha]
      · split at ha
        · cases ha
        · rw [advanceC_read ha]
    · split at ha
      · split at ha
        · split at ha
          · cases ha
          · split at ha
            · cases ha
            · rw [advanceC_read ha]
        · split at ha
          · cases ha
          · rw [advanceC_read ha]
      · split at ha
        · cases ha
        · rw [advanceC_read ha]
    · split at ha
      · cases ha
      · split at ha
        · cases ha
        · rw [advanceC_read ha]
    · rw [advanceC_read ha]

theorem refusal_full (mx : U32) (e : http2.Error) (l : List U8) :
    feedC (refusal mx e) l = (refusal mx e, l) :=
  feedC_full _ _ (fullC_refusal mx e)

/-- Feeding either ends in a refusal or counts every octet it took. -/
theorem feed_count (c : Cfg) (l : List U8) :
    (∃ e, (feedC c l).1 = refusal c.mx e) ∨
      (feedC c l).1.read + (feedC c l).2.length = c.read + l.length := by
  induction l generalizing c with
  | nil => exact Or.inr rfl
  | cons b l ih =>
    by_cases hf : fullC c = true
    · rw [feedC_full _ _ hf]
      exact Or.inr rfl
    · rw [feedC_open _ _ _ (by simpa using hf)]
      rcases byte_count c b (by simpa using hf) with ⟨e, he⟩ | hr
      · rw [he, refusal_full]
        exact Or.inl ⟨e, rfl⟩
      · rcases ih (byteC c b) with h | h
        · rw [byteC_mx] at h
          exact Or.inl h
        · refine Or.inr ?_
          rw [h, hr, List.length_cons]
          omega

theorem fullC_out (c : Cfg) (h : fullC c = false) : c.out = none := by
  unfold fullC at h
  cases ho : c.out
  · rfl
  · rw [ho] at h; simp at h

theorem fullC_state (c : Cfg) (h : fullC c = false) : stEq c.state .Given = false := by
  unfold fullC at h
  cases hs : c.state <;> rw [hs] at h <;> simp_all [stEq]

theorem next_none (c : Cfg) (h : c.out = none) : ({ c with out := none } : Cfg) = c := by
  cases c
  simp_all

/-! ## Frames at the front of the octets -/

theorem split_of (h9 p rest : List U8) (h9l : h9.length = 9) (hpl : p.length = (hdrOf h9).length.val) :
    Http2.splitFrame (octs (h9 ++ p ++ rest)) = some (specHdr h9, octs p, octs rest) := by
  match h9, h9l with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8], _ =>
    unfold Http2.splitFrame
    rw [List.append_assoc, parse_hdr]
    simp only [specHdr_length, List.length_map, List.length_append, hpl]
    simp only [Nat.le_add_right, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
    rw [← hpl, ← List.map_take, ← List.map_drop, List.take_left, List.drop_left]
    exact ⟨rfl, rfl⟩

theorem split_inv (w : List U8) (H : Http2.FrameHeader) (P R : Http2.Bytes)
    (h : Http2.splitFrame (octs w) = some (H, P, R)) :
    ∃ h9 p rest, w = h9 ++ p ++ rest ∧ h9.length = 9 ∧ p.length = (hdrOf h9).length.val ∧
      H = specHdr h9 ∧ P = octs p ∧ R = octs rest := by
  match w with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: r =>
    have hp := parse_hdr a0 a1 a2 a3 a4 a5 a6 a7 a8 r
    have hw : a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: r =
        [a0, a1, a2, a3, a4, a5, a6, a7, a8] ++ r := rfl
    rw [hw] at h
    unfold Http2.splitFrame at h
    rw [hp] at h
    simp only at h
    split at h
    · rename_i hle
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [List.length_map, specHdr_length] at hle
      refine ⟨[a0, a1, a2, a3, a4, a5, a6, a7, a8], r.take (hdrOf [a0, a1, a2, a3, a4, a5, a6, a7, a8]).length.val,
        r.drop (hdrOf [a0, a1, a2, a3, a4, a5, a6, a7, a8]).length.val, ?_, rfl, ?_, rfl, ?_, ?_⟩
      · simp
      · simp; omega
      · rw [specHdr_length, List.map_take]
      · rw [specHdr_length, List.map_drop]
    · cases h
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] => simp [Http2.splitFrame, Http2.parseHeader] at h

/-- Octets that start no complete frame, made one by octets after them. -/
theorem complete_of_none (bs : List U8) (h : Http2.splitFrame (octs bs) = none) :
    ∃ zs h9 p, zs ≠ [] ∧ bs ++ zs = h9 ++ p ∧ h9.length = 9 ∧ p.length = (hdrOf h9).length.val := by
  by_cases hl : bs.length < 9
  · let h9 := bs ++ List.replicate (9 - bs.length) 0#u8
    let L := (hdrOf h9).length.val
    refine ⟨List.replicate (9 - bs.length) 0#u8 ++ List.replicate L 0#u8, h9, List.replicate L 0#u8,
      by simp; omega, by simp [h9], by simp [h9]; omega, by simp [L]⟩
  · obtain ⟨h9, r, rfl, h9l⟩ : ∃ h9 r, bs = h9 ++ r ∧ h9.length = 9 :=
      ⟨bs.take 9, bs.drop 9, (List.take_append_drop 9 bs).symm, by simp; omega⟩
    have hlt : r.length < (hdrOf h9).length.val := by
      by_contra hc
      have := split_of h9 (r.take (hdrOf h9).length.val) (r.drop (hdrOf h9).length.val) h9l
        (by simp; omega)
      rw [List.append_assoc, List.take_append_drop] at this
      rw [this] at h
      cases h
    refine ⟨List.replicate ((hdrOf h9).length.val - r.length) 0#u8, h9,
      r ++ List.replicate ((hdrOf h9).length.val - r.length) 0#u8, by simp; omega, by simp, h9l,
      by simp; omega⟩

/-! ## Feeding stops only when the reader is full -/

theorem feed_suffix (c : Cfg) (l : List U8) : ∃ n, (feedC c l).2 = l.drop n := by
  induction l generalizing c with
  | nil => exact ⟨0, rfl⟩
  | cons b l ih =>
    by_cases hf : fullC c = true
    · exact ⟨0, by rw [feedC_full _ _ hf]; rfl⟩
    · rw [feedC_open _ _ _ (by simpa using hf)]
      obtain ⟨n, hn⟩ := ih (byteC c b)
      exact ⟨n + 1, by rw [hn]; rfl⟩

theorem feed_left_full (c : Cfg) (l : List U8) (h : (feedC c l).2 ≠ []) : fullC (feedC c l).1 = true := by
  induction l generalizing c with
  | nil => exact absurd rfl h
  | cons b l ih =>
    by_cases hf : fullC c = true
    · rw [feedC_full _ _ hf]; exact hf
    · rw [feedC_open _ _ _ (by simpa using hf)] at h ⊢
      exact ih _ h

theorem feed_len (c : Cfg) (l : List U8) : (feedC c l).2.length ≤ l.length := by
  obtain ⟨n, hn⟩ := feed_suffix c l
  rw [hn]; simp

/-- A full reader that leaves exactly the octets `b` after `a` stopped at the
end of `a`. -/
theorem feed_prefix (c t : Cfg) (a b : List U8) (h : feedC c (a ++ b) = (t, b)) (_ht : fullC t = true) :
    feedC c a = (t, []) := by
  unfold feedC at h
  rw [CodecInputProofs.feed_cut] at h
  split at h
  · rename_i h0
    have e : feedC c a = ((feedC c a).1, []) := Prod.ext rfl h0
    rw [e]
    congr 1
    by_cases hf : fullC (feedC c a).1 = true
    · have := feedC_full _ b hf
      unfold feedC at this
      rw [this] at h
      exact (Prod.mk.inj h).1
    · cases b with
      | nil =>
        have := feedC_nil (feedC c a).1
        unfold feedC at this
        rw [this] at h
        exact (Prod.mk.inj h).1
      | cons x b' =>
        have := feedC_open (feedC c a).1 x b' (by simpa using hf)
        unfold feedC at this
        rw [this] at h
        have hl := feed_len (byteC (feedC c a).1 x) b'
        unfold feedC at hl
        rw [h] at hl
        simp at hl
  · rename_i h0
    have := congrArg (fun r => r.2.length) h
    simp only [List.length_append] at this
    exact absurd (List.length_eq_zero_iff.mp (by omega)) h0

theorem refusal_out (mx : U32) (e : http2.Error) : (refusal mx e).out = some (.Err e) := rfl

theorem refusal_inj {mx mx' : U32} {e e' : http2.Error} (h : refusal mx e = refusal mx' e') :
    e = e' := by
  have := congrArg Cfg.out h
  simpa [refusal_out] using this

/-- A refusal after the first `n` octets is one the RFC allows whatever
octets complete them to a frame. -/
theorem refuse_permitted (mx : U32) (hm : 256 ≤ mx.val) (pre : List U8) (e : http2.Error)
    (h : feedC (c0 mx) pre = (refusal mx e, []))
    (w : List U8) (hw : pre <+: w) (H : Http2.FrameHeader) (P R : Http2.Bytes)
    (hs : Http2.splitFrame (octs w) = some (H, P, R)) : Permitted mx.val e H P := by
  obtain ⟨t, rfl⟩ := hw
  obtain ⟨h9, p, rest, hwe, h9l, hpl, rfl, rfl, rfl⟩ := split_inv _ H P R hs
  have hop := op_frame mx h9 p rest h9l hpl
  rw [← hwe, feedC_append _ _ _ _ h, feedC_full _ _ (fullC_refusal mx e)] at hop
  have hrr := read_rfc (mx := mx) h9 p h9l hpl hm
  cases hr : rustRead mx h9 p with
  | frame f =>
    rw [hr] at hop
    obtain ⟨-, ho, -⟩ := hop
    simp [refusal_out] at ho
  | refused e' k =>
    rw [hr] at hop hrr
    obtain ⟨h1, -⟩ := hop
    have := refusal_inj (Prod.mk.inj h1).1
    subst this
    exact hrr

/-! ## The whole reader against RFC 9113

The statement below names nothing of this folder: the map from the reader's
values to the spec's is written out in these notations. -/

/- The rules on a received frame's own content, for the connection state
`c` (`frameContent`): the settings of a SETTINGS frame without ACK (§6.5.2,
§6.9.2), the promised stream of a PUSH_PROMISE (§6.6), the increment of a
WINDOW_UPDATE (§6.9), as `Http2.receiveViolationsAt` lists them. -/
set_option quotPrecheck false in
local notation "CONTENT " c:max f:max =>
  ((match (f : Http2.Frame) with
   | .settings false ps => Http2.settingsViolations c ps
   | .pushPromise _ _ _ promised _ => Http2.pushViolations c promised
   | .windowUpdate s inc => Http2.windowUpdateViolations c s inc
   | _ => []) : List Http2.Violation)

/- A refusal the RFC allows (`Permitted`) by a receiver with
SETTINGS_MAX_FRAME_SIZE `m`, on the octets `bs` that start with the frame
`H`, `P` and go on with `R`: a violation `v` of the refusal's code that is
a report `Http2.ReadAllowed` permits on `bs` (a size, layout or padding rule,
under the spec's scope rule); or a rule of `Http2.streamIdViolations`; or,
on a frame `Http2.ReadAllowed` lets the reader give, a required rule on its
content broken in every connection state, under the same scope rule. -/
set_option quotPrecheck false in
local notation "PERMITTED " m:max e:max bs:max H:max P:max R:max =>
  ∃ v : Http2.Violation,
    (match (e : http2.Error) with
     | .Length => some Http2.ErrorCode.frameSizeError
     | .Stream => some Http2.ErrorCode.protocolError
     | .Padding => some Http2.ErrorCode.protocolError
     | .PaddingOctets => some Http2.ErrorCode.protocolError
     | .Setting => some Http2.ErrorCode.protocolError
     | .SettingWindow => some Http2.ErrorCode.flowControlError
     | .Window => some Http2.ErrorCode.protocolError
     | _ => none) = some v.code ∧
    (Http2.ReadAllowed m bs (.frame H P (.error v) R) ∨ v ∈ Http2.streamIdViolations H ∨
      ∃ f, Http2.ReadAllowed m bs (.frame H P (.ok f) R) ∧ v.mandatory = true ∧
        ∀ c : Http2.Conn, v ∈ CONTENT c f ∧
          (v.scope ≠ .connection →
            ∀ w ∈ CONTENT c f, w.mandatory = true → w.scope ≠ .connection))

/- The octets a span names in the frame's octets `fr` (`spanOf`). -/
set_option quotPrecheck false in
local notation "SPAN " fr:max s:max =>
  List.map (fun b : U8 => (⟨b.bv⟩ : UInt8))
    (List.take (UScalar.val (fictionet_codec.parse.Span.end s) - UScalar.val (fictionet_codec.parse.Span.start s))
      (List.drop (UScalar.val (fictionet_codec.parse.Span.start s)) fr))

/- The priority fields of a `Dependency` (`depMeaning`). -/
set_option quotPrecheck false in
local notation "DEP " d:max =>
  (⟨decide (2 ^ 31 ≤ Wire.beNat (http2.Dependency.node d).val),
    Wire.beNat (http2.Dependency.node d).val % 2 ^ 31, (http2.Dependency.weight d).val⟩ : Http2.Priority)

/- The spec's frame for a frame the reader gives, from the frame's octets
`fr` (`meaning`). -/
set_option quotPrecheck false in
local notation "MEANING " fr:max f:max =>
  (match (http2.Frame.payload f : http2.Payload) with
   | .Data d pad => Http2.Frame.data (http2.Frame.stream f).val (Http2.bit (http2.Frame.flags f).val 0)
       (pad.map (fun s => SPAN fr s)) (SPAN fr d)
   | .Headers frag pri pad =>
     Http2.Frame.headers (http2.Frame.stream f).val (Http2.bit (http2.Frame.flags f).val 0)
       (Http2.bit (http2.Frame.flags f).val 2) (pad.map (fun s => SPAN fr s)) (pri.map (fun d => DEP d))
       (SPAN fr frag)
   | .Priority d => Http2.Frame.priority (http2.Frame.stream f).val (DEP d)
   | .Reset code => Http2.Frame.rstStream (http2.Frame.stream f).val (Http2.ErrorCode.ofNat code.val)
   | .Settings l => Http2.Frame.settings (Http2.bit (http2.Frame.flags f).val 0)
       (Http2.decodeSettings (SPAN fr l.span))
   | .PushPromise pr frag pad => Http2.Frame.pushPromise (http2.Frame.stream f).val
       (Http2.bit (http2.Frame.flags f).val 2) (pad.map (fun s => SPAN fr s)) pr.val (SPAN fr frag)
   | .Ping a => Http2.Frame.ping (Http2.bit (http2.Frame.flags f).val 0)
       (List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) a.val)
   | .GoAway last code dbg => Http2.Frame.goaway last.val (Http2.ErrorCode.ofNat code.val) (SPAN fr dbg)
   | .WindowUpdate inc => Http2.Frame.windowUpdate (http2.Frame.stream f).val inc.val
   | .Continuation frag => Http2.Frame.continuation (http2.Frame.stream f).val
       (Http2.bit (http2.Frame.flags f).val 2) (SPAN fr frag)
   | .Unknown k b => Http2.Frame.unknown k.val (http2.Frame.flags f).val (http2.Frame.stream f).val
       (SPAN fr b))

theorem permitted_eq (m : Nat) (e : http2.Error) (bs : Http2.Bytes) (H : Http2.FrameHeader)
    (P R : Http2.Bytes) (hs : Http2.splitFrame bs = some (H, P, R)) :
    Permitted m e H P → PERMITTED m e bs H P R := by
  rintro ⟨v, hc, hv | hv | ⟨f, hd, hm, hall⟩⟩
  · exact ⟨v, hc, Or.inl (by simp only [Http2.ReadAllowed]; exact ⟨hs, hv⟩)⟩
  · exact ⟨v, hc, Or.inr (Or.inl hv)⟩
  · refine ⟨v, hc, Or.inr (Or.inr ⟨f, by simp only [Http2.ReadAllowed]; exact ⟨hs, hd⟩, hm, ?_⟩)⟩
    intro c
    obtain ⟨h1, h2⟩ := hall c
    cases f <;> exact ⟨h1, h2⟩

theorem meaning_eq (fr : List U8) (f : http2.Frame) : meaning fr f = MEANING fr f := by
  unfold meaning spanOf depMeaning
  rcases f with ⟨s, fl, p⟩
  cases p <;> first | rfl | simp only [bit_eq]

theorem feedC_append_full (c : Cfg) (a b : List U8) (hf : fullC (feedC c a).1 = true) :
    feedC c (a ++ b) = ((feedC c a).1, (feedC c a).2 ++ b) := by
  unfold feedC
  rw [CodecInputProofs.feed_cut]
  split
  · rename_i h0
    have := feedC_full _ b hf
    unfold feedC at this
    rw [this, h0, List.nil_append]
  · rfl

/-- RFC 9113 §4.1, §4.2, §5.4, §6. `Frame::parser(mx)`, for a receiver
whose SETTINGS_MAX_FRAME_SIZE `mx` is one §6.5.2 allows, given any octets
one at a time (`Bytewise::byte`), then `next`:
* while no complete frame starts the octets (`Http2.splitFrame`), it gives
  no frame; if it gives nothing, ending the input refuses a cut frame (and is
  fine on no octets); if it refuses, the refusal is one the RFC allows
  (`PERMITTED`) on every frame the octets start, whatever octets complete
  it;
* on a complete frame, it gives the frame and leaves the octets after it, a
  report `Http2.ReadAllowed` permits at SETTINGS_MAX_FRAME_SIZE `mx` (the
  spec's `Http2.decodeFrame` meaning), on a stream identifier
  `Http2.streamIdViolations` allows; or it refuses the frame as the RFC
  allows (`PERMITTED`). -/
theorem frame_reader_rfc (mx : U32) (hm : Http2.minMaxFrameSize ≤ mx.val) (input : List U8) :
    ∃ s o s', (do
        let p ← http2.Frame.parser mx
        input.foldlM http2.FrameParser.Insts.Fictionet_codecParseBytewise.byte p) = ok s ∧
      http2.FrameParser.Insts.Fictionet_codecMachineSourceResultFedFrameError.next s = ok (o, s') ∧
      match Http2.splitFrame (octs input) with
      | none =>
        (∀ v, o ≠ some (.Ok v)) ∧
        (o = none → ∃ s'', http2.FrameParser.Insts.Fictionet_codecParseParseFrameError.end s =
            ok ((if input = [] then .Ok () else .Err .Cut), s'')) ∧
        (∀ e, o = some (.Err e) → ∀ w : List U8, input <+: w → ∀ H P R,
            Http2.splitFrame (octs w) = some (H, P, R) → PERMITTED mx.val e (octs w) H P R)
      | some (H, P, R) =>
        match o with
        | some (.Ok (.Last f)) =>
          s.read.val = 9 + P.length ∧
          Http2.ReadAllowed mx.val (octs input)
            (.frame H P (.ok (MEANING (input.take (9 + P.length)) f)) (octs (input.drop s.read.val))) ∧
          Http2.streamIdViolations H = []
        | some (.Err e) => PERMITTED mx.val e (octs input) H P R
        | _ => False := by
  have hm' : 256 ≤ mx.val := by simp only [Http2.minMaxFrameSize] at hm; omega
  have hfold : (do
      let p ← http2.Frame.parser mx
      input.foldlM http2.FrameParser.Insts.Fictionet_codecParseBytewise.byte p) =
      ok (feedC (c0 mx) input).1.toP := by
    rw [parser_eq]
    simpa using fold_eq (c0 mx) (inv_c0 mx) input
  have hinv := inv_feed (c0 mx) (inv_c0 mx) input
  refine ⟨_, _, _, hfold, next_eq _, ?_⟩
  cases hs : Http2.splitFrame (octs input) with
  | some t =>
    obtain ⟨H, P, R⟩ := t
    have hs0 := hs
    obtain ⟨h9, p, rest, rfl, h9l, hpl, rfl, rfl, rfl⟩ := split_inv _ H P R hs
    have hop := op_frame mx h9 p rest h9l hpl
    have hrr := read_rfc (mx := mx) h9 p h9l hpl hm'
    simp only [List.length_map]
    cases hr : rustRead mx h9 p with
    | frame f =>
      rw [hr] at hop hrr
      obtain ⟨hfull, hout, hrest⟩ := hop
      rw [hout]
      dsimp only
      have hcount : (feedC (c0 mx) (h9 ++ p ++ rest)).1.read = 9 + p.length := by
        rcases feed_count (c0 mx) (h9 ++ p ++ rest) with ⟨e, he⟩ | hc
        · rw [he] at hout; simp [refusal_out] at hout
        · rw [hrest] at hc
          simp only [show (c0 mx).read = 0 from rfl, List.length_append, h9l] at hc
          omega
      have hread : (feedC (c0 mx) (h9 ++ p ++ rest)).1.toP.read.val = 9 + p.length := by
        show (uz _).val = _
        rw [uz_val_of _ hinv.1.read, hcount]
      have h9p : 9 + p.length = (h9 ++ p).length := by simp [h9l]
      have htake : (h9 ++ p ++ rest).take (9 + p.length) = h9 ++ p := by
        rw [h9p, List.take_left]
      have hdrop : (h9 ++ p ++ rest).drop (9 + p.length) = rest := by
        rw [h9p, List.drop_left]
      refine ⟨hread, ?_, hrr.2⟩
      simp only [Http2.ReadAllowed]
      refine ⟨?_, ?_⟩
      · rw [hs, hread, hdrop]
      · have hd := hrr.1
        rw [meaning_eq] at hd
        rw [htake]
        exact hd
    | refused e k =>
      rw [hr] at hop hrr
      obtain ⟨h1, -⟩ := hop
      rw [h1]
      simp only [refusal_out]
      exact permitted_eq _ e _ _ _ _ hs0 hrr
  | none =>
    dsimp only
    by_cases hf : fullC (feedC (c0 mx) input).1 = true
    · obtain ⟨zs, h9, p, hz, hzs, h9l, hpl⟩ := complete_of_none input hs
      have hop := op_frame mx h9 p [] h9l hpl
      rw [List.append_nil, ← hzs, feedC_append_full _ _ _ hf] at hop
      cases hr : rustRead mx h9 p with
      | frame f =>
        rw [hr] at hop
        obtain ⟨-, -, hrest⟩ := hop
        simp only at hrest
        exact absurd (List.append_eq_nil_iff.mp hrest).2 hz
      | refused e k =>
        rw [hr] at hop
        obtain ⟨h1, -⟩ := hop
        have hc : (feedC (c0 mx) input).1 = refusal mx e := (Prod.mk.inj h1).1
        rw [hc, refusal_out]
        refine ⟨(fun v h => by cases h), (fun h => by cases h), ?_⟩
        intro e' he' w hw H P R hsw
        simp only [Option.some.injEq, core.result.Result.Err.injEq] at he'
        subst he'
        obtain ⟨n, hn⟩ := feed_suffix (c0 mx) input
        have hpre : feedC (c0 mx) (input.take n) = (refusal mx e, []) := by
          apply feed_prefix (c0 mx) (refusal mx e) (input.take n) (input.drop n) _ (fullC_refusal mx e)
          rw [List.take_append_drop, ← hn, ← hc]
        exact permitted_eq _ e _ H P R hsw
          (refuse_permitted mx hm' (input.take n) e hpre w ((List.take_prefix n input).trans hw) H P R hsw)
    · have hf' : fullC (feedC (c0 mx) input).1 = false := by simpa using hf
      have ho := fullC_out _ hf'
      rw [ho]
      refine ⟨(fun v h => by cases h), (fun _ => ?_), (fun e h => by cases h)⟩
      have hleft : (feedC (c0 mx) input).2 = [] := by
        by_contra hne
        exact hf (feed_left_full (c0 mx) input hne)
      have hcount : (feedC (c0 mx) input).1.read = input.length := by
        rcases feed_count (c0 mx) input with ⟨e, he⟩ | hc
        · rw [he] at hf'; simp [fullC_refusal] at hf'
        · rw [hleft] at hc; simpa [show (c0 mx).read = 0 from rfl] using hc
      refine ⟨(feedC (c0 mx) input).1.toP, ?_⟩
      rw [stop_eq _ hinv.1, fullC_state _ hf', hcount]
      by_cases hi : input = []
      · subst hi; rfl
      · simp [hi]

/-- RFC 9113 §4.1, §6.5: input that ends inside a frame identifiable as
SETTINGS (`Http2.incompleteSettings`) is never taken as a frame: the reader
gives none, and either it refused the frame already or ending the input
refuses it. -/
theorem incomplete_settings_rfc (mx : U32) (hm : Http2.minMaxFrameSize ≤ mx.val) (input : List U8)
    (h : Http2.incompleteSettings (octs input) = true) :
    ∃ s o s', (do
        let p ← http2.Frame.parser mx
        input.foldlM http2.FrameParser.Insts.Fictionet_codecParseBytewise.byte p) = ok s ∧
      http2.FrameParser.Insts.Fictionet_codecMachineSourceResultFedFrameError.next s = ok (o, s') ∧
      (∀ v, o ≠ some (.Ok v)) ∧
      (o = none → ∃ e s'', http2.FrameParser.Insts.Fictionet_codecParseParseFrameError.end s =
        ok (.Err e, s'')) := by
  unfold Http2.incompleteSettings at h
  have hs : Http2.splitFrame (octs input) = none := by
    cases hsp : Http2.splitFrame (octs input) <;> simp_all
  have hne : input ≠ [] := by
    rintro rfl; simp at h
  obtain ⟨s, o, s', hrun, hnext, hr⟩ := frame_reader_rfc mx hm input
  rw [hs] at hr
  obtain ⟨hv, hend, -⟩ := hr
  refine ⟨s, o, s', hrun, hnext, hv, fun ho => ?_⟩
  obtain ⟨s'', he⟩ := hend ho
  simp only [hne, ↓reduceIte] at he
  exact ⟨_, s'', he⟩

/-! ## The frame writer against RFC 9113 -/

/- A span inside the storage `st` (`Inside`). -/
set_option quotPrecheck false in
local notation "INSIDE " st:max s:max =>
  (UScalar.val (fictionet_codec.parse.Span.start s) ≤ UScalar.val (fictionet_codec.parse.Span.end s) ∧
    UScalar.val (fictionet_codec.parse.Span.end s) ≤ List.length st)

/- The spans of a frame lie in the storage, and a SETTINGS list counts its
settings (`SpansIn`). -/
set_option quotPrecheck false in
local notation "SPANSIN " st:max f:max =>
  (match (http2.Frame.payload f : http2.Payload) with
   | .Data d pad => INSIDE st d ∧ ∀ p, pad = some p → INSIDE st p
   | .Headers frag _ pad => INSIDE st frag ∧ ∀ p, pad = some p → INSIDE st p
   | .Settings l => INSIDE st (http2.SettingList.span l) ∧
       (http2.SettingList.count l).val * 6 =
         (fictionet_codec.parse.Span.end (http2.SettingList.span l)).val -
           (fictionet_codec.parse.Span.start (http2.SettingList.span l)).val
   | .PushPromise _ frag pad => INSIDE st frag ∧ ∀ p, pad = some p → INSIDE st p
   | .GoAway _ _ dbg => INSIDE st dbg
   | .Continuation frag => INSIDE st frag
   | .Unknown _ b => INSIDE st b
   | _ => True)

/- The send rules of §5.1.1 and §6 a frame shows by itself, for a writer
of role `role` (`SendRules`). -/
set_option quotPrecheck false in
local notation "SENDRULES " role:max F:max =>
  (match (F : Http2.Frame) with
   | .data s _ pad _ => s ≠ 0 ∧ Http2.padSendViolations pad = []
   | .headers s _ _ pad pri _ => s ≠ 0 ∧ Http2.padSendViolations pad = [] ∧
       (match pri with | some p => Http2.prioritySendViolations p | none => []) = []
   | .priority s p => s ≠ 0 ∧ Http2.prioritySendViolations p = []
   | .rstStream s _ => s ≠ 0
   | .settings _ ps => ps.flatMap (Http2.settingSendViolations
       (match (role : http2.Role) with | .Client => .client | .Server => .server)) = []
   | .pushPromise s _ pad promised _ => s ≠ 0 ∧ Http2.padSendViolations pad = [] ∧ promised ≠ 0
   | .ping _ _ => True
   | .goaway _ _ _ => True
   | .windowUpdate _ inc => inc ≠ 0
   | .continuation s _ _ => s ≠ 0
   | .unknown _ _ _ _ => True)

/- A frame a writer of role `role` may write (`Sendable`). -/
set_option quotPrecheck false in
local notation "SENDABLE " role:max st:max f:max =>
  (SPANSIN st f ∧ (http2.Frame.flags f).val = (MEANING st f).flagBits ∧
    (http2.Frame.stream f).val = (MEANING st f).streamId ∧
    (MEANING st f).header.sendValid Http2.maxMaxFrameSize = true ∧
    Http2.Properties.WellFormed (MEANING st f) ∧ SENDRULES role (MEANING st f))

theorem sendRules_eq (role : http2.Role) (F : Http2.Frame) : SendRules role F ↔ SENDRULES role F := by
  cases role <;> cases F <;> exact Iff.rfl

theorem sendable_eq (role : http2.Role) (st : List U8) (f : http2.Frame) :
    Sendable role st f ↔ SENDABLE role st f := by
  unfold Sendable
  rw [meaning_eq]
  constructor
  · rintro ⟨a, b, c, d, e, g⟩
    exact ⟨a, b, c, d, e, (sendRules_eq role _).mp g⟩
  · rintro ⟨a, b, c, d, e, g⟩
    exact ⟨a, b, c, d, e, (sendRules_eq role _).mpr g⟩

theorem encodeHeader_length (h : Http2.FrameHeader) : (Http2.encodeHeader h).length = 9 := by
  simp [Http2.encodeHeader]

theorem fields_len (e : http2.PutFrame) (fb : List U8) (hl : e.len.val = fb.length)
    (hf : e.fields.val.take e.len.val = fb) : e.len.val ≤ 8 := by
  have := congrArg List.length hf
  rw [List.length_take] at this
  have h8 : e.fields.val.length = 8 := by simp
  omega

/-- RFC 9113 §4.1, §6. `Frame::emitter`, given a frame and the storage its
spans name, accepts it exactly when the spec lets a sender write the frame's
meaning (`MEANING`, with the octets the spans name): its spans in the
storage, the flags and stream identifier the spec writes for that meaning, a
header `Http2.FrameHeader.sendValid` allows at the largest
SETTINGS_MAX_FRAME_SIZE, fields in their widths
(`Http2.Properties.WellFormed`), and the send rules a frame shows by itself
(`Http2.padSendViolations`, `Http2.prioritySendViolations`,
`Http2.settingSendViolations` for the writer's role, a stream other than 0
for a frame of a stream, a promised stream and an increment other than 0).
The `PutFrame` it builds then writes, into any room large enough, exactly
`Http2.encode` of that meaning. -/
theorem frame_emitter_rfc (role : http2.Role) (f : http2.Frame) (storage : Slice U8) :
    ∃ r, http2.Frame.emitter f role storage = ok r ∧
      ((∃ e, r = .Ok e) ↔ SENDABLE role storage.val f) ∧
      ∀ e, r = .Ok e → ∀ out : Slice U8, (Http2.encode (MEANING storage.val f)).length ≤ out.val.length →
        ∃ n e' out', http2.PutFrame.Insts.Fictionet_codecEmitEmit.emit e out = ok ((n, true), e', out') ∧
          octs (out'.val.take n.val) = Http2.encode (MEANING storage.val f) := by
  obtain ⟨r, hr, hpost⟩ := Library.ok_of_spec (emitter_spec role f storage)
  refine ⟨r, hr, ?_⟩
  have hw := write_rfc role f storage.val
  rw [← meaning_eq]
  cases hW : writeN role f storage.val with
  | none =>
    rw [hW] at hpost hw
    rcases r with e | err
    · exact hpost.elim
    · refine ⟨⟨(fun ⟨e, he⟩ => by cases he), (fun hS => absurd ((sendable_eq _ _ _).mpr hS) hw)⟩, ?_⟩
      intro e he
      cases he
  | some W =>
    obtain ⟨kind, fb, c, pad⟩ := W
    rw [hW] at hpost hw
    obtain ⟨hS, hbytes, hhdr⟩ := hw
    rcases r with e | err
    · obtain ⟨hok, hb, hha, hat, hle, hfe, hc, hp⟩ := hpost
      refine ⟨⟨fun _ => (sendable_eq _ _ _).mp hS, fun _ => ⟨e, rfl⟩⟩, ?_⟩
      intro e' he' out hroom
      simp only [core.result.Result.Ok.injEq] at he'
      subst he'
      have hlen8 := fields_len e fb hle hfe
      have hencl : (Http2.encode (meaning storage.val f)).length = 9 + fb.length + c.length + pad.length := by
        unfold Http2.encode
        rw [List.length_append, ← hhdr, encodeHeader_length, ← hbytes]
        simp only [List.length_map, List.length_append]
        omega
      obtain ⟨n, e', out', hem, htake⟩ := putFrame_emit e hha hat hlen8 out
        (by rw [hle, hc, hp]; omega)
      refine ⟨n, e', out', hem, ?_⟩
      rw [htake, hfe, hc, hp, List.map_append, List.map_append, List.map_append, hb]
      unfold Http2.encode
      rw [← hhdr, ← hbytes, List.map_append, List.map_append]
      simp only [List.append_assoc]
    · exact hpost.elim

/-! ## A refusal from the nine header octets alone -/

theorem tailC_out (c : Cfg) (hc : c.out = none) (e : http2.Error) : (tailC c).out ≠ some (.Err e) := by
  unfold tailC
  split
  · split
    · split <;> simp [hc]
    · simp [hc]
  · split <;> simp [hc]
  · simp [hc]

theorem beginBodyC_out {c c1 : Cfg} (h : beginBodyC c = .ok c1) : c1.out = c.out := by
  obtain ⟨pl, rfl, -, -⟩ := beginBodyC_spec h
  rfl

theorem advanceC_out {c c' : Cfg} (hc : c.out = none) (h : advanceC c = .ok c') (e : http2.Error) :
    c'.out ≠ some (.Err e) := by
  unfold advanceC at h
  split at h
  · split at h
    · cases hb : beginBodyC c with
      | error e' => rw [hb] at h; cases h
      | ok c1 =>
        rw [hb] at h
        cases h
        exact tailC_out c1 (by rw [beginBodyC_out hb]; exact hc) e
    · cases h; simp [hc]
  · cases h; exact tailC_out c hc e

/-- `begin_body` right after a header that has no fixed fields goes on. -/
theorem beginBody_zero (c : Cfg) (hw : c.want = 0) (hp : c.pad = 0) (hl : c.seen.length.val < 2 ^ 24)
    (h5 : c.seen.kind.val ≠ 5) (h8 : c.seen.kind.val ≠ 8) : ∃ B, beginBodyC c = .ok B := by
  have hmb := max_big
  unfold beginBodyC payloadOf
  simp only [hw, hp]
  rw [ite_f _ _ (by omega), ite_f _ _ (by omega), ite_f _ _ (by omega), ite_f _ _ (by omega)]
  simp only [h5, h8, ↓reduceIte]
  split_ifs <;> exact ⟨_, rfl⟩

theorem fixedN_five (fl : Nat) : 4 ≤ fixedN 5 fl := by simp [fixedN]
theorem fixedN_eight (fl : Nat) : fixedN 8 fl = 4 := by simp [fixedN]

/-- After the nine header octets, a refusal is the refusal `fields` gives. -/
theorem early_core (mx : U32) (h9 : List U8) (h9l : h9.length = 9) (e : http2.Error)
    (ho : (feedC (c0 mx) h9).1.out = some (.Err e)) :
    fieldsN mx.val (hdrOf h9).length.val (hdrOf h9).kind.val (hdrOf h9).flags.val
      (hdrOf h9).stream.val = .Err e := by
  have hlen := hdrOf_len24 h9 h9l
  match h9, h9l with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8], _ =>
    have hsplit : [a0, a1, a2, a3, a4, a5, a6, a7, a8] =
        [a0, a1, a2, a3, a4, a5, a6, a7] ++ a8 :: [] := rfl
    rw [hsplit, feed_hdr9 mx _ rfl, feedC_nil, hdr_last mx _ rfl a8] at ho
    have h8 : [a0, a1, a2, a3, a4, a5, a6, a7] ++ [a8] = [a0, a1, a2, a3, a4, a5, a6, a7, a8] := rfl
    simp only [h8] at ho
    generalize [a0, a1, a2, a3, a4, a5, a6, a7, a8] = h9 at *
    cases hf : fieldsN mx.val (hdrOf h9).length.val (hdrOf h9).kind.val (hdrOf h9).flags.val
        (hdrOf h9).stream.val with
    | Err e' =>
      rw [hf] at ho
      simp only [refusal_out, Option.some.injEq, core.result.Result.Err.injEq] at ho
      rw [ho]
    | Ok w =>
      rw [hf] at ho
      simp only at ho
      exfalso
      obtain ⟨hw, -, -, -, -, -, -⟩ := fieldsN_ok hf
      cases ha : advanceC { c0 mx with hp := hp9 h9, seen := hdrOf h9, state := .Fields, read := 9, want := w } with
      | ok c' =>
        rw [ha] at ho
        exact advanceC_out rfl ha e ho
      | error e'' =>
        by_cases hw0 : w = 0
        · subst hw0
          rw [advanceC_body _ rfl rfl] at ha
          have hk5 : (hdrOf h9).kind.val ≠ 5 := by
            intro h; have := fixedN_five (hdrOf h9).flags.val; rw [← h] at this; omega
          have hk8 : (hdrOf h9).kind.val ≠ 8 := by
            intro h; have := fixedN_eight (hdrOf h9).flags.val; rw [← h] at this; omega
          obtain ⟨B, hB⟩ := beginBody_zero { c0 mx with hp := hp9 h9, seen := hdrOf h9, state := .Fields, read := 9, want := 0 }
            rfl rfl (by simp; omega) hk5 hk8
          rw [hB] at ha
          cases ha
        · rw [advanceC_wait _ rfl (by simp [c0]; omega)] at ha
          cases ha

theorem stream_hdr (h : Http2.FrameHeader) (hs : streamOkN h.type h.streamId = false) :
    ∃ v ∈ Http2.streamIdViolations h, codeOf .Stream = some v.code := by
  have hk : h.type = 0 ∨ h.type = 1 ∨ h.type = 2 ∨ h.type = 3 ∨ h.type = 4 ∨ h.type = 5 ∨
      h.type = 6 ∨ h.type = 7 ∨ h.type = 8 ∨ h.type = 9 ∨ 10 ≤ h.type := by omega
  rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
  all_goals first
    | (have h0 : h.streamId = 0 := by
         simp [streamOkN, hk] at hs; omega
       refine ⟨.conn .streamIdZero .protocolError, ?_, rfl⟩
       simp [Http2.streamIdViolations, hk, h0, Http2.FrameType.ofNat])
    | (have h0 : h.streamId ≠ 0 := by
         simp [streamOkN, hk] at hs; omega
       refine ⟨.conn .streamIdNonZero .protocolError, ?_, rfl⟩
       simp [Http2.streamIdViolations, hk, h0, Http2.FrameType.ofNat])
    | (exfalso
       simp [streamOkN, hk] at hs
       done)
    | (exfalso
       have h1 : ¬ (h.type = 0 ∨ h.type = 1 ∨ h.type = 2 ∨ h.type = 3 ∨ h.type = 5 ∨ h.type = 9) := by
         omega
       have h2 : ¬ (h.type = 4 ∨ h.type = 6 ∨ h.type = 7) := by omega
       simp only [streamOkN, h1, h2, ↓reduceIte] at hs
       simp at hs)

theorem length_hdr (m : Nat) (h : Http2.FrameHeader)
    (hlen : lengthOkN h.type h.flags h.length = false ∨
      h.length < (if paddedN h.type h.flags then 1 else fixedN h.type h.flags)) :
    ∃ v ∈ Http2.headerViolations m h, codeOf .Length = some v.code := by
  obtain ⟨l, t, f, r, s⟩ := h
  simp only at hlen ⊢
  by_cases hm : m < l
  · exact ⟨Http2.sizeViolation .exceedsMaxFrameSize (Http2.FrameType.ofNat t) s,
      by simp [Http2.headerViolations, hm], rfl⟩
  have hk : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨
      t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ 10 ≤ t := by omega
  rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
  · -- DATA
    subst hk
    by_cases hp : bitN f 3 = true
    · have h0 : l = 0 := by simp [lengthOkN, paddedN, hp] at hlen; omega
      refine ⟨Http2.sizeViolation .padLengthMissing .data s, ?_, rfl⟩
      simp [Http2.headerViolations, hm, Http2.FrameType.ofNat, Http2.padHeaderViolations, hdr_padded, hp,
        h0]
    · exfalso; simp [lengthOkN, paddedN, fixedN, hp] at hlen
  · -- HEADERS
    subst hk
    by_cases hp : bitN f 3 = true
    · have h0 : l = 0 := by simp [lengthOkN, paddedN, hp] at hlen; omega
      refine ⟨Http2.sizeViolation .padLengthMissing .headers s, ?_, rfl⟩
      simp [Http2.headerViolations, hm, Http2.FrameType.ofNat, Http2.padHeaderViolations, hdr_padded, hp,
        h0]
    · have h5 : l < (if bitN f 5 = true then 5 else 0) := by
        simpa [lengthOkN, paddedN, fixedN, hp] using hlen
      refine ⟨Http2.sizeViolation .tooSmall .headers s, ?_, rfl⟩
      simp only [Http2.headerViolations, hm, Http2.FrameType.ofNat, Http2.padHeaderViolations,
        hdr_padded, hdr_prio, hp, Bool.false_eq_true, ↓reduceIte]
      simp [h5]
  · -- PRIORITY
    subst hk
    have h5 : l ≠ 5 := by simp [lengthOkN, fixedN, paddedN] at hlen; omega
    refine ⟨Http2.sizeViolation .priorityLength .priority s, ?_, rfl⟩
    simp [Http2.headerViolations, hm, Http2.FrameType.ofNat, h5]
  · -- RST_STREAM
    subst hk
    have h4 : l ≠ 4 := by simp [lengthOkN, fixedN, paddedN] at hlen; omega
    refine ⟨.conn .rstStreamLength .frameSizeError, ?_, rfl⟩
    simp [Http2.headerViolations, hm, Http2.FrameType.ofNat, h4]
  · -- SETTINGS
    subst hk
    by_cases ha : bitN f 0 = true
    · have h0 : l ≠ 0 := by simp [lengthOkN, fixedN, paddedN, ha] at hlen; omega
      refine ⟨.conn .settingsAckLength .frameSizeError, ?_, rfl⟩
      simp [Http2.headerViolations, hm, Http2.FrameType.ofNat, hdr_ack, ha, h0]
    · have h6 : l % 6 ≠ 0 := by simp [lengthOkN, fixedN, paddedN, ha] at hlen; omega
      refine ⟨.conn .settingsLength .frameSizeError, ?_, rfl⟩
      simp [Http2.headerViolations, hm, Http2.FrameType.ofNat, hdr_ack, ha, h6]
  · -- PUSH_PROMISE
    subst hk
    by_cases hp : bitN f 3 = true
    · have h0 : l = 0 := by simp [lengthOkN, paddedN, hp] at hlen; omega
      refine ⟨Http2.sizeViolation .padLengthMissing .pushPromise s, ?_, rfl⟩
      simp [Http2.headerViolations, hm, Http2.FrameType.ofNat, Http2.padHeaderViolations, hdr_padded, hp,
        h0]
    · have h4 : l < 4 := by simpa [lengthOkN, paddedN, fixedN, hp] using hlen
      refine ⟨Http2.sizeViolation .tooSmall .pushPromise s, ?_, rfl⟩
      simp only [Http2.headerViolations, hm, Http2.FrameType.ofNat, Http2.padHeaderViolations,
        hdr_padded, hp, Bool.false_eq_true, ↓reduceIte]
      simp [h4]
  · -- PING
    subst hk
    have h8 : l ≠ 8 := by simp [lengthOkN, fixedN, paddedN] at hlen; omega
    refine ⟨.conn .pingLength .frameSizeError, ?_, rfl⟩
    simp [Http2.headerViolations, hm, Http2.FrameType.ofNat, h8]
  · -- GOAWAY
    subst hk
    have h8 : l < 8 := by simp [lengthOkN, fixedN, paddedN] at hlen; omega
    refine ⟨Http2.sizeViolation .tooSmall .goaway s, ?_, rfl⟩
    simp [Http2.headerViolations, hm, Http2.FrameType.ofNat, h8]
  · -- WINDOW_UPDATE
    subst hk
    have h4 : l ≠ 4 := by simp [lengthOkN, fixedN, paddedN] at hlen; omega
    refine ⟨.conn .windowUpdateLength .frameSizeError, ?_, rfl⟩
    simp [Http2.headerViolations, hm, Http2.FrameType.ofNat, h4]
  · -- CONTINUATION
    subst hk
    exfalso; simp [lengthOkN, fixedN, paddedN] at hlen
  · exfalso
    have : ¬ t = 2 := by omega
    have : ¬ (t = 3 ∨ t = 8) := by omega
    have : ¬ t = 4 := by omega
    have : ¬ t = 6 := by omega
    have : ¬ t = 7 := by omega
    have : ¬ (t = 0 ∨ t = 1 ∨ t = 5) := by omega
    have : ¬ t = 0 := by omega
    have : ¬ t = 1 := by omega
    have : ¬ (t = 3 ∨ t = 8) := by omega
    have : ¬ t = 5 := by omega
    have : ¬ (t = 6 ∨ t = 7) := by omega
    simp [lengthOkN, fixedN, paddedN, *] at hlen

/-- A refusal `fields` gives a header is one the header alone shows: a rule
of `Http2.headerViolations` (size and layout) or of
`Http2.streamIdViolations`, of the refusal's code. -/
theorem fields_hdr (mx : U32) (h9 : List U8) (h9l : h9.length = 9) (e : http2.Error)
    (hf : fieldsN mx.val (hdrOf h9).length.val (hdrOf h9).kind.val (hdrOf h9).flags.val
      (hdrOf h9).stream.val = .Err e) :
    (∃ v ∈ Http2.headerViolations mx.val (specHdr h9), codeOf e = some v.code) ∨
      ∃ v ∈ Http2.streamIdViolations (specHdr h9), codeOf e = some v.code := by
  have hs := hdr_stream_lt h9 h9l
  have hl := hdr_length_lt h9 h9l
  unfold fieldsN at hf
  by_cases h1 : 2147483647 < (hdrOf h9).stream.val
  · omega
  rw [ite_f _ _ h1] at hf
  by_cases h2 : streamOkN (hdrOf h9).kind.val (hdrOf h9).stream.val = true
  · rw [ite_f _ _ (by simpa using h2)] at hf
    by_cases h3 : lengthOkN (hdrOf h9).kind.val (hdrOf h9).flags.val (hdrOf h9).length.val = true
    · rw [ite_f _ _ (by simpa using h3)] at hf
      by_cases h4 : mx.val < (hdrOf h9).length.val
      · rw [ite_t _ _ h4] at hf
        cases hf
        exact Or.inl ⟨Http2.sizeViolation .exceedsMaxFrameSize
          (Http2.FrameType.ofNat (specHdr h9).type) (specHdr h9).streamId,
          by simp [Http2.headerViolations, specHdr, h4], rfl⟩
      rw [ite_f _ _ h4] at hf
      by_cases h5 : (hdrOf h9).length.val <
          (if paddedN (hdrOf h9).kind.val (hdrOf h9).flags.val then 1 else fixedN (hdrOf h9).kind.val (hdrOf h9).flags.val)
      · rw [ite_t _ _ h5] at hf
        cases hf
        exact Or.inl (length_hdr mx.val (specHdr h9) (Or.inr h5))
      · rw [ite_f _ _ h5] at hf
        cases hf
    · rw [ite_t _ _ (by simpa using h3)] at hf
      cases hf
      exact Or.inl (length_hdr mx.val (specHdr h9)
        (Or.inl (by simpa using h3 : lengthOkN (hdrOf h9).kind.val (hdrOf h9).flags.val (hdrOf h9).length.val = false)))
  · rw [ite_t _ _ (by simpa using h2)] at hf
    cases hf
    exact Or.inr (stream_hdr (specHdr h9)
      (by simpa using h2 : streamOkN (hdrOf h9).kind.val (hdrOf h9).stream.val = false))

/-- §4.2: of two violations a header shows, one a required connection error
and one not a connection error, both have the code FRAME_SIZE_ERROR. -/
theorem hdr_codes (m : Nat) (h : Http2.FrameHeader) (v w : Http2.Violation)
    (hv : v ∈ Http2.headerViolations m h) (hw : w ∈ Http2.headerViolations m h)
    (hvs : v.scope ≠ .connection) (hwm : w.mandatory = true) (hws : w.scope = .connection) :
    w.code = v.code := by
  obtain ⟨l, t, f, r, s⟩ := h
  unfold Http2.headerViolations at hv hw
  simp only at hv hw
  generalize Http2.FrameType.ofNat t = k at hv hw
  cases k <;>
    simp only [Http2.padHeaderViolations, Http2.sizeViolation, Http2.sizeScope, Http2.Violation.conn,
      List.mem_append] at hv hw
  all_goals (split_ifs at hv hw <;>
    simp only [List.mem_cons, List.mem_nil_iff, or_false, false_or] at hv hw <;> aesop)

/-- A refusal a rule of the header backs is a report the header alone
shows, under the scope rule of `Http2.ReadAllowed`. -/
theorem hdr_early (m : Nat) (h : Http2.FrameHeader) (e : http2.Error)
    (hb : ∃ v ∈ Http2.headerViolations m h, codeOf e = some v.code) :
    ∃ v ∈ Http2.headerViolations m h, codeOf e = some v.code ∧
      ScopeOk (Http2.headerViolations m h) v := by
  obtain ⟨v, hv, hc⟩ := hb
  by_cases hs : v.scope = .connection
  · exact ⟨v, hv, hc, fun h' => absurd hs h'⟩
  by_cases hall : ∀ w ∈ Http2.headerViolations m h, w.mandatory = true → w.scope ≠ .connection
  · exact ⟨v, hv, hc, fun _ => hall⟩
  · simp only [not_forall, Classical.not_imp, not_not] at hall
    obtain ⟨w, hw, hwm, hws⟩ := hall
    refine ⟨w, hw, ?_, fun h' => absurd hws h'⟩
    rw [hc, hdr_codes m h v w hv hw hs hwm hws]

/- The RFC error code of a refusal (`codeOf`). -/
set_option quotPrecheck false in
local notation "CODE " e:max =>
  (match (e : http2.Error) with
   | .Length => some Http2.ErrorCode.frameSizeError
   | .Stream => some Http2.ErrorCode.protocolError
   | .Padding => some Http2.ErrorCode.protocolError
   | .PaddingOctets => some Http2.ErrorCode.protocolError
   | .Setting => some Http2.ErrorCode.protocolError
   | .SettingWindow => some Http2.ErrorCode.flowControlError
   | .Window => some Http2.ErrorCode.protocolError
   | _ => none)

theorem code_eq (e : http2.Error) : codeOf e = CODE e := by
  cases e <;> rfl

/-- RFC 9113 §4.2, §5.4, §6. After the nine octets of a frame header, the
translated reader with SETTINGS_MAX_FRAME_SIZE `mx` either goes on or
refuses the frame for what its header alone shows: a report
`Http2.ReadAllowed` permits on those octets (`.early`: a rule of
`Http2.headerViolations`, such as a length over `mx`, a length its type does
not allow, or padding with no room for the Pad Length octet or fixed fields,
under the spec's scope rule), or a rule of `Http2.streamIdViolations`, of
the refusal's code. -/
theorem early_refusal_rfc (mx : U32) (h9 : List U8) (h9l : h9.length = 9) :
    ∃ s o s', (do
        let p ← http2.Frame.parser mx
        h9.foldlM http2.FrameParser.Insts.Fictionet_codecParseBytewise.byte p) = ok s ∧
      http2.FrameParser.Insts.Fictionet_codecMachineSourceResultFedFrameError.next s = ok (o, s') ∧
      ∀ e, o = some (.Err e) → ∀ H rest, Http2.parseHeader (octs h9) = some (H, rest) →
        ∃ v : Http2.Violation, CODE e = some v.code ∧
          (Http2.ReadAllowed mx.val (octs h9) (.early H v) ∨ v ∈ Http2.streamIdViolations H) := by
  have hfold : (do
      let p ← http2.Frame.parser mx
      h9.foldlM http2.FrameParser.Insts.Fictionet_codecParseBytewise.byte p) =
      ok (feedC (c0 mx) h9).1.toP := by
    rw [parser_eq]
    simpa using fold_eq (c0 mx) (inv_c0 mx) h9
  refine ⟨_, _, _, hfold, next_eq _, ?_⟩
  intro e he H rest hp
  have hf := early_core mx h9 h9l e he
  have hp' : Http2.parseHeader (octs h9) = some (specHdr h9, []) := by
    match h9, h9l with
    | [a0, a1, a2, a3, a4, a5, a6, a7, a8], _ =>
      have := parse_hdr a0 a1 a2 a3 a4 a5 a6 a7 a8 []
      simpa using this
  have hpH := hp
  rw [hp'] at hp
  simp only [Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, -⟩ := hp
  rcases fields_hdr mx h9 h9l e hf with hb | ⟨v, hv, hc⟩
  · obtain ⟨v, hv, hc, hs⟩ := hdr_early mx.val (specHdr h9) e hb
    refine ⟨v, by rw [← code_eq]; exact hc, Or.inl ?_⟩
    simp only [Http2.ReadAllowed]
    exact ⟨⟨rest, hpH⟩, hv, hs⟩
  · exact ⟨v, by rw [← code_eq]; exact hc, Or.inr hv⟩

end ProtoHttp2
