import Http1BridgeEncoder

/-! # Bridge: `encoder.rs`, the body

The translated encoder's body calls (`content`, `content_end`, `last_chunk`,
`finish` before a trailer section) against `encContent` and `encFinish`
below: the body as `encoder.rs` writes it, in the spec's octets (content under
Content-Length as it is, a chunk per piece under chunked, then the
last-chunk and trailer section, RFC 9112 7.1). They are this package's
description of the Rust, not the RFC: the RFC's sender rules are
`RequestSendOk` and `ResponseSendOk`.

`InBody e st` says the translated encoder `e` is in the body of a message,
between pieces, and the state of that body is `st`: the same flags, and its
`Sending` state is `st`'s `remaining` and `chunked`. Two of its fields are
facts about every state a head leaves: a message that must carry content and
has none yet is not at the end of its length (a head holding 100-continue
asks for content), and an empty trailer section passes the
trailer rules (they look only at the trailers and at fields the head
already passed).

The reference writes one piece as one call. The translated encoder splits a
piece around the caller's octets: `content` writes what goes before them
and `content_end` what goes after. `piece_chunked` puts the two together:
before, the piece, and after are the reference's octets, and the encoder is
again in the body the reference moved to. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes if_t if_f)
open Http1Spec Http1Spec.Ref

namespace Http1Bridge.Encoder

open Http1Bridge (overwrite)

/-! ## The body as `encoder.rs` writes it -/

/-- What the encoder keeps between a head and the end of its message. -/
structure EncState where
  /-- Content octets still owed under Content-Length; `none` when the body is
  chunked or runs to the close. -/
  remaining : Option Nat
  /-- The final coding is chunked: each piece is written as a chunk, and the
  message ends with a last-chunk and trailer section. -/
  chunked : Bool
  /-- The message may carry content. -/
  allowContent : Bool
  /-- The message must carry content (it holds a 100-continue expectation). -/
  needContent : Bool
  /-- Some content was written. -/
  sawContent : Bool
  /-- The trailer fields the message may end with. -/
  trailersOk : List Field → Bool

/-- One piece of content. -/
def encContent (st : EncState) (p : Bytes) : Option (Bytes × EncState) :=
  if p.isEmpty || !st.allowContent then none
  else
    match st.remaining with
    | some n =>
      if p.length ≤ n then some (p, { st with remaining := some (n - p.length), sawContent := true })
      else none
    | none =>
      some (if st.chunked then renderChunkSize p.length ++ CRLF ++ p ++ CRLF else p,
        { st with sawContent := true })

/-- The end of the body: under Content-Length nothing more; under a final
chunked coding the last-chunk and the trailer section. -/
def encFinish (st : EncState) (trailers : List Field) : Option Bytes :=
  match st.remaining with
  | some n => if n == 0 && trailers.isEmpty then some [] else none
  | none =>
    if st.chunked && (!st.needContent || st.sawContent) && st.trailersOk trailers then
      some (renderChunkSize 0 ++ CRLF ++ joinLines (fieldLinesOf trailers) ++ CRLF)
    else none

variable {K : Type} {LINES : Usize}

/-- The translated encoder is between pieces of a body whose reference state
is `st`. -/
structure InBody (e : http1.encoder.Encoder K LINES) (st : EncState) : Prop where
  allow : e.allow_content = st.allowContent
  need : e.need_content = st.needContent
  saw : e.saw_content = st.sawContent
  kind : (∃ n : U64, e.state = .Length n ∧ st.remaining = some n.val ∧ st.chunked = false) ∨
    (e.state = .Chunked ∧ st.remaining = none ∧ st.chunked = true) ∨
    (e.state = .UntilClose ∧ st.remaining = none ∧ st.chunked = false)
  owed : st.needContent = true → st.sawContent = false → st.remaining ≠ some 0
  empty : st.trailersOk [] = true

theorem usize_lt (x : Usize) : x.val < 2 ^ 64 := by
  have h : x.val < 2 ^ UScalarTy.Usize.numBits := x.bv.isLt
  rw [UScalarTy.Usize_numBits_eq] at h
  rcases System.Platform.numBits_eq with h' | h' <;> rw [h'] at h <;> simp at h ⊢ <;> omega

theorem cast_u64 (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
  exact Nat.mod_eq_of_lt (usize_lt x)

theorem overwrite_nil (l : List U8) : overwrite l 0 [] = l := by
  simp [overwrite]

/-- `write` at the start of the room, read as its two outcomes. -/
theorem write_start (out : Slice U8) (bytes : Slice U8) :
    ∃ ro rs, http1.encoder.write out 0#usize bytes = ok (ro, rs) ∧
      rs.val = overwrite out.val 0 bytes.val ∧
      (bytes.val.length ≤ out.val.length → ∃ w : Usize, ro = some w ∧ w.val = bytes.val.length) ∧
      (out.val.length < bytes.val.length → ro = none) := by
  obtain ⟨⟨ro, rs⟩, hrun, hrv, hre⟩ := write_spec out 0#usize bytes
  have h0 : (0#usize : Usize).val = 0 := rfl
  rw [h0, Nat.zero_add] at hre
  rw [h0] at hrv
  refine ⟨ro, rs, hrun, hrv, ?_, ?_⟩
  · intro hfit
    rw [if_t hfit] at hre
    cases ro with
    | none => simp at hre
    | some w => exact ⟨w, rfl, by simpa using hre⟩
  · intro hno
    rw [if_f (by omega)] at hre
    cases ro with
    | none => rfl
    | some w => simp at hre

/-! ## The calls, state by state -/

theorem eta_state (e : http1.encoder.Encoder K LINES) {s : http1.encoder.Sending}
    (hst : e.state = s) : { e with state := s } = e := by
  rw [← hst]

theorem content_eq_invalid (inst : http1.send.Knowledge K) (e : http1.encoder.Encoder K LINES)
    (len : Usize) (out : Slice U8) (h : len = 0#usize ∨ e.allow_content = false) :
    http1.encoder.Encoder.content inst e len out = ok (.Err .Invalid, e, out) := by
  unfold http1.encoder.Encoder.content
  rcases h with h | h <;> simp [h]

theorem content_eq_over (inst : http1.send.Knowledge K) (e : http1.encoder.Encoder K LINES)
    (len : Usize) (out : Slice U8) (ha : e.allow_content = true) (n : U64)
    (hst : e.state = .Length n) (hgt : n.val < len.val) :
    http1.encoder.Encoder.content inst e len out = ok (.Err .Invalid, e, out) := by
  have hz : len ≠ 0#usize := by
    intro h0
    rw [h0] at hgt
    simp at hgt
  unfold http1.encoder.Encoder.content
  simp [hz, ha, hst, lift, hgt]

theorem content_eq_length (inst : http1.send.Knowledge K) (e : http1.encoder.Encoder K LINES)
    (len : Usize) (out : Slice U8) (hz : len ≠ 0#usize) (ha : e.allow_content = true) (n : U64)
    (hst : e.state = .Length n) (hle : len.val ≤ n.val) :
    http1.encoder.Encoder.content inst e len out =
      ok (.Ok 0#usize, { e with state := .Length (core.num.U64.wrapping_sub n
        (UScalar.cast .U64 len)), saw_content := true }, out) := by
  have hc : ¬ n.val < len.val := by omega
  unfold http1.encoder.Encoder.content
  simp [hz, ha, hst, lift, hc]

theorem content_eq_chunked_room (inst : http1.send.Knowledge K)
    (e : http1.encoder.Encoder K LINES) (len : Usize) (out : Slice U8) (hz : len ≠ 0#usize)
    (ha : e.allow_content = true) (hst : e.state = .Chunked) (rs : Slice U8)
    (hw : http1.encoder.chunk_size_line out (UScalar.cast .U64 len) = ok (none, rs)) :
    http1.encoder.Encoder.content inst e len out = ok (.Err .Room, e, rs) := by
  unfold http1.encoder.Encoder.content
  simp [hz, ha, hst, lift, hw]

theorem content_eq_chunked_ok (inst : http1.send.Knowledge K)
    (e : http1.encoder.Encoder K LINES) (len : Usize) (out : Slice U8) (hz : len ≠ 0#usize)
    (ha : e.allow_content = true) (hst : e.state = .Chunked) (w : Usize) (rs : Slice U8)
    (hw : http1.encoder.chunk_size_line out (UScalar.cast .U64 len) = ok (some w, rs)) :
    http1.encoder.Encoder.content inst e len out =
      ok (.Ok w, { e with state := .Chunk, saw_content := true }, rs) := by
  unfold http1.encoder.Encoder.content
  simp [hz, ha, hst, lift, hw]

theorem content_eq_until_close (inst : http1.send.Knowledge K)
    (e : http1.encoder.Encoder K LINES) (len : Usize) (out : Slice U8) (hz : len ≠ 0#usize)
    (ha : e.allow_content = true) (hst : e.state = .UntilClose) :
    http1.encoder.Encoder.content inst e len out =
      ok (.Ok 0#usize, { e with saw_content := true }, out) := by
  unfold http1.encoder.Encoder.content
  simp [hz, ha, hst]

theorem content_eq_bad_state (inst : http1.send.Knowledge K)
    (e : http1.encoder.Encoder K LINES) (len : Usize) (out : Slice U8)
    (h : e.state = .Idle ∨ e.state = .Head ∨ e.state = .Chunk ∨ e.state = .Trailers) :
    http1.encoder.Encoder.content inst e len out = ok (.Err .Invalid, e, out) := by
  unfold http1.encoder.Encoder.content
  rcases h with h | h | h | h <;> simp [h]

theorem content_end_eq_room (inst : http1.send.Knowledge K) (e : http1.encoder.Encoder K LINES)
    (out : Slice U8) (hst : e.state = .Chunk) (rs : Slice U8)
    (hw : http1.encoder.write out 0#usize (Array.to_slice (Array.make 2#usize [13#u8, 10#u8])) =
      ok (none, rs)) :
    http1.encoder.Encoder.content_end inst e out = ok (.Err .Room, e, rs) := by
  unfold http1.encoder.Encoder.content_end
  simp [hst, lift, hw]

theorem content_end_eq_ok (inst : http1.send.Knowledge K) (e : http1.encoder.Encoder K LINES)
    (out : Slice U8) (hst : e.state = .Chunk) (w : Usize) (rs : Slice U8)
    (hw : http1.encoder.write out 0#usize (Array.to_slice (Array.make 2#usize [13#u8, 10#u8])) =
      ok (some w, rs)) :
    http1.encoder.Encoder.content_end inst e out = ok (.Ok w, { e with state := .Chunked }, rs) := by
  unfold http1.encoder.Encoder.content_end
  simp [hst, lift, hw]

theorem content_end_eq_plain (inst : http1.send.Knowledge K) (e : http1.encoder.Encoder K LINES)
    (out : Slice U8) (hst : (∃ n, e.state = .Length n) ∨ e.state = .UntilClose) :
    http1.encoder.Encoder.content_end inst e out = ok (.Ok 0#usize, e, out) := by
  unfold http1.encoder.Encoder.content_end
  rcases hst with ⟨n, hst⟩ | hst <;> simp [hst]

theorem content_end_eq_idle (inst : http1.send.Knowledge K) (e : http1.encoder.Encoder K LINES)
    (out : Slice U8) (hst : e.state = .Idle) :
    http1.encoder.Encoder.content_end inst e out = ok (.Ok 0#usize, e, out) := by
  unfold http1.encoder.Encoder.content_end
  simp [hst]

theorem content_end_eq_bad_state (inst : http1.send.Knowledge K)
    (e : http1.encoder.Encoder K LINES) (out : Slice U8)
    (h : e.state = .Head ∨ e.state = .Chunked ∨ e.state = .Trailers) :
    http1.encoder.Encoder.content_end inst e out = ok (.Err .Invalid, e, out) := by
  unfold http1.encoder.Encoder.content_end
  rcases h with h | h | h <;> simp [h]

theorem finish_eq_owed (inst : http1.send.Knowledge K) (e : http1.encoder.Encoder K LINES)
    (out : Slice U8) (hneed : e.need_content = true) (hsaw : e.saw_content = false) :
    http1.encoder.Encoder.finish inst e out = ok (.Err .Invalid, e, out) := by
  unfold http1.encoder.Encoder.finish
  simp [hneed, hsaw]

theorem not_owed {e : http1.encoder.Encoder K LINES}
    (hok : e.need_content = false ∨ e.saw_content = true) :
    (e.need_content && decide ¬e.saw_content = true) = false := by
  rcases hok with h | h <;> simp [h]

theorem finish_eq_ended (inst : http1.send.Knowledge K) (e : http1.encoder.Encoder K LINES)
    (out : Slice U8) (hok : e.need_content = false ∨ e.saw_content = true)
    (hst : e.state = .Length 0#u64) :
    http1.encoder.Encoder.finish inst e out = ok (.Ok 0#usize, { e with state := .Idle }, out) := by
  unfold http1.encoder.Encoder.finish
  simp only [not_owed hok, Bool.false_eq_true, ↓reduceIte]
  simp [hst]
  split
  · rfl
  · rename_i hh
    exact absurd rfl hh

theorem finish_eq_owing (inst : http1.send.Knowledge K) (e : http1.encoder.Encoder K LINES)
    (out : Slice U8) (hok : e.need_content = false ∨ e.saw_content = true) (n : U64)
    (hst : e.state = .Length n) (hn : n ≠ 0#u64) :
    http1.encoder.Encoder.finish inst e out = ok (.Err .Invalid, e, out) := by
  unfold http1.encoder.Encoder.finish
  simp only [not_owed hok, Bool.false_eq_true, ↓reduceIte]
  simp [hst]
  split
  · rename_i hh
    exact absurd rfl hn
  · simp [eta_state e hst]

theorem finish_eq_chunked_room (inst : http1.send.Knowledge K)
    (e : http1.encoder.Encoder K LINES) (out : Slice U8)
    (hok : e.need_content = false ∨ e.saw_content = true) (hst : e.state = .Chunked)
    (rs : Slice U8)
    (hw : http1.encoder.write out 0#usize
      (Array.to_slice (Array.make 5#usize [48#u8, 13#u8, 10#u8, 13#u8, 10#u8])) = ok (none, rs)) :
    http1.encoder.Encoder.finish inst e out = ok (.Err .Room, e, rs) := by
  unfold http1.encoder.Encoder.finish
  simp only [not_owed hok, Bool.false_eq_true, ↓reduceIte]
  simp [hst, lift, hw, eta_state e hst]

theorem finish_eq_chunked_ok (inst : http1.send.Knowledge K)
    (e : http1.encoder.Encoder K LINES) (out : Slice U8)
    (hok : e.need_content = false ∨ e.saw_content = true) (hst : e.state = .Chunked)
    (w : Usize) (rs : Slice U8)
    (hw : http1.encoder.write out 0#usize
      (Array.to_slice (Array.make 5#usize [48#u8, 13#u8, 10#u8, 13#u8, 10#u8])) =
        ok (some w, rs)) :
    http1.encoder.Encoder.finish inst e out = ok (.Ok w, { e with state := .Idle }, rs) := by
  unfold http1.encoder.Encoder.finish
  simp only [not_owed hok, Bool.false_eq_true, ↓reduceIte]
  simp [hst, lift, hw]

theorem finish_eq_until_close (inst : http1.send.Knowledge K)
    (e : http1.encoder.Encoder K LINES) (out : Slice U8)
    (hok : e.need_content = false ∨ e.saw_content = true) (hst : e.state = .UntilClose) :
    http1.encoder.Encoder.finish inst e out = ok (.Err .Invalid, e, out) := by
  unfold http1.encoder.Encoder.finish
  simp only [not_owed hok, Bool.false_eq_true, ↓reduceIte]
  simp [hst, eta_state e hst]

theorem last_chunk_eq_owed (inst : http1.send.Knowledge K) (e : http1.encoder.Encoder K LINES)
    (out : Slice U8) (hst : e.state = .Chunked) (hneed : e.need_content = true)
    (hsaw : e.saw_content = false) :
    http1.encoder.Encoder.last_chunk inst e out = ok (.Err .Invalid, e, out) := by
  cases e
  unfold http1.encoder.Encoder.last_chunk
  simp_all

theorem last_chunk_eq_room (inst : http1.send.Knowledge K) (e : http1.encoder.Encoder K LINES)
    (out : Slice U8) (hst : e.state = .Chunked)
    (hok : e.need_content = false ∨ e.saw_content = true) (rs : Slice U8)
    (hw : http1.encoder.write out 0#usize
      (Array.to_slice (Array.make 3#usize [48#u8, 13#u8, 10#u8])) = ok (none, rs)) :
    http1.encoder.Encoder.last_chunk inst e out = ok (.Err .Room, e, rs) := by
  have hnot : ¬ (e.need_content = true ∧ e.saw_content = false) := by
    rcases hok with h | h <;> simp [h]
  unfold http1.encoder.Encoder.last_chunk
  simp [hst, hnot, lift, hw, eta_state e hst]

theorem last_chunk_eq_ok (inst : http1.send.Knowledge K) (e : http1.encoder.Encoder K LINES)
    (out : Slice U8) (hst : e.state = .Chunked)
    (hok : e.need_content = false ∨ e.saw_content = true) (w : Usize) (rs : Slice U8)
    (hw : http1.encoder.write out 0#usize
      (Array.to_slice (Array.make 3#usize [48#u8, 13#u8, 10#u8])) = ok (some w, rs)) :
    http1.encoder.Encoder.last_chunk inst e out =
      ok (.Ok (), { e with state := .Trailers, filled := w, count := 0#usize }, rs) := by
  have hnot : ¬ (e.need_content = true ∧ e.saw_content = false) := by
    rcases hok with h | h <;> simp [h]
  unfold http1.encoder.Encoder.last_chunk
  simp [hst, hnot, lift, hw]

theorem last_chunk_eq_bad_state (inst : http1.send.Knowledge K)
    (e : http1.encoder.Encoder K LINES) (out : Slice U8) (hst : e.state ≠ .Chunked) :
    http1.encoder.Encoder.last_chunk inst e out = ok (.Err .Invalid, e, out) := by
  unfold http1.encoder.Encoder.last_chunk
  cases h : e.state <;> simp_all [eta_state e h]

private theorem bind_ok_iff' {α β : Type} {x : Result α} {f : α → Result β} {r : β} :
    Std.bind x f = ok r ↔ ∃ a, x = ok a ∧ f a = ok r := by
  constructor
  · intro h
    induction x using Result.cases with
    | ret a => exact ⟨a, rfl, by simpa using h⟩
    | vis i k => simp at h
    | div => simp at h
  · rintro ⟨a, rfl, h⟩
    simpa using h

theorem finish_eq_bad_state (inst : http1.send.Knowledge K) (e : http1.encoder.Encoder K LINES)
    (out : Slice U8) (h : e.state = .Idle ∨ e.state = .Head ∨ e.state = .Chunk) :
    http1.encoder.Encoder.finish inst e out = ok (.Err .Invalid, e, out) := by
  unfold http1.encoder.Encoder.finish
  split
  · rfl
  · rcases h with h | h | h <;> simp [h, eta_state e h]

theorem finish_trailers_ok (inst : http1.send.Knowledge K) {e e' : http1.encoder.Encoder K LINES}
    {w : Usize} {out o : Slice U8} (hst : e.state = .Trailers)
    (hok : e.need_content = false ∨ e.saw_content = true)
    (h : http1.encoder.Encoder.finish inst e out = ok (.Ok w, e', o)) :
    e'.limits = e.limits ∧ e'.state = .Idle ∧
      http1.encoder.write out e.filled
        (Array.to_slice (Array.make 2#usize [13#u8, 10#u8])) = ok (some w, o) := by
  have hnot : ¬ (e.need_content && decide ¬e.saw_content = true) = true := by
    rcases hok with h1 | h1 <;> simp [h1]
  unfold http1.encoder.Encoder.finish at h
  split at h
  · exact absurd ‹_› hnot
  simp [hst, lift, Std.Array.to_slice_mut] at h
  split at h
  · simp at h
  obtain ⟨⟨sec, s2⟩, -, h⟩ := bind_ok_iff'.mp h
  simp at h
  obtain ⟨_, -, h⟩ := bind_ok_iff'.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff'.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff'.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff'.mp h
  obtain ⟨b1, -, h⟩ := bind_ok_iff'.mp h
  split at h
  · obtain ⟨⟨ro, rs⟩, hrun, h⟩ := bind_ok_iff'.mp h
    cases ro with
    | none => simp at h
    | some w' =>
      simp at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, hrun⟩
  · simp at h

/-! ## Refused pieces -/

/-- A piece the reference refuses (empty, not allowed, or past the length) is
refused as invalid, and nothing changes. -/
theorem content_refused (inst : http1.send.Knowledge K) {e : http1.encoder.Encoder K LINES}
    {st : EncState} (h : InBody e st) (len : Usize) (p : Bytes) (hp : p.length = len.val)
    (out : Slice U8) (hn : encContent st p = none) :
    http1.encoder.Encoder.content inst e len out = ok (.Err .Invalid, e, out) := by
  unfold encContent at hn
  by_cases hz : len = 0#usize
  · exact content_eq_invalid inst e len out (Or.inl hz)
  by_cases ha : e.allow_content = true
  · have hpe : p.isEmpty = false := by
      cases p with
      | nil =>
        exfalso
        apply hz
        apply UScalar.eq_of_val_eq
        simp only [List.length_nil] at hp
        simp [← hp]
      | cons _ _ => rfl
    have ha' : st.allowContent = true := by rw [← h.allow]; exact ha
    simp only [hpe, ha', Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hn
    rcases h.kind with ⟨n, hst, hr, -⟩ | ⟨-, hr, -⟩ | ⟨-, hr, -⟩
    · rw [hr] at hn
      have hgt : n.val < len.val := by
        by_contra hle
        simp only at hn
        rw [if_t (by omega)] at hn
        simp at hn
      exact content_eq_over inst e len out ha n hst hgt
    · rw [hr] at hn
      simp at hn
    · rw [hr] at hn
      simp at hn
  · exact content_eq_invalid inst e len out (Or.inr (by simpa using ha))

/-! ## Pieces of a body of known length, or that runs to the close -/

/-- The facts every taken piece gives: it is not empty, the body allows
content, and the reference's result. -/
theorem taken (st : EncState) (p : Bytes) {bytes : Bytes} {st' : EncState}
    (hs : encContent st p = some (bytes, st')) :
    p.isEmpty = false ∧ st.allowContent = true := by
  unfold encContent at hs
  cases hpe : p.isEmpty <;> cases ha : st.allowContent <;> simp_all

/-- In a body that is not chunked, a piece the reference takes goes out as it
is: `content` writes nothing, takes the piece off the length, and
`content_end` writes nothing. -/
theorem content_plain (inst : http1.send.Knowledge K) {e : http1.encoder.Encoder K LINES}
    {st : EncState} (h : InBody e st) (hc : st.chunked = false) (len : Usize) (p : Bytes)
    (hp : p.length = len.val) (out out2 : Slice U8) {bytes : Bytes} {st' : EncState}
    (hs : encContent st p = some (bytes, st')) :
    ∃ e', http1.encoder.Encoder.content inst e len out = ok (.Ok 0#usize, e', out) ∧
      bytes = p ∧ InBody e' st' ∧
      http1.encoder.Encoder.content_end inst e' out2 = ok (.Ok 0#usize, e', out2) := by
  obtain ⟨hpe, ha⟩ := taken st p hs
  have hz : len ≠ 0#usize := by
    intro h0
    rw [h0] at hp
    cases p with
    | nil => simp at hpe
    | cons _ _ => simp at hp
  have ha' : e.allow_content = true := by rw [h.allow]; exact ha
  unfold encContent at hs
  simp only [hpe, ha, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hs
  rcases h.kind with ⟨n, hst, hr, -⟩ | ⟨-, -, hc'⟩ | ⟨hst, hr, -⟩
  · rw [hr] at hs
    simp only at hs
    have hle : p.length ≤ n.val := by
      by_contra hgt
      rw [if_f hgt] at hs
      simp at hs
    rw [if_t hle] at hs
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨hb, hst'⟩ := hs
    have hw : (core.num.U64.wrapping_sub n (UScalar.cast .U64 len)).val = n.val - len.val := by
      rw [core.num.U64.wrapping_sub_val_eq, cast_u64]
      have : n.val < UScalar.size .U64 := by scalar_tac
      rw [show n.val + (UScalar.size .U64 - len.val) = (n.val - len.val) + UScalar.size .U64 by
        omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨_, content_eq_length inst e len out hz ha' n hst (by omega), hb.symm, ?_, ?_⟩
    · subst hst'
      refine ⟨ha', h.need, rfl, Or.inl ⟨_, rfl, ?_, hc⟩, ?_, h.empty⟩
      · show some (n.val - p.length) = some _
        rw [hw, hp]
      · intro _ hsaw
        exact absurd hsaw (by simp)
    · exact content_end_eq_plain inst _ out2 (Or.inl ⟨_, rfl⟩)
  · rw [hc] at hc'
    exact absurd hc' (by simp)
  · rw [hr] at hs
    simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨hb, hst'⟩ := hs
    refine ⟨_, content_eq_until_close inst e len out hz ha' hst, hb.symm, ?_, ?_⟩
    · subst hst'
      refine ⟨ha', h.need, rfl, Or.inr (Or.inr ⟨hst, rfl, rfl⟩), ?_, h.empty⟩
      intro _ hsaw
      exact absurd hsaw (by simp)
    · exact content_end_eq_plain inst _ out2 (Or.inr hst)

/-! ## Chunks -/

theorem chunked_state {e : http1.encoder.Encoder K LINES} {st : EncState} (h : InBody e st)
    (hc : st.chunked = true) : e.state = .Chunked ∧ st.remaining = none := by
  rcases h.kind with ⟨_, _, _, hc'⟩ | ⟨hst, hr, _⟩ | ⟨_, _, hc'⟩
  · rw [hc] at hc'
    exact absurd hc' (by simp)
  · exact ⟨hst, hr⟩
  · rw [hc] at hc'
    exact absurd hc' (by simp)

/-- In a chunked body, `content` writes the piece's chunk-size line at the
start of the room: the reference's `renderChunkSize` and CRLF. When the line
does not fit, it is refused for room and the encoder does not change. -/
theorem content_chunked (inst : http1.send.Knowledge K) {e : http1.encoder.Encoder K LINES}
    {st : EncState} (h : InBody e st) (hc : st.chunked = true) (len : Usize) (p : Bytes)
    (hp : p.length = len.val) (out : Slice U8) {bytes : Bytes} {st' : EncState}
    (hs : encContent st p = some (bytes, st')) :
    ∃ L r e' o, http1.encoder.Encoder.content inst e len out = ok (r, e', o) ∧
      specBytes L = renderChunkSize len.val ++ CRLF ∧
      o.val = overwrite out.val 0 L ∧
      (L.length ≤ out.val.length →
        ∃ w : Usize, r = .Ok w ∧ w.val = L.length ∧
          e' = { e with state := .Chunk, saw_content := true }) ∧
      (out.val.length < L.length → r = .Err .Room ∧ e' = e) := by
  obtain ⟨hpe, ha⟩ := taken st p hs
  have hz : len ≠ 0#usize := by
    intro h0
    rw [h0] at hp
    cases p with
    | nil => simp at hpe
    | cons _ _ => simp at hp
  have ha' : e.allow_content = true := by rw [h.allow]; exact ha
  have hst := (chunked_state h hc).1
  obtain ⟨L, ⟨ro, rs⟩, hrun, hL, hrv, hre⟩ := chunk_size_line_spec out (UScalar.cast .U64 len)
  rw [cast_u64] at hL
  cases ro with
  | none =>
    refine ⟨L, _, _, _, content_eq_chunked_room inst e len out hz ha' hst rs hrun, hL, hrv, fun hfit => ?_, fun _ => ⟨rfl, rfl⟩⟩
    rw [if_t hfit] at hre
    simp at hre
  | some w =>
    refine ⟨L, _, _, _, content_eq_chunked_ok inst e len out hz ha' hst w rs hrun, hL, hrv, fun hfit => ⟨w, rfl, ?_, rfl⟩, fun hno => ?_⟩
    · rw [if_t hfit] at hre
      simpa using hre
    · rw [if_f (by omega)] at hre
      simp at hre

/-- After a chunk's octets, `content_end` writes the CRLF that ends the chunk
at the start of the room and goes back to between chunks. When the CRLF does
not fit, it is refused for room and the encoder does not change. -/
theorem content_end_chunk (inst : http1.send.Knowledge K) (e : http1.encoder.Encoder K LINES)
    (hst : e.state = .Chunk) (out : Slice U8) :
    ∃ r e' o, http1.encoder.Encoder.content_end inst e out = ok (r, e', o) ∧
      o.val = overwrite out.val 0 [13#u8, 10#u8] ∧
      (2 ≤ out.val.length →
        ∃ w : Usize, r = .Ok w ∧ w.val = 2 ∧ e' = { e with state := .Chunked }) ∧
      (out.val.length < 2 → r = .Err .Room ∧ e' = e) := by
  obtain ⟨ro, rs, hrun, hrv, hfit, hno⟩ :=
    write_start out (Array.to_slice (Array.make 2#usize [13#u8, 10#u8]))
  have hv : (Array.to_slice (Array.make 2#usize [13#u8, 10#u8])).val = [13#u8, 10#u8] := rfl
  rw [hv] at hrv hfit hno
  cases ro with
  | none =>
    refine ⟨_, _, _, content_end_eq_room inst e out hst rs hrun, hrv, fun hf => ?_, fun _ => ⟨rfl, rfl⟩⟩
    obtain ⟨w, hw, -⟩ := hfit (by simpa using hf)
    simp at hw
  | some w =>
    refine ⟨_, _, _, content_end_eq_ok inst e out hst w rs hrun, hrv, fun hf => ?_, fun hn => ?_⟩
    · obtain ⟨w', hw', hwv⟩ := hfit (by simpa using hf)
      simp only [Option.some.injEq] at hw'
      subst hw'
      exact ⟨w, rfl, by simpa using hwv, rfl⟩
    · have := hno (by simpa using hn)
      simp at this

/-- One piece of a chunked body, both calls together: when the chunk-size line
and the CRLF fit their rooms, the octets before, the piece, and the octets
after are what the reference writes for the piece, and the encoder is again
between chunks of the body the reference moved to. -/
theorem piece_chunked (inst : http1.send.Knowledge K) {e : http1.encoder.Encoder K LINES}
    {st : EncState} (h : InBody e st) (hc : st.chunked = true) (len : Usize) (p : Bytes)
    (hp : p.length = len.val) (out1 out2 : Slice U8) {bytes : Bytes} {st' : EncState}
    (hs : encContent st p = some (bytes, st'))
    (fit1 : (renderChunkSize len.val ++ CRLF).length ≤ out1.val.length)
    (fit2 : 2 ≤ out2.val.length) :
    ∃ (L1 L2 : List U8) (w1 w2 : Usize) (e1 e2 : http1.encoder.Encoder K LINES)
      (o1 o2 : Slice U8),
      http1.encoder.Encoder.content inst e len out1 = ok (.Ok w1, e1, o1) ∧
      http1.encoder.Encoder.content_end inst e1 out2 = ok (.Ok w2, e2, o2) ∧
      w1.val = L1.length ∧ o1.val = overwrite out1.val 0 L1 ∧
      w2.val = L2.length ∧ o2.val = overwrite out2.val 0 L2 ∧
      specBytes L1 ++ p ++ specBytes L2 = bytes ∧ InBody e2 st' := by
  obtain ⟨L1, r1, e1, o1, hrun1, hL1, ho1, hfit1, -⟩ :=
    content_chunked inst h hc len p hp out1 hs
  have hl1 : L1.length ≤ out1.val.length := by
    have := congrArg List.length hL1
    simp only [specBytes, List.length_map] at this
    omega
  obtain ⟨w1, hr1, hw1, he1⟩ := hfit1 hl1
  have hst1 : e1.state = .Chunk := by rw [he1]
  obtain ⟨r2, e2, o2, hrun2, ho2, hfit2, -⟩ := content_end_chunk inst e1 hst1 out2
  obtain ⟨w2, hr2, hw2, he2⟩ := hfit2 fit2
  subst hr1 hr2
  obtain ⟨hpe, ha⟩ := taken st p hs
  have hr := (chunked_state h hc).2
  unfold encContent at hs
  simp only [hpe, ha, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hr, hc,
    Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨hb, hst'⟩ := hs
  refine ⟨L1, [13#u8, 10#u8], w1, w2, e1, e2, o1, o2, hrun1, hrun2, hw1, ho1, by simpa using hw2,
    ho2, ?_, ?_⟩
  · rw [← hb, hL1, hp]
    simp [specBytes, specByte, CRLF, bCR, bLF]
  · subst hst'
    rw [he2, he1]
    refine ⟨h.allow.trans ha, h.need, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), ?_, h.empty⟩
    intro _ hsaw
    exact absurd hsaw (by simp)

/-! ## The end of the body, with no trailer fields -/

/-- `finish` with no trailer section is the reference's `encFinish` with no
trailer fields: a body of a known length ends with nothing once its content
is all out, a chunked body with `0` CRLF CRLF, and every other end is
refused as invalid with nothing changed. The chunked end is refused for room
when it does not fit, with nothing changed. -/
theorem finish_spec (inst : http1.send.Knowledge K) {e : http1.encoder.Encoder K LINES}
    {st : EncState} (h : InBody e st) (out : Slice U8) :
    ∃ r e' o, http1.encoder.Encoder.finish inst e out = ok (r, e', o) ∧
      match encFinish st [] with
      | none => r = .Err .Invalid ∧ e' = e ∧ o = out
      | some bytes =>
        ∃ L, specBytes L = bytes ∧ o.val = overwrite out.val 0 L ∧
          (L.length ≤ out.val.length →
            ∃ w : Usize, r = .Ok w ∧ w.val = L.length ∧ e' = { e with state := .Idle }) ∧
          (out.val.length < L.length → r = .Err .Room ∧ e' = e) := by
  by_cases howed : e.need_content = true ∧ e.saw_content = false
  · -- content is owed: both refuse
    obtain ⟨hneed, hsaw⟩ := howed
    have hneed' : st.needContent = true := by rw [← h.need]; exact hneed
    have hsaw' : st.sawContent = false := by rw [← h.saw]; exact hsaw
    refine ⟨_, _, _, finish_eq_owed inst e out hneed hsaw, ?_⟩
    have hnone : encFinish st [] = none := by
      unfold encFinish
      rcases h.kind with ⟨n, -, hr, -⟩ | ⟨-, hr, hc⟩ | ⟨-, hr, hc⟩
      · rw [hr]
        have hn0 : n.val ≠ 0 := fun h0 => h.owed hneed' hsaw' (by rw [hr, h0])
        simp [hn0]
      · simp [hr, hc, hneed', hsaw']
      · simp [hr, hc]
    rw [hnone]
    exact ⟨rfl, rfl, rfl⟩
  have hok : e.need_content = false ∨ e.saw_content = true := by
    cases hn : e.need_content <;> cases hs : e.saw_content <;> simp_all
  have hok' : (!st.needContent || st.sawContent) = true := by
    rw [← h.need, ← h.saw]
    rcases hok with h1 | h1 <;> simp [h1]
  rcases h.kind with ⟨n, hst, hr, hc⟩ | ⟨hst, hr, hc⟩ | ⟨hst, hr, hc⟩
  · -- a body of a known length
    by_cases hn : n = 0#u64
    · refine ⟨_, _, _, finish_eq_ended inst e out hok (by rw [hst, hn]), ?_⟩
      have hn0 : n.val = 0 := by rw [hn]; rfl
      have hsome : encFinish st [] = some [] := by
        unfold encFinish
        simp [hr, hn0]
      rw [hsome]
      refine ⟨[], rfl, by simp [overwrite_nil], fun _ => ⟨0#usize, rfl, rfl, rfl⟩, ?_⟩
      intro hlt
      simp at hlt
    · refine ⟨_, _, _, finish_eq_owing inst e out hok n hst hn, ?_⟩
      have hn0 : n.val ≠ 0 := by
        intro h0
        exact hn (UScalar.eq_of_val_eq (by rw [h0]; rfl))
      have hnone : encFinish st [] = none := by
        unfold encFinish
        simp [hr, hn0]
      rw [hnone]
      exact ⟨rfl, rfl, rfl⟩
  · -- a chunked body
    obtain ⟨ro, rs, hrun, hrv, hfit, hno⟩ := write_start out
      (Array.to_slice (Array.make 5#usize [48#u8, 13#u8, 10#u8, 13#u8, 10#u8]))
    have hv : (Array.to_slice (Array.make 5#usize [48#u8, 13#u8, 10#u8, 13#u8, 10#u8])).val =
        [48#u8, 13#u8, 10#u8, 13#u8, 10#u8] := rfl
    rw [hv] at hrv hfit hno
    have hsome : encFinish st [] =
        some (renderChunkSize 0 ++ CRLF ++ joinLines (fieldLinesOf []) ++ CRLF) := by
      unfold encFinish
      simp only [hr, hc, hok', h.empty, Bool.and_self, ↓reduceIte]
    have hoct : specBytes [48#u8, 13#u8, 10#u8, 13#u8, 10#u8] =
        renderChunkSize 0 ++ CRLF ++ joinLines (fieldLinesOf []) ++ CRLF := by
      simp [specBytes, specByte, renderChunkSize, hexDigitsAux, hexDigit, fieldLinesOf,
        joinLines, CRLF, bCR, bLF]
    cases ro with
    | none =>
      refine ⟨_, _, _, finish_eq_chunked_room inst e out hok hst rs hrun, ?_⟩
      rw [hsome]
      refine ⟨_, hoct, hrv, fun hf => ?_, fun _ => ⟨rfl, rfl⟩⟩
      obtain ⟨w, hw, -⟩ := hfit hf
      simp at hw
    | some w =>
      refine ⟨_, _, _, finish_eq_chunked_ok inst e out hok hst w rs hrun, ?_⟩
      rw [hsome]
      refine ⟨_, hoct, hrv, fun hf => ?_, fun hn => ?_⟩
      · obtain ⟨w', hw', hwv⟩ := hfit hf
        simp only [Option.some.injEq] at hw'
        subst hw'
        exact ⟨w, rfl, hwv, rfl⟩
      · have := hno hn
        simp at this
  · -- a body that runs to the close
    refine ⟨_, _, _, finish_eq_until_close inst e out hok hst, ?_⟩
    have hnone : encFinish st [] = none := by
      unfold encFinish
      simp [hr, hc]
    rw [hnone]
    exact ⟨rfl, rfl, rfl⟩

/-! ## The last chunk before trailer fields -/

/-- `last_chunk` in a chunked body writes the last chunk, `0` CRLF (the
reference's `renderChunkSize 0 ++ CRLF`, the start of what `encFinish`
writes), at the start of the room and starts the trailer section after it.
A message that must carry content and has none is refused as invalid, as
`encFinish` refuses it for any trailer fields. -/
theorem last_chunk_spec (inst : http1.send.Knowledge K) {e : http1.encoder.Encoder K LINES}
    {st : EncState} (h : InBody e st) (hc : st.chunked = true) (out : Slice U8) :
    ∃ r e' o, http1.encoder.Encoder.last_chunk inst e out = ok (r, e', o) ∧
      (st.needContent = true → st.sawContent = false →
        (∀ trailers, encFinish st trailers = none) ∧ r = .Err .Invalid ∧ e' = e ∧ o = out) ∧
      ((st.needContent = true → st.sawContent = true) →
        ∃ L, specBytes L = renderChunkSize 0 ++ CRLF ∧ o.val = overwrite out.val 0 L ∧
          (L.length ≤ out.val.length → ∃ w : Usize, r = .Ok () ∧ w.val = L.length ∧
            e' = { e with state := .Trailers, filled := w, count := 0#usize }) ∧
          (out.val.length < L.length → r = .Err .Room ∧ e' = e)) := by
  obtain ⟨hst, hr⟩ := chunked_state h hc
  by_cases howed : e.need_content = true ∧ e.saw_content = false
  · obtain ⟨hneed, hsaw⟩ := howed
    have hneed' : st.needContent = true := by rw [← h.need]; exact hneed
    have hsaw' : st.sawContent = false := by rw [← h.saw]; exact hsaw
    refine ⟨_, _, _, last_chunk_eq_owed inst e out hst hneed hsaw, fun _ _ => ?_, fun himp => ?_⟩
    · refine ⟨fun trailers => ?_, rfl, rfl, rfl⟩
      unfold encFinish
      simp [hr, hc, hneed', hsaw']
    · rw [himp hneed'] at hsaw'
      exact absurd hsaw' (by simp)
  have hok : e.need_content = false ∨ e.saw_content = true := by
    cases hn : e.need_content <;> cases hs : e.saw_content <;> simp_all
  obtain ⟨ro, rs, hrun, hrv, hfit, hno⟩ :=
    write_start out (Array.to_slice (Array.make 3#usize [48#u8, 13#u8, 10#u8]))
  have hv : (Array.to_slice (Array.make 3#usize [48#u8, 13#u8, 10#u8])).val =
      [48#u8, 13#u8, 10#u8] := rfl
  rw [hv] at hrv hfit hno
  have hoct : specBytes [48#u8, 13#u8, 10#u8] = renderChunkSize 0 ++ CRLF := by
    simp [specBytes, specByte, renderChunkSize, hexDigitsAux, hexDigit, CRLF, bCR, bLF]
  have hnot : st.needContent = true → st.sawContent = false → False := by
    intro hneed hsaw
    rw [← h.need] at hneed
    rw [← h.saw] at hsaw
    rcases hok with h1 | h1 <;> simp_all
  cases ro with
  | none =>
    refine ⟨_, _, _, last_chunk_eq_room inst e out hst hok rs hrun,
      fun hneed hsaw => absurd (hnot hneed hsaw) id, fun _ => ?_⟩
    refine ⟨_, hoct, hrv, fun hf => ?_, fun _ => ⟨rfl, rfl⟩⟩
    obtain ⟨w, hw, -⟩ := hfit hf
    simp at hw
  | some w =>
    refine ⟨_, _, _, last_chunk_eq_ok inst e out hst hok w rs hrun,
      fun hneed hsaw => absurd (hnot hneed hsaw) id, fun _ => ?_⟩
    refine ⟨_, hoct, hrv, fun hf => ?_, fun hn => ?_⟩
    · obtain ⟨w', hw', hwv⟩ := hfit hf
      simp only [Option.some.injEq] at hw'
      subst hw'
      exact ⟨w, rfl, hwv, rfl⟩
    · have := hno hn
      simp at this

#print axioms content_refused
#print axioms content_plain
#print axioms content_chunked
#print axioms content_end_chunk
#print axioms piece_chunked
#print axioms finish_spec
#print axioms last_chunk_spec

end Http1Bridge.Encoder
