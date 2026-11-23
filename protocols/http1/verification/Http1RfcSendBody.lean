import Http1RfcEncode
import Http1RfcChunkLine

/-! # The body the encoder sends, against RFC 9112

What the translated encoder's body calls put on the wire, against the spec's
rule for the body a sender generates:

* `chunked_send_encode`: from an encoder between the chunks of a chunked
  body, every run of body calls the encoder accepts that ends the message
  writes, with the content the caller sends after each `content`, a chunked
  body as a sender generates it (`ChunkedSend`, RFC 9112 7.1): a chunk per
  piece of content, the last chunk, the trailer fields as written, the empty
  line, and a trailer section within the encoder's own limits (RFC 9110
  2.3).

A run is a list of steps. Each step is one call that the encoder accepted,
with the encoder it left, the room it was given and the room it gave back,
the octets that go on the wire for it, the content octets the caller sends
for it, and the trailer field it wrote, if any:

* `content` of `n` octets: what it wrote before the content (the first `w`
  octets of the room it gave back), then the `n` content octets the caller
  sends;
* `content_end`: what it wrote after the content (the first `w` octets);
* `last_chunk` and a trailer `field`: nothing yet; they write into the room
  that `finish` then sends, and the room is passed on from one call to the
  next ("in the same room", `encoder.rs`);
* `finish`: the first `w` octets of the room. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes if_t if_f)
open Http1Spec

set_option autoImplicit false

namespace Http1Rfc.SendBody

open Http1Bridge (overwrite)

variable {K : Type} {LINES : Usize}

/-! ## `Result` -/

theorem bind_ok_iff {α β : Type} {x : Result α} {f : α → Result β} {r : β} :
    Std.bind x f = ok r ↔ ∃ a, x = ok a ∧ f a = ok r := by
  constructor
  · intro h
    induction x using Result.cases with
    | ret a => exact ⟨a, rfl, by simpa using h⟩
    | vis i k => simp at h
    | div => simp at h
  · rintro ⟨a, rfl, h⟩
    simpa using h

/-! ## Writes -/

/-- A `write` that wrote: where it ended, and the room with the octets in. -/
theorem write_some {out : Slice U8} {at_ : Usize} {bytes : Slice U8} {w : Usize}
    {o : Slice U8} (h : http1.encoder.write out at_ bytes = ok (some w, o)) :
    w.val = at_.val + bytes.val.length ∧ o.val = overwrite out.val at_.val bytes.val ∧
      at_.val + bytes.val.length ≤ out.val.length := by
  obtain ⟨⟨ro, rs⟩, hrun, hrv, hre⟩ := Http1Bridge.Encoder.write_spec out at_ bytes
  rw [h] at hrun
  simp only [ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  by_cases hfit : at_.val + bytes.val.length ≤ out.val.length
  · rw [if_t hfit] at hre
    simp only [Option.map_some, Option.some.injEq] at hre
    exact ⟨hre, hrv, hfit⟩
  · rw [if_f hfit] at hre
    simp at hre

/-- The first octets of a room after a write that wrote: what was before it,
then the octets written. -/
theorem write_take {out : Slice U8} {at_ : Usize} {bytes : Slice U8} {w : Usize}
    {o : Slice U8} (h : http1.encoder.write out at_ bytes = ok (some w, o)) :
    o.val.take w.val = out.val.take at_.val ++ bytes.val ∧ w.val ≤ o.val.length := by
  obtain ⟨hw, ho, hfit⟩ := write_some h
  refine ⟨?_, ?_⟩
  · rw [hw, ho]
    exact take_overwrite out.val at_.val bytes.val hfit
  · rw [ho, Http1Bridge.Encoder.overwrite_length, hw]
    exact hfit

/-! ## The calls that were accepted -/

theorem bind_ok_iff' {α β : Type} {x : Result α} {f : α → Result β} {r : β} :
    (x >>= f) = ok r ↔ ∃ a, x = ok a ∧ f a = ok r := bind_ok_iff

/-- `content` took the content: a body of a known length with room for it, a
chunked body with its chunk-size line written, or a body that runs to the
close. -/
theorem content_ok_inv (inst : http1.send.Knowledge K) {e e' : http1.encoder.Encoder K LINES}
    {len w : Usize} {out o : Slice U8}
    (h : http1.encoder.Encoder.content inst e len out = ok (.Ok w, e', o)) :
    len ≠ 0#usize ∧ e'.limits = e.limits ∧
      ((∃ n : U64, e.state = .Length n ∧ w.val = 0 ∧ o = out ∧ ∃ m : U64, e'.state = .Length m) ∨
        (e.state = .Chunked ∧
          http1.encoder.chunk_size_line out (UScalar.cast .U64 len) = ok (some w, o) ∧
          e'.state = .Chunk) ∨
        (e.state = .UntilClose ∧ w.val = 0 ∧ o = out ∧ e'.state = .UntilClose)) := by
  by_cases hz : len = 0#usize
  · rw [Http1Bridge.Encoder.content_eq_invalid inst e len out (Or.inl hz)] at h
    simp at h
  by_cases ha : e.allow_content = true
  swap
  · rw [Http1Bridge.Encoder.content_eq_invalid inst e len out (Or.inr (by simpa using ha))] at h
    simp at h
  refine ⟨hz, ?_⟩
  cases hs : e.state with
  | Idle => unfold http1.encoder.Encoder.content at h; simp [hs] at h
  | Head => unfold http1.encoder.Encoder.content at h; simp [hs] at h
  | Chunk => unfold http1.encoder.Encoder.content at h; simp [hs] at h
  | Trailers => unfold http1.encoder.Encoder.content at h; simp [hs] at h
  | Length n =>
    by_cases hgt : n.val < len.val
    · rw [Http1Bridge.Encoder.content_eq_over inst e len out ha n hs hgt] at h
      simp at h
    · rw [Http1Bridge.Encoder.content_eq_length inst e len out hz ha n hs (by omega)] at h
      simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, Or.inl ⟨n, rfl, rfl, rfl, _, rfl⟩⟩
  | Chunked =>
    obtain ⟨⟨ro, rs⟩, hrun⟩ : ∃ r, http1.encoder.chunk_size_line out (UScalar.cast .U64 len) = ok r :=
      let ⟨_, r, hr, _⟩ := Http1Bridge.Encoder.chunk_size_line_spec out (UScalar.cast .U64 len)
      ⟨r, hr⟩
    cases ro with
    | none =>
      rw [Http1Bridge.Encoder.content_eq_chunked_room inst e len out hz ha hs rs hrun] at h
      simp at h
    | some w' =>
      rw [Http1Bridge.Encoder.content_eq_chunked_ok inst e len out hz ha hs w' rs hrun] at h
      simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, Or.inr (Or.inl ⟨rfl, hrun, rfl⟩)⟩
  | UntilClose =>
    rw [Http1Bridge.Encoder.content_eq_until_close inst e len out hz ha hs] at h
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl, hs⟩)⟩

/-- `content_end` went on: nothing to end outside a chunk, or the CRLF that
ends a chunk written. -/
theorem content_end_ok_inv (inst : http1.send.Knowledge K) {e e' : http1.encoder.Encoder K LINES}
    {w : Usize} {out o : Slice U8}
    (h : http1.encoder.Encoder.content_end inst e out = ok (.Ok w, e', o)) :
    ((e.state = .Idle ∨ (∃ n, e.state = .Length n) ∨ e.state = .UntilClose) ∧
        w.val = 0 ∧ o = out ∧ e' = e) ∨
      (e.state = .Chunk ∧
        http1.encoder.write out 0#usize (Array.to_slice (Array.make 2#usize [13#u8, 10#u8])) =
          ok (some w, o) ∧ e' = { e with state := .Chunked }) := by
  cases hs : e.state with
  | Idle =>
    have hr : http1.encoder.Encoder.content_end inst e out = ok (.Ok 0#usize, e, out) := by
      unfold http1.encoder.Encoder.content_end
      simp [hs]
    rw [hr] at h
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact Or.inl ⟨Or.inl rfl, rfl, rfl, rfl⟩
  | Length n =>
    rw [Http1Bridge.Encoder.content_end_eq_plain inst e out (Or.inl ⟨n, hs⟩)] at h
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact Or.inl ⟨Or.inr (Or.inl ⟨n, rfl⟩), rfl, rfl, rfl⟩
  | UntilClose =>
    rw [Http1Bridge.Encoder.content_end_eq_plain inst e out (Or.inr hs)] at h
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact Or.inl ⟨Or.inr (Or.inr rfl), rfl, rfl, rfl⟩
  | Head =>
    unfold http1.encoder.Encoder.content_end at h
    simp [hs] at h
  | Chunked =>
    unfold http1.encoder.Encoder.content_end at h
    simp [hs] at h
  | Trailers =>
    unfold http1.encoder.Encoder.content_end at h
    simp [hs] at h
  | Chunk =>
    obtain ⟨⟨ro, rs⟩, hrun⟩ : ∃ r, http1.encoder.write out 0#usize
        (Array.to_slice (Array.make 2#usize [13#u8, 10#u8])) = ok r :=
      let ⟨r, hr, _⟩ := Http1Bridge.Encoder.write_spec out 0#usize
        (Array.to_slice (Array.make 2#usize [13#u8, 10#u8]))
      ⟨r, hr⟩
    cases ro with
    | none =>
      rw [Http1Bridge.Encoder.content_end_eq_room inst e out hs rs hrun] at h
      simp at h
    | some w' =>
      rw [Http1Bridge.Encoder.content_end_eq_ok inst e out hs w' rs hrun] at h
      simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact Or.inr ⟨rfl, hrun, rfl⟩

/-- `last_chunk` went on: in a chunked body, `0` CRLF written at the start of
the room, and the trailer section starts after it. -/
theorem last_chunk_ok_inv (inst : http1.send.Knowledge K) {e e' : http1.encoder.Encoder K LINES}
    {out o : Slice U8}
    (h : http1.encoder.Encoder.last_chunk inst e out = ok (.Ok (), e', o)) :
    e.state = .Chunked ∧ ∃ w : Usize,
      http1.encoder.write out 0#usize (Array.to_slice (Array.make 3#usize [48#u8, 13#u8, 10#u8])) =
        ok (some w, o) ∧
      e' = { e with state := .Trailers, filled := w, count := 0#usize } := by
  cases hs : e.state
  case Chunked =>
    by_cases howed : e.need_content = true ∧ e.saw_content = false
    · rw [Http1Bridge.Encoder.last_chunk_eq_owed inst e out hs howed.1 howed.2] at h
      simp at h
    have hok : e.need_content = false ∨ e.saw_content = true := by
      cases hn : e.need_content <;> cases hw : e.saw_content <;> simp_all
    obtain ⟨⟨ro, rs⟩, hrun⟩ : ∃ r, http1.encoder.write out 0#usize
        (Array.to_slice (Array.make 3#usize [48#u8, 13#u8, 10#u8])) = ok r :=
      let ⟨r, hr, _⟩ := Http1Bridge.Encoder.write_spec out 0#usize
        (Array.to_slice (Array.make 3#usize [48#u8, 13#u8, 10#u8]))
      ⟨r, hr⟩
    cases ro with
    | none =>
      rw [Http1Bridge.Encoder.last_chunk_eq_room inst e out hs hok rs hrun] at h
      simp at h
    | some w =>
      rw [Http1Bridge.Encoder.last_chunk_eq_ok inst e out hs hok w rs hrun] at h
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact ⟨rfl, w, hrun, rfl⟩
  all_goals
    unfold http1.encoder.Encoder.last_chunk at h
    simp [hs] at h

/-- `field` writes only in a head or a trailer section. -/
theorem field_ok_state (inst : http1.send.Knowledge K) {e e' : http1.encoder.Encoder K LINES}
    {out nm vl o : Slice U8}
    (h : http1.encoder.Encoder.field inst e out nm vl = ok (.Ok (), e', o)) :
    e.state = .Head ∨ e.state = .Trailers := by
  cases hs : e.state
  case Head => exact Or.inl rfl
  case Trailers => exact Or.inr rfl
  all_goals
    unfold http1.encoder.Encoder.field at h
    simp [hs, http1.encoder.Encoder.refuse] at h

/-- `finish` ended the body: a body of a known length with all its content, a
chunked body with `0` CRLF CRLF written at the start of the room, or a
trailer section with the CRLF that ends it written after its lines. -/
theorem finish_ok_inv (inst : http1.send.Knowledge K) {e e' : http1.encoder.Encoder K LINES}
    {w : Usize} {out o : Slice U8}
    (h : http1.encoder.Encoder.finish inst e out = ok (.Ok w, e', o)) :
    e'.limits = e.limits ∧ e'.state = .Idle ∧
      ((e.state = .Length 0#u64 ∧ w.val = 0 ∧ o = out) ∨
        (e.state = .Chunked ∧
          http1.encoder.write out 0#usize
            (Array.to_slice (Array.make 5#usize [48#u8, 13#u8, 10#u8, 13#u8, 10#u8])) =
            ok (some w, o)) ∨
        (e.state = .Trailers ∧
          http1.encoder.write out e.filled (Array.to_slice (Array.make 2#usize [13#u8, 10#u8])) =
            ok (some w, o))) := by
  by_cases howed : e.need_content = true ∧ e.saw_content = false
  · rw [Http1Bridge.Encoder.finish_eq_owed inst e out howed.1 howed.2] at h
    simp at h
  have hok : e.need_content = false ∨ e.saw_content = true := by
    cases hn : e.need_content <;> cases hw : e.saw_content <;> simp_all
  cases hs : e.state
  case Length n =>
    by_cases hn : n = 0#u64
    · subst hn
      rw [Http1Bridge.Encoder.finish_eq_ended inst e out hok hs] at h
      simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · rw [Http1Bridge.Encoder.finish_eq_owing inst e out hok n hs hn] at h
      simp at h
  case Chunked =>
    obtain ⟨⟨ro, rs⟩, hrun⟩ : ∃ r, http1.encoder.write out 0#usize
        (Array.to_slice (Array.make 5#usize [48#u8, 13#u8, 10#u8, 13#u8, 10#u8])) = ok r :=
      let ⟨r, hr, _⟩ := Http1Bridge.Encoder.write_spec out 0#usize
        (Array.to_slice (Array.make 5#usize [48#u8, 13#u8, 10#u8, 13#u8, 10#u8]))
      ⟨r, hr⟩
    cases ro with
    | none =>
      rw [Http1Bridge.Encoder.finish_eq_chunked_room inst e out hok hs rs hrun] at h
      simp at h
    | some w' =>
      rw [Http1Bridge.Encoder.finish_eq_chunked_ok inst e out hok hs w' rs hrun] at h
      simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, Or.inr (Or.inl ⟨rfl, hrun⟩)⟩
  case UntilClose =>
    rw [Http1Bridge.Encoder.finish_eq_until_close inst e out hok hs] at h
    simp at h
  case Trailers =>
    have hnot : ¬ (e.need_content && decide ¬e.saw_content = true) = true := by
      rcases hok with h1 | h1 <;> simp [h1]
    unfold http1.encoder.Encoder.finish at h
    split at h
    · exact absurd ‹_› hnot
    simp [hs, lift, Std.Array.to_slice_mut] at h
    obtain ⟨⟨sec, s2⟩, -, h⟩ := bind_ok_iff.mp h
    simp at h
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨b1, -, h⟩ := bind_ok_iff.mp h
    split at h
    · obtain ⟨⟨ro, rs⟩, hrun, h⟩ := bind_ok_iff.mp h
      cases ro with
      | none => simp at h
      | some w' =>
        simp at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl, hrun⟩)⟩
    · simp at h
  all_goals
    unfold http1.encoder.Encoder.finish at h
    split at h <;> simp [hs] at h

/-! ## Lists -/

theorem concat_cons (x : Bytes) (xs : List Bytes) : concat (x :: xs) = x ++ concat xs := rfl

theorem concat_snoc (xs : List Bytes) (x : Bytes) : concat (xs ++ [x]) = concat xs ++ x := by
  induction xs with
  | nil => simp [concat]
  | cons a t ih => rw [List.cons_append, concat_cons, concat_cons, ih, List.append_assoc]

theorem joinLines_cons (l : Bytes) (ls : List Bytes) :
    joinLines (l :: ls) = l ++ CRLF ++ joinLines ls := rfl

theorem joinLines_snoc (ls : List Bytes) (l : Bytes) :
    joinLines (ls ++ [l]) = joinLines ls ++ (l ++ CRLF) := by
  induction ls with
  | nil => simp [joinLines]
  | cons a t ih => rw [List.cons_append, joinLines_cons, joinLines_cons, ih]; simp

theorem each2_snoc {α β : Type} {r : α → β → Prop} {xs : List α} {ys : List β} {a : α} {b : β}
    (h : Each2 r xs ys) (hab : r a b) : Each2 r (xs ++ [a]) (ys ++ [b]) := by
  induction h with
  | nil => exact .cons hab .nil
  | cons h1 _ ih => exact .cons h1 ih

/-! ## The body so far -/

/-- One call of a run, as the statements below take it: the encoder after
it, the room it was given and the room it gave back, the octets on the wire
for it, the content octets the caller sends with it, and the trailer field it
wrote. -/
abbrev Step (K : Type) (LINES : Usize) :=
  http1.encoder.Encoder K LINES × Slice U8 × Slice U8 × List U8 × List U8 ×
    Option (Slice U8 × Slice U8)

/-- A call the encoder `e` accepted, as `Step` reads it. -/
def BodyStep (inst : http1.send.Knowledge K) (e : http1.encoder.Encoder K LINES)
    (s : Step K LINES) : Prop :=
  (∃ len w : Usize, http1.encoder.Encoder.content inst e len s.2.1 = ok (.Ok w, s.1, s.2.2.1) ∧
      s.2.2.2.2.1.length = len.val ∧ s.2.2.2.1 = s.2.2.1.val.take w.val ++ s.2.2.2.2.1 ∧
      s.2.2.2.2.2 = none) ∨
    (∃ w : Usize, http1.encoder.Encoder.content_end inst e s.2.1 = ok (.Ok w, s.1, s.2.2.1) ∧
      s.2.2.2.1 = s.2.2.1.val.take w.val ∧ s.2.2.2.2.1 = [] ∧ s.2.2.2.2.2 = none) ∨
    (http1.encoder.Encoder.last_chunk inst e s.2.1 = ok (.Ok (), s.1, s.2.2.1) ∧
      s.2.2.2.1 = [] ∧ s.2.2.2.2.1 = [] ∧ s.2.2.2.2.2 = none) ∨
    (∃ nm vl : Slice U8, http1.encoder.Encoder.field inst e s.2.1 nm vl = ok (.Ok (), s.1, s.2.2.1) ∧
      s.2.2.2.1 = [] ∧ s.2.2.2.2.1 = [] ∧ s.2.2.2.2.2 = some (nm, vl)) ∨
    (∃ w : Usize, http1.encoder.Encoder.finish inst e s.2.1 = ok (.Ok w, s.1, s.2.2.1) ∧
      s.2.2.2.1 = s.2.2.1.val.take w.val ∧ s.2.2.2.2.1 = [] ∧ s.2.2.2.2.2 = none)

/-- The trailer field a call wrote, in the spec's octets. -/
def trailerOf (t : Option (Slice U8 × Slice U8)) : List Field :=
  match t with
  | none => []
  | some nv => [⟨specBytes nv.1.val, specBytes nv.2.val⟩]

/-- What the octets sent so far, the content and the trailer fields come to,
by where the encoder is in a chunked body: chunks so far; a chunk whose
content went out and whose CRLF is owed; chunks and the last chunk, with the
trailer section written so far in `room` after it; or a complete chunked body
as a sender generates it. -/
def Inv (own : Limits) (e : http1.encoder.Encoder K LINES) (room : Slice U8)
    (body content : Bytes) (trailers : List Field) : Prop :=
  match e.state with
  | .Chunked => ∃ parts chunks, body = concat parts ∧ Each2 (ChunkStrict (lit [])) parts chunks ∧
      content = concat (chunks.map (·.data)) ∧ trailers = []
  | .Chunk => ∃ parts chunks line d, body = concat parts ++ (line ++ CRLF ++ d) ∧
      Each2 (ChunkStrict (lit [])) parts chunks ∧ ChunkSizeLine (lit []) line d.length [] ∧
      d ≠ [] ∧ content = concat (chunks.map (·.data)) ++ d ∧ trailers = []
  | .Trailers => ∃ parts chunks tlines, body = concat parts ∧
      Each2 (ChunkStrict (lit [])) parts chunks ∧ content = concat (chunks.map (·.data)) ∧
      SendFields FieldLine tlines trailers ∧
      SectionWithin own.maxTrailer own.maxFieldLine (joinLines tlines) tlines ∧
      e.filled.val ≤ room.val.length ∧
      specBytes (room.val.take e.filled.val) = Ref.renderChunkSize 0 ++ CRLF ++ joinLines tlines
  | .Idle => ∃ cb, ChunkedSend FieldLine own body cb ∧ cb.content = content ∧ cb.trailers = trailers
  | _ => False

theorem zero_line : specBytes [48#u8, 13#u8, 10#u8] = Ref.renderChunkSize 0 ++ CRLF := by
  simp [specBytes, specByte, Ref.renderChunkSize, Ref.hexDigitsAux, Ref.hexDigit, CRLF, bCR, bLF]

theorem zero_end :
    specBytes [48#u8, 13#u8, 10#u8, 13#u8, 10#u8] =
      Ref.renderChunkSize 0 ++ CRLF ++ joinLines [] ++ CRLF := by
  simp [specBytes, specByte, Ref.renderChunkSize, Ref.hexDigitsAux, Ref.hexDigit, CRLF, bCR, bLF,
    joinLines]

theorem crlf_bytes : specBytes [13#u8, 10#u8] = CRLF := by
  simp [specBytes, specByte, CRLF, bCR, bLF]

theorem specBytes_append (a b : List U8) : specBytes (a ++ b) = specBytes a ++ specBytes b := by
  simp [specBytes]

theorem specBytes_length (a : List U8) : (specBytes a).length = a.length := by
  simp [specBytes]

theorem within_nil (own : Limits) : SectionWithin own.maxTrailer own.maxFieldLine (joinLines []) [] :=
  ⟨Nat.zero_le _, fun _ h => absurd h (by simp)⟩

theorem trailerOf_some (nm vl : Slice U8) :
    trailerOf (some (nm, vl)) = [⟨specBytes nm.val, specBytes vl.val⟩] := rfl

/-- A trailer field `field` took: the line it wrote is a field-line of the
field, and the line and the section with it are within the encoder's own
limits. -/
theorem field_trailer (inst : http1.send.Knowledge K) {e e' : http1.encoder.Encoder K LINES}
    (hst : e.state = .Trailers) {out nm vl o : Slice U8}
    (h : http1.encoder.Encoder.field inst e out nm vl = ok (.Ok (), e', o)) :
    ∃ L : List U8, FieldLine (specBytes L) ⟨specBytes nm.val, specBytes vl.val⟩ ∧
      L.length ≤ e.limits.max_field_line.val ∧
      e.filled.val + L.length + 2 - 3 ≤ e.limits.max_trailer.val ∧
      e.filled.val + L.length + 2 ≤ out.val.length ∧
      e'.filled.val = e.filled.val + L.length + 2 ∧
      o.val = overwrite out.val e.filled.val (L ++ [13#u8, 10#u8]) ∧
      e'.state = .Trailers ∧ e'.limits = e.limits := by
  obtain ⟨L, r, e1, o1, hr, -, hL, hinv, hfull, hroom, hbig, hlim, -, hok⟩ :=
    Http1Bridge.Encoder.field_spec inst e true (Or.inr ⟨hst, rfl⟩) out nm vl
  rw [h] at hr
  simp only [ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl, rfl⟩ := hr
  cases hfo : Http1Bridge.Encoder.fieldOk true ⟨Http1Bridge.sb nm, Http1Bridge.sb vl⟩ with
  | false => exact absurd (hinv hfo).1 (by simp)
  | true =>
    by_cases hc : LINES.val ≤ e.count.val
    · exact absurd (hfull hfo hc).1 (by simp)
    have hc' : e.count.val < LINES.val := by omega
    by_cases hr2 : out.val.length < e.filled.val + L.length + 2
    · exact absurd (hroom hfo hc' hr2).1 (by simp)
    have hfit : e.filled.val + L.length + 2 ≤ out.val.length := by omega
    have hsmall : e.filled.val + L.length + 2 ≤ 4294967295 := by
      by_contra hb
      exact absurd (hbig hfo hc' hfit (by omega)).1 (by simp)
    cases hwo : Http1Bridge.Encoder.withinOk e L with
    | false => exact absurd (hlim hfo hc' hfit hsmall rfl hwo).1 (by simp)
    | true =>
      obtain ⟨we, w, rows, hwe, hw, -, ho, -, he⟩ := hok hfo hc' hfit hsmall (fun _ => hwo)
        (fun h => by cases h)
      have hsend : Ref.sendFieldB ⟨Http1Bridge.sb nm, Http1Bridge.sb vl⟩ = true := by
        unfold Http1Bridge.Encoder.fieldOk at hfo
        simp only [Bool.and_eq_true] at hfo
        exact hfo.1.1
      have hline : FieldLine (specBytes L) ⟨specBytes nm.val, specBytes vl.val⟩ := by
        rw [hL]
        exact (Ref.fieldLineOf_spare hsend).fieldLine
      unfold Http1Bridge.Encoder.withinOk at hwo
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwo
      refine ⟨L, hline, hwo.1, hwo.2, hfit, ?_, ho, ?_, ?_⟩
      · rw [he]
        show w.val = _
        omega
      · rw [he]
        exact hst
      · rw [he]

/-- One accepted call keeps the encoder's limits and takes the body so far to
the body so far with the call's octets, content and trailer field. -/
theorem step_inv (inst : http1.send.Knowledge K) (own : Limits) (e : http1.encoder.Encoder K LINES)
    (room : Slice U8) (body content : Bytes) (trailers : List Field) (s : Step K LINES)
    (hown : own.maxTrailer = e.limits.max_trailer.val ∧
      own.maxFieldLine = e.limits.max_field_line.val)
    (hi : Inv own e room body content trailers) (hs : BodyStep inst e s)
    (hroom : e.state = .Trailers → s.2.1 = room) :
    s.1.limits = e.limits ∧
      Inv own s.1 s.2.2.1 (body ++ specBytes s.2.2.2.1) (content ++ specBytes s.2.2.2.2.1)
        (trailers ++ trailerOf s.2.2.2.2.2) := by
  obtain ⟨e', out, o, p, d, t⟩ := s
  unfold BodyStep at hs
  dsimp only at hs hroom ⊢
  unfold Inv at hi
  rcases hs with ⟨len, w, hc, hd, hp, ht⟩ | ⟨w, hc, hp, hd, ht⟩ | ⟨hc, hp, hd, ht⟩ |
    ⟨nm, vl, hc, hp, hd, ht⟩ | ⟨w, hc, hp, hd, ht⟩
  · -- content
    obtain ⟨hz, hlim, hk⟩ := content_ok_inv inst hc
    refine ⟨hlim, ?_⟩
    rcases hk with ⟨n, hst, -⟩ | ⟨hst, hcsl, hst'⟩ | ⟨hst, -⟩
    · rw [hst] at hi
      exact hi.elim
    · rw [hst] at hi
      obtain ⟨parts, chunks, hB, hE, hC, hT⟩ := hi
      obtain ⟨-, line, hline, hsz, -, -⟩ := chunk_size_line_encode out _ w o hcsl
      unfold Inv
      rw [hst']
      have hlen : (UScalar.cast .U64 len).val = (specBytes d).length := by
        rw [Http1Bridge.Encoder.cast_u64, specBytes_length, hd]
      rw [hlen] at hsz
      refine ⟨parts, chunks, line, specBytes d, ?_, hE, hsz, ?_, ?_, ?_⟩
      · rw [hB, hp, specBytes_append]
        change _ = _ ++ (line ++ CRLF ++ specBytes d)
        rw [show specBytes (o.val.take w.val) = line ++ CRLF from hline]
      · intro hnil
        apply hz
        have : d.length = 0 := by
          have := congrArg List.length hnil
          rw [specBytes_length] at this
          simpa using this
        apply UScalar.eq_of_val_eq
        rw [← hd, this]
        rfl
      · rw [hC]
      · rw [hT, ht]
        rfl
    · rw [hst] at hi
      exact hi.elim
  · -- content_end
    rcases content_end_ok_inv inst hc with ⟨hst, hw0, rfl, rfl⟩ | ⟨hst, hwr, rfl⟩
    · refine ⟨rfl, ?_⟩
      rcases hst with hst | ⟨n, hst⟩ | hst
      · unfold Inv
        rw [hst] at hi ⊢
        obtain ⟨cb, h1, h2, h3⟩ := hi
        have hp0 : p = [] := by
          rw [hp]
          have : w.val = 0 := hw0
          rw [this]
          rfl
        refine ⟨cb, ?_, ?_, ?_⟩
        · rw [hp0]; simpa [specBytes] using h1
        · rw [hd, h2]; simp [specBytes]
        · rw [ht, h3]; simp [trailerOf]
      · rw [hst] at hi
        exact hi.elim
      · rw [hst] at hi
        exact hi.elim
    · refine ⟨rfl, ?_⟩
      rw [hst] at hi
      obtain ⟨parts, chunks, line, dd, hB, hE, hsz, hne, hC, hT⟩ := hi
      obtain ⟨htake, -⟩ := write_take hwr
      unfold Inv
      simp only
      refine ⟨parts ++ [line ++ CRLF ++ dd ++ CRLF], chunks ++ [⟨[], dd⟩], ?_, ?_, ?_, ?_⟩
      · rw [concat_snoc, hB, hp, htake]
        rw [show (0#usize : Usize).val = 0 from rfl, List.take_zero, List.nil_append]
        rw [show (Array.to_slice (Array.make 2#usize [13#u8, 10#u8])).val = [13#u8, 10#u8] from rfl,
          crlf_bytes]
        simp only [List.append_assoc]
      · exact each2_snoc hE ⟨line, rfl, hsz, hne⟩
      · rw [hC, hd, List.map_append, List.map_cons, List.map_nil, concat_snoc]
        simp [specBytes]
      · rw [hT, ht]
        rfl
  · -- last_chunk
    obtain ⟨hst, w, hwr, rfl⟩ := last_chunk_ok_inv inst hc
    refine ⟨rfl, ?_⟩
    rw [hst] at hi
    obtain ⟨parts, chunks, hB, hE, hC, hT⟩ := hi
    obtain ⟨htake, hle⟩ := write_take hwr
    obtain ⟨hwv, -, -⟩ := write_some hwr
    unfold Inv
    simp only
    refine ⟨parts, chunks, [], ?_, hE, ?_, ?_, within_nil own, ?_, ?_⟩
    · rw [hB, hp]
      simp [specBytes]
    · rw [hC, hd]
      simp [specBytes]
    · rw [hT, ht]
      exact .nil
    · exact hle
    · rw [htake]
      rw [show (0#usize : Usize).val = 0 from rfl, List.take_zero, List.nil_append]
      rw [show (Array.to_slice (Array.make 3#usize [48#u8, 13#u8, 10#u8])).val =
        [48#u8, 13#u8, 10#u8] from rfl, zero_line]
      simp [joinLines]
  · -- a trailer field
    rcases field_ok_state inst hc with hst | hst
    · rw [hst] at hi
      exact hi.elim
    have hout := hroom hst
    subst hout
    obtain ⟨L, hline, hll, hls, hfit, hfill, ho, hst', hlim⟩ := field_trailer inst hst hc
    refine ⟨hlim, ?_⟩
    rw [hst] at hi
    obtain ⟨parts, chunks, tlines, hB, hE, hC, hT, hW, hle, htake⟩ := hi
    have hz : (Ref.renderChunkSize 0 ++ CRLF).length = 3 := by
      simp [Ref.renderChunkSize, Ref.hexDigitsAux, CRLF]
    have hjl : (joinLines tlines).length + 3 = e.filled.val := by
      have h1 := congrArg List.length htake
      rw [specBytes_length, List.length_take, List.length_append, hz] at h1
      omega
    unfold Inv
    rw [hst']
    refine ⟨parts, chunks, tlines ++ [specBytes L], ?_, hE, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hB, hp]
      simp [specBytes]
    · rw [hC, hd]
      simp [specBytes]
    · rw [ht, trailerOf_some]
      exact each2_snoc hT hline
    · rw [joinLines_snoc, List.length_append, List.length_append, specBytes_length]
      simp only [CRLF, List.length_cons, List.length_nil]
      rw [hown.1]
      omega
    · intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · exact hW.2 l hl
      · simp only [List.mem_singleton] at hl
        rw [hl, specBytes_length, hown.2]
        exact hll
    · rw [hfill, ho, Http1Bridge.Encoder.overwrite_length]
      exact hfit
    · rw [hfill, ho]
      have ht2 := take_overwrite out.val e.filled.val (L ++ [13#u8, 10#u8]) (by simp; omega)
      rw [show e.filled.val + L.length + 2 = e.filled.val + (L ++ [13#u8, 10#u8]).length by
          simp only [List.length_append, List.length_cons, List.length_nil]; omega,
        ht2, specBytes_append, htake, specBytes_append, crlf_bytes, joinLines_snoc]
      simp only [List.append_assoc]
  · -- finish
    obtain ⟨hlim, hidle, hk⟩ := finish_ok_inv inst hc
    refine ⟨hlim, ?_⟩
    unfold Inv
    rw [hidle]
    rcases hk with ⟨hst, -⟩ | ⟨hst, hwr⟩ | ⟨hst, hwr⟩
    · rw [hst] at hi
      exact hi.elim
    · rw [hst] at hi
      obtain ⟨parts, chunks, hB, hE, hC, hT⟩ := hi
      obtain ⟨htake, -⟩ := write_take hwr
      refine ⟨⟨chunks, [], trailers⟩, ⟨parts, Ref.renderChunkSize 0, [], ?_, hE,
        Ref.renderChunkSize_last, ?_, within_nil own⟩, ?_, ?_⟩
      · rw [hB, hp, htake]
        rw [show (0#usize : Usize).val = 0 from rfl, List.take_zero, List.nil_append]
        rw [show (Array.to_slice (Array.make 5#usize [48#u8, 13#u8, 10#u8, 13#u8, 10#u8])).val =
          [48#u8, 13#u8, 10#u8, 13#u8, 10#u8] from rfl, zero_end]
        simp only [List.append_assoc]
      · rw [hT]
        exact .nil
      · show concat (chunks.map (·.data)) = _
        rw [hC, hd]
        simp [specBytes]
      · rw [ht]
        simp [trailerOf]
    · rw [hst] at hi
      have hout := hroom hst
      subst hout
      obtain ⟨parts, chunks, tlines, hB, hE, hC, hT, hW, hle, htake'⟩ := hi
      obtain ⟨htake, -⟩ := write_take hwr
      refine ⟨⟨chunks, [], trailers⟩, ⟨parts, Ref.renderChunkSize 0, tlines, ?_, hE,
        Ref.renderChunkSize_last, hT, hW⟩, ?_, ?_⟩
      · rw [hB, hp, htake, specBytes_append, htake',
          show (Array.to_slice (Array.make 2#usize [13#u8, 10#u8])).val = [13#u8, 10#u8] from rfl,
          crlf_bytes]
        simp only [List.append_assoc]
      · show concat (chunks.map (·.data)) = _
        rw [hC, hd]
        simp [specBytes]
      · rw [ht]
        simp [trailerOf]

/-! ## Runs -/

/-- A run of accepted calls from `e`, each in the room the call before gave
back while the encoder is in a trailer section (`room` is the room before
the first call). -/
def Runs (inst : http1.send.Knowledge K) :
    http1.encoder.Encoder K LINES → Slice U8 → List (Step K LINES) → Prop
  | _, _, [] => True
  | e, room, s :: rest =>
    BodyStep inst e s ∧ (e.state = .Trailers → s.2.1 = room) ∧ Runs inst s.1 s.2.2.1 rest

/-- The encoder after a run. -/
def lastOf (e : http1.encoder.Encoder K LINES) : List (Step K LINES) → http1.encoder.Encoder K LINES
  | [] => e
  | s :: rest => lastOf s.1 rest

/-- The room after a run. -/
def roomOf (room : Slice U8) : List (Step K LINES) → Slice U8
  | [] => room
  | s :: rest => roomOf s.2.2.1 rest

theorem lastOf_getLast (e : http1.encoder.Encoder K LINES) (run : List (Step K LINES)) :
    (e :: run.map (fun s => s.1)).getLast (List.cons_ne_nil _ _) = lastOf e run := by
  induction run generalizing e with
  | nil => rfl
  | cons s rest ih =>
    rw [List.map_cons, List.getLast_cons (List.cons_ne_nil _ _), ih s.1]
    rfl

/-- The steps and rooms of a run, given pairwise as the statements give them. -/
theorem runs_of (inst : http1.send.Knowledge K) :
    ∀ (run : List (Step K LINES)) (e : http1.encoder.Encoder K LINES) (room : Slice U8),
      (∀ x ∈ (e :: run.map (fun s => s.1)).zip run, BodyStep inst x.1 x.2) →
      (∀ y ∈ run.zip run.tail, y.1.1.state = .Trailers → y.2.2.1 = y.1.2.2.1) →
      (e.state = .Trailers → ∀ s ∈ run.head?, s.2.1 = room) →
      Runs inst e room run
  | [], _, _, _, _, _ => trivial
  | s :: rest, e, room, hsteps, hrooms, h0 => by
    refine ⟨hsteps (e, s) (by simp), fun h => h0 h s rfl, ?_⟩
    apply runs_of inst rest s.1 s.2.2.1
    · intro x hx
      apply hsteps x
      rw [List.map_cons, List.zip_cons_cons]
      exact List.mem_cons_of_mem _ hx
    · intro y hy
      apply hrooms y
      cases rest with
      | nil => simp at hy
      | cons s2 rest2 =>
        simp only [List.tail_cons, List.zip_cons_cons] at hy ⊢
        exact List.mem_cons_of_mem _ hy
    · intro hst s2 hs2
      cases rest with
      | nil => simp at hs2
      | cons s3 rest3 =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hs2
        rw [← hs2]
        exact hrooms (s, s3) (by simp) hst

/-- The body so far after a run: the octets, content and trailer fields of
its calls added, the limits kept. -/
theorem runs_inv (inst : http1.send.Knowledge K) (own : Limits) :
    ∀ (run : List (Step K LINES)) (e : http1.encoder.Encoder K LINES) (room : Slice U8)
      (body content : Bytes) (trailers : List Field),
      own.maxTrailer = e.limits.max_trailer.val →
      own.maxFieldLine = e.limits.max_field_line.val →
      Inv own e room body content trailers → Runs inst e room run →
      Inv own (lastOf e run) (roomOf room run)
        (body ++ specBytes (run.map (fun s => s.2.2.2.1)).flatten)
        (content ++ specBytes (run.map (fun s => s.2.2.2.2.1)).flatten)
        (trailers ++ run.flatMap (fun s => trailerOf s.2.2.2.2.2))
  | [], e, room, body, content, trailers, _, _, hi, _ => by
    simpa [lastOf, roomOf, specBytes] using hi
  | s :: rest, e, room, body, content, trailers, h1, h2, hi, ⟨hs, hr, hrest⟩ => by
    obtain ⟨hlim, hi'⟩ := step_inv inst own e room body content trailers s ⟨h1, h2⟩ hi hs hr
    have := runs_inv inst own rest s.1 s.2.2.1 _ _ _ (by rw [hlim]; exact h1)
      (by rw [hlim]; exact h2) hi' hrest
    simp only [lastOf, roomOf, List.map_cons, List.flatten_cons, List.flatMap_cons,
      specBytes_append, List.append_assoc] at this ⊢
    exact this

theorem flatMap_trailerOf (run : List (Step K LINES)) :
    run.flatMap (fun s => trailerOf s.2.2.2.2.2) =
      run.filterMap (fun s => s.2.2.2.2.2.map (fun nv =>
        (⟨nv.1.val.map (fun b : U8 => UInt8.ofNat b.val),
          nv.2.val.map (fun b : U8 => UInt8.ofNat b.val)⟩ : Field))) := by
  induction run with
  | nil => rfl
  | cons s rest ih =>
    rw [List.flatMap_cons, List.filterMap_cons, ih]
    obtain ⟨_, _, _, _, _, t⟩ := s
    cases t with
    | none => rfl
    | some nv => rfl

end Http1Rfc.SendBody

namespace Http1Rfc

open Http1Rfc.SendBody

variable {K : Type} {LINES : Usize}

/-! ## The chunked body -/

/- One call the encoder `e` accepted, for the statements: `s` is the encoder
after it, the room it was given, the room it gave back, the octets on the
wire for it, the content octets the caller sends with it, and the trailer
field it wrote. -/
set_option quotPrecheck false in
local notation "Accepted" inst:max e:max s:max =>
  ((∃ len w : Usize, http1.encoder.Encoder.content inst e len s.2.1 = ok (core.result.Result.Ok w, s.1, s.2.2.1) ∧
      s.2.2.2.2.1.length = len.val ∧ s.2.2.2.1 = s.2.2.1.val.take w.val ++ s.2.2.2.2.1 ∧
      s.2.2.2.2.2 = none) ∨
    (∃ w : Usize, http1.encoder.Encoder.content_end inst e s.2.1 = ok (core.result.Result.Ok w, s.1, s.2.2.1) ∧
      s.2.2.2.1 = s.2.2.1.val.take w.val ∧ s.2.2.2.2.1 = [] ∧ s.2.2.2.2.2 = none) ∨
    (http1.encoder.Encoder.last_chunk inst e s.2.1 = ok (core.result.Result.Ok (), s.1, s.2.2.1) ∧
      s.2.2.2.1 = [] ∧ s.2.2.2.2.1 = [] ∧ s.2.2.2.2.2 = none) ∨
    (∃ nm vl : Slice U8, http1.encoder.Encoder.field inst e s.2.1 nm vl = ok (core.result.Result.Ok (), s.1, s.2.2.1) ∧
      s.2.2.2.1 = [] ∧ s.2.2.2.2.1 = [] ∧ s.2.2.2.2.2 = some (nm, vl)) ∨
    (∃ w : Usize, http1.encoder.Encoder.finish inst e s.2.1 = ok (core.result.Result.Ok w, s.1, s.2.2.1) ∧
      s.2.2.2.1 = s.2.2.1.val.take w.val ∧ s.2.2.2.2.1 = [] ∧ s.2.2.2.2.2 = none))

/-- RFC 9112 7.1, RFC 9110 2.3: from an encoder between the chunks of a
chunked body, a run of calls the encoder accepted that ends the message (the
encoder is between messages after it) puts on the wire a chunked body as a
sender generates it, `ChunkedSend` with the sender's own limits `own` (the
encoder's): its chunks carry the content the caller sent, in order, and its
trailer fields are the ones written, in order.

A call in a trailer section is given the room the call before gave back
(`last_chunk`, the trailer fields and `finish` share one room, which
`finish` then sends). -/
theorem chunked_send_encode (inst : http1.send.Knowledge K) (own : Limits)
    (e0 : http1.encoder.Encoder K LINES) (hst : e0.state = .Chunked)
    (hown : own.maxTrailer = e0.limits.max_trailer.val ∧
      own.maxFieldLine = e0.limits.max_field_line.val)
    (run : List (http1.encoder.Encoder K LINES × Slice U8 × Slice U8 × List U8 × List U8 ×
      Option (Slice U8 × Slice U8)))
    (hsteps : ∀ x ∈ (e0 :: run.map (fun s => s.1)).zip run, Accepted inst x.1 x.2)
    (hrooms : ∀ y ∈ run.zip run.tail, y.1.1.state = .Trailers → y.2.2.1 = y.1.2.2.1)
    (hend : ((e0 :: run.map (fun s => s.1)).getLast (List.cons_ne_nil _ _)).state = .Idle) :
    ∃ cb, ChunkedSend FieldLine own
        ((run.map (fun s => s.2.2.2.1)).flatten.map (fun b : U8 => UInt8.ofNat b.val)) cb ∧
      cb.content = (run.map (fun s => s.2.2.2.2.1)).flatten.map (fun b : U8 => UInt8.ofNat b.val) ∧
      cb.trailers = run.filterMap (fun s => s.2.2.2.2.2.map (fun nv =>
        (⟨nv.1.val.map (fun b : U8 => UInt8.ofNat b.val),
          nv.2.val.map (fun b : U8 => UInt8.ofNat b.val)⟩ : Field))) := by
  have hruns : Runs inst e0 (Slice.from ([] : List U8) (by simp)) run :=
    runs_of inst run e0 _ hsteps hrooms (fun h => by rw [hst] at h; cases h)
  have hi0 : SendBody.Inv own e0 (Slice.from ([] : List U8) (by simp)) [] [] [] := by
    unfold SendBody.Inv
    rw [hst]
    exact ⟨[], [], rfl, .nil, rfl, rfl⟩
  have hi := runs_inv inst own run e0 _ [] [] [] hown.1 hown.2 hi0 hruns
  rw [lastOf_getLast] at hend
  unfold SendBody.Inv at hi
  rw [hend] at hi
  obtain ⟨cb, h1, h2, h3⟩ := hi
  refine ⟨cb, ?_, ?_, ?_⟩
  · rw [List.nil_append] at h1
    exact h1
  · rw [h2, List.nil_append]
    rfl
  · rw [h3, List.nil_append, flatMap_trailerOf]

#print axioms chunked_send_encode

end Http1Rfc
