import Http1RfcStartWitness

/-! # The top theorems, with one translated function broken, are false

For each theorem `ProtoHttp1Acceptance.lean` checks, its statement with one translated
function replaced by a broken one (the mutant named in `ProtoHttp1Acceptance.lean`),
and a proof that it is false. `#rfc_acceptance` checks the same refutations;
they are stated here as theorems so that a change that breaks one shows in
the package build. Nothing else imports this module. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec

set_option autoImplicit false

namespace Http1Rfc.Witness

/-- Eighteen zero octets: room for any chunk-size line of a `u64`. -/
def room : Slice U8 :=
  slice (List.replicate 18 0#u8) (by simp; scalar_tac)

/-- `chunk_size_line` writes the line of size zero into `room`. -/
theorem room_writes :
    ∃ len out', http1.encoder.chunk_size_line room 0#u64 = ok (some len, out') := by
  obtain ⟨w, r, hr, hw, _, hlen⟩ := Http1Bridge.Encoder.chunk_size_line_spec room 0#u64
  have hwl : w.length = 3 := by
    have := congrArg List.length hw
    rw [Http1ChunkLine.specBytes_length] at this
    rw [this]; decide
  have hroom : room.val.length = 18 := by rw [room, slice_val]; simp
  rw [hwl, hroom] at hlen
  simp only [show (3 ≤ 18) = True from by decide, ↓reduceIte] at hlen
  cases hr1 : r.1 with
  | none => rw [hr1] at hlen; cases hlen
  | some len => exact ⟨len, r.2, by rw [hr, ← hr1]⟩

/-- `chunk_line_bytes_decode` with `next` always giving a line of size zero:
`G`, which starts with no chunk-size line, would start with one. -/
theorem decode_refuted
    (claim : ∀ (ch : Choices) (most : U64) (s s1 s2 : http1.chunk_line.ChunkLine),
      http1.chunk_line.ChunkLine.new most (ch.bareCR == .replaceWithSP) = ok s →
      ∀ (l : List U8),
      List.foldlM http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.byte s l = ok s1 →
      ∀ (v : http1.chunk_line.ChunkSize),
      (fun s : http1.chunk_line.ChunkLine =>
        (ok (some (.Ok (.Last (.Exact 0#u64))), s) : Result (Option (core.result.Result
          (parse.Fed http1.chunk_line.ChunkSize) http1.chunk_line.ChunkLineError) ×
          http1.chunk_line.ChunkLine))) s1 = ok (some (.Ok (.Last v)), s2) →
      ∃ raw line rest size exts,
        l.map (fun b : U8 => UInt8.ofNat b.val) = raw ++ CRLF ++ rest ∧ bLF ∉ raw ∧
        NormCR ch raw line ∧ ChunkSizeLine BWS line size exts ∧
        ((size ≤ most.val ∧ ∃ x : U64, v = .Exact x ∧ x.val = size) ∨
          (most.val < size ∧ v = .TooLarge))) : False := by
  obtain ⟨s, hs, s1, h1, -⟩ := notLine_read 16#u64
  obtain ⟨raw, line, rest, size, exts, he, hl, hc, hz, -⟩ :=
    claim strictChoices 16#u64 s s1 s1 hs notLine h1 (.Exact 0#u64) rfl
  exact notLine_rfc ⟨raw, line, rest, size, exts, he, hl, hc, hz⟩

/-- `chunk_line_bytes_refuse` with `next` always refusing: `0` CRLF, a
chunk-size line, would start with none. -/
theorem refuse_refuted
    (claim : ∀ (ch : Choices) (most : U64) (s s1 s2 : http1.chunk_line.ChunkLine),
      http1.chunk_line.ChunkLine.new most (ch.bareCR == .replaceWithSP) = ok s →
      ∀ (l : List U8),
      List.foldlM http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.byte s l = ok s1 →
      ∀ (e : http1.chunk_line.ChunkLineError),
      (fun s : http1.chunk_line.ChunkLine =>
        (ok (some (.Err .Malformed), s) : Result (Option (core.result.Result
          (parse.Fed http1.chunk_line.ChunkSize) http1.chunk_line.ChunkLineError) ×
          http1.chunk_line.ChunkLine))) s1 = ok (some (.Err e), s2) →
      e = .Malformed ∧
        ¬ ∃ raw line rest size exts,
          l.map (fun b : U8 => UInt8.ofNat b.val) = raw ++ CRLF ++ rest ∧ bLF ∉ raw ∧
          NormCR ch raw line ∧ ChunkSizeLine BWS line size exts) : False := by
  obtain ⟨s, hs, s1, h1, -⟩ := zeroLine_read 16#u64
  obtain ⟨-, hno⟩ := claim strictChoices 16#u64 s s1 s1 hs zeroLine h1 .Malformed rfl
  obtain ⟨h1, h2, h3, h4⟩ := zeroLine_rfc
  exact hno ⟨_, _, _, _, _, h1, h2, h3, h4⟩

/-- `chunk_line_bytes_complete` with `next` never giving anything: `0` CRLF
would give no line. -/
theorem complete_refuted
    (claim : ∀ (ch : Choices) (most : U64) (s : http1.chunk_line.ChunkLine),
      http1.chunk_line.ChunkLine.new most (ch.bareCR == .replaceWithSP) = ok s →
      ∀ (l : List U8) (raw line rest : Bytes) (size : Nat) (exts : List ChunkExt),
      l.map (fun b : U8 => UInt8.ofNat b.val) = raw ++ CRLF ++ rest → bLF ∉ raw →
      NormCR ch raw line → ChunkSizeLine BWS line size exts →
      ∃ s1 s2 v,
        List.foldlM http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.byte s l = ok s1 ∧
        (fun s : http1.chunk_line.ChunkLine =>
          (ok (none, s) : Result (Option (core.result.Result
            (parse.Fed http1.chunk_line.ChunkSize) http1.chunk_line.ChunkLineError) ×
            http1.chunk_line.ChunkLine))) s1 = ok (some (.Ok (.Last v)), s2) ∧
        ((size ≤ most.val ∧ ∃ x : U64, v = .Exact x ∧ x.val = size) ∨
          (most.val < size ∧ v = .TooLarge))) : False := by
  obtain ⟨s, hs, -⟩ := fresh 16#u64
  obtain ⟨h1, h2, h3, h4⟩ := zeroLine_rfc
  obtain ⟨_, _, _, _, hn, _⟩ := claim strictChoices 16#u64 s hs zeroLine _ _ _ _ _ h1 h2 h3 h4
  simp at hn

/-- `chunk_size_line_encode` with a writer that writes nothing and says it
wrote nothing: the empty octets would be a chunk-size line and CRLF. -/
theorem encode_refuted
    (claim : ∀ (out : Slice U8) (size : U64) (len : Usize) (out' : Slice U8),
      (fun (out : Slice U8) (_ : U64) =>
        (ok (some 0#usize, out) : Result (Option Usize × Slice U8))) out size =
          ok (some len, out') →
      len.val ≤ out'.val.length ∧
      ∃ line, (out'.val.take len.val).map (fun b : U8 => UInt8.ofNat b.val) = line ++ CRLF ∧
        ChunkSizeLine (lit []) line size.val [] ∧ bCR ∉ line ∧ bLF ∉ line) : False := by
  obtain ⟨-, line, he, -⟩ := claim room 0#u64 0#usize room rfl
  have := congrArg List.length he
  simp [CRLF] at this

/-- `chunk_size_line_last` with a writer that writes nothing and says it
wrote nothing: the empty octets would be a last-chunk line and CRLF. -/
theorem last_refuted
    (claim : ∀ (out : Slice U8) (len : Usize) (out' : Slice U8),
      (fun (out : Slice U8) (_ : U64) =>
        (ok (some 0#usize, out) : Result (Option Usize × Slice U8))) out 0#u64 =
          ok (some len, out') →
      ∃ line, (out'.val.take len.val).map (fun b : U8 => UInt8.ofNat b.val) = line ++ CRLF ∧
        LastChunkLine (lit []) line []) : False := by
  obtain ⟨line, he, -⟩ := claim room 0#usize room rfl
  have := congrArg List.length he
  simp [CRLF] at this

/-- `chunk_size_line_bytes_round_trip` with `next` never giving anything: what
`chunk_size_line` wrote would give no line. -/
theorem round_trip_refuted
    (claim : ∀ (out : Slice U8) (size : U64) (len : Usize) (out' : Slice U8),
      http1.encoder.chunk_size_line out size = ok (some len, out') →
      ∀ (ch : Choices) (most : U64) (s : http1.chunk_line.ChunkLine),
      http1.chunk_line.ChunkLine.new most (ch.bareCR == .replaceWithSP) = ok s →
      ∀ (l : List U8), out'.val.take len.val <+: l →
      ∃ s1 s2 v,
        List.foldlM http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.byte s l = ok s1 ∧
        (fun s : http1.chunk_line.ChunkLine =>
          (ok (none, s) : Result (Option (core.result.Result
            (parse.Fed http1.chunk_line.ChunkSize) http1.chunk_line.ChunkLineError) ×
            http1.chunk_line.ChunkLine))) s1 = ok (some (.Ok (.Last v)), s2) ∧
        ((size.val ≤ most.val ∧ ∃ x : U64, v = .Exact x ∧ x.val = size.val) ∨
          (most.val < size.val ∧ v = .TooLarge))) : False := by
  obtain ⟨len, out', hw⟩ := room_writes
  obtain ⟨s, hs, -⟩ := fresh 16#u64
  obtain ⟨_, _, _, _, hn, _⟩ := claim room 0#u64 len out' hw strictChoices 16#u64 s hs
    (out'.val.take len.val) (List.prefix_refl _)
  simp at hn

/-- `status_line_rfc` with a reader that never reads a status-line:
`HTTP/1.1 200 OK` would be none. -/
theorem status_line_refuted
    (claim : ∀ (line : Slice U8) (clean : Bool),
      clean = (line.val.map (fun b : U8 => UInt8.ofNat b.val)).all
        (fun x => isWsp x || isVchar x || isObsText x) →
      ∃ r, (fun (_ : Slice U8) (_ : Bool) =>
          (ok none : Result (Option http1.start.StatusLine))) line clean = ok r ∧
        (∀ s : http1.start.StatusLine, r = some s →
          let sl : StatusLine := ⟨⟨s.version.major.val, s.version.minor.val⟩, s.code.val,
            (line.val.drop s.reason.val).map (fun b : U8 => UInt8.ofNat b.val)⟩
          sl.Valid ∧ sl.render = line.val.map (fun b : U8 => UInt8.ofNat b.val)) ∧
        (r = none → ¬ ∃ sl : StatusLine, sl.Valid ∧
          sl.render = line.val.map (fun b : U8 => UInt8.ofNat b.val))) : False := by
  obtain ⟨r, hr, -, hn⟩ := claim okLine true okLine_clean
  simp only [ok.injEq] at hr
  exact hn hr.symm okLine_valid

/-- `host_value_rfc` with a check that refuses everything: `a` would not be a
Host value. -/
theorem host_value_refuted
    (claim : ∀ (bytes : Slice U8) (frm stop : Usize), frm.val ≤ stop.val →
      stop.val ≤ bytes.val.length →
      ∃ b, (fun (_ : Slice U8) (_ _ : Usize) => (ok false : Result Bool)) bytes frm stop = ok b ∧
        (b = true ↔ hostValue (((bytes.val.take stop.val).drop frm.val).map
          (fun b : U8 => UInt8.ofNat b.val)))) : False := by
  obtain ⟨b, hb, hv⟩ := claim hostA 0#usize 1#usize (by decide) (by rw [hostA, slice_val]; decide)
  simp only [ok.injEq] at hb
  subst hb
  exact absurd (hv.mpr hostA_value) (by decide)

/-- `media_type_rfc` with a check that refuses everything: `text/plain` would
not be a media type. -/
theorem media_type_refuted
    (claim : ∀ (bytes : Slice U8),
      ∃ b, (fun (_ : Slice U8) => (ok false : Result Bool)) bytes = ok b ∧
        (b = true ↔ mediaType (bytes.val.map (fun b : U8 => UInt8.ofNat b.val)))) : False := by
  obtain ⟨b, hb, hv⟩ := claim textPlain
  simp only [ok.injEq] at hb
  subst hb
  exact absurd (hv.mpr textPlain_media) (by decide)

/-- `protocol_matches_rfc` with a check that matches nothing: `h2` would not
match itself. -/
theorem protocol_matches_refuted
    (claim : ∀ (a b : Slice U8), protocol (a.val.map (fun b : U8 => UInt8.ofNat b.val)) →
      protocol (b.val.map (fun b : U8 => UInt8.ofNat b.val)) →
      ∃ m, (fun (_ _ : Slice U8) => (ok false : Result Bool)) a b = ok m ∧
        (m = true ↔ ProtocolMatches (a.val.map (fun b : U8 => UInt8.ofNat b.val))
          (b.val.map (fun b : U8 => UInt8.ofNat b.val)))) : False := by
  obtain ⟨m, hm, hv⟩ := claim h2 h2 h2_protocol h2_protocol
  simp only [ok.injEq] at hm
  subst hm
  exact absurd (hv.mpr h2_matches) (by decide)

/-- `request_line_recv` with the verdict flipped: `GET / HTTP/1.1`, which a
strict recipient reads, would not be valid. -/
theorem request_line_recv_refuted
    (claim : ∀ (line : Slice U8) (no_cr : Bool) (ch : Choices), ch.bareCR = .reject →
      ch.lenientStartLine = false →
      ∃ r, (do let r ← http1.start.request_line line no_cr; ok { r with valid := !r.valid }) = ok r ∧
        (r.valid = true ↔ ∃ rl : RequestLine,
          RecvRequestLine ch (line.val.map (fun b : U8 => UInt8.ofNat b.val)) rl)) : False := by
  obtain ⟨r0, h0, hv0⟩ := request_line_recv getLine false strictChoices (by decide) (by decide)
  obtain ⟨r, hr, hv⟩ := claim getLine false strictChoices (by decide) (by decide)
  rw [h0] at hr
  simp only [bind_ok, ok.injEq] at hr
  subst hr
  obtain ⟨rl, h1, h2⟩ := getLine_valid
  have hrecv : ∃ rl : RequestLine,
      RecvRequestLine strictChoices (getLine.val.map (fun b : U8 => UInt8.ofNat b.val)) rl :=
    ⟨rl, (Ref.recvRequestLine_iff _ (by decide) (by decide) _ _).mpr
      ((Ref.parseRequestLine_iff _ _).mpr ⟨h1, h2⟩)⟩
  have h3 : r0.valid = true := hv0.mpr hrecv
  have h4 := hv.mpr hrecv
  simp [h3] at h4

/-- `status_line_recv` with a reader that never reads a status-line:
`HTTP/1.1 200 OK`, which a strict recipient reads, would give nothing. -/
theorem status_line_recv_refuted
    (claim : ∀ (line : Slice U8) (clean : Bool),
      clean = (line.val.map (fun b : U8 => UInt8.ofNat b.val)).all
        (fun x => isWsp x || isVchar x || isObsText x) →
      ∀ (ch : Choices), ch.bareCR = .reject → ch.lenientStartLine = false →
      ∃ r, (fun (_ : Slice U8) (_ : Bool) =>
          (ok none : Result (Option http1.start.StatusLine))) line clean = ok r ∧
        (∀ s : http1.start.StatusLine, r = some s →
          RecvStatusLine ch (line.val.map (fun b : U8 => UInt8.ofNat b.val))
            ⟨⟨s.version.major.val, s.version.minor.val⟩, s.code.val,
              (line.val.drop s.reason.val).map (fun b : U8 => UInt8.ofNat b.val)⟩) ∧
        (r = none → ¬ ∃ sl : StatusLine,
          RecvStatusLine ch (line.val.map (fun b : U8 => UInt8.ofNat b.val)) sl)) : False := by
  obtain ⟨r, hr, -, hn⟩ := claim okLine true okLine_clean strictChoices (by decide) (by decide)
  simp only [ok.injEq] at hr
  obtain ⟨sl, h1, h2⟩ := okLine_valid
  exact hn hr.symm ⟨sl, (Ref.recvStatusLine_iff _ (by decide) (by decide) _ _).mpr
    ((Ref.parseStatusLine_iff _ _).mpr ⟨h1, h2⟩)⟩

end Http1Rfc.Witness
