import Http1BridgeStartLineRef
import Http1BridgeHostValue
import Http1BridgeSendMedia
import Http1BridgeSendProtocol
import Http1BridgeSendRange

/-! # Start-lines and Host values, against RFC 9112 and RFC 3986

The translated readers of `start.rs` and `uri.rs` against the spec's own
grammar:

* `request_line_rfc`: `start::request_line` finds a valid request-line
  (RFC 9112 3: `method SP request-target SP HTTP-version`, the target in one
  of the four forms of 3.2, `RequestLine.Valid` and `RequestLine.render`)
  exactly when the octets are one, and on one it reads the method's length
  and the version as the spec's.
* `status_line_rfc`: `start::status_line`, on a line whose reason-phrase
  octets it was told are clean, reads a status-line (RFC 9112 4,
  `StatusLine.Valid` and `StatusLine.render`) exactly when the octets are
  one, with the spec's version, status code and reason-phrase.
* `host_value_rfc`: `uri::host_value` accepts exactly the octets that are a
  Host field value, `uri-host [ ":" port ]` (RFC 9110 7.2, RFC 3986 3.2.2,
  3.2.3).
* `content_range_rfc`: `send::content_range`, the check a sender makes of a
  Content-Range it generates, accepts exactly the octets that are a
  Content-Range value (RFC 9110 14.4, `ContentRangeValue`) that the section
  does not call invalid (`ContentRange.Valid`).
* `connect_port_rfc`: `uri::connect_port` accepts exactly the ports of a
  CONNECT target that are valid: not empty and at most 65535 (RFC 9110 9.3.6,
  `connectPortValid`).
* `port_rfc`: `uri::port` gives the end of the longest run of digits at a
  position, and the octets up to a position are a `port` (RFC 3986 3.2.3,
  `port = *DIGIT`) exactly when the position is at or before that end.
* `media_type_rfc`: `send::media_type` accepts exactly the octets that are a
  `media-type` (RFC 9110 8.3.1), the check a sender makes of a Content-Type
  it generates.
* `protocol_matches_rfc`: `send::protocol_matches`, on two `protocol`s
  (RFC 9110 7.8), says whether they are the same protocol, as the spec's
  `ProtocolMatches` does. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1Spec

set_option autoImplicit false

namespace Http1Rfc

/-- RFC 9112 3, 3.2: `start::request_line` returns, and the line is valid
exactly when its octets are a request-line of the spec; on such a line, the
method ends where the spec's method ends and the version is the spec's. -/
theorem request_line_rfc (line : Slice U8) (no_cr : Bool) :
    ∃ r, http1.start.request_line line no_cr = ok r ∧
      (r.valid = true ↔ ∃ rl : RequestLine, rl.Valid ∧
        rl.render = line.val.map (fun b : U8 => UInt8.ofNat b.val)) ∧
      ∀ rl : RequestLine, rl.Valid → rl.render = line.val.map (fun b : U8 => UInt8.ofNat b.val) →
        r.method_end.val = rl.method.length ∧ r.version.major.val = rl.version.major ∧
          r.version.minor.val = rl.version.minor := by
  obtain ⟨r, hr, hv⟩ := Http1Bridge.request_line_valid line no_cr
  refine ⟨r, hr, ?_, ?_⟩
  · rw [hv]
    constructor
    · intro h
      obtain ⟨rl, hrl⟩ := Option.isSome_iff_exists.mp h
      exact ⟨rl, (Ref.parseRequestLine_iff _ _).mp hrl⟩
    · rintro ⟨rl, h1, h2⟩
      have : Ref.parseRequestLine (Http1ChunkLine.specBytes line.val) = some rl :=
        (Ref.parseRequestLine_iff _ _).mpr ⟨h1, h2⟩
      rw [this]; rfl
  · intro rl h1 h2
    have hp : Ref.parseRequestLine (Http1ChunkLine.specBytes line.val) = some rl :=
      (Ref.parseRequestLine_iff _ _).mpr ⟨h1, h2⟩
    obtain ⟨r', hr', -, hagree⟩ := Http1Bridge.request_line_agrees line no_cr rl hp
    rw [hr] at hr'
    simp only [ok.injEq] at hr'
    subst hr'
    have hver := hagree.version
    simp only [Http1Bridge.Head.specVersion] at hver
    refine ⟨hagree.method, ?_, ?_⟩
    · rw [← hver]
    · rw [← hver]

/-- RFC 9112 4: `start::status_line`, told whether every octet of the line is
one a reason-phrase may hold (HTAB, SP, VCHAR, obs-text), returns; it reads a
status-line exactly when the octets are a status-line of the spec, and then
the version, the status code and the reason-phrase it reads are the spec's. -/
theorem status_line_rfc (line : Slice U8) (clean : Bool)
    (hc : clean = (line.val.map (fun b : U8 => UInt8.ofNat b.val)).all
      (fun x => isWsp x || isVchar x || isObsText x)) :
    ∃ r, http1.start.status_line line clean = ok r ∧
      (∀ s : http1.start.StatusLine, r = some s →
        let sl : StatusLine := ⟨⟨s.version.major.val, s.version.minor.val⟩, s.code.val,
          (line.val.drop s.reason.val).map (fun b : U8 => UInt8.ofNat b.val)⟩
        sl.Valid ∧ sl.render = line.val.map (fun b : U8 => UInt8.ofNat b.val)) ∧
      (r = none → ¬ ∃ sl : StatusLine, sl.Valid ∧
        sl.render = line.val.map (fun b : U8 => UInt8.ofNat b.val)) := by
  obtain ⟨r, hr, hm⟩ := Http1Bridge.status_line_spec line clean hc
  refine ⟨r, hr, ?_, ?_⟩
  · intro s hs
    subst hs
    simp only [Option.map_some] at hm
    exact (Ref.parseStatusLine_iff _ _).mp hm.symm
  · intro hn
    subst hn
    simp only [Option.map_none] at hm
    rintro ⟨sl, h1, h2⟩
    have := (Ref.parseStatusLine_iff _ _).mpr ⟨h1, h2⟩
    have h3 : Ref.parseStatusLine (Http1ChunkLine.specBytes line.val) = some sl := this
    rw [← hm] at h3
    cases h3

/-- RFC 9110 7.2, RFC 3986 3.2.2, 3.2.3: `uri::host_value` on the octets
`frm..stop` of `bytes` returns `true` exactly when they are a Host field value,
`uri-host [ ":" port ]`. -/
theorem host_value_rfc (bytes : Slice U8) (frm stop : Usize) (h1 : frm.val ≤ stop.val)
    (h2 : stop.val ≤ bytes.val.length) :
    ∃ b, http1.uri.host_value bytes frm stop = ok b ∧
      (b = true ↔ hostValue (((bytes.val.take stop.val).drop frm.val).map
        (fun b : U8 => UInt8.ofNat b.val))) :=
  ⟨_, Http1Bridge.host_value_ref bytes frm stop h1 h2, Ref.hostValueB_iff _⟩

/-- RFC 9110 9.3.6, RFC 9112 3.2.3: `uri::connect_port` on the octets
`frm..stop` of `bytes`, a `port` (digits), returns `true` exactly when they
are a valid CONNECT port, not empty and a TCP port number. -/
theorem connect_port_rfc (bytes : Slice U8) (frm stop : Usize) (h1 : frm.val ≤ stop.val)
    (h2 : stop.val ≤ bytes.val.length)
    (hd : (((bytes.val.take stop.val).drop frm.val).map (fun b : U8 => UInt8.ofNat b.val)).all
      isDigit = true) :
    ∃ b, http1.uri.connect_port bytes frm stop = ok b ∧
      (b = true ↔ connectPortValid (((bytes.val.take stop.val).drop frm.val).map
        (fun b : U8 => UInt8.ofNat b.val))) := by
  have hs : Http1ChunkLine.specBytes (Http1Bridge.range bytes.val frm.val stop.val) =
      ((bytes.val.take stop.val).drop frm.val).map (fun b : U8 => UInt8.ofNat b.val) := by
    simp only [Http1Bridge.range, h1, h2, and_self, ↓reduceIte]
    rfl
  refine ⟨_, Http1Bridge.connect_port_spec bytes frm stop h1 h2 (by rw [hs]; exact hd), ?_⟩
  rw [hs]
  exact Http1Bridge.connectPortB_iff _

/-- A run of `rep n DIGIT` is all digits (RFC 5234 B.1, `DIGIT`). -/
theorem port_rep_all : ∀ (n : Nat) (s : Http1Spec.Bytes),
    Http1Spec.rep n Http1Spec.DIGIT s → s.all isDigit = true := by
  intro n
  induction n with
  | zero =>
    intro s hs
    change s = [] at hs
    subst hs
    rfl
  | succ n ih =>
    intro s hs
    change ∃ x y, s = x ++ y ∧ Http1Spec.DIGIT x ∧ Http1Spec.rep n Http1Spec.DIGIT y at hs
    obtain ⟨x, y, rfl, ⟨c, rfl, hc⟩, hy⟩ := hs
    simp [hc, ih y hy]

/-- Every list of digits is `rep n DIGIT` for some `n`. -/
theorem digits_rep : ∀ (s : Http1Spec.Bytes), s.all isDigit = true →
    ∃ n, Http1Spec.rep n Http1Spec.DIGIT s := by
  intro s
  induction s with
  | nil =>
    intro _
    exact ⟨0, rfl⟩
  | cons c t ih =>
    intro h
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨n, hn⟩ := ih h.2
    refine ⟨n + 1, ?_⟩
    change ∃ x y, c :: t = x ++ y ∧ Http1Spec.DIGIT x ∧ Http1Spec.rep n Http1Spec.DIGIT y
    exact ⟨[c], t, rfl, ⟨c, rfl, h.1⟩, hn⟩

/-- RFC 3986 3.2.3: `port = *DIGIT` (`Http1Spec.port`) holds of a run of octets
exactly when every octet is a digit. -/
theorem port_iff_digits (s : Http1Spec.Bytes) :
    Http1Spec.port s ↔ s.all isDigit = true := by
  constructor
  · rintro ⟨n, hn⟩
    exact port_rep_all n s hn
  · intro h
    obtain ⟨n, hn⟩ := digits_rep s h
    exact ⟨n, hn⟩

/-- The first `m` items of `L` all satisfy `p` exactly when `m` is at most the
length of the longest prefix of `L` that does. -/
theorem take_all_iff_le {α : Type} (p : α → Bool) : ∀ (L : List α) (m : Nat),
    m ≤ L.length → ((L.take m).all p = true ↔ m ≤ (L.takeWhile p).length) := by
  intro L
  induction L with
  | nil =>
    intro m hm
    simp only [List.length_nil, Nat.le_zero] at hm
    subst hm
    simp
  | cons x L ih =>
    intro m hm
    cases m with
    | zero => simp
    | succ m =>
      simp only [List.length_cons] at hm
      have hm' : m ≤ L.length := by omega
      cases hpx : p x
      · simp [hpx]
      · simpa [List.takeWhile_cons, hpx] using ih m hm'

/-- RFC 3986 3.2.3, `port = *DIGIT`: `uri::port` at `frm` gives the end of the
longest run of digits there. The octets `frm..stop` of `bytes` are a port
exactly when `stop` is at or before that end. -/
theorem port_rfc (bytes : Slice U8) (frm : Usize) :
    ∃ e, http1.uri.port bytes frm = ok e ∧
      ∀ stop : Nat, frm.val ≤ stop → stop ≤ bytes.val.length →
        (Http1Spec.port (((bytes.val.take stop).drop frm.val).map
          (fun b : U8 => UInt8.ofNat b.val)) ↔ stop ≤ e.val) := by
  obtain ⟨e, he, hev⟩ := Http1Bridge.port_spec bytes frm
  refine ⟨e, he, ?_⟩
  intro stop h1 h2
  have hs : ((bytes.val.take stop).drop frm.val).map (fun b : U8 => UInt8.ofNat b.val) =
      (Http1ChunkLine.specBytes (bytes.val.drop frm.val)).take (stop - frm.val) := by
    rw [List.drop_take, List.map_take]
    try rfl
  have hk : stop - frm.val ≤ (Http1ChunkLine.specBytes (bytes.val.drop frm.val)).length := by
    simp only [Http1ChunkLine.specBytes, List.length_map, List.length_drop]
    omega
  have key := take_all_iff_le isDigit (Http1ChunkLine.specBytes (bytes.val.drop frm.val))
    (stop - frm.val) hk
  rw [hs, port_iff_digits, key, hev]
  constructor
  · intro h
    omega
  · intro h
    omega

/-- RFC 9110 14.4, 2.2: `send::content_range` returns `true` exactly when the
octets are a Content-Range value, `range-unit SP ( range-resp /
unsatisfied-range )`, that is not invalid: no last position below the first,
no complete length at or below the last position. -/
theorem content_range_rfc (bytes : Slice U8) :
    ∃ b, http1.send.content_range bytes = ok b ∧
      (b = true ↔ ∃ cr, ContentRangeValue (bytes.val.map (fun b : U8 => UInt8.ofNat b.val)) cr ∧
        cr.Valid) := by
  refine ⟨_, Http1Bridge.Range.content_range_spec bytes, ?_⟩
  rw [Http1Bridge.Range.crR_eq]
  exact Ref.contentRangeB_iff _

/-- RFC 9110 8.3.1: `send::media_type` returns `true` exactly when the octets
are a `media-type`. -/
theorem media_type_rfc (bytes : Slice U8) :
    ∃ b, http1.send.media_type bytes = ok b ∧
      (b = true ↔ mediaType (bytes.val.map (fun b : U8 => UInt8.ofNat b.val))) :=
  ⟨_, Http1Bridge.media_type_spec bytes, Ref.mediaTypeB_iff _⟩

/-- RFC 9110 7.8: on two octet strings that are each a `protocol`,
`send::protocol_matches` returns `true` exactly when the spec's
`ProtocolMatches` holds of them. -/
theorem protocol_matches_rfc (a b : Slice U8)
    (ha : protocol (a.val.map (fun b : U8 => UInt8.ofNat b.val)))
    (hb : protocol (b.val.map (fun b : U8 => UInt8.ofNat b.val))) :
    ∃ m, http1.send.protocol_matches a b = ok m ∧
      (m = true ↔ ProtocolMatches (a.val.map (fun b : U8 => UInt8.ofNat b.val))
        (b.val.map (fun b : U8 => UInt8.ofNat b.val))) :=
  ⟨_, Http1Bridge.protocol_matches_ref a b ha hb, Ref.protocolMatchesB_iff _ _⟩

/-- RFC 9112 3, 2.2: for a recipient that rejects a bare CR and parses the
request-line strictly, `start::request_line` finds a valid line exactly when
the recipient's `RecvRequestLine` reads one from the octets. -/
theorem request_line_recv (line : Slice U8) (no_cr : Bool) (ch : Choices)
    (hcr : ch.bareCR = .reject) (hl : ch.lenientStartLine = false) :
    ∃ r, http1.start.request_line line no_cr = ok r ∧
      (r.valid = true ↔ ∃ rl : RequestLine,
        RecvRequestLine ch (line.val.map (fun b : U8 => UInt8.ofNat b.val)) rl) := by
  obtain ⟨r, hr, hv, -⟩ := request_line_rfc line no_cr
  refine ⟨r, hr, ?_⟩
  rw [hv]
  constructor
  · rintro ⟨rl, h1, h2⟩
    exact ⟨rl, (Ref.recvRequestLine_iff ch hcr hl _ _).mpr ((Ref.parseRequestLine_iff _ _).mpr ⟨h1, h2⟩)⟩
  · rintro ⟨rl, h⟩
    exact ⟨rl, (Ref.parseRequestLine_iff _ _).mp ((Ref.recvRequestLine_iff ch hcr hl _ _).mp h)⟩

/-- RFC 9112 4, 2.2: for a recipient that rejects a bare CR and parses the
status-line strictly, `start::status_line` reads what the recipient's
`RecvStatusLine` reads from the octets, and nothing when it reads none. -/
theorem status_line_recv (line : Slice U8) (clean : Bool)
    (hc : clean = (line.val.map (fun b : U8 => UInt8.ofNat b.val)).all
      (fun x => isWsp x || isVchar x || isObsText x)) (ch : Choices)
    (hcr : ch.bareCR = .reject) (hl : ch.lenientStartLine = false) :
    ∃ r, http1.start.status_line line clean = ok r ∧
      (∀ s : http1.start.StatusLine, r = some s →
        RecvStatusLine ch (line.val.map (fun b : U8 => UInt8.ofNat b.val))
          ⟨⟨s.version.major.val, s.version.minor.val⟩, s.code.val,
            (line.val.drop s.reason.val).map (fun b : U8 => UInt8.ofNat b.val)⟩) ∧
      (r = none → ¬ ∃ sl : StatusLine,
        RecvStatusLine ch (line.val.map (fun b : U8 => UInt8.ofNat b.val)) sl) := by
  obtain ⟨r, hr, hs, hn⟩ := status_line_rfc line clean hc
  refine ⟨r, hr, fun s h => ?_, fun h => ?_⟩
  · obtain ⟨h1, h2⟩ := hs s h
    exact (Ref.recvStatusLine_iff ch hcr hl _ _).mpr ((Ref.parseStatusLine_iff _ _).mpr ⟨h1, h2⟩)
  · rintro ⟨sl, hsl⟩
    exact hn h ⟨sl, (Ref.parseStatusLine_iff _ _).mp ((Ref.recvStatusLine_iff ch hcr hl _ _).mp hsl)⟩

#print axioms request_line_recv
#print axioms status_line_recv
#print axioms media_type_rfc
#print axioms protocol_matches_rfc
#print axioms request_line_rfc
#print axioms status_line_rfc
#print axioms host_value_rfc
#print axioms connect_port_rfc
#print axioms content_range_rfc

end Http1Rfc
