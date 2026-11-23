import Http1RfcContentLength
import Http1BridgeHeadResponse

/-! # The framing of a message, against RFC 9112 6.3

`head::framing` over a field section the strict recipient accepts, put
together with the readers of Transfer-Encoding and Content-Length it calls:
`framing_recv` says the body length it gives is the spec's `Framing`
(RFC 9112 6.3 items 3 to 8) for the message, a request or a response whose
length items 1 and 2 do not decide. `response_framing_recv` adds those two
items for a response: `head::bodiless`, called before `framing`, decides them
as `Framing` does. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes if_t if_f)
open Http1Spec Http1Spec.Ref
open Http1Bridge.Head (plusOne wordAt)

set_option autoImplicit false

namespace Http1Rfc

/-- RFC 9112 6.3 items 3 to 8, RFC 9110 8.6, 5.3: over a field section the
strict recipient accepts (a message with both Transfer-Encoding and
Content-Length, an invalid Transfer-Encoding, and a list of one repeated
Content-Length value each refused), `head::framing` gives the body length
the spec's `Framing` gives the message: the same framing error, or the same
kind of body, with a length over `most` reported as exceeding it; for a
chunked body or one read until the close, `codings` counts the codings of the
spec's list, the ones still on the content (the translation keeps their
number, and the field's octets hold the codings themselves). The
message is a request, or a response whose length items 1 and 2 do not
decide. The lines, with a comma for each, fit in a `usize`. -/
theorem framing_recv (sec : Slice U8) (rows : Slice http1.lines.Row) (count : Usize)
    (ch : Choices) (hch : StrictLines ch) (hrep : ch.repeatedCl = .reject)
    (hboth : ch.bothClTe = .reject) (hinv : ch.invalidTeUntilClose = false) (afterStart : Bool)
    (fls : List Bytes)
    (hlen : count.val ≤ rows.val.length) (hsmall : count.val < 2 ^ 32)
    (hn : fls.length = count.val)
    (hrows : ∀ k, k < count.val → ∃ row, rows.val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ sec.val.length ∧ row.next.val = 0 ∧
      fls[k]? = some (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)) ∧
      row.clean = (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x))
    (hfit : (fls.map List.length).sum + fls.length ≤ Usize.max) (most : U64)
    (request : Bool) (m : Bytes) (st : Nat)
    (hresp : request = false →
      (m == str "HEAD" || isInformational st || st == 204 || st == 304) = false ∧
        (m == str "CONNECT" && isSuccessful st) = false) :
    ∃ (out : http1.head.Section) (rows' : Slice http1.lines.Row),
      http1.head.field_section sec rows count = ok (out, rows') ∧
      ∀ (fs : List Field), RecvFieldSection ch afterStart false fls fs →
        ∃ framed, http1.head.framing sec rows' out request false most = ok framed ∧
          ∀ r, Framing ch ⟨request, m, st, fs⟩ r →
            match framed.kind, r with
            | .Err e, .error e' =>
              (match e with
                | .TeNotChunkedFinal => FramingError.teNotChunkedFinal
                | .InvalidContentLength => FramingError.invalidContentLength
                | .BothClTe => FramingError.bothClTe
                | .RepeatedCl => FramingError.repeatedClRejected
                | .InvalidTransferEncoding => FramingError.invalidTransferEncoding) = e'
            | .Ok k, .ok k' =>
              (framed.exceeds = true → ∃ n, k' = .length n ∧ most.val < n) ∧
              (framed.exceeds = false →
                match k, k' with
                | .None, .none => True
                | .Tunnel, .tunnel => True
                | .Switched, .switched => True
                | .Chunked, .chunked tcs => framed.codings.val = tcs.length
                | .UntilClose, .untilClose tcs => framed.codings.val = tcs.length
                | .Length n, .length n' => n.val = n'
                | _, _ => False)
            | _, _ => False := by
  obtain ⟨out, rows', s, r, hsec, hsi, hra, hfs⟩ :=
    section_spec sec rows count ch hch afterStart fls hlen hsmall hn hrows
  obtain ⟨out2, rows2, cl2, hsec2, hcl2, hcl⟩ := content_length_recv sec rows count ch hch hrep
    afterStart fls hlen hsmall hn hrows hfit most
  rw [hsec] at hsec2
  simp only [ok.injEq, Prod.mk.injEq] at hsec2
  obtain ⟨rfl, rfl⟩ := hsec2
  refine ⟨out, rows', hsec, ?_⟩
  intro fs hrecv
  obtain ⟨hlen', hl, he, -⟩ := hfs fs hrecv
  obtain ⟨te, hte, htev⟩ := first_cast out http1.field.TRANSFER_ENCODING
  obtain ⟨clv, hclv1, hclv⟩ := first_cast out http1.field.CONTENT_LENGTH
  rw [hcl2] at hclv1
  simp only [ok.injEq] at hclv1
  subst hclv1
  rw [← hlen'] at hsi hra
  obtain ⟨-, hzte, hjte, -, -⟩ := section_known sec rows rows' s r out fs hsi hra hl 3
    (str "Transfer-Encoding") (by decide) (by decide) knownRef_te
  obtain ⟨-, hzcl, -, -, -⟩ := section_known sec rows rows' s r out fs hsi hra hl 2
    (str "Content-Length") (by decide) (by decide) knownRef_cl
  rw [TRANSFER_ENCODING_val] at htev
  rw [CONTENT_LENGTH_val] at hclv
  have hteP : te ≠ 0#usize ↔ (combinedValue fs (str "Transfer-Encoding")).isSome := by
    rw [Option.isSome_iff_ne_none, ne_eq, ne_eq, ← hzte, ← htev]
    constructor
    · intro h h0; exact h (UScalar.eq_of_val_eq (by simpa using h0))
    · intro h h0; exact h (by rw [h0]; rfl)
  have hclP : cl2 ≠ 0#usize ↔ countOf fs (str "Content-Length") > 0 := by
    have hc : countOf fs (str "Content-Length") > 0 ↔
        combinedValue fs (str "Content-Length") ≠ none := by
      rw [ne_eq, combined_none, countOf]
      cases valuesOf fs (str "Content-Length") <;> simp
    rw [hc, ne_eq, ne_eq, ← hzcl, ← hclv]
    constructor
    · intro h h0; exact h (UScalar.eq_of_val_eq (by simpa using h0))
    · intro h h0; exact h (by rw [h0]; rfl)
  have hteA : (combinedValue fs (str "Transfer-Encoding")).isSome →
      ∃ found, http1.field.transfer_encoding sec rows' te false = ok found ∧
        Http1Bridge.Head.TeAgrees found fs := by
    intro hs
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    have hvl := combined_length fs fls _ v he hv
    exact Http1Bridge.Field.transfer_encoding_recipient sec rows' te fs v hv
      (by rw [htev]; exact hjte v hv) (by omega)
  have hclA : combinedValue fs (str "Transfer-Encoding") = none →
      ∃ r, http1.field.content_length sec rows' cl2 most = ok r ∧
        Http1Bridge.Head.ClAgrees ch most.val r fs := by
    intro _
    obtain ⟨res, hres, hm⟩ := hcl fs hrecv
    refine ⟨res, hres, ?_⟩
    cases res with
    | Absent => exact ((contentLengthF_iff ch fs _).mp hm).symm
    | Value n => exact ⟨((contentLengthF_iff ch fs _).mp hm.1).symm, hm.2⟩
    | Exceeds =>
      obtain ⟨n, h1, h2⟩ := hm
      exact ⟨n, ((contentLengthF_iff ch fs _).mp h1).symm, h2⟩
    | Repeated => exact ((contentLengthF_iff ch fs _).mp hm).symm
    | Invalid => exact ((contentLengthF_iff ch fs _).mp hm).symm
  obtain ⟨framed, hfr, hfa⟩ := Http1Bridge.Head.framing_spec ch hboth hinv
    (fun tc => isChunked tc && tc.params.isEmpty) (fun _ => rfl) sec rows' out request false most fs
    te cl2 hte hcl2 hteP hclP hteA hclA
  refine ⟨framed, hfr, ?_⟩
  intro r hr
  have hctx : framingF ch ⟨request, m, st, fs⟩ = framingF ch ⟨request, [], 200, fs⟩ := by
    cases request with
    | true => exact Http1Bridge.Head.framingF_request ch m st fs
    | false =>
      obtain ⟨h1, h2⟩ := hresp rfl
      rw [Http1Bridge.Head.framingF_response, h1, h2]
      rfl
  rw [(framingF_iff ch _ r).mp hr, hctx]
  have hk := hfa.kind
  have hcod := hfa.codings
  revert hk hcod
  generalize framingF ch ⟨request, [], 200, fs⟩ = fr
  intro hk hcod
  cases hfk : framed.kind with
  | Err e =>
    rw [hfk] at hk
    cases fr with
    | error e' => exact hk
    | ok k' => exact hk
  | Ok k =>
    rw [hfk] at hk
    cases fr with
    | error e' => exact hk
    | ok k' =>
      refine ⟨fun hex => ?_, fun hex => ?_⟩
      · simp only [Http1Bridge.Head.KindResultAgrees, hex] at hk
        exact hk
      · have hc := hcod k' rfl
        simp only [Http1Bridge.Head.KindResultAgrees, hex] at hk
        cases k <;> cases k' <;> simp_all [Http1Bridge.Head.KindAgrees, codingsOf]

/-- RFC 9112 6.3 items 1 to 8, RFC 9110 8.6, 5.3, for a response: over a
field section the strict recipient accepts, with `head::asked` reading the
method of the request it answers, `head::bodiless` decides the body when items
1 and 2 do (a response to HEAD, a 1xx, 204 or 304 status, a 2xx to CONNECT),
and gives no body, a tunnel or a protocol switch exactly as the spec's
`Framing` does; otherwise it gives nothing and `head::framing` gives what
`Framing` gives for the response, as `framing_recv` states it. The lines,
with a comma for each, fit in a `usize`. -/
theorem response_framing_recv (sec : Slice U8) (rows : Slice http1.lines.Row) (count : Usize)
    (ch : Choices) (hch : StrictLines ch) (hrep : ch.repeatedCl = .reject)
    (hboth : ch.bothClTe = .reject) (hinv : ch.invalidTeUntilClose = false) (afterStart : Bool)
    (fls : List Bytes)
    (hlen : count.val ≤ rows.val.length) (hsmall : count.val < 2 ^ 32)
    (hn : fls.length = count.val)
    (hrows : ∀ k, k < count.val → ∃ row, rows.val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ sec.val.length ∧ row.next.val = 0 ∧
      fls[k]? = some (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)) ∧
      row.clean = (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x))
    (hfit : (fls.map List.length).sum + fls.length ≤ Usize.max) (most : U64)
    (m : Slice U8) (st : U16) :
    ∃ (out : http1.head.Section) (rows' : Slice http1.lines.Row),
      http1.head.field_section sec rows count = ok (out, rows') ∧
      ∀ (fs : List Field), RecvFieldSection ch afterStart false fls fs →
        ∃ a, http1.head.asked m = ok a ∧
          ((∃ k, http1.head.bodiless a st = ok (some k) ∧
              ∀ r, Framing ch ⟨false, m.val.map (fun b : U8 => UInt8.ofNat b.val), st.val, fs⟩ r →
                match k, r with
                | .None, .ok .none => True
                | .Tunnel, .ok .tunnel => True
                | .Switched, .ok .switched => True
                | _, _ => False) ∨
           (http1.head.bodiless a st = ok none ∧
            ∃ framed, http1.head.framing sec rows' out false false most = ok framed ∧
              ∀ r, Framing ch ⟨false, m.val.map (fun b : U8 => UInt8.ofNat b.val), st.val, fs⟩ r →
                match framed.kind, r with
                | .Err e, .error e' =>
                  (match e with
                    | .TeNotChunkedFinal => FramingError.teNotChunkedFinal
                    | .InvalidContentLength => FramingError.invalidContentLength
                    | .BothClTe => FramingError.bothClTe
                    | .RepeatedCl => FramingError.repeatedClRejected
                    | .InvalidTransferEncoding => FramingError.invalidTransferEncoding) = e'
                | .Ok k, .ok k' =>
                  (framed.exceeds = true → ∃ n, k' = .length n ∧ most.val < n) ∧
                  (framed.exceeds = false →
                    match k, k' with
                    | .None, .none => True
                    | .Tunnel, .tunnel => True
                    | .Switched, .switched => True
                    | .Chunked, .chunked tcs => framed.codings.val = tcs.length
                    | .UntilClose, .untilClose tcs => framed.codings.val = tcs.length
                    | .Length n, .length n' => n.val = n'
                    | _, _ => False)
                | _, _ => False)) := by
  have hplain : (([] : Bytes) == str "HEAD" || isInformational 200 || (200 : Nat) == 204 ||
      (200 : Nat) == 304) = false ∧ (([] : Bytes) == str "CONNECT" && isSuccessful 200) = false :=
    by decide
  obtain ⟨out, rows', hsec, hall⟩ := framing_recv sec rows count ch hch hrep hboth hinv afterStart
    fls hlen hsmall hn hrows hfit most false [] 200 (fun _ => hplain)
  refine ⟨out, rows', hsec, ?_⟩
  intro fs hrecv
  obtain ⟨a, ha, hb⟩ := Http1Bridge.Head.bodiless_spec ch m st fs
  refine ⟨a, ha, ?_⟩
  have hm : m.val.map (fun b : U8 => UInt8.ofNat b.val) = Http1Bridge.sb m := rfl
  rw [hm]
  rcases hb with ⟨k, k', hbk, hfk, hag⟩ | ⟨hbn, hfe⟩
  · refine Or.inl ⟨k, hbk, fun r hr => ?_⟩
    rw [(framingF_iff ch _ r).mp hr, hfk]
    rcases Http1Bridge.Head.bodiless_kind a st k hbk with rfl | rfl | rfl <;> cases k' <;>
      simp_all [Http1Bridge.Head.KindAgrees]
  · obtain ⟨framed, hfr, hag⟩ := hall fs hrecv
    refine Or.inr ⟨hbn, framed, hfr, fun r hr => hag r ?_⟩
    rw [framingF_iff, ← hfe]
    exact (framingF_iff ch _ r).mp hr

theorem bool_of_iff {b : Bool} {P : Prop} {c : Bool} (h1 : b = true ↔ P) (h2 : c = true ↔ P) :
    b = c := by
  cases b <;> cases c <;> simp_all

/-- RFC 9112 9.3: over a field section the strict recipient accepts, for a
recipient that honors keep-alive from an HTTP/1.0 peer, `head::persists`
on the Connection options `field::connection` reads at the section's first
Connection line says the connection persists after the message exactly when
the spec's `persists` holds for the message's version and fields. -/
theorem persists_recv (sec : Slice U8) (rows : Slice http1.lines.Row) (count : Usize)
    (ch : Choices) (hch : StrictLines ch) (hk : ch.honorKeepAlive = true) (afterStart : Bool)
    (fls : List Bytes)
    (hlen : count.val ≤ rows.val.length) (hsmall : count.val < 2 ^ 32)
    (hn : fls.length = count.val)
    (hrows : ∀ k, k < count.val → ∃ row, rows.val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ sec.val.length ∧ row.next.val = 0 ∧
      fls[k]? = some (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)) ∧
      row.clean = (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x))
    (version : http1.start.Version) :
    ∃ (out : http1.head.Section) (rows' : Slice http1.lines.Row) (fi : Usize),
      http1.head.field_section sec rows count = ok (out, rows') ∧
      http1.head.first_of out http1.field.CONNECTION = ok fi ∧
      ∀ (fs : List Field), RecvFieldSection ch afterStart false fls fs →
        ∃ cn b, http1.field.connection sec rows' fi false = ok cn ∧
          http1.head.persists cn version = ok b ∧
          (b = true ↔ persists ch ⟨version.major.val, version.minor.val⟩ fs) := by
  obtain ⟨out, rows', fi, hsec, hfi, hall⟩ := connection_recv sec rows count ch hch afterStart fls
    hlen hsmall hn hrows
  refine ⟨out, rows', fi, hsec, hfi, ?_⟩
  intro fs hrecv
  obtain ⟨cn, hcn, -, hclose, hka, -⟩ := hall fs hrecv
  refine ⟨cn, _, hcn, Http1Bridge.Head.persists_spec ch hk cn version fs
    (bool_of_iff hclose (hasConnOptB_iff _ _)) (bool_of_iff hka (hasConnOptB_iff _ _)),
    persistsB_iff _ _ _⟩

end Http1Rfc
