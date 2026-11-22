import Http1RfcContentLength

/-! # The framing of a message, against RFC 9112 6.3

`head::framing` over a field section the strict recipient accepts, put
together with the readers of Transfer-Encoding and Content-Length it calls:
`framing_recv` says the body length it gives is the spec's `Framing`
(RFC 9112 6.3 items 3 to 8) for the message, a request or a response whose
length items 1 and 2 do not decide (those `head::bodiless` decides before
`framing` is called). -/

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
kind of body, with a length over `most` reported as exceeding it. The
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
                | .Chunked, .chunked _ => True
                | .UntilClose, .untilClose _ => True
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
  obtain ⟨hlen', hl, he⟩ := hfs fs hrecv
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
  revert hk
  generalize framingF ch ⟨request, [], 200, fs⟩ = fr
  intro hk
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
      · simp only [Http1Bridge.Head.KindResultAgrees, hex] at hk
        cases k <;> cases k' <;> simp_all [Http1Bridge.Head.KindAgrees]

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
