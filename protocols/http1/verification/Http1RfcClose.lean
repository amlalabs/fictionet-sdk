import Http1RfcFraming

/-! # Whether the server closes after its response, against RFC 9112 6.1, 9.3

`head::request_facts`, which `head::request_head` calls on a request head that
decodes, writes `close`: the server closes the connection after its response
to the request. `close_required_recv` says it is set exactly when the spec's
`closeRequired` holds for the request-line's version and the fields: both
Content-Length and Transfer-Encoding, or HTTP/1.0 with Transfer-Encoding
(`framingForbidsReuse`, RFC 9112 6.1), or a connection that does not persist
(`persists`, RFC 9112 9.3, 9.6). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes)
open Http1Spec Http1Spec.Ref
open Http1Bridge.Head (SectionIs RowsAre wordAt specVersion)

set_option autoImplicit false

namespace Http1Rfc

theorem row_ok (rows : Slice http1.lines.Row) (i : Usize) :
    ∃ r, http1.lines.row rows i = ok r := by
  unfold http1.lines.row
  have hg : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice http1.lines.Row) rows i =
      ok rows.val[i.val]? := by
    simp [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq]
  rw [hg, bind_ok]
  cases rows.val[i.val]? <;> exact ⟨_, rfl⟩

theorem host_field_ok (rows : Slice http1.lines.Row) (i : Usize) :
    ∃ o, http1.head.host_field rows i = ok o := by
  unfold http1.head.host_field
  split
  · exact ⟨_, rfl⟩
  · obtain ⟨r, hr⟩ := row_ok rows (core.num.Usize.wrapping_sub i 1#usize)
    simp only [lift, bind_ok, hr, http1.head.span]
    exact ⟨_, rfl⟩

theorem ne_zero_iff_pos (x : Usize) (n : Nat) (h : x.val = n) : (x != 0#usize) = decide (n > 0) := by
  have : (x = 0#usize) ↔ n = 0 := by
    constructor
    · intro e; rw [← h, e]; rfl
    · intro e; apply UScalar.eq_of_val_eq; rw [h, e]; rfl
  by_cases hn : n = 0
  · have : x = 0#usize := this.mpr hn
    simp [this, hn]
  · have hx : ¬ x = 0#usize := fun e => hn (this.mp e)
    have hp : n > 0 := Nat.pos_of_ne_zero hn
    simp [hx, hp]

/-- RFC 9112 6.1, 9.3, 9.6: over a field section the strict recipient accepts,
for a server that honors keep-alive from an HTTP/1.0 client,
`head::request_facts` marks the request `close` (the server closes the
connection after its response) exactly when the spec's `closeRequired` holds
for the request-line's version and the fields: the request has both
Content-Length and Transfer-Encoding, or is HTTP/1.0 with Transfer-Encoding
(`framingForbidsReuse`), or the connection does not persist after it
(`persists`). The lines, with a comma for each, fit in a `usize`. -/
theorem close_required_recv (sec : Slice U8) (rows : Slice http1.lines.Row) (count : Usize)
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
    (hfit : (fls.map List.length).sum + fls.length ≤ Usize.max)
    (line : http1.start.RequestLine) (base : Usize) (read : http1.head.RequestHead) :
    ∃ (out : http1.head.Section) (rows' : Slice http1.lines.Row),
      http1.head.field_section sec rows count = ok (out, rows') ∧
      ∀ (fs : List Field), RecvFieldSection ch afterStart false fls fs →
        ∃ read', http1.head.request_facts sec rows' out line base read = ok read' ∧
          (read'.close = true ↔
            closeRequired ch ⟨line.version.major.val, line.version.minor.val⟩ fs) := by
  obtain ⟨out, rows', s, r, hsec, hsi, hra, hfs⟩ :=
    section_spec sec rows count ch hch afterStart fls hlen hsmall hn hrows
  obtain ⟨out1, rows1, fc, hsec1, hfc, hconn⟩ := connection_recv sec rows count ch hch afterStart
    fls hlen hsmall hn hrows
  obtain ⟨out2, rows2, fu, hsec2, hfu, hupg⟩ := upgrade_recv sec rows count ch hch afterStart
    fls hlen hsmall hn hrows hfit
  obtain ⟨out3, rows3, fe, hsec3, hfe, hexp⟩ := expect_recv sec rows count ch hch afterStart
    fls hlen hsmall hn hrows
  rw [hsec] at hsec1 hsec2 hsec3
  simp only [ok.injEq, Prod.mk.injEq] at hsec1 hsec2 hsec3
  obtain ⟨rfl, rfl⟩ := hsec1
  obtain ⟨rfl, rfl⟩ := hsec2
  obtain ⟨rfl, rfl⟩ := hsec3
  refine ⟨out, rows', hsec, ?_⟩
  intro fs hrecv
  obtain ⟨cn, hcn, -, hclose, hka, -⟩ := hconn fs hrecv
  obtain ⟨bu, hbu, -⟩ := hupg fs hrecv
  obtain ⟨ex, hex, -⟩ := hexp fs hrecv
  obtain ⟨hlen', hl, -⟩ := hfs fs hrecv
  rw [← hlen'] at hsi hra
  obtain ⟨hcte, -⟩ := section_known sec rows rows' s r out fs hsi hra hl 3
    (str "Transfer-Encoding") (by decide) (by decide) knownRef_te
  obtain ⟨hccl, -⟩ := section_known sec rows rows' s r out fs hsi hra hl 2
    (str "Content-Length") (by decide) (by decide) knownRef_cl
  obtain ⟨lte, hlte, hltev⟩ := lines_cast out http1.field.TRANSFER_ENCODING
  obtain ⟨lcl, hlcl, hlclv⟩ := lines_cast out http1.field.CONTENT_LENGTH
  rw [TRANSFER_ENCODING_val, hcte] at hltev
  rw [CONTENT_LENGTH_val, hccl] at hlclv
  have hp := Http1Bridge.Head.persists_spec ch hk cn line.version fs
    (bool_of_iff hclose (hasConnOptB_iff _ _)) (bool_of_iff hka (hasConnOptB_iff _ _))
  have hte0 := ne_zero_iff_pos lte _ hltev
  have hcl0 := ne_zero_iff_pos lcl _ hlclv
  -- the value `close` gets, whatever the target's form
  have key : ((((lcl != 0#usize) && (lte != 0#usize)) ||
      ((specVersion line.version == http10) && (lte != 0#usize))) ||
      decide ¬ (persistsB ch (specVersion line.version) fs = true)) = true ↔
      closeRequired ch ⟨line.version.major.val, line.version.minor.val⟩ fs := by
    rw [hte0, hcl0]
    have hP := persistsB_iff ch (specVersion line.version) fs
    generalize persistsB ch (specVersion line.version) fs = pb at hP ⊢
    unfold closeRequired framingForbidsReuse
    show _ ↔ _ ∨ ¬ persists ch (specVersion line.version) fs
    rw [← hP]
    cases pb
    · simp
    · simp
      exact Iff.rfl
  unfold http1.head.request_facts
  simp only [hlte, hlcl, Http1Bridge.Head.is_10_eq, hfc, hcn, hp, hfu, hbu, hfe, hex, bind_ok]
  cases hform : line.target.form with
  | Origin =>
    obtain ⟨fh, hfh⟩ := first_cast out http1.field.HOST
    obtain ⟨o, ho⟩ := host_field_ok rows' fh
    simp only [hfh, ho, bind_ok]
    exact ⟨_, rfl, key⟩
  | Absolute =>
    simp only [lift, http1.head.span, bind_ok]
    exact ⟨_, rfl, key⟩
  | Authority =>
    obtain ⟨fh, hfh⟩ := first_cast out http1.field.HOST
    obtain ⟨o, ho⟩ := host_field_ok rows' fh
    simp only [hfh, ho, bind_ok]
    exact ⟨_, rfl, key⟩
  | Asterisk =>
    obtain ⟨fh, hfh⟩ := first_cast out http1.field.HOST
    obtain ⟨o, ho⟩ := host_field_ok rows' fh
    simp only [hfh, ho, bind_ok]
    exact ⟨_, rfl, key⟩

#print axioms close_required_recv

end Http1Rfc
