import Http1RfcKnown
import Http1BridgeFieldTe
import Http1BridgeHeadRequest
import Http1BridgeHostValue
import Http1BridgeFieldExpect

/-! # The fields framing and routing depend on, against RFC 9112 and RFC 9110

`head::field_section` put together with the readers of `field.rs` and
`head.rs`, over a field section the strict recipient accepts
(`field_section_recv`), against the spec's own rules:

* `transfer_encoding_recv`: `field::transfer_encoding` at the section's first
  Transfer-Encoding line reads the combined value (RFC 9110 5.3) as the
  recipient's `TransferEncodingValue` (RFC 9112 6.1) does: valid exactly when
  it is one, and then the codings it counts and whether chunked is the final
  one are the spec's.
* `host_ok_recv`: `head::host_ok` holds exactly when the spec's `HostOk`
  does (RFC 9112 3.2, RFC 9110 7.2).
* `connection_recv`: `field::connection` at the section's first Connection
  line finds a valid value exactly when the field is absent or its combined
  value is a `ConnectionValue` (RFC 9110 7.6.1), and finds the options close,
  keep-alive and upgrade exactly when the spec's `hasConnectionOption` does.
* `upgrade_recv`: `field::upgrade` at the section's first Upgrade line finds a
  protocol exactly when the combined value is an `UpgradeValue` (RFC 9110
  7.8) that names one.

The rows hold the lines of the section as the lines scanner leaves them: each
row's octets are its line, it is marked clean exactly when every octet of the
line is HTAB, SP, VCHAR or obs-text, and it links to no other line yet. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes)
open Http1Spec Http1Spec.Ref
open Http1Bridge.Head (SectionIs RowsAre group InField plusOne wordAt)

set_option autoImplicit false

namespace Http1Rfc

/-! ## Known names -/

theorem knownRef_val (nm : Bytes) : (Http1Bridge.Field.knownRef nm).val =
    if lowerBytes nm = str "host" then 1
    else if lowerBytes nm = str "content-length" then 2
    else if lowerBytes nm = str "transfer-encoding" then 3
    else if lowerBytes nm = str "connection" then 4
    else if lowerBytes nm = str "expect" then 5
    else if lowerBytes nm = str "upgrade" then 6
    else if lowerBytes nm = str "te" then 7 else 0 := by
  unfold Http1Bridge.Field.knownRef
  simp only [Http1Bridge.Field.ciEq_lower _ _ Http1Bridge.Field.lower_host,
    Http1Bridge.Field.ciEq_lower _ _ Http1Bridge.Field.lower_cl,
    Http1Bridge.Field.ciEq_lower _ _ Http1Bridge.Field.lower_te_long,
    Http1Bridge.Field.ciEq_lower _ _ Http1Bridge.Field.lower_connection,
    Http1Bridge.Field.ciEq_lower _ _ Http1Bridge.Field.lower_expect,
    Http1Bridge.Field.ciEq_lower _ _ Http1Bridge.Field.lower_upgrade,
    Http1Bridge.Field.ciEq_lower _ _ Http1Bridge.Field.lower_te, decide_eq_true_eq]
  split_ifs <;> rfl

theorem lower_Host : lowerBytes (str "Host") = str "host" := by decide +kernel
theorem lower_TE : lowerBytes (str "Transfer-Encoding") = str "transfer-encoding" := by
  decide +kernel
theorem lower_Connection : lowerBytes (str "Connection") = str "connection" := by decide +kernel
theorem lower_Upgrade : lowerBytes (str "Upgrade") = str "upgrade" := by decide +kernel

theorem knownRef_host (nm : Bytes) :
    (Http1Bridge.Field.knownRef nm).val = 1 ↔ ciEq nm (str "Host") = true := by
  rw [knownRef_val, ciEq, lower_Host, beq_iff_eq]
  generalize lowerBytes nm = l
  split_ifs <;> first | (subst_vars; decide +kernel) | simp_all

theorem knownRef_te (nm : Bytes) :
    (Http1Bridge.Field.knownRef nm).val = 3 ↔ ciEq nm (str "Transfer-Encoding") = true := by
  rw [knownRef_val, ciEq, lower_TE, beq_iff_eq]
  generalize lowerBytes nm = l
  split_ifs <;> first | (subst_vars; decide +kernel) | simp_all

theorem knownRef_connection (nm : Bytes) :
    (Http1Bridge.Field.knownRef nm).val = 4 ↔ ciEq nm (str "Connection") = true := by
  rw [knownRef_val, ciEq, lower_Connection, beq_iff_eq]
  generalize lowerBytes nm = l
  split_ifs <;> first | (subst_vars; decide +kernel) | simp_all

theorem knownRef_upgrade (nm : Bytes) :
    (Http1Bridge.Field.knownRef nm).val = 6 ↔ ciEq nm (str "Upgrade") = true := by
  rw [knownRef_val, ciEq, lower_Upgrade, beq_iff_eq]
  generalize lowerBytes nm = l
  split_ifs <;> first | (subst_vars; decide +kernel) | simp_all

/-! ## One field line, with the known field it names -/

theorem field_line_known (sec : Slice U8) (row : http1.lines.Row) (ch : Choices)
    (hnul : ch.nul = .reject) (hctl : ch.otherCtl = .reject)
    (hse : row.start.val ≤ row.end.val) (he : row.end.val ≤ sec.val.length)
    (hc : row.clean = (((sec.val.take row.end.val).drop row.start.val).map
      (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x))
    (f : Field) (hf : RecvFieldLine ch (((sec.val.take row.end.val).drop row.start.val).map
      (fun b : U8 => UInt8.ofNat b.val)) f) :
    ∃ row', http1.field.field_line sec row = ok (.Field, row') ∧
      row'.known = Http1Bridge.Field.knownRef f.name ∧ row'.next = row.next ∧
      row'.value_start.val ≤ row'.value_end.val ∧ row'.value_end.val ≤ sec.val.length ∧
      Http1Bridge.Field.seg sec.val row'.value_start.val row'.value_end.val = f.value ∧
      row'.start = row.start ∧ row.start.val ≤ row'.name_end.val ∧
      row'.name_end.val ≤ sec.val.length ∧
      Http1Bridge.Field.seg sec.val row.start.val row'.name_end.val = f.name := by
  obtain ⟨sh, row', hfl, hiff, hpos⟩ := field_line_recv sec row ch hnul hctl hse he hc
  have hsh : sh = .Field := hiff.mp ⟨f, hf⟩
  subst hsh
  obtain ⟨hst', -, hsn, hnv, hvv, hve, hnm, hval⟩ := hpos f hf
  have hnameseg : Http1Bridge.Field.seg sec.val row.start.val row'.name_end.val = f.name := by
    rw [hnm, seg_map sec.val hsn (by omega)]
  obtain ⟨row'', hfl2, -, hfield⟩ := Http1Bridge.Field.field_line_spec sec row hse he
  rw [hfl] at hfl2
  simp only [ok.injEq, Prod.mk.injEq] at hfl2
  obtain ⟨hs, hr⟩ := hfl2
  subst hr
  have hL := seg_map sec.val hse he
  rw [hL] at hs hfield
  obtain ⟨ne, vs, ve, hrow, -, -, -⟩ := hfield hs.symm
  have hp := (parseFieldLine_iff ch hnul hctl _ f).mp hf
  have hsome : (parseFieldLine (((sec.val.take row.end.val).drop row.start.val).map
      (fun b : U8 => UInt8.ofNat b.val))).isSome = true := by rw [hp]; rfl
  obtain ⟨hname, hall⟩ := (parse_isSome_iff _).mp hsome
  have hafter : (afterColon (((sec.val.take row.end.val).drop row.start.val).map
      (fun b : U8 => UInt8.ofNat b.val))).all valueOctet = true := by
    unfold afterColon
    exact List.all_eq_true.mpr fun x hx =>
      List.all_eq_true.mp hall x
        (((List.drop_sublist 1 _).trans (List.dropWhile_sublist _)).subset hx)
  rw [parseFieldLine_of_shape hname hafter] at hp
  cases hp
  refine ⟨_, hfl, by rw [hrow]; rfl, by rw [hrow]; rfl, by omega, by omega, ?_, hst', hsn,
    by omega, hnameseg⟩
  rw [seg_map sec.val (by omega) (by omega)]
  exact hval.symm

/-! ## Sizes -/

theorem parse_value_le (l : Bytes) (f : Field) (h : parseFieldLine l = some f) :
    f.value.length ≤ l.length := by
  have hs : (parseFieldLine l).isSome = true := by rw [h]; rfl
  obtain ⟨hname, hall⟩ := (parse_isSome_iff l).mp hs
  have hafter : (afterColon l).all valueOctet = true := by
    unfold afterColon
    exact List.all_eq_true.mpr fun x hx =>
      List.all_eq_true.mp hall x
        (((List.drop_sublist 1 _).trans (List.dropWhile_sublist _)).subset hx)
  rw [parseFieldLine_of_shape hname hafter] at h
  cases h
  have h1 := Http1Bridge.Field.dropWsRight_length (dropWsLeft (afterColon l))
  have h2 : (dropWsLeft (afterColon l)).length ≤ (afterColon l).length :=
    (List.dropWhile_sublist _).length_le
  have h3 : (afterColon l).length ≤ l.length :=
    ((List.drop_sublist 1 _).trans (List.dropWhile_sublist _)).length_le
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)

theorem joinVals_length : ∀ vs : List Bytes,
    (joinVals vs).length = (vs.map (fun v => v.length + 1)).sum
  | [] => rfl
  | v :: vs => by
    simp only [joinVals, List.length_cons, List.length_append, joinVals_length vs, List.map_cons,
      List.sum_cons]

theorem sum_sublist {l₁ l₂ : List Nat} (h : l₁.Sublist l₂) : l₁.sum ≤ l₂.sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => simp only [List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.sum_cons]; omega

theorem sum_each2 : ∀ {fls : List Bytes} {fs : List Field},
    Each2 (fun l f => parseFieldLine l = some f) fls fs →
      (fs.map (fun f => f.value.length + 1)).sum ≤ (fls.map List.length).sum + fls.length
  | _, _, Each2.nil => Nat.le_refl _
  | _, _, Each2.cons h1 h2 => by
    have := parse_value_le _ _ h1
    have ih := sum_each2 h2
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem combined_length (fs : List Field) (fls : List Bytes) (N v : Bytes)
    (he : Each2 (fun l f => parseFieldLine l = some f) fls fs)
    (h : combinedValue fs N = some v) : v.length + 1 ≤ (fls.map List.length).sum + fls.length := by
  have hj := congrArg List.length (combined_join fs N v h)
  rw [List.length_cons, joinVals_length] at hj
  rw [hj]
  refine Nat.le_trans ?_ (sum_each2 he)
  unfold valuesOf
  rw [List.map_map]
  exact sum_sublist (List.filter_sublist.map _)

/-! ## The section, read -/

theorem each2_length {α β : Type} {P : α → β → Prop} :
    ∀ {ls : List α} {fs : List β}, Each2 P ls fs → ls.length = fs.length
  | _, _, Each2.nil => rfl
  | _, _, Each2.cons _ h => by simp [each2_length h]

/-- `field_section` over rows that hold the lines `fls`: its result in the
terms of `field_section_spec`, and, for each field section the recipient
reads from the lines, what each row says of its field. -/
theorem section_spec (sec : Slice U8) (rows : Slice http1.lines.Row) (count : Usize)
    (ch : Choices) (hch : StrictLines ch) (afterStart : Bool) (fls : List Bytes)
    (hlen : count.val ≤ rows.val.length) (hsmall : count.val < 2 ^ 32)
    (hn : fls.length = count.val)
    (hrows : ∀ k, k < count.val → ∃ row, rows.val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ sec.val.length ∧ row.next.val = 0 ∧
      fls[k]? = some (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)) ∧
      row.clean = (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x)) :
    ∃ out rows' s r, http1.head.field_section sec rows count = ok (out, rows') ∧
      SectionIs s r count.val out ∧ RowsAre rows rows' s r count.val ∧
      ∀ fs, RecvFieldSection ch afterStart false fls fs →
        fs.length = count.val ∧ LinesAre sec.val s r fs ∧
        Each2 (fun l f => parseFieldLine l = some f) fls fs ∧ NamesAre sec.val r fs := by
  have hex : ∀ k, ∃ p : http1.field.Shape × http1.lines.Row, k < count.val →
      http1.field.field_line sec (rows.val[k]?.getD http1.lines.Row.EMPTY) = ok p := by
    intro k
    by_cases hk : k < count.val
    · obtain ⟨row, hr, h1, h2, -, -, hc⟩ := hrows k hk
      obtain ⟨sh, row', hfl, -⟩ := field_line_recv sec row ch hch.nul hch.ctl h1 h2 hc
      refine ⟨(sh, row'), fun _ => ?_⟩
      rw [hr]
      exact hfl
    · exact ⟨(.Bad, http1.lines.Row.EMPTY), fun h => absurd h hk⟩
  obtain ⟨out, rows', hsec, hsi, hra⟩ := Http1Bridge.Head.field_section_spec sec rows count
    (fun k => (Classical.choose (hex k)).1) (fun k => (Classical.choose (hex k)).2) hlen hsmall
    (fun k hk => Classical.choose_spec (hex k) hk)
  refine ⟨out, rows', _, _, hsec, hsi, hra, ?_⟩
  intro fs hfs
  rw [recvFieldSection_strict_iff ch hch afterStart fls fs, parseFieldsStrict_eq,
    parseFieldLines_iff] at hfs
  have hlen' : fs.length = count.val := by rw [← each2_length hfs, hn]
  refine ⟨hlen', ?_⟩
  -- each line, through `field_line_known`
  have hk : ∀ k (h : k < fs.length), ∃ row', http1.field.field_line sec
      (rows.val[k]?.getD http1.lines.Row.EMPTY) = ok (.Field, row') ∧
      row'.known = Http1Bridge.Field.knownRef fs[k].name ∧ row'.next.val = 0 ∧
      row'.value_start.val ≤ row'.value_end.val ∧ row'.value_end.val ≤ sec.val.length ∧
      Http1Bridge.Field.seg sec.val row'.value_start.val row'.value_end.val = fs[k].value ∧
      row'.start.val ≤ row'.name_end.val ∧ row'.name_end.val ≤ sec.val.length ∧
      Http1Bridge.Field.seg sec.val row'.start.val row'.name_end.val = fs[k].name := by
    intro k h
    obtain ⟨row, hr, h1, h2, hnx, hl, hc⟩ := hrows k (by omega)
    obtain ⟨l, hl', hp⟩ := each2_getElem hfs k fs[k] (List.getElem?_eq_getElem h)
    rw [hl] at hl'
    simp only [Option.some.injEq] at hl'
    subst hl'
    obtain ⟨row', hfl, hkn, hnext, h3, h4, h5, h6, h7, h8, h9⟩ := field_line_known sec row ch
      hch.nul hch.ctl h1 h2 hc fs[k] ((parseFieldLine_iff ch hch.nul hch.ctl _ _).mpr hp)
    refine ⟨row', by rw [hr]; exact hfl, hkn, by rw [hnext]; exact hnx, h3, h4, h5,
      by rw [h6]; exact h7, h8, by rw [h6]; exact h9⟩
  have hc : ∀ k (h : k < fs.length), Classical.choose (hex k) = (.Field, (hk k h).choose) := by
    intro k h
    have hP := Classical.choose_spec (hex k) (by omega)
    generalize Classical.choose (hex k) = q at hP
    rw [(hk k h).choose_spec.1] at hP
    simp only [ok.injEq] at hP
    exact hP.symm
  exact ⟨⟨fun k h => by rw [hc k h], fun k h => by rw [hc k h]; exact (hk k h).choose_spec.2.1,
    fun k h => by rw [hc k h]; exact (hk k h).choose_spec.2.2.1,
    fun k h => by rw [hc k h]; exact (hk k h).choose_spec.2.2.2.1,
    fun k h => by rw [hc k h]; exact (hk k h).choose_spec.2.2.2.2.1,
    fun k h => by rw [hc k h]; exact (hk k h).choose_spec.2.2.2.2.2.1⟩, hfs,
    ⟨fun k h => by rw [hc k h]; exact (hk k h).choose_spec.2.2.2.2.2.2⟩⟩

theorem first_cast (out : http1.head.Section) (known : U8) :
    ∃ fi, http1.head.first_of out known = ok fi ∧ fi.val = (wordAt out.first known.val).val :=
  ⟨_, Http1Bridge.Head.first_of_spec out known, Http1Bridge.Head.cast32 _⟩

theorem lines_cast (out : http1.head.Section) (known : U8) :
    ∃ ln, http1.head.lines_of out known = ok ln ∧ ln.val = (wordAt out.lines known.val).val :=
  ⟨_, Http1Bridge.Head.lines_of_spec out known, Http1Bridge.Head.cast32 _⟩

theorem TRANSFER_ENCODING_val : http1.field.TRANSFER_ENCODING.val = 3 := by
  simp [http1.field.TRANSFER_ENCODING]

theorem HOST_val : http1.field.HOST.val = 1 := by simp [http1.field.HOST]

theorem CONNECTION_val : http1.field.CONNECTION.val = 4 := by simp [http1.field.CONNECTION]

theorem UPGRADE_val : http1.field.UPGRADE.val = 6 := by simp [http1.field.UPGRADE]

/-! ## Transfer-Encoding -/

/-- RFC 9112 6.1, RFC 9110 5.3: over a field section the strict recipient
accepts, `field::transfer_encoding` at the section's first Transfer-Encoding
line (none exactly when the field is absent) finds the combined value valid
exactly when it is a `TransferEncodingValue`, and then counts its codings and
its chunked codings, and finds whether chunked is the final coding
(`chunkedFinal`), as the spec does; and it finds a chunked coding with
parameters exactly when `chunkedHasParams` holds (RFC 9112 7.1), and a
compression coding with parameters exactly when `compressionHasParams` holds
(RFC 9112 7.2). The lines, with a comma for each, fit in a `usize`. -/
theorem transfer_encoding_recv (sec : Slice U8) (rows : Slice http1.lines.Row) (count : Usize)
    (ch : Choices) (hch : StrictLines ch) (afterStart : Bool) (fls : List Bytes)
    (hlen : count.val ≤ rows.val.length) (hsmall : count.val < 2 ^ 32)
    (hn : fls.length = count.val)
    (hrows : ∀ k, k < count.val → ∃ row, rows.val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ sec.val.length ∧ row.next.val = 0 ∧
      fls[k]? = some (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)) ∧
      row.clean = (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x))
    (hfit : (fls.map List.length).sum + fls.length ≤ Usize.max) :
    ∃ (out : http1.head.Section) (rows' : Slice http1.lines.Row) (te : Usize),
      http1.head.field_section sec rows count = ok (out, rows') ∧
      http1.head.first_of out http1.field.TRANSFER_ENCODING = ok te ∧
      ∀ (fs : List Field), RecvFieldSection ch afterStart false fls fs →
        (te.val = 0 ↔ combinedValue fs (str "Transfer-Encoding") = none) ∧
        ∀ v, combinedValue fs (str "Transfer-Encoding") = some v →
          ∃ found, http1.field.transfer_encoding sec rows' te false = ok found ∧
            (found.valid = true ↔ ∃ tcs, TransferEncodingValue v tcs) ∧
            (∀ tcs, TransferEncodingValue v tcs →
              found.chunked_final = chunkedFinal tcs ∧ found.count.val = tcs.length ∧
              found.chunked.val = (tcs.filter isChunked).length) ∧
            (found.chunked_params = true ↔ chunkedHasParams fs) ∧
            (found.compression_params = true ↔ compressionHasParams fs) := by
  obtain ⟨out, rows', s, r, hsec, hsi, hra, hfs⟩ :=
    section_spec sec rows count ch hch afterStart fls hlen hsmall hn hrows
  obtain ⟨te, hte, htev⟩ := first_cast out http1.field.TRANSFER_ENCODING
  refine ⟨out, rows', te, hsec, hte, ?_⟩
  intro fs hrecv
  obtain ⟨hlen', hl, he, -⟩ := hfs fs hrecv
  rw [← hlen'] at hsi hra
  obtain ⟨-, hz, hj, -⟩ := section_known sec rows rows' s r out fs hsi hra hl 3
    (str "Transfer-Encoding") (by decide) (by decide) knownRef_te
  rw [htev, TRANSFER_ENCODING_val]
  refine ⟨hz, ?_⟩
  intro v hv
  have hvl := combined_length fs fls _ v he hv
  obtain ⟨found, hf, hm⟩ := Http1Bridge.Field.transfer_encoding_spec sec rows' te v
    (by rw [htev, TRANSFER_ENCODING_val]; exact hj v hv) (by omega) false
  refine ⟨found, hf, ?_⟩
  obtain ⟨found2, hf2, hfc, hfz⟩ := Http1Bridge.Field.transfer_encoding_flags sec rows' te v
    (by rw [htev, TRANSFER_ENCODING_val]; exact hj v hv) false
  rw [hf] at hf2
  simp only [ok.injEq] at hf2
  subst hf2
  have htc : transferCodingsOf fs = parseTransferEncoding v := by
    unfold transferCodingsOf
    rw [hv]
  rw [← chunkedHasParamsB_iff, ← compressionHasParamsB_iff]
  unfold chunkedHasParamsB compressionHasParamsB
  rw [htc]
  have hl2 : Http1Bridge.Field.listOf false (scanTransferCoding (!false)) v =
      parseTransferEncoding v := rfl
  rw [hl2] at hm
  cases hp : parseTransferEncoding v with
  | none =>
    rw [hp] at hm
    refine ⟨⟨fun h => ?_, fun ⟨tcs, ht⟩ => ?_⟩, fun tcs ht => ?_, ?_, ?_⟩
    · rw [hm] at h
      cases h
    · rw [(parseTransferEncoding_iff v tcs).mpr ht] at hp
      cases hp
    · rw [(parseTransferEncoding_iff v tcs).mpr ht] at hp
      cases hp
    · rw [hfc, hm]
      simp
    · rw [hfz, hm]
      simp
  | some tcs =>
    rw [hp] at hm
    obtain ⟨hv1, hv2, hv3, hv4, hv5, hv6⟩ := hm
    refine ⟨⟨fun _ => ⟨tcs, (parseTransferEncoding_iff v tcs).mp hp⟩, fun _ => hv1⟩, ?_,
      by rw [hv5], by rw [hv6]⟩
    intro tcs' ht
    rw [(parseTransferEncoding_iff v tcs').mpr ht] at hp
    simp only [Option.some.injEq] at hp
    subst hp
    exact ⟨hv2, hv3, hv4⟩

/-! ## Host -/

/-- RFC 9112 3.2, RFC 9110 7.2: over a field section the strict recipient
accepts, `head::host_ok` holds of the section exactly when the spec's
`HostOk` holds of its fields for the request's version: a Host field when
the version is 1.1 or later, at most one, and its value a Host value. -/
theorem host_ok_recv (sec : Slice U8) (rows : Slice http1.lines.Row) (count : Usize)
    (ch : Choices) (hch : StrictLines ch) (afterStart : Bool) (fls : List Bytes)
    (hlen : count.val ≤ rows.val.length) (hsmall : count.val < 2 ^ 32)
    (hn : fls.length = count.val)
    (hrows : ∀ k, k < count.val → ∃ row, rows.val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ sec.val.length ∧ row.next.val = 0 ∧
      fls[k]? = some (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)) ∧
      row.clean = (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x))
    (version : http1.start.Version) :
    ∃ (out : http1.head.Section) (rows' : Slice http1.lines.Row),
      http1.head.field_section sec rows count = ok (out, rows') ∧
      ∀ (fs : List Field), RecvFieldSection ch afterStart false fls fs →
        ∃ b, http1.head.host_ok sec rows' out version = ok b ∧
          (b = true ↔ HostOk ⟨version.major.val, version.minor.val⟩ fs) := by
  obtain ⟨out, rows', s, r, hsec, hsi, hra, hfs⟩ :=
    section_spec sec rows count ch hch afterStart fls hlen hsmall hn hrows
  refine ⟨out, rows', hsec, ?_⟩
  intro fs hrecv
  obtain ⟨hlen', hl, -⟩ := hfs fs hrecv
  rw [← hlen'] at hsi hra
  obtain ⟨hcnt, -, -, hone, -⟩ := section_known sec rows rows' s r out fs hsi hra hl 1
    (str "Host") (by decide) (by decide) knownRef_host
  obtain ⟨ln, hln, hlnv⟩ := lines_cast out http1.field.HOST
  refine ⟨_, Http1Bridge.Head.host_ok_spec sec rows' out version fs ln hln ?_ ?_,
    hostOkB_iff _ _⟩
  · rw [hlnv, HOST_val, hcnt]
    rfl
  · intro x hx
    obtain ⟨k, row, hfirst, hr, h1, h2, hseg⟩ := hone x hx
    obtain ⟨fi, hfi, hfiv⟩ := first_cast out http1.field.HOST
    rw [HOST_val, hfirst] at hfiv
    refine ⟨fi, row, hfi, ?_, ?_⟩
    · have hw : (core.num.Usize.wrapping_sub fi 1#usize).val = k := by
        rw [Http1Bridge.wsub_val _ _ (by
          have : (1#usize : Usize).val = 1 := rfl
          rw [this, hfiv]; omega), hfiv]
        rfl
      rw [Http1Bridge.Head.row_eq, hw, hr]
      rfl
    · have c1 := Http1Bridge.Head.cast32 row.value_start
      have c2 := Http1Bridge.Head.cast32 row.value_end
      rw [Http1Bridge.host_value_ref sec _ _ (by rw [c1, c2]; exact h1) (by rw [c2]; exact h2),
        c1, c2, ← hseg, Http1Bridge.Field.seg_eq _ h1 h2, Http1Bridge.specBytes_drop']

/-! ## Connection -/

/-- RFC 9110 7.6.1, 5.3: over a field section the strict recipient accepts,
`field::connection` at the section's first Connection line finds the field
valid exactly when it is absent or its combined value is a
`ConnectionValue`, and finds the options close, keep-alive and upgrade
exactly when the spec's `hasConnectionOption` holds of the fields. -/
theorem connection_recv (sec : Slice U8) (rows : Slice http1.lines.Row) (count : Usize)
    (ch : Choices) (hch : StrictLines ch) (afterStart : Bool) (fls : List Bytes)
    (hlen : count.val ≤ rows.val.length) (hsmall : count.val < 2 ^ 32)
    (hn : fls.length = count.val)
    (hrows : ∀ k, k < count.val → ∃ row, rows.val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ sec.val.length ∧ row.next.val = 0 ∧
      fls[k]? = some (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)) ∧
      row.clean = (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x)) :
    ∃ (out : http1.head.Section) (rows' : Slice http1.lines.Row) (fi : Usize),
      http1.head.field_section sec rows count = ok (out, rows') ∧
      http1.head.first_of out http1.field.CONNECTION = ok fi ∧
      ∀ (fs : List Field), RecvFieldSection ch afterStart false fls fs →
        ∃ cn, http1.field.connection sec rows' fi false = ok cn ∧
          (cn.valid = true ↔ (combinedValue fs (str "Connection") = none ∨
            ∃ v opts, combinedValue fs (str "Connection") = some v ∧ ConnectionValue v opts)) ∧
          (cn.close = true ↔ hasConnectionOption fs (str "close")) ∧
          (cn.keep_alive = true ↔ hasConnectionOption fs (str "keep-alive")) ∧
          (cn.upgrade = true ↔ hasConnectionOption fs (str "upgrade")) := by
  obtain ⟨out, rows', s, r, hsec, hsi, hra, hfs⟩ :=
    section_spec sec rows count ch hch afterStart fls hlen hsmall hn hrows
  obtain ⟨fi, hfi, hfiv⟩ := first_cast out http1.field.CONNECTION
  refine ⟨out, rows', fi, hsec, hfi, ?_⟩
  intro fs hrecv
  obtain ⟨hlen', hl, -⟩ := hfs fs hrecv
  rw [← hlen'] at hsi hra
  obtain ⟨-, hz, hj, -⟩ := section_known sec rows rows' s r out fs hsi hra hl 4
    (str "Connection") (by decide) (by decide) knownRef_connection
  rw [CONNECTION_val] at hfiv
  have hjo : Http1Bridge.Field.JoinedOpt sec rows' fi.val (combinedValue fs (str "Connection")) := by
    cases hc : combinedValue fs (str "Connection") with
    | none => exact hfiv.trans (hz.mpr hc)
    | some v => rw [hfiv]; exact hj v hc
  obtain ⟨cn, hcn, hv, h1, h2, h3⟩ := Http1Bridge.Field.connection_recipient sec rows' fi fs hjo
  refine ⟨cn, hcn, ?_, by rw [h1]; exact hasConnOptB_iff _ _, by rw [h2]; exact hasConnOptB_iff _ _,
    by rw [h3]; exact hasConnOptB_iff _ _⟩
  rw [hv]
  cases hc : combinedValue fs (str "Connection") with
  | none => simp
  | some v =>
    simp only [Option.some.injEq, reduceCtorEq, false_or, exists_and_left, exists_eq_left']
    cases hp : parseConnection v with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
      intro opts ho
      rw [(parseConnection_iff v opts).mpr ho] at hp
      cases hp
    | some opts =>
      simp only [Option.isSome_some, true_iff]
      exact ⟨opts, (parseConnection_iff v opts).mp hp⟩

/-! ## Upgrade -/

/-- RFC 9110 7.8, 5.3: over a field section the strict recipient accepts,
`field::upgrade` at the section's first Upgrade line finds a protocol exactly
when the combined Upgrade value is an `UpgradeValue` that names at least one.
The lines, with a comma for each, fit in a `usize`. -/
theorem upgrade_recv (sec : Slice U8) (rows : Slice http1.lines.Row) (count : Usize)
    (ch : Choices) (hch : StrictLines ch) (afterStart : Bool) (fls : List Bytes)
    (hlen : count.val ≤ rows.val.length) (hsmall : count.val < 2 ^ 32)
    (hn : fls.length = count.val)
    (hrows : ∀ k, k < count.val → ∃ row, rows.val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ sec.val.length ∧ row.next.val = 0 ∧
      fls[k]? = some (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)) ∧
      row.clean = (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x))
    (hfit : (fls.map List.length).sum + fls.length ≤ Usize.max) :
    ∃ (out : http1.head.Section) (rows' : Slice http1.lines.Row) (fi : Usize),
      http1.head.field_section sec rows count = ok (out, rows') ∧
      http1.head.first_of out http1.field.UPGRADE = ok fi ∧
      ∀ (fs : List Field), RecvFieldSection ch afterStart false fls fs →
        ∃ b, http1.field.upgrade sec rows' fi = ok b ∧
          (b = true ↔ ∃ v ps, combinedValue fs (str "Upgrade") = some v ∧ UpgradeValue v ps ∧
            ps ≠ []) := by
  obtain ⟨out, rows', s, r, hsec, hsi, hra, hfs⟩ :=
    section_spec sec rows count ch hch afterStart fls hlen hsmall hn hrows
  obtain ⟨fi, hfi, hfiv⟩ := first_cast out http1.field.UPGRADE
  refine ⟨out, rows', fi, hsec, hfi, ?_⟩
  intro fs hrecv
  obtain ⟨hlen', hl, he, -⟩ := hfs fs hrecv
  rw [← hlen'] at hsi hra
  obtain ⟨-, hz, hj, -⟩ := section_known sec rows rows' s r out fs hsi hra hl 6
    (str "Upgrade") (by decide) (by decide) knownRef_upgrade
  rw [UPGRADE_val] at hfiv
  have hjo : Http1Bridge.Field.JoinedOpt sec rows' fi.val (combinedValue fs (str "Upgrade")) := by
    cases hc : combinedValue fs (str "Upgrade") with
    | none => exact hfiv.trans (hz.mpr hc)
    | some v => rw [hfiv]; exact hj v hc
  refine ⟨_, Http1Bridge.Field.upgrade_fields sec rows' fi fs hjo (fun v hv => by
    have := combined_length fs fls _ v he hv
    omega), ?_⟩
  unfold upgradeListOf
  cases hc : combinedValue fs (str "Upgrade") with
  | none => simp
  | some v =>
    simp only [Option.some.injEq, exists_and_left, exists_eq_left']
    cases hp : parseUpgrade v with
    | none =>
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro ps hu
      rw [(parseUpgrade_iff v ps).mpr hu] at hp
      cases hp
    | some ps =>
      constructor
      · intro h
        refine ⟨ps, (parseUpgrade_iff v ps).mp hp, ?_⟩
        cases ps <;> simp_all
      · rintro ⟨ps', hu, hne⟩
        rw [(parseUpgrade_iff v ps').mpr hu] at hp
        simp only [Option.some.injEq] at hp
        subst hp
        cases ps' <;> simp_all

/-! ## Expect -/

theorem EXPECT_val : http1.field.EXPECT.val = 5 := by simp [http1.field.EXPECT]

theorem lower_Expect : lowerBytes (str "Expect") = str "expect" := by decide +kernel

theorem knownRef_expect (nm : Bytes) :
    (Http1Bridge.Field.knownRef nm).val = 5 ↔ ciEq nm (str "Expect") = true := by
  rw [knownRef_val, ciEq, lower_Expect, beq_iff_eq]
  generalize lowerBytes nm = l
  split_ifs <;> first | (subst_vars; decide +kernel) | simp_all

/-- An expectation the scanner flags as not 100-continue is one. -/
theorem each2_exp_false {es : List Bytes} {bs : List Bool} (h : Each2 Fields.Exp es bs) :
    false ∈ bs → ∃ e ∈ es, ciEq e (str "100-continue") = false := by
  induction h with
  | nil =>
    intro hb
    cases hb
  | @cons e b es bs hab _ ih =>
    intro hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨e, List.mem_cons_self .., hab.2.symm⟩
    · obtain ⟨e', he', hc⟩ := ih hb'
      exact ⟨e', List.mem_cons_of_mem _ he', hc⟩

/-- RFC 9110 10.1.1, 5.3: over a field section the strict recipient accepts,
`field::expect` at the section's first Expect line finds the field valid
exactly when it is absent or its combined value is a list of expectations
(`Expect = #expectation`), finds 100-continue exactly when the spec's
`hasExpect100` holds of the fields, and finds another member exactly when
`hasOtherExpectation` holds (the member a server MAY answer with 417). -/
theorem expect_recv (sec : Slice U8) (rows : Slice http1.lines.Row) (count : Usize)
    (ch : Choices) (hch : StrictLines ch) (afterStart : Bool) (fls : List Bytes)
    (hlen : count.val ≤ rows.val.length) (hsmall : count.val < 2 ^ 32)
    (hn : fls.length = count.val)
    (hrows : ∀ k, k < count.val → ∃ row, rows.val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ sec.val.length ∧ row.next.val = 0 ∧
      fls[k]? = some (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)) ∧
      row.clean = (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x)) :
    ∃ (out : http1.head.Section) (rows' : Slice http1.lines.Row) (fi : Usize),
      http1.head.field_section sec rows count = ok (out, rows') ∧
      http1.head.first_of out http1.field.EXPECT = ok fi ∧
      ∀ (fs : List Field), RecvFieldSection ch afterStart false fls fs →
        ∃ ex, http1.field.expect sec rows' fi false = ok ex ∧
          (ex.valid = true ↔ (combinedValue fs (str "Expect") = none ∨
            ∃ v es, combinedValue fs (str "Expect") = some v ∧ RecipientList expectation v es)) ∧
          (ex.continue_100 = true ↔ hasExpect100 fs) ∧
          (ex.other = true ↔ hasOtherExpectation fs) := by
  obtain ⟨out, rows', s, r, hsec, hsi, hra, hfs⟩ :=
    section_spec sec rows count ch hch afterStart fls hlen hsmall hn hrows
  obtain ⟨fi, hfi, hfiv⟩ := first_cast out http1.field.EXPECT
  refine ⟨out, rows', fi, hsec, hfi, ?_⟩
  intro fs hrecv
  obtain ⟨hlen', hl, -⟩ := hfs fs hrecv
  rw [← hlen'] at hsi hra
  obtain ⟨-, hz, hj, -⟩ := section_known sec rows rows' s r out fs hsi hra hl 5
    (str "Expect") (by decide) (by decide) knownRef_expect
  rw [EXPECT_val] at hfiv
  have hjo : Http1Bridge.Field.JoinedOpt sec rows' fi.val (combinedValue fs (str "Expect")) := by
    cases hc : combinedValue fs (str "Expect") with
    | none => exact hfiv.trans (hz.mpr hc)
    | some v => rw [hfiv]; exact hj v hc
  obtain ⟨ex, hex, hc100⟩ := Http1Bridge.Field.expect_recipient sec rows' fi fs hjo
  have hspec := Http1Bridge.Field.expect_spec sec rows' fi _ hjo false
  refine ⟨ex, hex, ?_, by rw [hc100]; exact hasExpect100B_iff fs, ?_⟩
  swap
  · rw [hspec, ok.injEq] at hex
    subst hex
    cases hc : combinedValue fs (str "Expect") with
    | none =>
      show false = true ↔ _
      constructor
      · intro h
        cases h
      · rintro ⟨v, es, h, -⟩
        rw [hc] at h
        cases h
    | some v =>
      simp only [Option.map_some, Http1Bridge.Field.listOf, Bool.false_eq_true, ite_false]
      cases hr : recipientList scanExpectation v with
      | none =>
        show false = true ↔ _
        constructor
        · intro h
          cases h
        · rintro ⟨v', es, h, hRL, -⟩
          rw [hc] at h
          cases h
          have hmem := Fields.list_mem hRL
          rw [← Fields.exp_lang] at hRL
          have := Fields.recipientListGo_complete Fields.scanExpectation_ok _ _ (Nat.lt_succ_self _)
            es _ hRL (Fields.each2_exp es hmem)
          rw [recipientList] at hr
          rw [hr] at this
          cases this
      | some bs =>
        show bs.contains false = true ↔ _
        constructor
        · intro h
          rw [recipientList] at hr
          obtain ⟨raws, hRL, hE⟩ := Fields.recipientListGo_sound Fields.scanExpectation_ok _ _ _ hr
          rw [Fields.exp_lang] at hRL
          exact ⟨v, raws, hc, hRL, each2_exp_false hE (by simpa using h)⟩
        · rintro ⟨v', es, h, hRL, e, he, hce⟩
          rw [hc] at h
          cases h
          have hmem := Fields.list_mem hRL
          rw [← Fields.exp_lang] at hRL
          have hr2 := Fields.recipientListGo_complete Fields.scanExpectation_ok _ _
            (Nat.lt_succ_self _) es _ hRL (Fields.each2_exp es hmem)
          rw [recipientList] at hr
          rw [hr] at hr2
          have hb := Option.some.inj hr2
          subst hb
          simp only [List.contains_eq_mem, List.mem_map, decide_eq_true_eq]
          exact ⟨e, he, hce⟩
  rw [hspec, ok.injEq] at hex
  subst hex
  cases hc : combinedValue fs (str "Expect") with
  | none => simp
  | some v =>
    simp only [Option.map_some, Http1Bridge.Field.listOf, Bool.false_eq_true, ite_false,
      Option.some.injEq, reduceCtorEq, false_or, exists_and_left, exists_eq_left']
    cases hr : recipientList scanExpectation v with
    | none =>
      simp only [Bool.false_eq_true, false_iff, not_exists]
      intro es hRL
      have hmem := Fields.list_mem hRL
      rw [← Fields.exp_lang] at hRL
      have := Fields.recipientListGo_complete Fields.scanExpectation_ok _ _ (Nat.lt_succ_self _)
        es _ hRL (Fields.each2_exp es hmem)
      rw [recipientList] at hr
      rw [hr] at this
      cases this
    | some bs =>
      simp only [true_iff]
      rw [recipientList] at hr
      obtain ⟨raws, hRL, -⟩ := Fields.recipientListGo_sound Fields.scanExpectation_ok _ _ _ hr
      rw [Fields.exp_lang] at hRL
      exact ⟨raws, hRL⟩

end Http1Rfc
