import RfcAcceptance
import Http1RfcRefute
import Http1RfcEncodeWitness
import Http1RfcFieldWitness
import Http1RfcHeadWitness
import Http1RfcFoldWitness
import Http1RfcBodyWitness
import Http1RfcRequestLine
import Http1RfcH16
import Http1RfcScheme
import Http1RfcClass
import Http1RfcSendBodyWitness
import Http1RfcSendFullWitness
import Http1DecoderRequestRfc
import Http1DecoderResponseRfc

/-! # HTTP/1.1: the RFC acceptance test

The top theorems of `protocols/http1/verification`, each checked by
`#rfc_acceptance` against `rfc/http1` (`Http1ProtoSpec`): the witness that
meets its hypotheses (from `Http1RfcChunkWitness`, `Http1RfcStartWitness`,
`Http1RfcEncodeWitness`), and the refutation with one translated function
broken (`Http1RfcRefute`, `Http1RfcEncodeWitness`). `#rfc_coverage` lists
the rules of `Http1ProtoSpec` the codec is responsible for, each with its
theorem or "not covered". -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec Http1Rfc

/-! ## The chunk-size line (RFC 9112 7.1, 7.1.1, 2.2) -/

#rfc_acceptance chunk_line_bytes_decode
  (witness := by
    obtain ⟨s, hs, s1, h1, hn⟩ := Witness.zeroLine_read 16#u64
    exact ⟨strictChoices, 16#u64, s, s1, _, hs, Witness.zeroLine, h1, _, hn, trivial⟩)
  (mutant http1.chunk_line.ChunkLine.Insts.Fictionet_codecMachineSourceResultFedChunkSizeChunkLineError.next :=
    fun s => ok (some (.Ok (.Last (.Exact 0#u64))), s))
  (refutes := fun claim => Witness.decode_refuted claim)
  (pin := 12771468675814636682)

#rfc_acceptance chunk_line_bytes_refuse
  (witness := by
    obtain ⟨s, hs, s1, h1, hn⟩ := Witness.notLine_read 16#u64
    exact ⟨strictChoices, 16#u64, s, s1, _, hs, Witness.notLine, h1, _, hn, trivial⟩)
  (mutant http1.chunk_line.ChunkLine.Insts.Fictionet_codecMachineSourceResultFedChunkSizeChunkLineError.next :=
    fun s => ok (some (.Err .Malformed), s))
  (refutes := fun claim => Witness.refuse_refuted claim)
  (pin := 9383895139922885206)

#rfc_acceptance chunk_line_bytes_complete
  (witness := by
    obtain ⟨s, hs, -⟩ := Witness.fresh 16#u64
    obtain ⟨h1, h2, h3, h4⟩ := Witness.zeroLine_rfc
    exact ⟨strictChoices, 16#u64, s, hs, Witness.zeroLine, _, _, _, _, _, h1, h2, h3, h4, trivial⟩)
  (mutant http1.chunk_line.ChunkLine.Insts.Fictionet_codecMachineSourceResultFedChunkSizeChunkLineError.next :=
    fun s => ok (none, s))
  (refutes := fun claim => Witness.complete_refuted claim)
  (pin := 543183675170287737)

#rfc_acceptance chunk_size_line_encode
  (witness := by
    obtain ⟨len, out', h⟩ := Witness.room_writes
    exact ⟨Witness.room, 0#u64, len, out', h, trivial⟩)
  (mutant http1.encoder.chunk_size_line := fun out _ => ok (some 0#usize, out))
  (refutes := fun claim => Witness.encode_refuted claim)
  (pin := 1158907595563855981)

#rfc_acceptance chunk_size_line_last
  (witness := by
    obtain ⟨len, out', h⟩ := Witness.room_writes
    exact ⟨Witness.room, len, out', h, trivial⟩)
  (mutant http1.encoder.chunk_size_line := fun out _ => ok (some 0#usize, out))
  (refutes := fun claim => Witness.last_refuted claim)
  (pin := 5361316065928575349)

#rfc_acceptance chunk_size_line_bytes_round_trip
  (witness := by
    obtain ⟨len, out', h⟩ := Witness.room_writes
    obtain ⟨s, hs, -⟩ := Witness.fresh 16#u64
    exact ⟨Witness.room, 0#u64, len, out', h, strictChoices, 16#u64, s, hs,
      out'.val.take len.val, List.prefix_refl _, trivial⟩)
  (mutant http1.chunk_line.ChunkLine.Insts.Fictionet_codecMachineSourceResultFedChunkSizeChunkLineError.next :=
    fun s => ok (none, s))
  (refutes := fun claim => Witness.round_trip_refuted claim)
  (pin := 16518833460220590657)

/-! ## Start-lines and field grammars (RFC 9112 3, 4; RFC 9110 7.2, 7.8, 8.3.1) -/

#rfc_acceptance request_line_rfc
  (witness := ⟨Witness.getLine, false, trivial⟩)
  (mutant http1.start.request_line := fun l c => do
    let r ← http1.start.request_line l c
    ok { r with valid := !r.valid })
  (refutes := fun claim => Witness.request_line_refuted claim)
  (pin := 2050625548377431219)

#rfc_acceptance request_line_recv
  (witness := ⟨Witness.getLine, false, strictChoices, by decide, by decide, trivial⟩)
  (mutant http1.start.request_line := fun l c => do
    let r ← http1.start.request_line l c
    ok { r with valid := !r.valid })
  (refutes := fun claim => Witness.request_line_recv_refuted claim)
  (pin := 9866505778384354194)

#rfc_acceptance status_line_recv
  (witness := ⟨Witness.okLine, true, Witness.okLine_clean, strictChoices, by decide, by decide,
    trivial⟩)
  (mutant http1.start.status_line := fun _ _ => ok none)
  (refutes := fun claim => Witness.status_line_recv_refuted claim)
  (pin := 4845336653165198510)

#rfc_acceptance status_line_rfc
  (witness := ⟨Witness.okLine, true, Witness.okLine_clean, trivial⟩)
  (mutant http1.start.status_line := fun _ _ => ok none)
  (refutes := fun claim => Witness.status_line_refuted claim)
  (pin := 12635488929636464118)

#rfc_acceptance host_value_rfc
  (witness := ⟨Witness.hostA, 0#usize, 1#usize, by decide,
    by rw [Witness.hostA, Witness.slice_val]; decide, trivial⟩)
  (mutant http1.uri.host_value := fun _ _ _ => ok false)
  (refutes := fun claim => Witness.host_value_refuted claim)
  (pin := 12953919673409494974)

#rfc_acceptance content_range_rfc
  (witness := ⟨Witness.rangeB, trivial⟩)
  (mutant http1.send.content_range := fun _ => ok false)
  (refutes := fun claim => by
    obtain ⟨b, hb, hiff⟩ := claim Witness.rangeB
    simp only [ok.injEq] at hb
    subst hb
    have := hiff.mpr Witness.rangeB_valid
    cases this)
  (pin := 17655262747365908117)

#rfc_acceptance connect_port_rfc
  (witness := ⟨Witness.port80, 0#usize, 2#usize, by decide, Witness.port80_bound,
    Witness.port80_digits, trivial⟩)
  (mutant http1.uri.connect_port := fun _ _ _ => ok false)
  (refutes := fun claim => by
    obtain ⟨b, hb, hiff⟩ := claim Witness.port80 0#usize 2#usize (by decide) Witness.port80_bound
      Witness.port80_digits
    simp only [ok.injEq] at hb
    subst hb
    have := hiff.mpr Witness.port80_valid
    cases this)
  (pin := 17416113186109725133)

#rfc_acceptance port_rfc
  (witness := ⟨Witness.port80, 0#usize, trivial⟩)
  (mutant http1.uri.port := fun _ _ => ok 0#usize)
  (refutes := fun claim => by
    obtain ⟨e, he, hiff⟩ := claim Witness.port80 0#usize
    simp only [ok.injEq] at he
    subst he
    exact absurd ((hiff 2 (by decide) Witness.port80_bound).mp
      ((port_iff_digits _).mpr Witness.port80_digits)) (by decide))
  (pin := 3071577387160711168)

#rfc_acceptance media_type_rfc
  (witness := ⟨Witness.textPlain, trivial⟩)
  (mutant http1.send.media_type := fun _ => ok false)
  (refutes := fun claim => Witness.media_type_refuted claim)
  (pin := 6301291340013453486)

#rfc_acceptance protocol_matches_rfc
  (witness := ⟨Witness.h2, Witness.h2, Witness.h2_protocol, Witness.h2_protocol, trivial⟩)
  (mutant http1.send.protocol_matches := fun _ _ => ok false)
  (refutes := fun claim => Witness.protocol_matches_refuted claim)
  (pin := 3613134424323390702)

/-! ## The encoder's head (RFC 9112 4, 5; RFC 9110 5.6.3) -/

#rfc_acceptance status_line_encode
  (witness := by
    obtain ⟨e, hst, e', o, h, -⟩ := Witness.writes_status
    exact ⟨http1.send.Known, 4#usize, Witness.KnownInst, e, hst, Witness.room64, Witness.v11,
      200#u16, Witness.reasonOK, ⟨rfl, Or.inl rfl⟩, by decide, e', o, h, trivial⟩)
  (mutant http1.encoder.Encoder.status_line := fun _ e out _ _ _ =>
    ok (.Ok (), { e with filled := 0#usize }, out))
  (refutes := fun claim => Witness.status_line_encode_refuted claim)
  (pin := 16452578947914790054)

#rfc_acceptance field_encode
  (witness := by
    obtain ⟨e, hst, out, e', o, h⟩ := Witness.writes_field
    exact ⟨http1.send.Known, 4#usize, Witness.KnownInst, e, Or.inl hst, out, Witness.hostA,
      Witness.valueB, e', o, h, trivial⟩)
  (mutant http1.encoder.Encoder.field := fun _ e out _ _ => ok (.Ok (), e, out))
  (refutes := fun claim => Witness.field_encode_refuted claim)
  (pin := 14992520348068619768)

/-! ## The body the encoder sends (RFC 9112 7.1; RFC 9110 2.3) -/

#rfc_acceptance chunked_send_encode
  (witness := by
    obtain ⟨e0, e', o, w, hst, hl, hf, hidle⟩ := Witness.chunked_finish
    exact ⟨http1.send.Known, 4#usize, Witness.KnownInst, ⟨64, 64, 16, 64, 64, 0, 0⟩, e0, hst,
      by rw [hl]; exact ⟨rfl, rfl⟩, [(e', Witness.room64, o, o.val.take w.val, [], none)],
      fun x hx => by
        simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
          List.mem_singleton] at hx
        subst hx
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨w, hf, rfl, rfl, rfl⟩))),
      fun y hy => by simp at hy, hidle, trivial⟩)
  (mutant http1.encoder.Encoder.finish := fun _ e out =>
    ok (.Ok 0#usize, { e with state := .Idle }, out))
  (refutes := fun claim => by
    obtain ⟨e0, hst, -, hl⟩ := Witness.chunked_encoder
    obtain ⟨cb, hcs, -⟩ := claim Witness.KnownInst ⟨64, 64, 16, 64, 64, 0, 0⟩ e0 hst
      (by rw [hl]; exact ⟨rfl, rfl⟩)
      [({ e0 with state := .Idle }, Witness.room64, Witness.room64, [], [], none)]
      (fun x hx => by
        simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
          List.mem_singleton] at hx
        subst hx
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0#usize, rfl, rfl, rfl, rfl⟩))))
      (fun y hy => by simp at hy) rfl
    obtain ⟨parts, last, tlines, hs, -⟩ := hcs
    have := congrArg List.length hs
    simp [CRLF] at this)
  (pin := 1307014097402781161)

#rfc_acceptance send_body_encode
  (witness := by
    obtain ⟨e0, e1, o1, hl, hs, -, w, eb, ob, hh⟩ := Witness.head_200
    exact ⟨http1.send.Known, 4#usize, Witness.KnownInst, ⟨64, 64, 16, 64, 64, 0, 0⟩, e0, e1,
      Witness.room64, o1, by rw [hl]; exact ⟨rfl, rfl⟩,
      Or.inr ⟨Witness.v11, 200#u16, Witness.reasonOK, hs⟩, [], (fun x hx => by simp at hx),
      .Response Witness.ctxGET, .UntilClose, w, eb, ob, hh, Or.inr (Or.inr (Or.inl rfl)), [],
      (fun x hx => by simp at hx), (fun y hy => by simp at hy), (fun h => by cases h), trivial⟩)
  (mutant http1.encoder.Encoder.head := fun _ e out _ _ =>
    ok (.Ok 0#usize, { e with state := .Chunked }, out))
  (refutes := fun claim => by
    obtain ⟨e0, e1, o1, hl, hs, hn, -⟩ := Witness.head_200
    obtain ⟨w, o, hf, ht⟩ := Witness.finish_chunked { e1 with state := .Chunked } rfl hn
    obtain ⟨codings, hsb⟩ := claim Witness.KnownInst ⟨64, 64, 16, 64, 64, 0, 0⟩ e0 e1 Witness.room64
      o1 (by rw [hl]; exact ⟨rfl, rfl⟩) (Or.inr ⟨Witness.v11, 200#u16, Witness.reasonOK, hs⟩) []
      (fun x hx => by simp at hx) (.Response Witness.ctxGET) .UntilClose 0#usize
      { e1 with state := .Chunked } o1 rfl (Or.inr (Or.inr (Or.inl rfl)))
      [({ { e1 with state := .Chunked } with state := .Idle }, Witness.room64, o, o.val.take w.val,
        [], none)]
      (fun x hx => by
        simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
          List.mem_singleton] at hx
        subst hx
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨w, hf, rfl, rfl, rfl⟩))))
      (fun y hy => by simp at hy) (fun h => by cases h)
    unfold SendBody at hsb
    simp only [List.map_nil, List.map_cons, List.flatten_cons, List.flatten_nil, List.append_nil,
      ht, show combinedValue [] (str "Transfer-Encoding") = none from rfl] at hsb
    simp at hsb)
  (pin := 9441108743499243579)

/-! ## Field lines and field sections (RFC 9112 5, 5.2, 2.2; RFC 9110 5.5) -/

#rfc_acceptance field_line_recv
  (witness := ⟨Witness.lineAB, Witness.rowAB, strictChoices, rfl, rfl, Witness.lineAB_bounds.1,
    Witness.lineAB_bounds.2, Witness.lineAB_clean, trivial⟩)
  (mutant http1.field.field_line := fun _ r => ok (.Bad, r))
  (refutes := fun claim => Witness.field_line_refuted claim)
  (pin := 5416023971879050075)

#rfc_acceptance field_section_recv
  (witness := ⟨Witness.lineAB, Witness.rowsAB, 1#usize, strictChoices, Witness.strict_lines, true,
    [Witness.octetsAB], Witness.rowsAB_length, by decide, rfl, Witness.rowsAB_rows, trivial⟩)
  (mutant http1.head.field_section := fun _ rows _ =>
    ok ({ http1.head.Section.EMPTY with bad := true }, rows))
  (refutes := fun claim => by
    obtain ⟨out, rows', h, hiff, -⟩ := claim Witness.lineAB Witness.rowsAB 1#usize strictChoices
      Witness.strict_lines true [Witness.octetsAB] Witness.rowsAB_length (by decide) rfl
      Witness.rowsAB_rows
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have := hiff.mpr ⟨_, Witness.sectionAB⟩
    simp at this)
  (pin := 14666374461007393333)

#rfc_acceptance field_section_fold_recv
  (witness := ⟨Witness.foldSec, Witness.foldRows, 2#usize, strictChoices, Witness.strict_lines,
    true, Witness.foldLines, Witness.foldRows_length, by decide, rfl, Witness.foldRows_rows,
    Witness.foldRows_apart, Witness.foldSec_big, trivial⟩)
  (mutant http1.head.unfold := fun bytes rows count => ok (count, bytes, rows))
  (refutes := fun claim => by
    obtain ⟨kept, sec', rows', out, rows'', hu, hsec, hiff, -⟩ := claim Witness.foldSec
      Witness.foldRows 2#usize strictChoices Witness.strict_lines true Witness.foldLines
      Witness.foldRows_length (by decide) rfl Witness.foldRows_rows Witness.foldRows_apart
      Witness.foldSec_big
    simp only [ok.injEq, Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl, rfl⟩ := hu
    obtain ⟨out2, rows2, hsec2, hiff2, -⟩ := field_section_recv Witness.foldSec Witness.foldRows
      2#usize strictChoices Witness.strict_lines true Witness.foldLines Witness.foldRows_length
      (by decide) rfl (fun k hk => by
        obtain ⟨r, h1, h2, h3, -, -, h6, h7⟩ := Witness.foldRows_rows k hk
        exact ⟨r, h1, h2, h3.le, h6, h7⟩)
    rw [hsec] at hsec2
    simp only [ok.injEq, Prod.mk.injEq] at hsec2
    obtain ⟨rfl, -⟩ := hsec2
    obtain ⟨fs, hfs⟩ := hiff2.mp (hiff.mpr ⟨_, Witness.foldSection⟩)
    exact Witness.foldLines_strict fs hfs)
  (pin := 4307365828198957207)

/-! ## The fields framing and routing depend on (RFC 9112 6.1, 3.2; RFC 9110 5.3, 7.2, 7.6.1, 7.8) -/

#rfc_acceptance transfer_encoding_recv
  (witness := ⟨Witness.teSec, Witness.teRows, 1#usize, strictChoices, Witness.strict_lines, true,
    [Witness.spec Witness.teL], Witness.oneRows_length _, by decide, rfl,
    Witness.one_rows Witness.teL Witness.teL_len 25#u32 (by simp [Witness.teL]),
    Witness.one_fit Witness.teL (by simp [Witness.teL]), trivial⟩)
  (mutant http1.field.transfer_encoding := fun _ _ _ _ => ok Witness.noCodings)
  (refutes := fun claim => by
    obtain ⟨out, rows', te, -, -, hall⟩ := claim Witness.teSec Witness.teRows 1#usize strictChoices
      Witness.strict_lines true [Witness.spec Witness.teL] (Witness.oneRows_length _) (by decide) rfl
      (Witness.one_rows Witness.teL Witness.teL_len 25#u32 (by simp [Witness.teL]))
      (Witness.one_fit Witness.teL (by simp [Witness.teL]))
    obtain ⟨-, hv⟩ := hall Witness.teFields Witness.te_section
    obtain ⟨found, hf, hiff, -⟩ := hv _ Witness.te_combined
    simp only [ok.injEq] at hf
    subst hf
    exact absurd (hiff.mpr Witness.te_value) (by simp [Witness.noCodings]))
  (pin := 12939281659524081485)

#rfc_acceptance host_ok_recv
  (witness := ⟨Witness.hostSec, Witness.hostRows, 1#usize, strictChoices, Witness.strict_lines, true,
    [Witness.spec Witness.hostL], Witness.oneRows_length _, by decide, rfl,
    Witness.one_rows Witness.hostL Witness.hostL_len 6#u32 (by simp [Witness.hostL]),
    ⟨1#u8, 1#u8⟩, trivial⟩)
  (mutant http1.head.host_ok := fun _ _ _ _ => ok false)
  (refutes := fun claim => by
    obtain ⟨out, rows', -, hall⟩ := claim Witness.hostSec Witness.hostRows 1#usize strictChoices
      Witness.strict_lines true [Witness.spec Witness.hostL] (Witness.oneRows_length _) (by decide)
      rfl (Witness.one_rows Witness.hostL Witness.hostL_len 6#u32 (by simp [Witness.hostL]))
      ⟨1#u8, 1#u8⟩
    obtain ⟨b, hb, hiff⟩ := hall _ Witness.host_section
    simp only [ok.injEq] at hb
    subst hb
    exact absurd (hiff.mpr Witness.host_ok_11) (by simp))
  (pin := 13078847114712643571)

#rfc_acceptance connection_recv
  (witness := ⟨Witness.abSec, Witness.abRows, 1#usize, strictChoices, Witness.strict_lines, true,
    [Witness.spec Witness.abL], Witness.oneRows_length _, by decide, rfl,
    Witness.one_rows Witness.abL Witness.abL_len 3#u32 (by simp [Witness.abL]), trivial⟩)
  (mutant http1.field.connection := fun _ _ _ _ =>
    ok { valid := false, close := false, keep_alive := false, upgrade := false })
  (refutes := fun claim => by
    obtain ⟨out, rows', fi, -, -, hall⟩ := claim Witness.abSec Witness.abRows 1#usize strictChoices
      Witness.strict_lines true [Witness.spec Witness.abL] (Witness.oneRows_length _) (by decide)
      rfl (Witness.one_rows Witness.abL Witness.abL_len 3#u32 (by simp [Witness.abL]))
    obtain ⟨cn, hcn, hv, -⟩ := hall _ Witness.ab_section
    simp only [ok.injEq] at hcn
    subst hcn
    exact absurd (hv.mpr (Or.inl Witness.ab_no_connection)) (by simp))
  (pin := 9126303287053746922)

#rfc_acceptance upgrade_recv
  (witness := ⟨Witness.upSec, Witness.upRows, 1#usize, strictChoices, Witness.strict_lines, true,
    [Witness.spec Witness.upL], Witness.oneRows_length _, by decide, rfl,
    Witness.one_rows Witness.upL Witness.upL_len 10#u32 (by simp [Witness.upL]),
    Witness.one_fit Witness.upL (by simp [Witness.upL]), trivial⟩)
  (mutant http1.field.upgrade := fun _ _ _ => ok false)
  (refutes := fun claim => by
    obtain ⟨out, rows', fi, -, -, hall⟩ := claim Witness.upSec Witness.upRows 1#usize strictChoices
      Witness.strict_lines true [Witness.spec Witness.upL] (Witness.oneRows_length _) (by decide)
      rfl (Witness.one_rows Witness.upL Witness.upL_len 10#u32 (by simp [Witness.upL]))
      (Witness.one_fit Witness.upL (by simp [Witness.upL]))
    obtain ⟨b, hb, hiff⟩ := hall _ Witness.up_section
    simp only [ok.injEq] at hb
    subst hb
    exact absurd (hiff.mpr ⟨_, _, Witness.up_combined, Witness.up_value, by simp⟩) (by simp))
  (pin := 10054445610298223873)

#rfc_acceptance expect_recv
  (witness := ⟨Witness.abSec, Witness.abRows, 1#usize, strictChoices, Witness.strict_lines, true,
    [Witness.spec Witness.abL], Witness.oneRows_length _, by decide, rfl,
    Witness.one_rows Witness.abL Witness.abL_len 3#u32 (by simp [Witness.abL]), trivial⟩)
  (mutant http1.field.expect := fun _ _ _ _ =>
    ok { valid := false, continue_100 := false, other := false })
  (refutes := fun claim => by
    obtain ⟨out, rows', fi, -, -, hall⟩ := claim Witness.abSec Witness.abRows 1#usize strictChoices
      Witness.strict_lines true [Witness.spec Witness.abL] (Witness.oneRows_length _) (by decide)
      rfl (Witness.one_rows Witness.abL Witness.abL_len 3#u32 (by simp [Witness.abL]))
    obtain ⟨ex, hex, hv, -⟩ := hall _ Witness.ab_section
    simp only [ok.injEq] at hex
    subst hex
    exact absurd (hv.mpr (Or.inl Witness.ab_no_expect)) (by simp))
  (pin := 15976727497303638029)

#rfc_acceptance content_length_recv
  (witness := ⟨Witness.abSec, Witness.abRows, 1#usize, strictChoices, Witness.strict_lines, rfl, true,
    [Witness.spec Witness.abL], Witness.oneRows_length _, by decide, rfl,
    Witness.one_rows Witness.abL Witness.abL_len 3#u32 (by simp [Witness.abL]),
    Witness.one_fit Witness.abL (by simp [Witness.abL]), 65536#u64, trivial⟩)
  (mutant http1.field.content_length := fun _ _ _ _ => ok .Invalid)
  (refutes := fun claim => by
    obtain ⟨out, rows', cl, -, -, hall⟩ := claim Witness.abSec Witness.abRows 1#usize strictChoices
      Witness.strict_lines rfl true [Witness.spec Witness.abL] (Witness.oneRows_length _)
      (by decide) rfl (Witness.one_rows Witness.abL Witness.abL_len 3#u32 (by simp [Witness.abL]))
      (Witness.one_fit Witness.abL (by simp [Witness.abL])) 65536#u64
    obtain ⟨r, hr, hm⟩ := hall _ Witness.ab_section
    simp only [ok.injEq] at hr
    subst hr
    unfold ContentLength at hm
    rw [Witness.ab_no_cl] at hm
    cases hm)
  (pin := 1007920335056605632)

#rfc_acceptance framing_recv
  (witness := ⟨Witness.abSec, Witness.abRows, 1#usize, strictChoices, Witness.strict_lines, rfl, rfl,
    rfl, true, [Witness.spec Witness.abL], Witness.oneRows_length _, by decide, rfl,
    Witness.one_rows Witness.abL Witness.abL_len 3#u32 (by simp [Witness.abL]),
    Witness.one_fit Witness.abL (by simp [Witness.abL]), 65536#u64, true, [], 200,
    (fun h => by cases h), trivial⟩)
  (mutant http1.head.framing := fun _ _ _ _ _ _ => ok Witness.badFramed)
  (refutes := fun claim => by
    obtain ⟨out, rows', -, hall⟩ := claim Witness.abSec Witness.abRows 1#usize strictChoices
      Witness.strict_lines rfl rfl rfl true [Witness.spec Witness.abL] (Witness.oneRows_length _)
      (by decide) rfl (Witness.one_rows Witness.abL Witness.abL_len 3#u32 (by simp [Witness.abL]))
      (Witness.one_fit Witness.abL (by simp [Witness.abL])) 65536#u64 true [] 200
      (fun h => by cases h)
    obtain ⟨framed, hf, hagree⟩ := hall _ Witness.ab_section
    simp only [ok.injEq] at hf
    subst hf
    have := hagree _ ((Ref.framingF_iff _ _ _).mpr Witness.ab_framing.symm)
    simp [Witness.badFramed] at this)
  (pin := 11124789123548996738)

#rfc_acceptance response_framing_recv
  (witness := ⟨Witness.abSec, Witness.abRows, 1#usize, strictChoices, Witness.strict_lines, rfl, rfl,
    rfl, true, [Witness.spec Witness.abL], Witness.oneRows_length _, by decide, rfl,
    Witness.one_rows Witness.abL Witness.abL_len 3#u32 (by simp [Witness.abL]),
    Witness.one_fit Witness.abL (by simp [Witness.abL]), 65536#u64, Witness.noMethod, 204#u16,
    trivial⟩)
  (mutant http1.head.bodiless := fun _ _ => ok none)
  (refutes := fun claim => by
    obtain ⟨out, rows', hsec, hall⟩ := claim Witness.abSec Witness.abRows 1#usize strictChoices
      Witness.strict_lines rfl rfl rfl true [Witness.spec Witness.abL] (Witness.oneRows_length _)
      (by decide) rfl (Witness.one_rows Witness.abL Witness.abL_len 3#u32 (by simp [Witness.abL]))
      (Witness.one_fit Witness.abL (by simp [Witness.abL])) 65536#u64 Witness.noMethod 204#u16
    obtain ⟨a, -, h⟩ := hall _ Witness.ab_section
    rcases h with ⟨k, hk, -⟩ | ⟨-, framed, hf, hag⟩
    · simp at hk
    · obtain ⟨hk1, hk2⟩ := Witness.ab_response_kind out rows' hsec framed hf
      have := hag _ Witness.no_content_framing
      rw [hk1] at this
      simp [hk2] at this)
  (pin := 3263788667067367400)

#rfc_acceptance persists_recv
  (witness := ⟨Witness.abSec, Witness.abRows, 1#usize, Witness.keepChoices, Witness.keep_lines, rfl,
    true, [Witness.spec Witness.abL], Witness.oneRows_length _, by decide, rfl,
    Witness.one_rows Witness.abL Witness.abL_len 3#u32 (by simp [Witness.abL]), ⟨1#u8, 1#u8⟩,
    trivial⟩)
  (mutant http1.head.persists := fun _ _ => ok false)
  (refutes := fun claim => by
    obtain ⟨out, rows', fi, -, -, hall⟩ := claim Witness.abSec Witness.abRows 1#usize
      Witness.keepChoices Witness.keep_lines rfl true [Witness.spec Witness.abL]
      (Witness.oneRows_length _) (by decide) rfl
      (Witness.one_rows Witness.abL Witness.abL_len 3#u32 (by simp [Witness.abL])) ⟨1#u8, 1#u8⟩
    obtain ⟨cn, b, -, hb, hiff⟩ := hall _ Witness.ab_section_keep
    simp only [ok.injEq] at hb
    subst hb
    exact absurd (hiff.mpr Witness.ab_persists) (by simp))
  (pin := 13405217084695644461)

/-! ## Chunk extensions, and closing after a response (RFC 9112 7.1.1, 6.1, 9.3) -/

#rfc_acceptance chunk_ext_rfc
  (witness := by
    obtain ⟨s, hs, -⟩ := Witness.fresh 16#u64
    exact ⟨strictChoices, 16#u64, s, hs, [49], [bSemi, 97], Witness.ext_hex, Witness.ext_head,
      by decide, by decide, Witness.extL, Witness.extL_map, trivial⟩)
  (mutant http1.chunk_line.ChunkLine.Insts.Fictionet_codecMachineSourceResultFedChunkSizeChunkLineError.next :=
    fun s => ok (some (.Err .Malformed), s))
  (refutes := fun claim => by
    obtain ⟨s, hs, -⟩ := Witness.fresh 16#u64
    obtain ⟨s1, s2, v, -, hn⟩ := (claim strictChoices 16#u64 s hs [49] [bSemi, 97] Witness.ext_hex
      Witness.ext_head (by decide) (by decide) Witness.extL Witness.extL_map).mpr Witness.ext_exts
    simp at hn)
  (pin := 2625653907295123522)

#rfc_acceptance close_required_recv
  (witness := ⟨Witness.abSec, Witness.abRows, 1#usize, Witness.keepChoices, Witness.keep_lines, rfl,
    true, [Witness.spec Witness.abL], Witness.oneRows_length _, by decide, rfl,
    Witness.one_rows Witness.abL Witness.abL_len 3#u32 (by simp [Witness.abL]),
    Witness.one_fit Witness.abL (by simp [Witness.abL]), Witness.v11Line, 0#usize,
    http1.head.RequestHead.EMPTY, trivial⟩)
  (mutant http1.head.request_facts := fun _ _ _ _ _ read => ok { read with close := true })
  (refutes := fun claim => by
    obtain ⟨out, rows', -, hall⟩ := claim Witness.abSec Witness.abRows 1#usize Witness.keepChoices
      Witness.keep_lines rfl true [Witness.spec Witness.abL] (Witness.oneRows_length _) (by decide)
      rfl (Witness.one_rows Witness.abL Witness.abL_len 3#u32 (by simp [Witness.abL]))
      (Witness.one_fit Witness.abL (by simp [Witness.abL])) Witness.v11Line 0#usize
      http1.head.RequestHead.EMPTY
    obtain ⟨read', hr, hiff⟩ := hall _ Witness.ab_section_keep
    simp only [ok.injEq] at hr
    subst hr
    exact Witness.ab_not_close (hiff.mp rfl))
  (pin := 16771688665558382485)

#rfc_acceptance request_line_fits_method
  (witness := by
    obtain ⟨r0, hr0, hv0, -⟩ := request_line_rfc Witness.getLine false
    exact ⟨Witness.getLine, false, r0, hr0, hv0.mpr Witness.getLine_valid, trivial⟩)
  (mutant http1.start.request_line := fun l c => do
    let r ← http1.start.request_line l c
    ok { r with target := { r.target with form := http1.start.Form.Authority } })
  (refutes := fun claim => Witness.fits_method_refuted claim)
  (pin := 6852421898518331818)

#rfc_acceptance request_line_version_valid
  (witness := by
    obtain ⟨r0, hr0, hv0, -⟩ := request_line_rfc Witness.getLine false
    exact ⟨Witness.getLine, false, r0, hr0, hv0.mpr Witness.getLine_valid, trivial⟩)
  (mutant http1.start.request_line := fun l c => do
    let r ← http1.start.request_line l c
    ok { r with version := { r.version with major := 10#u8 } })
  (refutes := fun claim => Witness.version_refuted claim)
  (pin := 7881785834030568612)
/-! ## The IPv6 pieces (RFC 3986 3.2.2: `h16 ":"`) -/

#rfc_acceptance Http1Rfc.H16.piece_h16c
  (witness := ⟨Http1Rfc.H16.aColon, trivial⟩)
  (mutant http1.uri.piece := fun _ _ => ok { «at» := 2#usize, count := 1#usize, compressed := false, «open» := false, done := false, refused := true })
  (refutes := fun claim => by
    obtain ⟨r, hr, hiff⟩ := claim Http1Rfc.H16.aColon
    simp only [ok.injEq] at hr
    subst hr
    exact absurd (hiff.mpr Http1Rfc.H16.aColon_h16c).1 (by decide))
  (pin := 6376799832653889315)

/-! ## The ABNF core rules DIGIT and HEXDIG (RFC 5234 B.1) -/

#rfc_acceptance digit_rfc
  (witness := ⟨0#u8, trivial⟩)
  (mutant http1.class.is_digit := fun _ => ok false)
  (refutes := fun claim => by
    have h := (claim 48#u8).mpr
      ((http1_oneOf_single Http1Spec.isDigit (UInt8.ofNat (48#u8).val)).mpr (by decide))
    simp at h)
  (pin := 2802423442745095395)

#rfc_acceptance hexdig_rfc
  (witness := ⟨0#u8, trivial⟩)
  (mutant http1.class.is_hex := fun _ => ok false)
  (refutes := fun claim => by
    have h := (claim 48#u8).mpr
      ((http1_oneOf_single Http1Spec.isHexdig (UInt8.ofNat (48#u8).val)).mpr (by decide))
    simp at h)
  (pin := 4265629975217781015)

/-! ## A whole response, over every cut of the stream (RFC 9112 2.1, 6, 7.1, 8, 9.8) -/

#rfc_acceptance Http1DecoderResponse.client_response_rfc_of
  (witness := by
    obtain ⟨d0, hd0⟩ := Http1DecoderResponse.Witness.client_ok
    obtain ⟨d, hd⟩ := Http1DecoderResponse.Witness.response_ok d0
    exact ⟨256#usize, 64#usize, Http1DecoderRequest.Witness.config, d0, d, hd0,
      Http1DecoderResponse.Witness.getM, _,
      Http1DecoderResponse.Witness.asked_ok, hd, by scalar_tac, Http1DecoderRequest.Witness.lim,
      Http1Spec.Ref.clientChoices, Http1Spec.Ref.clientChoices_strict, rfl, rfl, rfl, rfl, rfl,
      rfl, [Http1DecoderResponse.Witness.r204], by simp [Http1DecoderResponse.Witness.r204]; scalar_tac,
      .open, trivial⟩)
  (mutant http1.decoder.Decoder.step := fun d _ => ok (⟨0#usize, none, some .Close⟩, d))
  (refutes := fun claim => by
    obtain ⟨d0, hd0⟩ := Http1DecoderResponse.Witness.client_ok
    obtain ⟨d, hd⟩ := Http1DecoderResponse.Witness.response_ok d0
    have h := (claim Http1DecoderRequest.Witness.config d0 d hd0 Http1DecoderResponse.Witness.getM _
      Http1DecoderResponse.Witness.asked_ok hd (by scalar_tac) Http1DecoderRequest.Witness.lim
      Http1Spec.Ref.clientChoices Http1Spec.Ref.clientChoices_strict rfl rfl rfl rfl rfl rfl
      [Http1DecoderResponse.Witness.r204]
      (by simp [Http1DecoderResponse.Witness.r204]; scalar_tac) .open).2 _ d
      (Http1DecoderResponse.Witness.stop_run d)
    have hw : [Http1DecoderResponse.Witness.r204].flatten.map
        (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) =
          str "HTTP/1.1 204 No Content\r\n\r\n" := Http1DecoderResponse.Witness.r204_spec
    have hm : Http1DecoderResponse.Witness.getM.val.map
        (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) = str "GET" :=
      Http1DecoderResponse.Witness.getM_spec
    simp only [hw, hm] at h
    obtain ⟨resp', after', ⟨i, x, o, s, hi, hev, -⟩, -⟩ := h.2 _ _
      (Http1DecoderResponse.Witness.recv_204 .open) Http1DecoderResponse.Witness.within_204
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨-, rfl, -⟩ := hi
      cases hev
    · simp at hi)
  (pin := 14913622844467209759)

/-! ## Coverage of `Http1ProtoSpec`

The rules the codec is responsible for: what a recipient reads (the grammar
of each element, then the head, the body and the message), what it must
refuse, and what a sender generates.

The rules not covered yet, and what each needs:

* `HeadSplit`, `headDecodes`, `headFrames`: the head from the raw octets
  goes through `lines.rs`, whose bridge has only the scanner's start
  (`Http1BridgeLines.new_rel`); the field section from its rows on is
  covered (`field_section_recv` and the field theorems).
* `RecvChunk`, `RecvChunked`, `ChunkedBroken`, `ChunkExtReceived`,
  `ReadBody`: the chunked body is read by `decoder.rs` across segments;
  the chunk-size line is covered (`chunk_line_bytes_*`) and the decoder's
  single moves are bridged (`Http1BridgeDecoder`), with no theorem over a
  whole chunk, and the trailer section goes through `lines.rs`.
* `RecvRequest`, `RequestErrorAt`: a whole request, which needs the head and
  the body above. `RecvResponse` is covered for the client's decoder over
  every cut of the stream (`Http1DecoderResponse.client_response_rfc_of`).
* `ChunkStrict`, `ChunkedStrict`, `SendFields`, `RequestSendOk`,
  `ResponseSendOk`: a whole message as the encoder writes it; each field
  line (`field_encode`), the status-line, the chunk-size lines, the chunked
  body (`chunked_send_encode`, `ChunkedSend`) and the body after a head
  (`send_body_encode`, `SendBody`) are covered, and `send::known_field`, the
  check of `KnownFieldsGrammar` these require, has no proof yet.
* `TransferCodingParse`: the codec reads each transfer coding (name and
  parameters) only to decide whether the value is a list of them, how many
  there are, which are chunked, and whether a chunked or a compression coding
  has parameters (`transfer_encoding_recv`); it gives no coding's name or
  parameters, which stay in the field's octets.
* `ServerAllowed`, `ServerConforms`, `ClientAllowed`, `ClientConforms`: what
  a server or client does over a connection, which `engines/http1` decides,
  not this codec.

The other rules of `Http1ProtoSpec`, listed after those above, are not
covered either, for these reasons, group by group:

* ABNF building blocks (`lit`, `alt`, `cat`, `rep`, `star`, `opt`,
  `RWS`, `BWS` and the like): no rule of their own; the grammars the
  accepted theorems state are built from them.
* Parts of start-lines and URIs (`scheme`, `host`, `regName`, the IP
  address grammars, the paths, `query`, `Authority.Valid`, `AbsUri.Valid`,
  `AbsUri.httpHostOk`, `Target.Valid`, `reasonPhrase`): decided only inside
  `RequestLine.Valid`, `StatusLine.Valid` and `hostValue` (`request_line_rfc`,
  `status_line_rfc`, `host_value_rfc`). The readers of `uri.rs` for each
  part are bridged to this package's scanners, with no theorem stating one
  part against its rule alone, except `port` (`port_rfc`). `Target.fitsMethod`
  and `Version.Valid` have their own theorems (`request_line_fits_method`,
  `request_line_version_valid`).
* Value grammars: `QuotedString`, `TokenOrQuoted`, `parameter(s)`,
  `TransferParameter` and `TransferCodingParseB` are read only inside
  `TransferEncodingValue` and `RecipientList` (`transfer_encoding_recv`,
  `connection_recv`), `ChunkExtItem` and `ChunkExts` only inside
  `ChunkSizeLine` (`chunk_line_bytes_*`), with no theorem stating one alone.
  The codec has no
  reader of TE values (`TEValue`, `TEMemberParse(B)`, `Weight`, `QValue`,
  `hasTeTrailers`) and no reader or writer of Date (`HttpDateRecv`,
  `ImfFixdate`, `HttpDate.*`, `RefreshResponseDate`).
* What a sender generates (`SenderList`, `SenderTransferEncoding`,
  `KnownFieldsGrammar`, `NoForbiddenRepeats`, `ConnectionOptionsOk`,
  `SpareFields`, `Request/ResponseSendWith`,
  `Request/ResponseSendRecommended`, `upgradeList`, `acceptableCoding`): the
  checks in `send.rs` (`known_field`, `repeats`, `connection_options`) have
  no proof yet, as for `RequestSendOk`. Its check of Content-Range is covered
  (`content_range_rfc`).
* The head from raw octets and its size limits (`HeadSplitAny`, `LineEnd`,
  `headPart`, `RecvFieldSectionL`, `FieldLinesWithin`, `FieldLineTooLong`,
  `SectionWithin`, `ResponseWithin`, `ChunkedTrailerLines`,
  `ChunkedTrailerPart`, `RecvRequestWords`, `RecvRequestHead`,
  `respHeadDecodes`, `RecvFieldLineFraming`, `badRequestLineIn`,
  `headComplete`): these need the `lines.rs` scanner, as for `HeadSplit`.
* Server and client behaviour (error answers, where a request ends,
  persistence after errors, `hasObsFold` and the other `Inevitably` errors,
  what is delivered, status treatment, `Server*` and `Client*`): decided by
  `engines/http1` over a connection, not by this codec. -/

/-! ## The scheme reader (RFC 3986 3.1) -/

#rfc_acceptance scheme_rfc
  (witness := ⟨Http1Rfc.SchemeWitness.httpW, 0#usize, trivial⟩)
  (mutant http1.uri.scheme := fun _ frm => ok frm)
  (refutes := fun claim => by
    obtain ⟨r, hr, -, hmax⟩ := claim Http1Rfc.SchemeWitness.httpW 0#usize
    change ok (0#usize) = ok r at hr
    simp only [ok.injEq] at hr
    subst hr
    have h4 := hmax 4 (by decide)
      (by rw [Http1Rfc.SchemeWitness.httpW, Http1Rfc.SchemeWitness.slice_val]; decide)
      Http1Rfc.SchemeWitness.http_scheme
    simp at h4)
  (pin := 3876631935531555665)

/-! ## A whole request, over any cut of the stream (RFC 9112 2.1, 2.2, 6, 7.1) -/

#rfc_acceptance Http1DecoderRequest.server_request_rfc
  (witness := by
    obtain ⟨d0, hd0⟩ := Http1DecoderRequest.Witness.server_ok
    obtain ⟨d, hreq⟩ := Http1DecoderRequest.Witness.request_ok d0
    exact ⟨256#usize, 32#usize, Http1DecoderRequest.Witness.config, d0, d, hd0, hreq,
      by scalar_tac, Http1DecoderRequest.Witness.lim, Http1Spec.Ref.serverChoices,
      Http1Spec.Properties.serverChoices_strict, rfl, rfl, by decide, by decide, by decide,
      by decide, by decide, by decide, [Http1DecoderRequest.Witness.get],
      fun x hx => by
        simp only [List.mem_singleton] at hx
        subst hx
        have := Http1DecoderRequest.Witness.get_fits
        simp [Http1DecoderRequest.Witness.get] at this ⊢
        scalar_tac,
      Http1Spec.Ref.plainConnection, .open, trivial⟩)
  (mutant http1.decoder.Decoder.step := fun d _ => ok (⟨0#usize, none, some .Close⟩, d))
  (refutes := fun claim => by
    obtain ⟨d0, hd0⟩ := Http1DecoderRequest.Witness.server_ok
    obtain ⟨d, hreq⟩ := Http1DecoderRequest.Witness.request_ok d0
    obtain ⟨-, hall⟩ := claim Http1DecoderRequest.Witness.config d0 d hd0 hreq (by scalar_tac)
      Http1DecoderRequest.Witness.lim Http1Spec.Ref.serverChoices
      Http1Spec.Properties.serverChoices_strict rfl rfl (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) [Http1DecoderRequest.Witness.get]
      (fun x hx => by
        simp only [List.mem_singleton] at hx
        subst hx
        simp [Http1DecoderRequest.Witness.get]
        scalar_tac)
      Http1Spec.Ref.plainConnection .open
    obtain ⟨i, x, o, s, hi, hev, -⟩ := (hall _ _ (Http1DecoderRequest.Witness.stop_run d)
      Http1DecoderRequest.Witness.getReq []).mpr
      (Http1DecoderRequest.Witness.recv_get Http1Spec.Ref.plainConnection .open)
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨-, rfl, -⟩ := hi
      simp at hev
    · simp at hi)
  (pin := 15312825783683738078)

#rfc_coverage (spec := Http1ProtoSpec)
  Http1Spec.ChunkSizeLine => chunk_line_bytes_decode
  Http1Spec.ChunkSizeLine => chunk_line_bytes_refuse
  Http1Spec.ChunkSizeLine => chunk_line_bytes_complete
  Http1Spec.ChunkSizeLine => chunk_size_line_encode
  Http1Spec.NormCR => chunk_line_bytes_decode
  Http1Spec.NormCR => chunk_line_bytes_complete
  Http1Spec.RequestLine.Valid => request_line_rfc
  Http1Spec.StatusLine.Valid => status_line_rfc
  Http1Spec.StatusLine.Valid => status_line_encode
  Http1Spec.hostValue => host_value_rfc
  Http1Spec.connectPortValid => connect_port_rfc
  Http1Spec.ContentRangeValue => content_range_rfc
  Http1Spec.ContentRange.Valid => content_range_rfc
  Http1Spec.mediaType => media_type_rfc
  Http1Spec.ProtocolMatches => protocol_matches_rfc
  Http1Spec.FieldLine => field_encode
  Http1Spec.FieldLineSpare => field_encode
  Http1Spec.LastChunkLine => chunk_size_line_last
  Http1Spec.ChunkStrict => not covered
  Http1Spec.ChunkedStrict => not covered
  Http1Spec.RecvChunk => not covered
  Http1Spec.RecvChunked => Http1DecoderRequest.server_request_rfc
  Http1Spec.ChunkedBroken => not covered
  Http1Spec.ChunkExtReceived => not covered
  Http1Spec.RecvRequestLine => request_line_recv
  Http1Spec.RecvStatusLine => status_line_recv
  Http1Spec.RecvFieldLine => field_line_recv
  Http1Spec.RecvFieldValue => field_line_recv
  Http1Spec.fieldName => field_line_recv
  Http1Spec.fieldValue => field_line_recv
  Http1Spec.fieldContent => field_line_recv
  Http1Spec.OWS => field_line_recv
  Http1Spec.RecvFieldSection => field_section_recv
  Http1Spec.RecvFieldSection => field_section_fold_recv
  Http1Spec.Unfold => field_section_fold_recv
  Http1Spec.DropLeadingWs => field_section_recv
  Http1Spec.HeadSplit => Http1DecoderRequest.server_request_rfc
  Http1Spec.headDecodes => not covered
  Http1Spec.headFrames => not covered
  Http1Spec.ContentLength => content_length_recv
  Http1Spec.contentLengthValue => content_length_recv
  Http1Spec.TransferEncodingValue => transfer_encoding_recv
  Http1Spec.TransferCodingParse => not covered
  Http1Spec.chunkedHasParams => transfer_encoding_recv
  Http1Spec.compressionHasParams => transfer_encoding_recv
  Http1Spec.transferCoding => transfer_encoding_recv
  Http1Spec.RecipientList => connection_recv
  Http1Spec.token => connection_recv
  Http1Spec.ConnectionValue => connection_recv
  Http1Spec.hasConnectionOption => connection_recv
  Http1Spec.UpgradeValue => upgrade_recv
  Http1Spec.protocol => upgrade_recv
  Http1Spec.expectation => expect_recv
  Http1Spec.hasExpect100 => expect_recv
  Http1Spec.hasOtherExpectation => expect_recv
  Http1Spec.Framing => framing_recv
  Http1Spec.Framing => response_framing_recv
  Http1Spec.persists => persists_recv
  Http1Spec.HostOk => host_ok_recv
  Http1Spec.ReadBody => Http1DecoderRequest.server_request_rfc
  Http1Spec.RecvRequest => Http1DecoderRequest.server_request_rfc
  Http1Spec.RecvResponse => Http1DecoderResponse.client_response_rfc_of
  Http1Spec.RequestErrorAt => not covered
  Http1Spec.ServerAllowed => not covered
  Http1Spec.ServerConforms => not covered
  Http1Spec.ClientAllowed => not covered
  Http1Spec.ClientConforms => not covered
  Http1Spec.SendFields => not covered
  Http1Spec.SendBody => send_body_encode
  Http1Spec.RequestSendOk => not covered
  Http1Spec.ResponseSendOk => not covered
  -- ABNF building blocks
  Http1Spec.lit => not covered
  Http1Spec.litCI => not covered
  Http1Spec.oneOf => not covered
  Http1Spec.alt => not covered
  Http1Spec.alts => not covered
  Http1Spec.cat => not covered
  Http1Spec.cats => not covered
  Http1Spec.rep => not covered
  Http1Spec.repMin => not covered
  Http1Spec.repRange => not covered
  Http1Spec.star => not covered
  Http1Spec.opt => not covered
  Http1Spec.OptElem => not covered
  Http1Spec.ALPHA => not covered
  Http1Spec.DIGIT => digit_rfc
  Http1Spec.HEXDIG => hexdig_rfc
  Http1Spec.RWS => not covered
  Http1Spec.BWS => not covered
  -- parts of start-lines and URIs
  Http1Spec.scheme => scheme_rfc
  Http1Spec.userinfo => not covered
  Http1Spec.host => not covered
  Http1Spec.port => port_rfc
  Http1Spec.regName => not covered
  Http1Spec.ipLiteral => not covered
  Http1Spec.ipv4address => not covered
  Http1Spec.ipv6address => not covered
  Http1Spec.ipvFuture => not covered
  Http1Spec.h16 => not covered
  Http1Spec.h16c => Http1Rfc.H16.piece_h16c
  Http1Spec.h16pre => not covered
  Http1Spec.ls32 => not covered
  Http1Spec.dcolon => not covered
  Http1Spec.decOctet => not covered
  Http1Spec.pctEncoded => not covered
  Http1Spec.pchar => not covered
  Http1Spec.segment => not covered
  Http1Spec.segmentNz => not covered
  Http1Spec.pathAbempty => not covered
  Http1Spec.pathAbsolute => not covered
  Http1Spec.pathRootless => not covered
  Http1Spec.absolutePath => not covered
  Http1Spec.query => not covered
  Http1Spec.Authority.Valid => not covered
  Http1Spec.AbsUri.Valid => not covered
  Http1Spec.AbsUri.httpHostOk => not covered
  Http1Spec.Target.Valid => not covered
  Http1Spec.Target.fitsMethod => request_line_fits_method
  Http1Spec.Version.Valid => request_line_version_valid
  Http1Spec.reasonPhrase => not covered
  -- value grammars read inside a covered rule, or not read
  Http1Spec.QuotedString => not covered
  Http1Spec.quotedString => not covered
  Http1Spec.TokenOrQuoted => not covered
  Http1Spec.parameter => not covered
  Http1Spec.parameters => not covered
  Http1Spec.TransferParameter => not covered
  Http1Spec.TransferCodingParseB => not covered
  Http1Spec.ChunkExtItem => chunk_ext_rfc
  Http1Spec.ChunkExts => chunk_ext_rfc
  Http1Spec.TEValue => not covered
  Http1Spec.TEMemberParse => not covered
  Http1Spec.TEMemberParseB => not covered
  Http1Spec.Weight => not covered
  Http1Spec.QValue => not covered
  Http1Spec.hasTeTrailers => not covered
  Http1Spec.HttpDateRecv => not covered
  Http1Spec.ImfFixdate => not covered
  Http1Spec.HttpDate.Valid => not covered
  Http1Spec.HttpDate.InGrammar => not covered
  Http1Spec.RefreshResponseDate => not covered
  -- what a sender generates
  Http1Spec.SenderList => not covered
  Http1Spec.SenderList1 => not covered
  Http1Spec.SenderTransferEncoding => not covered
  Http1Spec.KnownFieldsGrammar => not covered
  Http1Spec.NoForbiddenRepeats => not covered
  Http1Spec.ConnectionOptionsOk => not covered
  Http1Spec.SpareFields => not covered
  Http1Spec.ChunkedSend => chunked_send_encode
  Http1Spec.RequestSendWith => not covered
  Http1Spec.ResponseSendWith => not covered
  Http1Spec.RequestSendRecommended => not covered
  Http1Spec.ResponseSendRecommended => not covered
  Http1Spec.upgradeList => not covered
  Http1Spec.acceptableCoding => not covered
  -- the head from raw octets, and its size limits
  Http1Spec.HeadSplitAny => not covered
  Http1Spec.LineEnd => not covered
  Http1Spec.headPart => not covered
  Http1Spec.RecvFieldSectionL => not covered
  Http1Spec.FieldLinesWithin => not covered
  Http1Spec.FieldLineTooLong => not covered
  Http1Spec.SectionWithin => not covered
  Http1Spec.ResponseWithin => not covered
  Http1Spec.ChunkedTrailerLines => not covered
  Http1Spec.ChunkedTrailerPart => not covered
  Http1Spec.RecvRequestWords => not covered
  Http1Spec.RecvRequestHead => not covered
  Http1Spec.respHeadDecodes => not covered
  Http1Spec.RecvFieldLineFraming => not covered
  Http1Spec.badRequestLineIn => not covered
  Http1Spec.headComplete => not covered
  -- server and client behaviour
  Http1Spec.AnswersError => not covered
  Http1Spec.ErrorStatusOk => not covered
  Http1Spec.RecommendedAnswer => not covered
  Http1Spec.RequestEnd => not covered
  Http1Spec.bodyPending => not covered
  Http1Spec.canFinish => not covered
  Http1Spec.closeRequired => close_required_recv
  Http1Spec.framingForbidsReuse => close_required_recv
  Http1Spec.contentFollows => not covered
  Http1Spec.expectsContinue => not covered
  Http1Spec.headPending => not covered
  Http1Spec.headerTooLargeAt => not covered
  Http1Spec.hasObsFold => not covered
  Http1Spec.hasTrailerObsFold => not covered
  Http1Spec.hasWsBeforeColon => not covered
  Http1Spec.obsFoldErrorAt => not covered
  Http1Spec.Inevitably => not covered
  Http1Spec.MisdirectedAt => not covered
  Http1Spec.ReconstructedTarget => not covered
  Http1Spec.Delivers => not covered
  Http1Spec.DeliversResponse => not covered
  Http1Spec.FieldsDelivered => not covered
  Http1Spec.FieldsEquiv => not covered
  Http1Spec.FieldsSafe => not covered
  Http1Spec.FieldDefs.merge => not covered
  Http1Spec.NeedsClNormalization => not covered
  Http1Spec.NormalizeContentLength => not covered
  Http1Spec.StatusTreatment => not covered
  Http1Spec.StatusTreatmentRecommended => not covered
  Http1Spec.ServerAllowedUnder => not covered
  Http1Spec.ServerHoldsOwnLengths => not covered
  Http1Spec.ServerRecommended => not covered
  Http1Spec.ClientAllowedUnder => not covered
  Http1Spec.ClientAllowedUnder.headCompleteResp => not covered
  Http1Spec.ClientHoldsOwnLengths => not covered
  Http1Spec.ClientRecommended => not covered
