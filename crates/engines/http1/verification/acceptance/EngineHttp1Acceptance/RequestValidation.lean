import EngineHttp1Acceptance.RequestEncoding
import Http1BridgeHead
import Http1Engine.Effect.Core.Octets
import Http1Engine.Effect.Http1.RetryNames
import Http1BridgeFieldExpect
import Http1BridgeFieldKnown
import Http1BridgeSend
import Http1RfcContentLength
import Http1SendKnowledge

/-! The protocol encoder accepts the concrete request's target and Host field. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open fictionet_proto_http1 fictionet_core.byte_stream.octets
open Http1EngineAcceptance Http1OverPipeAcceptance

namespace Http1RequestFixture

private def writtenHeader : Slice U8 := Slice.from headWithoutEmptyLine (by
  have len : headWithoutEmptyLine.length = 24 := by decide +kernel
  rw [len]
  scalar_tac)

private theorem slice_part_exact (inView : Slice U8) (a b : Usize) (view : Slice U8)
    (eq : view.val = Http1Bridge.range inView.val a.val b.val) :
    http1.class.part inView a b = ok view := by
  obtain ⟨actual, run, values⟩ := Http1Bridge.part_spec inView a b
  rw [run, Slice.ext actual view (values.trans eq.symm)]

theorem request_target_ok {line : http1.start.RequestLine} {uri : http1.uri.Absolute}
    (parsed : Http1Bridge.ofRequestLine line =
      Http1Bridge.requestLineM (Http1ChunkLine.specBytes firstLine) true)
    (authority : ReadAuthority uri) :
    http1.send.request_target kKU () clientSendContext uri line writtenHeader = ok true := by
  have methodEnd : line.method_end = 2#usize :=
    UScalar.eq_of_val_eq ((congrArg Http1Bridge.RLM.methodEnd parsed).trans (by with_unfolding_all rfl))
  have targetStart : line.target_start = 3#usize :=
    UScalar.eq_of_val_eq ((congrArg Http1Bridge.RLM.targetStart parsed).trans (by with_unfolding_all rfl))
  have targetEnd : line.target_end = 4#usize :=
    UScalar.eq_of_val_eq ((congrArg Http1Bridge.RLM.targetEnd parsed).trans (by with_unfolding_all rfl))
  have targetForm : line.target.form = .Origin :=
    (congrArg (fun l : Http1Bridge.RLM => l.target.form) parsed).trans (by with_unfolding_all rfl)
  have http : http1.uri.http_scheme uriView 0#usize 4#usize = ok true := by
    rw [Http1Bridge.http_scheme_spec uriView 0#usize 4#usize (by decide +kernel) (by decide +kernel)]
    congr 1
  have method : http1.class.part writtenHeader 0#usize 2#usize = ok methodView :=
    slice_part_exact _ _ _ _ (by decide +kernel)
  have target : http1.class.part writtenHeader 3#usize 4#usize = ok targetView :=
    slice_part_exact _ _ _ _ (by decide +kernel)
  have options : http1.class.exact methodView
      (Array.make 7#usize [79#u8, 80#u8, 84#u8, 73#u8, 79#u8, 78#u8, 83#u8]).to_slice = ok false := by
    rw [Http1Bridge.exact_spec]
    rfl
  have atSlash : http1.class.at targetView 0#usize = ok (UScalar.cast .U16 47#u8) := by
    obtain ⟨actual, run, data⟩ := Http1Bridge.at_spec targetView 0#usize
    have matchSlash : actual = UScalar.cast .U16 47#u8 :=
      UScalar.eq_of_val_eq (data.trans (by with_unfolding_all rfl))
    rw [run, matchSlash]
  have exactTarget : http1.class.exact targetView targetView = ok true := by
    rw [Http1Bridge.exact_spec]
    rfl
  have notEmpty : targetView.val ≠ [] := by decide +kernel
  unfold http1.send.request_target
  simp [clientSendContext, http, authority.schemeEnd, authority.authority, authority.hostStart,
    authority.hostEnd, authority.authorityEnd, authority.uriEnd, methodEnd, targetStart, targetEnd,
    targetForm, method, target, options, lift, uri_path, core.slice.Slice.is_empty, notEmpty, atSlash, exactTarget]


private def hostSection : http1.head.Section :=
  let marks := (Array.repeat 8#usize 0#u32).set 1#usize 1#u32
  { http1.head.Section.EMPTY with first := marks, last := marks, lines := marks }

private theorem cast_same_val {source target : UScalarTy} (a : UScalar source) (b : UScalar target)
    (same : a.val = b.val) : UScalar.cast target a = b := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, same, Nat.mod_eq_of_lt (UScalar.hBounds b)]

theorem written_section_host (rows : Slice http1.lines.Row)
    (row : rows.val[0]? = some hostRow) :
    http1.head.written_section rows 1#usize = ok (hostSection, rows) := by
  have first : http1.lines.row rows 0#usize = ok hostRow := by
    rw [Http1BridgeLines.row_spec]
    simpa using congrArg (fun o => o.getD http1.lines.Row.EMPTY) row
  have linked : http1.head.link http1.head.Section.EMPTY rows 1#usize 1#u32 =
      ok (hostSection, rows) := by
    obtain ⟨summary, rest, run, facts⟩ := Http1Bridge.Head.link_spec http1.head.Section.EMPTY rows 1#usize 1#u32
    obtain ⟨bad, ws, continuation, leading, fold, bare, _, fields⟩ := facts
    obtain ⟨front, back, counts, sameRows⟩ := fields (by simp)
    have zero : Http1Bridge.Head.wordAt http1.head.Section.EMPTY.last 1 = 0#u32 := by
      with_unfolding_all rfl
    simp only [UScalar.ofNatCore_val_eq, zero, ↓reduceIte] at front back counts sameRows
    have frontEq : summary.first = hostSection.first := by
      apply Std.Array.ext
      rw [front]
      with_unfolding_all rfl
    have backEq : summary.last = hostSection.last := by
      apply Std.Array.ext
      rw [back]
      with_unfolding_all rfl
    have countEq : summary.lines = hostSection.lines := by
      apply Std.Array.ext
      rw [counts]
      with_unfolding_all rfl
    have same : summary = hostSection := by
      cases summary
      simp only [hostSection, http1.head.Section.mk.injEq] at frontEq backEq countEq ⊢
      exact ⟨bad, ws, continuation, leading, fold, bare, frontEq, backEq, countEq⟩
    rw [run, same, Slice.ext _ _ sameRows]
  unfold http1.head.written_section
  rw [http1.head.written_section_loop.eq_1]
  simp only [show (0#usize : Usize) < 1#usize by decide +kernel, ↓reduceIte, first, lift, bind_ok]
  have known : UScalar.cast .Usize hostRow.known = 1#usize :=
    cast_same_val _ _ (by with_unfolding_all rfl)
  have advance : core.num.Usize.wrapping_add 0#usize 1#usize = 1#usize := by
    apply UScalar.eq_of_val_eq
    rw [core.num.Usize.wrapping_add_val_eq]
    exact Nat.mod_eq_of_lt (UScalar.hSize (1#usize : Usize))
  have one : UScalar.cast .U32 (core.num.Usize.wrapping_add 0#usize 1#usize) = 1#u32 := by
    rw [advance]
    exact cast_same_val _ _ rfl
  have atOne : (UScalar.cast .Usize (1#u32 : U32)) = 1#usize := cast_same_val _ _ rfl
  rw [known, one, atOne, linked, bind_ok]
  change http1.head.written_section_loop rows 1#usize hostSection 1#usize = _
  rw [http1.head.written_section_loop.eq_1]
  simp


private def hostHeaders (rows : Slice http1.lines.Row) : http1.send.Headers :=
  { bytes := writtenHeader, rows, count := 1#usize, «section» := hostSection }

private theorem host_row_read {rows : Slice http1.lines.Row}
    (row : rows.val[0]? = some hostRow) : http1.lines.row rows 0#usize = ok hostRow := by
  rw [Http1BridgeLines.row_spec]
  simpa using congrArg (fun o => o.getD http1.lines.Row.EMPTY) row

private theorem host_name_field {rows : Slice http1.lines.Row}
    (row : rows.val[0]? = some hostRow) : (hostHeaders rows).name 0#usize = ok nameView := by
  have start : UScalar.cast .Usize hostRow.start = 15#usize := by
    apply cast_same_val
    rw [hostRow, UScalar.cast_val_eq]
    decide +kernel
  have stop : UScalar.cast .Usize hostRow.name_end = 19#usize := by
    apply cast_same_val
    rw [hostRow, UScalar.cast_val_eq, core.num.Usize.wrapping_add_val_eq]
    change 19 % UScalar.size .Usize % 2 ^ UScalarTy.U32.numBits = 19
    have bound : 19 < UScalar.size .Usize := UScalar.hSize (19#usize : Usize)
    rw [Nat.mod_eq_of_lt bound, UScalarTy.U32_numBits_eq]
    decide
  have namePart : http1.class.part writtenHeader 15#usize 19#usize = ok nameView :=
    slice_part_exact _ _ _ _ (by decide +kernel)
  simp [http1.send.Headers.name, hostHeaders, host_row_read row, lift, start, stop, namePart]

private theorem host_value_start : UScalar.cast .Usize hostRow.value_start = 21#usize := by
  apply cast_same_val
  change (UScalar.cast .U32 (core.num.Usize.wrapping_sub 22#usize (Slice.len valueView))).val = _
  rw [UScalar.cast_val_eq, Http1Bridge.wsub_val _ _ (by decide +kernel)]
  decide +kernel

private theorem host_value_stop : UScalar.cast .Usize hostRow.value_end = 22#usize := by
  apply cast_same_val
  rw [hostRow, UScalar.cast_val_eq]
  decide +kernel

private theorem host_value_field {rows : Slice http1.lines.Row}
    (row : rows.val[0]? = some hostRow) : (hostHeaders rows).value 0#usize = ok valueView := by
  have valuePart : http1.class.part writtenHeader 21#usize 22#usize = ok valueView :=
    slice_part_exact _ _ _ _ (by decide +kernel)
  simp [http1.send.Headers.value, hostHeaders, host_row_read row, lift, host_value_start, host_value_stop,
    valuePart]

private theorem http_host_value : http1.uri.host_value valueView 0#usize 1#usize = ok true := by
  rw [Http1Bridge.host_value_spec]
  congr 1
  with_unfolding_all rfl

private theorem known_host_field : http1.send.known_field nameView valueView = ok true := by
  have known : http1.class.same nameView (Array.make 4#usize [104#u8, 111#u8, 115#u8, 116#u8]).to_slice =
      ok true := by
    rw [Http1Bridge.same_spec]
    rfl
  have nameLen : (Slice.len nameView).val = 4 := by simp [nameView]
  have valueLen : Slice.len valueView = 1#usize := UScalar.eq_of_val_eq (by simp [valueView])
  simp only [http1.send.known_field, nameLen, lift, bind_ok, known, ↓reduceIte, valueLen, http_host_value]

theorem host_fields_ok {rows : Slice http1.lines.Row}
    (row : rows.val[0]? = some hostRow) : http1.send.fields_ok (hostHeaders rows) = ok true := by
  unfold http1.send.fields_ok
  rw [http1.send.fields_ok_loop.eq_1]
  have advance := usize_add_eq 0#usize 1#usize 1#usize (by simp)
  have last : (hostHeaders rows).count = 1#usize := rfl
  simp only [last, show (0#usize : Usize) < 1#usize by decide +kernel, decide_true, Bool.true_and, ↓reduceIte]
  change (do
    let nm ← (hostHeaders rows).name 0#usize
    let vl ← (hostHeaders rows).value 0#usize
    let valid ← http1.send.known_field nm vl
    let next ← (0#usize : Usize) + 1#usize
    http1.send.fields_ok_loop writtenHeader rows 1#usize hostSection next valid) = _
  simp only [host_name_field row, host_value_field row, bind_tc_ok, known_host_field, advance]
  rw [http1.send.fields_ok_loop.eq_1]
  simp


theorem head_written_of_facts
    {before enc : http1.encoder.Encoder Unit 270#usize}
    (host : WrittenHost before enc) (limits : enc.limits = cfg.decoder.limits)
    (start : enc.start_end.val = 13)
    {names : http1.send.Names} {facts : http1.encoder.HeadFacts}
    (indexed : http1.send.Names.build enc.head_names (hostHeaders enc.rows.list.deref) = ok names)
    (checks : http1.encoder.Encoder.request_facts kKU {enc with state := .Head, head_names := names}
      (hostHeaders enc.rows.list.deref) names clientSendContext .None = ok facts)
    (valid : facts.valid = true) :
    ∃ encoded, http1.encoder.Encoder.head kKU enc (padded headWithoutEmptyLine)
      (.Request clientSendContext) .None =
        ok (.Ok 26#usize, encoded, padded (headWithoutEmptyLine ++ crlf.val)) := by
  have fieldCount : enc.count = 1#usize := UScalar.eq_of_val_eq host.count
  have filled : enc.filled = 24#usize := UScalar.eq_of_val_eq host.filled
  have row : enc.rows.list.deref.val[0]? = some hostRow := by simpa using host.row
  have written := written_section_host enc.rows.list.deref row
  have bytesRead : http1.class.part (padded headWithoutEmptyLine) 0#usize enc.filled = ok writtenHeader := by
    rw [filled]
    exact slice_part_exact _ _ _ _ (by decide +kernel)
  have roomLeft : ¬ core.num.Usize.saturating_sub (Slice.len (padded headWithoutEmptyLine))
      enc.filled < Slice.len crlf := by
    simp only [UScalar.lt_equiv, Http1EngineLengthBody.usize_saturating_sub_val, Slice.len_val, host.filled]
    decide +kernel
  have startBefore : enc.start_end.val ≤ enc.filled.val := by
    rw [start, host.filled]
    decide
  have fieldsSmall : ¬ enc.limits.max_header < core.num.Usize.wrapping_sub enc.filled enc.start_end := by
    rw [UScalar.lt_equiv, Http1Bridge.wsub_val _ _ startBefore, host.filled, start, limits]
    decide +kernel
  have lastWrite : http1.encoder.write (padded headWithoutEmptyLine) enc.filled crlf =
      ok (some 26#usize, padded (headWithoutEmptyLine ++ crlf.val)) := by
    rw [filled]
    exact write_exact _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have headBytes : http1.send.Headers.new writtenHeader enc.rows.list.deref 1#usize hostSection =
      ok (hostHeaders enc.rows.list.deref) := rfl
  have crlfEq : (Array.make 2#usize [13#u8, 10#u8]).to_slice = crlf := rfl
  simp only [fieldCount] at checks
  unfold http1.encoder.Encoder.head
  simp only [host.state, bind_ok, uncurry_apply_pair, ↓reduceIte, lift, crlfEq, roomLeft,
    Http1BridgeLines.all_mut_eq, Http1BridgeLines.all_eq, Http1BridgeLines.back_deref,
    Http1BridgeLines.back_self, fieldCount, written, bytesRead, headBytes, indexed,
    http1.encoder.Encoder.head_facts, checks, valid, Bool.and_false, Bool.false_eq_true, fieldsSmall,
    lastWrite]
  exact ⟨_, rfl⟩


private theorem host_mark_absent (tag : U8) (other : tag.val ≠ 1) :
    hostSection.first.val[tag.val]?.getD 0#u32 = 0#u32 := by
  simp only [hostSection, Array.set_val_eq, UScalar.ofNatCore_val_eq]
  rw [List.getElem?_set_ne (Ne.symm other)]
  simp only [Array.repeat_val, List.getElem?_replicate]
  split <;> rfl

private theorem host_first_absent (tag : U8) (other : tag.val ≠ 1) :
    http1.head.first_of hostSection tag = ok 0#usize := by
  rw [Http1Bridge.Head.first_of_spec, host_mark_absent tag other, cast_same_val (0#u32 : U32) (0#usize : Usize) rfl]

private theorem host_lines_absent (tag : U8) (other : tag.val ≠ 1) :
    http1.head.lines_of hostSection tag = ok 0#usize := by
  rw [Http1Bridge.Head.lines_of_spec]
  change ok (UScalar.cast .Usize (hostSection.first.val[tag.val]?.getD 0#u32)) = _
  rw [host_mark_absent tag other, cast_same_val (0#u32 : U32) (0#usize : Usize) rfl]

private theorem host_first : http1.head.first_of hostSection http1.field.HOST = ok 1#usize := by
  rw [Http1Bridge.Head.first_of_spec]
  congr 1
  apply cast_same_val
  with_unfolding_all rfl

private theorem host_lines : http1.head.lines_of hostSection http1.field.HOST = ok 1#usize := by
  rw [Http1Bridge.Head.lines_of_spec]
  congr 1
  apply cast_same_val
  with_unfolding_all rfl

private theorem first_expect : http1.head.first_of hostSection http1.field.EXPECT = ok 0#usize :=
  host_first_absent _ (by decide +kernel)

private theorem first_connection : http1.head.first_of hostSection http1.field.CONNECTION = ok 0#usize :=
  host_first_absent _ (by decide +kernel)

private theorem sent_host_ok {rows : Slice http1.lines.Row} {uri : http1.uri.Absolute}
    (row : rows.val[0]? = some hostRow) (authority : ReadAuthority uri) :
    http1.send.request_host uriView uri (hostHeaders rows) = ok true := by
  have zero : core.num.Usize.wrapping_sub 1#usize 1#usize = 0#usize :=
    UScalar.eq_of_val_eq (by rw [Http1Bridge.wsub_val _ _ (by simp)]; rfl)
  have same : http1.class.exact valueView valueView = ok true := by rw [Http1Bridge.exact_spec]; rfl
  have lines : (hostHeaders rows).lines http1.field.HOST = ok 1#usize := host_lines
  have first : (hostHeaders rows).first http1.field.HOST = ok 1#usize := host_first
  simp [http1.send.request_host, lines, first, lift, zero, host_value_field row, authority.authority,
    authority.hostStart, authority.authorityEnd, uri_host, same]

private theorem sent_expect_ok (rows : Slice http1.lines.Row) :
    http1.send.request_expect clientSendContext (hostHeaders rows) .None = ok true := by
  unfold http1.send.request_expect
  rw [show (hostHeaders rows).first http1.field.EXPECT = ok 0#usize from first_expect, bind_ok]
  simp only [hostHeaders, Http1Bridge.Field.expect_spec writtenHeader rows 0#usize none rfl false, bind_ok]
  rfl

private theorem sent_connection_ok {rows : Slice http1.lines.Row}
    (row : rows.val[0]? = some hostRow) :
    http1.send.request_connection kKU () clientSendContext (hostHeaders rows) = ok true := by
  have first : (hostHeaders rows).section = hostSection := rfl
  have te : (hostHeaders rows).lines http1.field.TE = ok 0#usize :=
    host_lines_absent _ (by decide +kernel)
  have upgrade : (hostHeaders rows).lines http1.field.UPGRADE = ok 0#usize :=
    host_lines_absent _ (by decide +kernel)
  have option (fieldName : Slice U8) : (hostHeaders rows).option fieldName = ok false := by
    simp [http1.send.Headers.option, first_connection, first]
  have connectionFields :
      http1.send.connection_fields kKU () (hostHeaders rows) (hostHeaders rows) = ok true := by
    unfold http1.send.connection_fields
    rw [http1.send.connection_fields_loop.eq_1]
    have positive : (0#usize : Usize) < 1#usize := by decide +kernel
    have count : (hostHeaders rows).count = 1#usize := rfl
    simp only [count, positive, decide_true, Bool.true_and, ↓reduceIte]
    have advance := usize_add_eq 0#usize 1#usize 1#usize (by simp)
    have actualName : http1.send.Headers.name
        { bytes := writtenHeader, rows := rows, count := 1#usize, «section» := hostSection } 0#usize =
        ok nameView := host_name_field row
    have ordinary : http1.send.connection_specific kKU () nameView = ok false := by
      rw [Http1Rfc.SendKnowledge.connection_specific_spec kKU rfl]
      with_unfolding_all rfl
    simp only [hostHeaders, actualName, ordinary, bind_ok, Bool.false_eq_true, ↓reduceIte, advance]
    rw [http1.send.connection_fields_loop.eq_1]
    simp
  have options : http1.send.connection_options kKU () (hostHeaders rows) = ok true := by
    simp [http1.send.connection_options, connectionFields, http1.send.Headers.option_end_to_end, first,
      first_connection]
  simp [http1.send.request_connection, te, http1.send.Headers.combined_known, lift,
    upgrade, option, options, clientSendContext]


private theorem first_length :
    http1.head.first_of hostSection http1.field.CONTENT_LENGTH = ok 0#usize :=
  host_first_absent _ (by decide +kernel)

private theorem first_coding :
    http1.head.first_of hostSection http1.field.TRANSFER_ENCODING = ok 0#usize :=
  host_first_absent _ (by decide +kernel)

private theorem absent_coding :
    http1.head.lines_of hostSection http1.field.TRANSFER_ENCODING = ok 0#usize :=
  host_lines_absent _ (by decide +kernel)

private theorem host_ok (rows : Slice http1.lines.Row) (row : rows.val[0]? = some hostRow)
    (version : http1.start.Version) :
    http1.head.host_ok writtenHeader rows hostSection version = ok true := by
  have zero : core.num.Usize.wrapping_sub 1#usize 1#usize = 0#usize :=
    UScalar.eq_of_val_eq (by rw [Http1Bridge.wsub_val _ _ (by simp)]; rfl)
  have value : http1.uri.host_value writtenHeader 21#usize 22#usize = ok true := by
    rw [Http1Bridge.host_value_spec]
    congr 1
    with_unfolding_all rfl
  simp [http1.head.host_ok, host_lines, host_first, lift, zero, host_row_read row, host_value_start,
    host_value_stop, value]

private theorem host_only_lists (enc : http1.encoder.Encoder Unit 270#usize)
    (rows : Slice http1.lines.Row) :
    http1.encoder.Encoder.lists kKU enc writtenHeader rows hostSection = ok true := by
  unfold http1.encoder.Encoder.lists
  rw [first_connection, bind_ok, Http1Bridge.Field.connection_spec writtenHeader rows 0#usize none rfl true,
    bind_ok, first_expect, bind_ok, Http1Bridge.Field.expect_spec writtenHeader rows 0#usize none rfl true, bind_ok]
  rfl

private theorem host_only_framed (rows : Slice http1.lines.Row) :
    http1.encoder.framed_as writtenHeader rows hostSection true .None = ok true := by
  unfold http1.encoder.framed_as
  rw [Http1Bridge.Head.framing_empty writtenHeader rows hostSection true true core.num.U64.MAX
    first_length first_coding (Http1Rfc.content_length_zero writtenHeader rows core.num.U64.MAX)]
  simp [Http1Bridge.Encoder.same_kind_refl]

private theorem request_ok_host (enc : http1.encoder.Encoder Unit 270#usize)
    (rows : Slice http1.lines.Row) (row : rows.val[0]? = some hostRow)
    (version : enc.version = http1.start.Version.HTTP_11) (noConnect : enc.connect = false) :
    http1.encoder.Encoder.request_ok kKU enc writtenHeader rows hostSection .None = ok true := by
  have atLeast : http1.start.Version.at_least_11 enc.version = ok true := by
    rw [version, Http1Bridge.at_least_11_spec]
    with_unfolding_all rfl
  simp [http1.encoder.Encoder.request_ok, host_lines, host_ok rows row enc.version, absent_coding,
    atLeast, noConnect, host_only_lists, host_only_framed]


private theorem stored_version (line : http1.start.RequestLine)
    (parsed : Http1Bridge.ofRequestLine line =
      Http1Bridge.requestLineM (Http1ChunkLine.specBytes firstLine) true) :
    line.version = http1.start.Version.HTTP_11 := by
  have meaning : Http1Bridge.viewVersion line.version = ⟨1, 1⟩ :=
    (congrArg Http1Bridge.RLM.version parsed).trans (by with_unfolding_all rfl)
  rw [Http1Bridge.version_HTTP_11_eq]
  generalize same : line.version = concrete at meaning ⊢
  cases concrete with
  | mk major minor =>
    simp only [Http1Bridge.viewVersion, Http1Spec.Version.mk.injEq] at meaning
    rw [UScalar.eq_of_val_eq (show major.val = (1#u8 : U8).val from meaning.1),
      UScalar.eq_of_val_eq (show minor.val = (1#u8 : U8).val from meaning.2)]

private theorem stored_method (line : http1.start.RequestLine)
    (parsed : Http1Bridge.ofRequestLine line =
      Http1Bridge.requestLineM (Http1ChunkLine.specBytes firstLine) true) :
    http1.class.part writtenHeader 0#usize line.method_end = ok methodView := by
  have methodEnd : line.method_end = 2#usize :=
    UScalar.eq_of_val_eq ((congrArg Http1Bridge.RLM.methodEnd parsed).trans (by with_unfolding_all rfl))
  rw [methodEnd]
  exact slice_part_exact _ _ _ _ (by decide +kernel)

private theorem not_trace : http1.class.exact methodView
    (Array.make 5#usize [84#u8, 82#u8, 65#u8, 67#u8, 69#u8]).to_slice = ok false := by
  rw [Http1Bridge.exact_spec]
  rfl

private theorem not_options : http1.class.exact methodView
    (Array.make 7#usize [79#u8, 80#u8, 84#u8, 73#u8, 79#u8, 78#u8, 83#u8]).to_slice = ok false := by
  rw [Http1Bridge.exact_spec]
  rfl

private theorem sent_request_head {rows : Slice http1.lines.Row}
    (row : rows.val[0]? = some hostRow) (line : http1.start.RequestLine)
    (parsed : Http1Bridge.ofRequestLine line =
      Http1Bridge.requestLineM (Http1ChunkLine.specBytes firstLine) true)
    (names : http1.send.Names)
    (noRepeats : http1.send.repeats kKU () (hostHeaders rows) names = ok true) :
    http1.send.request_head kKU () clientSendContext line (hostHeaders rows) names .None = ok true := by
  obtain ⟨uri, run, authority⟩ := uri_absolute
  have good : line.valid = true :=
    (congrArg Http1Bridge.RLM.valid parsed).trans (by with_unfolding_all rfl)
  have versionEq : http1.start.Version.Insts.CoreCmpPartialEqVersion.eq line.version
      http1.start.Version.HTTP_11 = ok true := by
    rw [stored_version line parsed, Http1Bridge.version_eq_spec]
    simp
  have version10 : http1.start.Version.is_10 line.version = ok false := by
    rw [stored_version line parsed]
    with_unfolding_all rfl
  have entire : uri.end = Slice.len uriView := by
    rw [authority.uriEnd]
    apply UScalar.eq_of_val_eq
    decide +kernel
  have content : http1.send.request_content kKU () clientSendContext line (hostHeaders rows) .None =
      ok true := by
    have atLeast : http1.start.Version.at_least_11 line.version = ok true := by
      rw [stored_version line parsed, Http1Bridge.at_least_11_spec]
      with_unfolding_all rfl
    have method : http1.class.part (hostHeaders rows).bytes 0#usize line.method_end = ok methodView :=
      stored_method line parsed
    simp [http1.send.request_content, atLeast, method, lift, not_trace]
  have target : http1.send.request_target kKU () clientSendContext uri line (hostHeaders rows).bytes =
      ok true := request_target_ok parsed authority
  have uriSource : clientSendContext.target_uri = uriView := rfl
  simp [http1.send.request_head, versionEq, version10, good, uriSource, run, entire,
    host_fields_ok row, noRepeats, sent_host_ok row authority, target, content, sent_connection_ok row,
    sent_expect_ok rows]

private theorem fixture_request_facts (enc : http1.encoder.Encoder Unit 270#usize)
    (rows : Slice http1.lines.Row) (row : rows.val[0]? = some hostRow)
    (names : http1.send.Names)
    (noRepeats : http1.send.repeats kKU () (hostHeaders rows) names = ok true)
    (requested : enc.request = true) (connect : enc.connect = false)
    (version : enc.version = http1.start.Version.HTTP_11) (line : http1.start.RequestLine)
    (stored : enc.line = some line)
    (parsed : Http1Bridge.ofRequestLine line =
      Http1Bridge.requestLineM (Http1ChunkLine.specBytes firstLine) true) :
    ∃ facts, http1.encoder.Encoder.request_facts kKU enc (hostHeaders rows) names clientSendContext .None =
      ok facts ∧ facts.valid = true := by
  have method : http1.class.part (hostHeaders rows).bytes 0#usize line.method_end = ok methodView :=
    stored_method line parsed
  have allows : http1.send.request_allows_content methodView (hostHeaders rows) = ok true := by
    simp [http1.send.request_allows_content, lift, not_trace, not_options]
  have first : http1.head.first_of (hostHeaders rows).section http1.field.EXPECT = ok 0#usize :=
    first_expect
  have expect := Http1Bridge.Field.expect_spec (hostHeaders rows).bytes (hostHeaders rows).rows 0#usize none rfl false
  have requestOK : http1.encoder.Encoder.request_ok kKU {enc with request := true, line := some line}
      (hostHeaders rows).bytes (hostHeaders rows).rows (hostHeaders rows).section .None = ok true :=
    request_ok_host _ rows row version connect
  have knowledge : enc.knowledge = () := Subsingleton.elim _ _
  refine ⟨⟨true, true, false, false, false⟩, ?_, rfl⟩
  have checked : http1.send.request_head kKU enc.knowledge clientSendContext line (hostHeaders rows) names
      .None = ok true := by rw [knowledge]; exact sent_request_head row line parsed names noRepeats
  unfold http1.encoder.Encoder.request_facts
  simp only [stored, bind_ok, uncurry_apply_pair, method, allows, first, expect, lift, not_trace, checked,
    requested]
  rw [requestOK, bind_ok]
  rfl


theorem head_written_of_names {before enc : http1.encoder.Encoder Unit 270#usize}
    (host : WrittenHost before enc) (limits : enc.limits = cfg.decoder.limits)
    (start : enc.start_end.val = 13)
    (indexed : ∃ names,
      http1.send.Names.build enc.head_names (hostHeaders enc.rows.list.deref) = ok names ∧
      http1.send.repeats kKU () (hostHeaders enc.rows.list.deref) names = ok true) :
    ∃ encoded, http1.encoder.Encoder.head kKU enc (padded headWithoutEmptyLine)
      (.Request clientSendContext) .None =
        ok (.Ok 26#usize, encoded, padded (headWithoutEmptyLine ++ crlf.val)) := by
  obtain ⟨names, built, noRepeats⟩ := indexed
  obtain ⟨line, stored, parsed⟩ := host.storedLine
  have row : enc.rows.list.deref.val[0]? = some hostRow := by simpa using host.row
  obtain ⟨facts, checked, valid⟩ :=
    fixture_request_facts {enc with state := .Head, head_names := names} _ row names noRepeats
      host.asked host.connect host.version line stored parsed
  exact head_written_of_facts host limits start built checked valid


theorem host_repeats_ok (rows : Slice http1.lines.Row) (names : http1.send.Names)
    (unmarked : http1.send.Names.impl.repeated names 0#usize = ok false) :
    http1.send.repeats kKU () (hostHeaders rows) names = ok true := by
  unfold http1.send.repeats
  rw [http1.send.repeats_loop.eq_1]
  have advance := usize_add_eq 0#usize 1#usize 1#usize (by simp)
  have count : (hostHeaders rows).count = 1#usize := rfl
  simp only [count, show (0#usize : Usize) < 1#usize by simp, decide_true, Bool.true_and, ↓reduceIte]
  change (do
    let repeats ← http1.send.Names.impl.repeated names 0#usize
    let valid ← (if repeats then _ else ok true)
    let next ← (0#usize : Usize) + 1#usize
    http1.send.repeats_loop kKU () writtenHeader rows 1#usize hostSection names next valid) = _
  simp only [unmarked, bind_tc_ok, Bool.false_eq_true, ↓reduceIte, advance]
  rw [http1.send.repeats_loop.eq_1]
  simp


theorem fixture_head_written {before enc : http1.encoder.Encoder Unit 270#usize}
    (host : WrittenHost before enc) (limits : enc.limits = cfg.decoder.limits)
    (start : enc.start_end.val = 13) :
    ∃ encoded, http1.encoder.Encoder.head kKU enc (padded headWithoutEmptyLine)
      (.Request clientSendContext) .None =
        ok (.Ok 26#usize, encoded, padded (headWithoutEmptyLine ++ crlf.val)) := by
  apply head_written_of_names host limits start
  have row : enc.rows.list.deref.val[0]? = some hostRow := by simpa using host.row
  obtain ⟨_, built, _, single⟩ := Http1EnginePorts.names_build_returns enc.head_names
    (hostHeaders enc.rows.list.deref)
  have one : (hostHeaders enc.rows.list.deref).count.val = 1 := rfl
  exact ⟨_, built, host_repeats_ok _ _
    (single (fun i j inside before => by omega) 0#usize (by simp [one]))⟩

end Http1RequestFixture
