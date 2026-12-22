module

public import HttpsigProofs.Lemmas.DisplayDecode
public import HttpsigProofs.Lemmas.Bare
public import StructuredFields.Bare
public import StructuredFields.Display
public import HttpsigProofs.Lemmas.Copy
public import FictionetProtoHttpsig.Groups.sf_serialize_write_bare
import all HttpsigProofs.Lemmas.DisplayString
import all HttpsigProofs.Lemmas.DisplayDecode
import all HttpsigProofs.Lemmas.ByteSequenceDecode
import all FictionetProtoHttpsig.Groups.sf_payload_HEX
import all FictionetProtoHttpsig.Groups.sf_payload_Utf8_new
import all FictionetProtoHttpsig.Groups.sf_payload_emit_display_byte
import all FictionetProtoHttpsig.Groups.sf_payload_emit_display_loop
import all FictionetProtoHttpsig.Groups.sf_printable
import all FictionetProtoHttpsig.Groups.sf_serialize_emit_bare
import all FictionetProtoHttpsig.Groups.sf_serialize_write_bare

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private def displayWire (c : UInt8) : List UInt8 :=
  (StructuredFields.displayEscape c).map (fun ch => UInt8.ofNat ch.toNat)

private theorem display_hex_index (i : U8) (bound : i.val < 16) :
    ∃ octet, Array.index_usize sf.payload.HEX (UScalar.cast .Usize i) = .ok octet ∧
      toByte octet = UInt8.ofNat (StructuredFields.hexChar i.val).toNat := by
  let index := UScalar.cast .Usize i
  have indexVal : index.val = i.val := U8.cast_Usize_val_eq i
  obtain ⟨octet, read, found⟩ := returns
    (Array.index_usize_spec sf.payload.HEX index (by simp [indexVal, bound]))
  refine ⟨octet, read, ?_⟩
  let check (n : Fin 16) := toByte (sf.payload.HEX.val[n.val]'(by simp)) =
    UInt8.ofNat (StructuredFields.hexChar n.val).toNat
  have checked : ∀ n, check n := by
    unfold check sf.payload.HEX
    decide +kernel
  rw [found]
  simpa [check, indexVal] using checked ⟨i.val, bound⟩

private theorem display_wire_cases (c : U8) :
    displayWire (toByte c) =
      if ((c >= 32#u8) && (c <= 126#u8)) && (c != 34#u8) && (c != 37#u8)
      then [toByte c]
      else [37, UInt8.ofNat (StructuredFields.hexChar (c.val / 16)).toNat,
        UInt8.ofNat (StructuredFields.hexChar (c.val % 16)).toNat] := by
  let test (i : Fin 256) :=
    let c := displayOctet i
    displayWire (toByte c) =
      if ((c >= 32#u8) && (c <= 126#u8)) && (c != 34#u8) && (c != 37#u8)
      then [toByte c]
      else [37, UInt8.ofNat (StructuredFields.hexChar (c.val / 16)).toNat,
        UInt8.ofNat (StructuredFields.hexChar (c.val % 16)).toNat]
  have verified : ∀ i, test i := by decide +kernel
  have checked := verified ⟨c.val, by scalar_tac⟩
  simpa only [test, octet_val] using checked

private def WritesDisplay (writer : sf.payload.Writer) (out : Slice U8) (values : List UInt8)
    (run : Result (core.result.Result Unit sf.Error × sf.payload.Writer × Slice U8)) : Prop :=
  ∃ next after, run = .ok (.Ok (), next, after) ∧
    next.at.val = writer.at.val + values.length ∧ after.val.length = out.val.length ∧
    after.val.map toByte = writeOctets values writer.at.val (out.val.map toByte)

private theorem push_display (writer : sf.payload.Writer) (out : Slice U8) (c : U8)
    (room : writer.at.val < out.val.length) :
    WritesDisplay writer out [toByte c] (writer.push out c) := by
  have capacity := write_byte_capacity writer out c
  rw [ite_eq_left room] at capacity
  obtain ⟨next, after, run, count, _, len, content⟩ := capacity
  exact ⟨next, after, run, count, len, by rw [content, List.map_set, writeOctets, writeOctets]⟩

private theorem display_wire_stores (writer : sf.payload.Writer) (out : Slice U8) (c : U8)
    (room : writer.at.val + (displayWire (toByte c)).length ≤ out.val.length) :
    WritesDisplay writer out (displayWire (toByte c)) (sf.payload.emit_display_byte writer out c) := by
  rw [display_wire_cases] at room ⊢
  let literal := ((c >= 32#u8) && (c <= 126#u8)) && (c != 34#u8) && (c != 37#u8)
  change writer.at.val + (if literal then _ else (_ : List UInt8)).length ≤ out.val.length at room
  change WritesDisplay writer out (if literal then _ else _) _
  have emit := sf.payload.emit_display_byte.eq_def writer out c
  simp only [sf.printable, bind_ok] at emit
  change sf.payload.emit_display_byte writer out c = (if literal then _ else _) at emit
  by_cases plain : literal = true
  · rw [ite_eq_left plain] at room ⊢
    rw [emit, ite_eq_left plain]
    exact push_display writer out c (by simp at room; omega)
  · rw [ite_eq_right plain] at room ⊢
    have enough : writer.at.val + 3 ≤ out.val.length := room
    clear room
    obtain ⟨afterPct, withPct, pushPct, pctAt, pctLen, pctContent⟩ :=
      push_display writer out 37#u8 (by omega)
    obtain ⟨high, shifted, highVal, _⟩ := returns
      (U8.ShiftRight_IScalar_spec c 4#i32 (by decide) (by decide))
    have highEq : high.val = c.val / 16 := by
      rw [show high.val = c.val >>> 4 from highVal, Nat.shiftRight_eq_div_pow]
    have byteBound : c.val < 256 := by scalar_tac
    obtain ⟨highHex, highRead, highByte⟩ := display_hex_index high (by omega)
    obtain ⟨afterHi, withHi, pushHi, hiAt, hiLen, hiContent⟩ :=
      push_display afterPct withPct highHex (by
        change afterPct.at.val = writer.at.val + 1 at pctAt
        omega)
    let low := c &&& 15#u8
    have lowVal : low.val = c.val % 16 := by
      rw [show low.val = c.val &&& 15 from UScalar.val_and _ _]
      exact Nat.and_two_pow_sub_one_eq_mod c.val 4
    obtain ⟨lowHex, lowRead, lowByte⟩ := display_hex_index low (by omega)
    obtain ⟨next, after, pushLo, loAt, loLen, loContent⟩ :=
      push_display afterHi withHi lowHex (by
        change afterPct.at.val = writer.at.val + 1 at pctAt
        change afterHi.at.val = afterPct.at.val + 1 at hiAt
        omega)
    change afterPct.at.val = writer.at.val + 1 at pctAt
    change afterHi.at.val = afterPct.at.val + 1 at hiAt
    change next.at.val = afterHi.at.val + 1 at loAt
    refine ⟨next, after, ?_, by simp; omega, (loLen.trans hiLen).trans pctLen, ?_⟩
    · rw [emit, ite_eq_right plain]
      simp [pushPct, shifted, lift, highRead, pushHi, low, lowRead, pushLo, bind_ok, branch_ok]
    · rw [loContent, hiContent, pctContent, hiAt, pctAt, highByte, lowByte, highEq, lowVal]
      rfl

private theorem writeOctets_append (first rest output : List UInt8) (cursor : Nat) :
    writeOctets (first ++ rest) cursor output =
      writeOctets rest (cursor + first.length) (writeOctets first cursor output) := by
  induction first generalizing cursor output with
  | nil => rfl
  | cons h tail ih =>
    simp only [List.cons_append, writeOctets, List.length_cons]
    rw [ih]
    congr 1
    omega

private theorem emit_display_loop_stores (wire output : Slice U8) (cursor : Usize)
    (writer : sf.payload.Writer) (state : sf.payload.Utf8) (value : List UInt8)
    (decoded : StructuredFields.parseDisplay (((wire.val.drop cursor.val).map charOf) ++ ['"']) =
      some (value, []))
    (valid : DisplayUtf8Valid state value) (within : cursor.val ≤ wire.val.length)
    (room : writer.at.val + (value.flatMap displayWire ++ [34]).length ≤ output.val.length) :
    WritesDisplay writer output (value.flatMap displayWire ++ [34])
      (sf.payload.emit_display_loop writer output wire cursor state) := by
  induction value generalizing cursor output writer state with
  | nil =>
    have stopped : ¬ cursor < Slice.len wire := by
      intro active
      have inside : cursor.val < wire.val.length := by
        simpa using (UScalar.lt_equiv _ _).mp active
      have nonempty : (wire.val.drop cursor.val).map charOf ≠ [] := by
        intro empty
        exact (Nat.not_le_of_gt inside) (List.drop_eq_nil_iff.mp (List.map_eq_nil_iff.mp empty))
      obtain ⟨_, _, _, _, _, values⟩ := display_decode_step _ [] nonempty decoded
      contradiction
    have done : state.finish = .ok (.Ok ()) := valid
    rw [sf.payload.emit_display_loop]
    simp only [stopped, ite_false, done, bind_ok, branch_ok]
    exact push_display writer output 34#u8 (by simp at room; omega)
  | cons byte more ih =>
    have inside : cursor.val < wire.val.length := by
      by_contra! past
      rw [List.drop_eq_nil_of_le past] at decoded
      simp [StructuredFields.parseDisplay] at decoded
    have active : cursor < Slice.len wire := by simpa using inside
    have nonempty : (wire.val.drop cursor.val).map charOf ≠ [] := by
      intro empty
      exact (Nat.not_le_of_gt inside) (List.drop_eq_nil_iff.mp (List.map_eq_nil_iff.mp empty))
    obtain ⟨code, rest, tail, step, remainder, values⟩ :=
      display_decode_step _ (byte :: more) nonempty decoded
    obtain ⟨rfl, rfl⟩ := List.cons.inj values
    obtain ⟨status, next, read, _, nextBound, checked⟩ :=
      display_byte_refines wire cursor (wire.val.drop cursor.val) rfl within
    rw [step] at checked
    obtain ⟨octet, rfl, rfl, _, suffix⟩ := checked
    obtain ⟨state', advances, tailValid⟩ := valid
    rw [octet_roundTrip] at advances
    rw [← suffix] at remainder
    let first := displayWire (toByte octet)
    let restWire := more.flatMap displayWire ++ [34]
    change writer.at.val + (first ++ more.flatMap displayWire ++ [34]).length ≤ output.val.length at room
    simp only [List.length_append, List.length_cons, List.length_nil] at room
    obtain ⟨afterFirst, firstOut, wrote, offset, firstLen, firstEq⟩ :=
      display_wire_stores writer output octet (by change writer.at.val + first.length ≤ output.val.length; omega)
    have enough : afterFirst.at.val + restWire.length ≤ firstOut.val.length := by
      change afterFirst.at.val = writer.at.val + first.length at offset
      simp only [restWire, List.length_append, List.length_cons, List.length_nil]
      omega
    obtain ⟨stop, final, run, count, afterLen, content⟩ :=
      ih firstOut next afterFirst state' remainder tailValid nextBound enough
    have nextCount : afterFirst.at.val = writer.at.val + first.length := offset
    refine ⟨stop, final, ?_, ?_, afterLen.trans firstLen, ?_⟩
    · rw [sf.payload.emit_display_loop]
      simp [active, read, advances, bind_ok, branch_ok, wrote, run]
    · change stop.at.val = writer.at.val + (first ++ more.flatMap displayWire ++ [34]).length
      simp only [List.length_append, List.length_cons, List.length_nil] at count ⊢
      omega
    · change final.val.map toByte = writeOctets (first ++ more.flatMap displayWire ++ [34])
        writer.at.val (output.val.map toByte)
      rw [List.append_assoc, writeOctets_append, content, firstEq, nextCount]

private theorem display_emit_stores (writer : sf.payload.Writer) (wire out : Slice U8) (value : List UInt8)
    (decoded : StructuredFields.parseDisplay (wire.val.map charOf ++ ['"']) = some (value, []))
    (valid : DisplayUtf8Valid ⟨0#u8, 128#u8, 191#u8⟩ value)
    (room : writer.at.val + (37 :: 34 :: value.flatMap displayWire ++ [34]).length ≤ out.val.length) :
    WritesDisplay writer out (37 :: 34 :: value.flatMap displayWire ++ [34])
      (sf.payload.emit_display writer out wire) := by
  simp only [List.length_cons, List.length_append, List.length_nil] at room
  obtain ⟨afterPct, withPct, pct, pctAt, pctLen, pctEq⟩ :=
    push_display writer out 37#u8 (by omega)
  change afterPct.at.val = writer.at.val + 1 at pctAt
  obtain ⟨afterQuote, withQuote, quote, quoteAt, quoteLen, quoteEq⟩ :=
    push_display afterPct withPct 34#u8 (by omega)
  have quotePos : afterQuote.at.val = writer.at.val + 1 + 1 := by
    change afterQuote.at.val = afterPct.at.val + 1 at quoteAt
    omega
  obtain ⟨stop, final, run, count, len, eq⟩ :=
    emit_display_loop_stores wire withQuote 0#usize afterQuote ⟨0#u8, 128#u8, 191#u8⟩
      value (by simpa using decoded) valid (by simp)
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  refine ⟨stop, final, ?_, ?_, (len.trans quoteLen).trans pctLen, ?_⟩
  · simp [sf.payload.emit_display, pct, quote, bind_ok, branch_ok, sf.payload.Utf8.new, run]
  · simp only [List.length_cons, List.length_append, List.length_nil] at count ⊢
    omega
  · rw [eq, quoteEq, pctEq, quotePos, pctAt]
    rfl

private theorem display_wire_rfc (value : List UInt8) :
    value.flatMap displayWire =
      (value.flatMap StructuredFields.displayEscape).map (fun ch => UInt8.ofNat ch.toNat) := by
  induction value with
  | nil => rfl
  | cons c tail ih => simp [displayWire, ih]

private def fromByte (octet : UInt8) : U8 := U8.ofNatCore octet.toNat octet.toNat_lt

private theorem from_toByte (octet : U8) : fromByte (toByte octet) = octet := by
  apply UScalar.eq_imp
  have within : octet.val < 256 := by scalar_tac
  simp [fromByte, toByte, Nat.mod_eq_of_lt within]

private theorem fromByte_char (octet : UInt8) : charOf (fromByte octet) = Char.ofNat octet.toNat := by
  simp [charOf, fromByte]

private theorem write_octets_slot (values output : List UInt8) (start pos : Nat)
    (room : start + values.length ≤ output.length) :
    (writeOctets values start output)[pos]? =
      if start ≤ pos ∧ pos < start + values.length
      then values[pos - start]? else output[pos]? := by
  induction values generalizing output start with
  | nil => simp [writeOctets]
  | cons head tail ih =>
    have roomHere : start < output.length := by simp only [List.length_cons] at room; omega
    rw [writeOctets, ih _ _ (by rw [List.length_set]; simp only [List.length_cons] at room; omega)]
    by_cases here : pos = start
    · subst pos
      simp [List.getElem?_set_self roomHere]
    · by_cases later : start + 1 ≤ pos ∧ pos < start + 1 + tail.length
      · have covers : start ≤ pos ∧ pos < start + (head :: tail).length := by simp; omega
        have offset : pos - start = (pos - (start + 1)) + 1 := by omega
        rw [ite_eq_left later, ite_eq_left covers, offset]
        rfl
      · have outside : ¬ (start ≤ pos ∧ pos < start + (head :: tail).length) := by simp; omega
        rw [ite_eq_right later, ite_eq_right outside, List.getElem?_set_ne (Ne.symm here)]

private theorem display_output_at (out encoded : Slice U8) (start : Nat) (bytes : List UInt8)
    (sameSize : encoded.val.length = out.val.length)
    (stored : encoded.val.map toByte = writeOctets bytes start (out.val.map toByte))
    (room : start + bytes.length ≤ out.val.length) :
    OutputAt out encoded start (bytes.map fromByte) := by
  refine ⟨sameSize, ?_⟩
  intro i
  have raw := congrArg (fun ls : List UInt8 => ls[i]?) stored
  simp only [List.getElem?_map] at raw
  rw [write_octets_slot _ _ start i (by simpa using room)] at raw
  have mapped := congrArg (Option.map fromByte) raw
  by_cases inside : start ≤ i ∧ i < start + bytes.length
  · simp only [List.length_map, ite_eq_left inside, List.getElem?_map]
    simpa only [ite_eq_left inside, Option.map_map, Function.comp_def, from_toByte, Option.map_id_apply'] using mapped
  · simp only [List.length_map, ite_eq_right inside]
    simpa only [ite_eq_right inside, List.getElem?_map, Option.map_map, Function.comp_def,
      from_toByte, Option.map_id_apply'] using mapped

/-- A valid Display String source serializes canonically at an arbitrary
    output cursor, preserving every slot outside its reserved range. -/
theorem emit_display_refines (input out : Slice U8) (writer : sf.payload.Writer) (span : sf.Span)
    (bytes : List UInt8) (value : String) (wire : List Char)
    (ordered : span.start.val ≤ span.end.val) (inside : span.end.val ≤ input.val.length)
    (parsed : StructuredFields.parseDisplay
      ((input.val.slice span.start.val span.end.val).map charOf ++ ['"']) = some (bytes, []))
    (utf8 : String.fromUTF8? bytes.toByteArray = some value)
    (serialized : StructuredFields.serializeBare (.display value) = some wire)
    (room : writer.at.val + wire.length ≤ out.val.length) :
    ∃ stop encoded octets, sf.serialize.emit_bare input writer out (.Display span) =
        .ok (.Ok (), stop, encoded) ∧
      stop.at.val = writer.at.val + octets.length ∧ octets.map charOf = wire ∧
      OutputAt out encoded writer.at.val octets := by
  have access := span_bounds span input
  rw [ite_eq_left ⟨ordered, inside⟩] at access
  obtain ⟨source, sliced, body, _⟩ := access
  have sourceParsed : StructuredFields.parseDisplay (source.val.map charOf ++ ['"']) = some (bytes, []) := by
    rwa [body]
  have valid := (displayUtf8Valid_iff_fromUTF8 bytes).mpr (by rw [utf8]; rfl)
  have toBytes : value.toUTF8 = bytes.toByteArray := by
    unfold String.fromUTF8? at utf8
    split at utf8
    · cases Option.some.inj utf8
      rfl
    · contradiction
  have valueBytes : value.toUTF8.data.toList = bytes := by
    rw [toBytes]
    simp
  have wireEq : '%' :: '"' :: bytes.flatMap StructuredFields.displayEscape ++ ['"'] = wire := by
    exact Option.some.inj (by simpa only [StructuredFields.serializeBare, valueBytes] using serialized)
  let raw := 37 :: 34 :: bytes.flatMap displayWire ++ [34]
  have octets : raw = wire.map (fun ch => UInt8.ofNat ch.toNat) := by
    rw [← wireEq]
    simp only [raw, List.map_cons, List.map_append, display_wire_rfc]
    rfl
  have capacity : writer.at.val + raw.length ≤ out.val.length := by simpa only [octets, List.length_map] using room
  obtain ⟨stop, encoded, run, cursor, size, stored⟩ :=
    display_emit_stores writer source out bytes sourceParsed valid capacity
  refine ⟨stop, encoded, raw.map fromByte, ?_, by simpa only [List.length_map] using cursor, ?_,
    display_output_at out encoded writer.at.val raw size stored capacity⟩
  · simp [sf.serialize.emit_bare, sliced, branch_ok, run]
  · have allAscii : wire.all (fun c => c.toNat < 128) = true := by
      rw [← wireEq]
      simp only [List.all_cons, List.all_append, StructuredFields.displayBody_ascii]
      decide
    rw [octets]
    simpa only [List.map_map, Function.comp_def, fromByte_char] using
      StructuredFields.ascii_octet_roundTrip wire allAscii

/-- The public translated Display String writer serializes an accepted span
    to the RFC canonical octets and preserves the unused output suffix. -/
theorem display_write_refines (input out : Slice U8) (span : sf.Span) (bytes : List UInt8)
    (value : String) (ordered : span.start.val ≤ span.end.val) (inside : span.end.val ≤ input.val.length)
    (parsed : StructuredFields.parseDisplay
        (((input.val.drop span.start.val).take (span.end.val - span.start.val)).map charOf ++ ['"']) =
      some (bytes, []))
    (utf8 : String.fromUTF8? bytes.toByteArray = some value)
    (room : ('%' :: '"' :: value.toUTF8.data.toList.flatMap StructuredFields.displayEscape ++ ['"']).length ≤
      out.val.length) :
    ∃ canonical count after, StructuredFields.serializeBare (.display value) = some canonical ∧
      sf.serialize.write_bare input (.Display span) out = .ok (.Ok count, after) ∧
      count.val = canonical.length ∧ after.val.length = out.val.length ∧
      after.val.map (fun octet => UInt8.ofNat octet.val) =
        canonical.map (fun ch => UInt8.ofNat ch.toNat) ++
          (out.val.map (fun octet => UInt8.ofNat octet.val)).drop canonical.length := by
  let canonical := '%' :: '"' :: value.toUTF8.data.toList.flatMap StructuredFields.displayEscape ++ ['"']
  have serial : StructuredFields.serializeBare (.display value) = some canonical := rfl
  obtain ⟨stop, after, octets, run, cursor, chars, layout⟩ :=
    emit_display_refines input out ⟨0#usize⟩ span bytes value canonical ordered inside parsed utf8 serial
      (by change 0 + canonical.length ≤ out.val.length; simpa only [zero_add] using room)
  have octetLength : octets.length = canonical.length := by
    simpa only [List.length_map] using congrArg List.length chars
  refine ⟨canonical, stop.at, after, serial, ?_, by simpa [octetLength] using cursor, layout.1, ?_⟩
  · simp [sf.serialize.write_bare, run, branch_ok]
  · have maps (octet : U8) : toByte octet = UInt8.ofNat (charOf octet).toNat := by
      let check (i : Fin 256) := toByte (displayOctet i) = UInt8.ofNat (charOf (displayOctet i)).toNat
      have checked : ∀ i, check i := by decide +kernel
      simpa only [check, octet_val] using checked ⟨octet.val, by scalar_tac⟩
    have fromChars : octets.map toByte = canonical.map (fun ch => UInt8.ofNat ch.toNat) := by
      rw [← chars, List.map_map]
      exact List.map_congr_left (fun octet _ => maps octet)
    change after.val.map toByte = canonical.map (fun ch => UInt8.ofNat ch.toNat) ++
      (out.val.map toByte).drop canonical.length
    rw [outputAt_zero out after octets layout, List.map_append, List.map_drop, fromChars, octetLength]

private theorem display_byte_slice_chars (bytes : List U8) :
    (bytes.map (fun octet => UInt8.ofNat octet.val)).map (fun b => Char.ofNat b.toNat) =
      bytes.map charOf := by
  rw [List.map_map]
  apply List.map_congr_left
  intro c _
  have bounded : c.val < 256 := by scalar_tac
  simp [charOf, UInt8.toNat_ofNat_of_lt' bounded]

/-- Writing a represented Display String and reading the resulting Bare Item
    recovers the original Unicode value and consumes exactly the canonical
    wire prefix. Both operations preserve the unused output suffix. -/
theorem display_roundTrip (input out : Slice U8) (span : sf.Span) (value : String)
    (represents : BareRepresents input (.Display span) (.display value))
    (room : ('%' :: '"' :: value.toUTF8.data.toList.flatMap StructuredFields.displayEscape ++ ['"']).length ≤
      out.val.length) (used : Usize) :
    ∃ canonical count written next parsedSpan,
      StructuredFields.serializeBare (.display value) = some canonical ∧
      sf.serialize.write_bare input (.Display span) out = .ok (.Ok count, written) ∧
      count.val = canonical.length ∧ written.val.length = out.val.length ∧
      written.val.map charOf = canonical ++ (out.val.drop count.val).map charOf ∧
      sf.Reader.bare ⟨0#usize, used⟩ written = .ok (.Ok (.Display parsedSpan), next) ∧
      next.at = count ∧ next.used = used ∧
      BareRepresents written (.Display parsedSpan) (.display value) := by
  obtain ⟨ordered, bound, bytes, body, utf8⟩ := represents
  obtain ⟨canonical, count, written, serialized, write, amount, fits, octets⟩ :=
    display_write_refines input out span bytes value ordered bound body utf8 room
  have output : written.val.map charOf =
      canonical ++ (out.val.drop count.val).map charOf := by
    have mapped := congrArg (List.map (fun b : UInt8 => Char.ofNat b.toNat)) octets
    rw [List.map_append, display_byte_slice_chars,
      StructuredFields.ascii_octet_roundTrip _ (StructuredFields.serializeBare_ascii _ _ serialized),
      ← List.map_drop, display_byte_slice_chars] at mapped
    simpa only [amount] using mapped
  have countBound : count.val ≤ out.val.length := by
    rw [amount]
    simp only [StructuredFields.serializeBare, Option.some.injEq] at serialized
    simpa [← serialized] using room
  have read := bare_refines written ⟨0#usize, used⟩ (by simp)
  obtain ⟨result, next, run, _, nextBound, arena, checked⟩ := read
  have parsed : StructuredFields.bare ((written.val.drop (0#usize).val).map charOf) =
      some (.display value, (out.val.drop count.val).map charOf) := by
    change StructuredFields.bare ((written.val.drop 0).map charOf) = _
    rw [List.drop_zero, output]
    exact StructuredFields.display_prefix_roundTrip _ _ _ serialized
  rw [parsed] at checked
  obtain ⟨raw, rfl, decoded, suffix⟩ := checked
  cases raw <;> try (exfalso; exact decoded)
  case Boolean truth => cases truth <;> exact False.elim decoded
  case Display parsedSpan =>
    have stopped : next.at = count := by
      apply UScalar.eq_imp
      have equalLength := congrArg List.length suffix
      simp only [List.length_map, List.length_drop, fits] at equalLength
      omega
    exact ⟨canonical, count, written, next, parsedSpan, serialized, write, amount, fits, output,
      run, stopped, arena, decoded⟩

end HttpsigInterface
