import QuicRules

open Aeneas Aeneas.Std Result fictionet_proto_http3 fictionet_proto_quic
open quic

namespace PacketNumberProofs

/-- RFC 9000 sections 1.3 and 17.1: unsigned network byte order.
This grammar uses natural numbers, independently of machine registers. -/
def network : List U8 → Nat
  | [] => 0
  | byte :: rest => byte.val * 256 ^ rest.length + network rest

/-- RFC 9000 section 17.1: the selected width is one through four octets.
The result gives the truncated number and its half-open wire span.
The width comes from the unprotected packet header; reconstruction of the
full packet number uses connection state and is outside this field grammar. -/
def grammar (width : Nat) (wire : List U8) : Except quic.Error (Nat × Nat × Nat) :=
  if width < 1 ∨ 4 < width then .error .PacketNumber
  else if wire.length < width then .error (.Shape .Cut)
  else .ok (network (wire.take width), 0, width)

private theorem network_bound (wire : List U8) : network wire < 256 ^ wire.length := by
  induction wire with
  | nil => simp [network]
  | cons byte rest ih =>
    have hb : byte.val < 256 := by scalar_tac
    have hm := Nat.mul_le_mul_right (256 ^ rest.length) (show byte.val ≤ 255 by omega)
    simp only [network, List.length_cons, pow_succ]
    omega

private theorem network_append (left right : List U8) :
    network (left ++ right) = network left * 256 ^ right.length + network right := by
  induction left with
  | nil => simp [network]
  | cons byte rest ih =>
    simp only [List.cons_append, network, List.length_append, pow_add, ih]
    simp [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

/-- An internal relation between the register and the wire prefix.
Only the proof bridge refers to the translated parser state. -/
private def represents (pre : List U8) (width : Nat) (s : ReadPacketNumber) : Prop :=
  s.have.val = pre.length ∧ s.len.val = width ∧ s.value.val = network pre

private def advance (s : ReadPacketNumber) (byte : U8) : ReadPacketNumber :=
  {s with
    value := (⟨s.value.bv <<< 8⟩ : U32) ||| core.convert.num.FromU32U8.from byte
    «have» := core.num.U8.saturating_add s.have 1#u8}

private theorem advance_represents (pre : List U8) (width : Nat) (s : ReadPacketNumber)
    (b : U8) (hr : represents pre width s) (hw : width ≤ 4) (ho : pre.length < width) :
    represents (pre ++ [b]) width (advance s b) := by
  obtain ⟨hh, hl, hv⟩ := hr
  have hbound := network_bound pre
  have hlen : pre.length ≤ 3 := by omega
  have hpow : 256 ^ pre.length ≤ 256 ^ 3 := Nat.pow_le_pow_right (by decide) hlen
  have hsmall : s.value.val * 256 < 2 ^ 32 := by omega
  have hs : (⟨s.value.bv <<< 8⟩ : U32).val = s.value.val * 256 := by
    change (s.value.bv <<< 8).toNat = _
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt hsmall
  have hb : b.val < 2 ^ 8 := by scalar_tac
  have hvalue : (advance s b).value.val = network pre * 256 + b.val := by
    simp only [advance, UScalar.val_or, hs, core.convert.num.FromU32U8.from_val_eq]
    rw [hv, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hb]
  unfold represents
  refine ⟨?_, hl, ?_⟩
  · simp only [advance, Feed.u8_sat_add_val, List.length_append, List.length_singleton, hh]
    have : (1#u8).val = 1 := by simp
    omega
  · simpa [network_append, network] using hvalue

private def found (s : ReadPacketNumber) : Option quic.PacketNumber :=
  if s.have = s.len then some ⟨s.value, s.len⟩ else none

private theorem byte_refines (s : ReadPacketNumber) (b : U8) :
    ReadPacketNumber.byte s b = ok (.Ok (found (advance s b)), advance s b) := by
  obtain ⟨up, hup, _, hbv⟩ := Feed.ok_of_spec
    (U32.ShiftLeft_IScalar_spec s.value 8#i32 (by simp) (by simp))
  have he : up = (⟨s.value.bv <<< 8⟩ : U32) := by
    apply (UScalar.eq_equiv_bv_eq _ _).mpr
    simpa using hbv
  simp only [ReadPacketNumber.byte, hup, he, lift, bind_ok, advance, found]
  split <;> rename_i h <;> simp only [h, ite_true, ite_false]

private def read : List U8 → ReadPacketNumber → Nat × Option quic.PacketNumber × ReadPacketNumber
  | [], s => (0, none, s)
  | b :: rest, s =>
    let next := advance s b
    match found next with
    | some value => (1, some value, next)
    | none =>
      let (n, value, last) := read rest next
      (n + 1, value, last)

private theorem read_none_out (wire : List U8) (s : ReadPacketNumber)
    (h : (read wire s).2.1 = none) : (read wire s).2.2.out = s.out := by
  induction wire generalizing s with
  | nil => rfl
  | cons b rest ih =>
    cases hf : found (advance s b) with
    | some value => simp [read, hf] at h
    | none =>
      simp only [read, hf] at h ⊢
      exact ih (advance s b) h

private theorem read_short (pre wire : List U8) (width : Nat) (s : ReadPacketNumber)
    (hr : represents pre width s) (hw : width ≤ 4)
    (hshort : pre.length + wire.length < width) :
    ∃ last, read wire s = (wire.length, none, last) ∧
      represents (pre ++ wire) width last := by
  induction wire generalizing pre s with
  | nil => exact ⟨s, by simp [read], by simpa using hr⟩
  | cons b rest ih =>
    have hn := advance_represents pre width s b hr hw (by simp_all; omega)
    have hne : (advance s b).have ≠ (advance s b).len := by
      intro he
      have := congrArg UScalar.val he
      simp only [represents, List.length_append, List.length_singleton] at hn
      simp only [List.length_cons] at hshort
      omega
    have hf : found (advance s b) = none := by simp [found, hne]
    obtain ⟨last, hl, hv⟩ := ih (pre ++ [b]) (advance s b) hn (by simp_all; omega)
    refine ⟨last, ?_, ?_⟩
    · simp [read, hf, hl, Nat.add_comm]
    · simpa [List.append_assoc] using hv

private theorem read_full (body suffix pre : List U8) (width : Nat) (s : ReadPacketNumber)
    (hr : represents pre width s) (hw : width ≤ 4)
    (hopen : pre.length < width) (hfull : pre.length + body.length = width) :
    ∃ value last, read (body ++ suffix) s = (body.length, some value, last) ∧
      represents (pre ++ body) width last ∧
      value.value.val = network (pre ++ body) ∧ value.len.val = width := by
  induction body generalizing pre s with
  | nil => simp only [List.length_nil, Nat.add_zero] at hfull; omega
  | cons b rest ih =>
    have hn := advance_represents pre width s b hr hw hopen
    cases rest with
    | nil =>
      have he : (advance s b).have = (advance s b).len := by
        apply Feed.u8_eq
        simp only [represents, List.length_append, List.length_singleton] at hn
        simp only [List.length_cons, List.length_nil] at hfull
        omega
      refine ⟨⟨(advance s b).value, (advance s b).len⟩, advance s b, ?_, hn, hn.2.2, hn.2.1⟩
      simp [read, found, he]
    | cons c rest =>
      have hne : (advance s b).have ≠ (advance s b).len := by
        intro he
        have := congrArg UScalar.val he
        simp only [represents, List.length_append, List.length_singleton] at hn
        simp only [List.length_cons] at hfull
        omega
      have hf : found (advance s b) = none := by simp [found, hne]
      obtain ⟨value, last, hl, hv, hval, hlen⟩ :=
        ih (pre ++ [b]) (advance s b) hn
          (by simp_all; omega) (by simp_all; omega)
      refine ⟨value, last, ?_, ?_, ?_, hlen⟩
      · rw [List.cons_append, read, hf, hl]
        simp only [List.length_cons, Nat.add_comm]
      · simpa [List.append_assoc] using hv
      · simpa [List.append_assoc] using hval

private def continueRead (rest : List U8)
    (r : Nat × Option quic.PacketNumber × ReadPacketNumber) :
    Nat × Option quic.PacketNumber × ReadPacketNumber :=
  match r.2.1 with
  | some _ => r
  | none =>
    let (n, value, last) := read rest r.2.2
    (r.1 + n, value, last)

private theorem read_append (left right : List U8) (s : ReadPacketNumber) :
    read (left ++ right) s = continueRead right (read left s) := by
  induction left generalizing s with
  | nil => simp [read, continueRead]
  | cons b rest ih =>
    simp only [List.cons_append, read]
    cases hf : found (advance s b) with
    | some value => simp [continueRead]
    | none =>
      rw [ih]
      rcases hr : read rest (advance s b) with ⟨n, value, last⟩
      cases value <;> simp [continueRead, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private def queued (value : Option quic.PacketNumber) (s : ReadPacketNumber) : ReadPacketNumber :=
  match value with
  | none => s
  | some v => {s with «have» := s.len, out := some (.Ok (.Last v))}

private theorem loop_unfold {I : Type} (source : fictionet_core.Source I U8)
    (input : I) (s : ReadPacketNumber) (did : Bool) :
    ReadPacketNumber.Insts.Fictionet_coreSMU8.step_loop source input s did = (do
      let r ← ReadPacketNumber.Insts.Fictionet_coreSMU8.step_loop.body source input s did
      match r with
      | .cont (input1, s1, did1) =>
        ReadPacketNumber.Insts.Fictionet_coreSMU8.step_loop source input1 s1 did1
      | .done x => ok x) := by
  conv_lhs => unfold ReadPacketNumber.Insts.Fictionet_coreSMU8.step_loop; rw [loop]
  dsimp only
  congr 1
  funext r
  rcases r with ⟨input1, s1, did1⟩ | x <;>
    simp [ReadPacketNumber.Insts.Fictionet_coreSMU8.step_loop]

private theorem loop_refines {I : Type} (source : fictionet_core.Source I U8)
    (bytes : I → List U8) (law : QuicVarint.SourceLaw source bytes)
    (wire : List U8) (input : I) (hi : bytes input = wire)
    (s : ReadPacketNumber) (did : Bool) :
    ∃ input1,
      ReadPacketNumber.Insts.Fictionet_coreSMU8.step_loop source input s did =
        ok (queued (read wire s).2.1 (read wire s).2.2, input1, did || !wire.isEmpty) ∧
      bytes input1 = wire.drop (read wire s).1 := by
  induction wire generalizing input s did with
  | nil =>
    obtain ⟨item, rest, hn, hp⟩ := law input
    rw [hi] at hp
    obtain ⟨rfl, hr⟩ := hp
    refine ⟨rest, ?_, by simpa [read] using hr⟩
    rw [loop_unfold]
    simp [ReadPacketNumber.Insts.Fictionet_coreSMU8.step_loop.body, hn, read, queued]
  | cons b rest ih =>
    obtain ⟨item, tail, hn, hp⟩ := law input
    rw [hi] at hp
    obtain ⟨rfl, ht⟩ := hp
    rw [loop_unfold]
    cases hf : found (advance s b) with
    | none =>
      obtain ⟨input1, hl, hr⟩ := ih tail ht (advance s b) true
      refine ⟨input1, ?_, ?_⟩
      · simpa [ReadPacketNumber.Insts.Fictionet_coreSMU8.step_loop.body,
          hn, byte_refines, hf, read] using hl
      · simpa [read, hf, Nat.add_comm] using hr
    | some value =>
      refine ⟨tail, ?_, ?_⟩
      · simp [ReadPacketNumber.Insts.Fictionet_coreSMU8.step_loop.body,
          hn, byte_refines, hf, read, queued]
      · simpa [read, hf] using ht

private def initial (width : U8) : ReadPacketNumber := ⟨0#u32, 0#u8, width, none⟩

/-- RFC 9000 section 17.1 permits exactly four packet-number widths. -/
theorem constructor_refinement (width : U8) :
    quic.PacketNumber.parser width = ok (
      if 1 ≤ width.val ∧ width.val ≤ 4 then .Ok (initial width)
      else .Err .PacketNumber) := by
  unfold quic.PacketNumber.parser
  split <;> split_ifs <;> simp_all [initial]; scalar_tac

private theorem initial_represents (width : U8) : represents [] width.val (initial width) := by
  simp [represents, initial, network]

private theorem step_refines {I : Type} (source : fictionet_core.Source I U8)
    (bytes : I → List U8) (law : QuicVarint.SourceLaw source bytes)
    (s : ReadPacketNumber) (now : fictionet_core.Time) (input : I)
    (h : s.have ≠ s.len) :
    ∃ input1,
      ReadPacketNumber.Insts.Fictionet_coreSMU8.step source s now input =
        ok ((if (bytes input).isEmpty then none else some now),
          queued (read (bytes input) s).2.1 (read (bytes input) s).2.2, input1) ∧
      bytes input1 = (bytes input).drop (read (bytes input) s).1 := by
  obtain ⟨input1, hl, hr⟩ := loop_refines source bytes law (bytes input) input rfl s false
  refine ⟨input1, ?_, hr⟩
  simp only [ReadPacketNumber.Insts.Fictionet_coreSMU8.step, h, ite_false, hl, bind_ok]
  cases (bytes input).isEmpty <;> rfl

private theorem read_count (wire : List U8) (s : ReadPacketNumber) :
    (read wire s).1 ≤ wire.length ∧
      ((read wire s).2.1 = none → (read wire s).1 = wire.length) := by
  induction wire generalizing s with
  | nil => simp [read]
  | cons b rest ih =>
    cases hf : found (advance s b) with
    | some value => simp [read, hf]
    | none =>
      have := ih (advance s b)
      simp only [read, hf, List.length_cons]
      refine ⟨by omega, ?_⟩
      intro hn
      have he := this.2 hn
      omega

private theorem read_none_open (wire : List U8) (s : ReadPacketNumber)
    (ho : s.have ≠ s.len) (hn : (read wire s).2.1 = none) :
    (read wire s).2.2.have ≠ (read wire s).2.2.len := by
  induction wire generalizing s with
  | nil => exact ho
  | cons b rest ih =>
    cases hf : found (advance s b) with
    | some value => simp [read, hf] at hn
    | none =>
      have hne : (advance s b).have ≠ (advance s b).len := by
        intro he
        simp [found, he] at hf
      simp only [read, hf] at hn ⊢
      exact ih (advance s b) hne hn

private def consume (wire : List U8) (s : ReadPacketNumber) : ReadPacketNumber × List U8 :=
  if s.have = s.len then (s, wire)
  else
    let (n, value, last) := read wire s
    (queued value last, wire.drop n)

private theorem consume_append (left right : List U8) (s : ReadPacketNumber) :
    consume (left ++ right) s =
      let (s1, unread1) := consume left s
      let (s2, unread2) := consume right s1
      (s2, unread1 ++ unread2) := by
  by_cases ho : s.have = s.len
  · simp [consume, ho]
  · have hc := read_count left s
    cases hr : read left s with
    | mk n tail =>
      cases tail with
      | mk value last =>
        cases value with
        | none =>
          have hn : n = left.length := by simpa only [hr] using hc.2 (by rw [hr])
          have hne := read_none_open left s ho (by rw [hr])
          rw [hr] at hne
          simp only [consume, ho, ite_false, read_append, hr, continueRead, queued]
          simp only [hne, ite_false]
          cases hright : read right last with
          | mk count result =>
            simp [hn, List.drop_append, Nat.add_comm]
        | some value =>
          have hn : n ≤ left.length := by simpa only [hr] using hc.1
          simp [consume, ho, read_append, hr, continueRead, queued, List.drop_append,
            Nat.sub_eq_zero_of_le hn]

private theorem consume_step {I : Type} (source : fictionet_core.Source I U8)
    (bytes : I → List U8) (law : QuicVarint.SourceLaw source bytes)
    (s : ReadPacketNumber) (now : fictionet_core.Time) (input : I) :
    ∃ progress last input1,
      ReadPacketNumber.Insts.Fictionet_coreSMU8.step source s now input =
        ok (progress, last, input1) ∧
      (last, bytes input1) = consume (bytes input) s := by
  by_cases ho : s.have = s.len
  · exact ⟨none, s, input, by simp [ReadPacketNumber.Insts.Fictionet_coreSMU8.step, ho],
      by simp [consume, ho]⟩
  · obtain ⟨input1, hs, hi⟩ := step_refines source bytes law s now input ho
    exact ⟨_, _, input1, hs, by simp [consume, ho, hi]⟩

/-- Execution over a finite list of source states calls only the real
translated step. Bytes left in each source are collected in wire order. -/
def pieces {I : Type} (source : fictionet_core.Source I U8) (bytes : I → List U8)
    (now : fictionet_core.Time) : List I → ReadPacketNumber →
      Result (ReadPacketNumber × List U8)
  | [], s => ok (s, [])
  | input :: rest, s => do
    let step ← ReadPacketNumber.Insts.Fictionet_coreSMU8.step source s now input
    let finalState ← pieces source bytes now rest step.2.1
    ok (finalState.1, bytes step.2.2 ++ finalState.2)

private theorem pieces_consume {I : Type} (source : fictionet_core.Source I U8)
    (bytes : I → List U8) (law : QuicVarint.SourceLaw source bytes)
    (now : fictionet_core.Time) (inputs : List I) (s : ReadPacketNumber) :
    pieces source bytes now inputs s = ok (consume (inputs.map bytes).flatten s) := by
  induction inputs generalizing s with
  | nil =>
    by_cases ho : s.have = s.len <;> simp [pieces, consume, ho, read, queued]
  | cons input rest ih =>
    obtain ⟨progress, last, input1, hs, hc⟩ := consume_step source bytes law s now input
    simp only [pieces, hs, bind_ok, ih, List.map_cons, List.flatten_cons, consume_append]
    rw [← hc]

/-- For every finite partition, repeated real steps leave exactly the same
state, value and unread suffix as one call on the concatenated bytes. -/
theorem cut_invariance {I : Type} (source : fictionet_core.Source I U8)
    (bytes : I → List U8) (law : QuicVarint.SourceLaw source bytes)
    (now : fictionet_core.Time) (left right : List I) (s : ReadPacketNumber)
    (hwire : (left.map bytes).flatten = (right.map bytes).flatten) :
    pieces source bytes now left s = pieces source bytes now right s := by
  rw [pieces_consume source bytes law, pieces_consume source bytes law, hwire]


/-- RFC 9000 section 17.1, for every byte sequence and every finite partition:
the real parser emits exactly the grammar's value and span, or its exact
truncation error. A following field is preserved in order and in full. -/
theorem refinement {I : Type} (source : fictionet_core.Source I U8)
    (bytes : I → List U8) (law : QuicVarint.SourceLaw source bytes)
    (width : U8) (hw : 1 ≤ width.val ∧ width.val ≤ 4)
    (now : fictionet_core.Time) (inputs : List I) :
    ∃ last unread, pieces source bytes now inputs (initial width) = ok (last, unread) ∧
      match grammar width.val (inputs.map bytes).flatten with
      | .ok (number, start, finish) => ∃ field,
          last.out = some (.Ok (.Last field)) ∧ field.value.val = number ∧
          field.len.val = width.val ∧ start = 0 ∧ finish = width.val ∧
          unread = (inputs.map bytes).flatten.drop finish ∧
          ReadPacketNumber.Insts.Fictionet_codecParseParsePacketNumberError.end last =
            ok (.Ok (), last)
      | .error error => last.out = none ∧ unread = [] ∧
          ReadPacketNumber.Insts.Fictionet_codecParseParsePacketNumberError.end last =
            ok (.Err error, last) := by
  let wire := (inputs.map bytes).flatten
  have hopen : (initial width).have ≠ (initial width).len := by
    intro he
    have := congrArg UScalar.val he
    simp [initial] at this
    omega
  have hvalid : ¬(width.val < 1 ∨ 4 < width.val) := by omega
  refine ⟨(consume wire (initial width)).1, (consume wire (initial width)).2, ?_, ?_⟩
  · exact pieces_consume source bytes law now inputs (initial width)
  · change (match grammar width.val wire with
      | .ok (number, start, finish) => _
      | .error error => _)
    by_cases hshort : wire.length < width.val
    · obtain ⟨last, hr, hv⟩ := read_short [] wire width.val (initial width)
        (initial_represents width) hw.2 (by simpa using hshort)
      have hout := read_none_out wire (initial width) (by rw [hr])
      rw [hr] at hout
      have hne : last.have ≠ last.len := by
        intro he
        have := congrArg UScalar.val he
        simp only [represents, List.nil_append] at hv
        omega
      simp only [grammar, hvalid, ite_false, hshort, ite_true, consume, hopen, hr, queued]
      refine ⟨hout, List.drop_length, ?_⟩
      simp [ReadPacketNumber.Insts.Fictionet_codecParseParsePacketNumberError.end, hne,
        core.convert.IntoFrom.into, quic.Error.Insts.CoreConvertFromFlaw.from]
    · have henough : width.val ≤ wire.length := by omega
      obtain ⟨field, last, hr, _, hv, hl⟩ := read_full
        (wire.take width.val) (wire.drop width.val) [] width.val (initial width)
        (initial_represents width) hw.2 (by simp only [List.length_nil]; omega)
        (by simp [List.length_take, Nat.min_eq_left henough])
      simp only [List.take_append_drop, List.length_take, Nat.min_eq_left henough] at hr
      simp only [grammar, hvalid, ite_false, hshort, consume, hopen, hr, queued]
      refine ⟨field, rfl, ?_, hl, True.intro, True.intro, rfl, ?_⟩
      · simpa only [List.nil_append] using hv
      · simp [ReadPacketNumber.Insts.Fictionet_codecParseParsePacketNumberError.end]

/-- RFC 9000 sections 1.3 and 17.1: the spec encoder writes the low octets
in network order, retaining the width selected by the packet header. -/
def encoding : Nat → Nat → List U8
  | 0, _ => []
  | n + 1, value => encoding n (value / 256) ++
      [U8.ofNatCore (value % 256) (Nat.mod_lt _ (by decide))]

private theorem encoding_length (width value : Nat) : (encoding width value).length = width := by
  induction width generalizing value with
  | zero => rfl
  | succ n ih => simp [encoding, ih]

private theorem encoding_value (width value : Nat) :
    network (encoding width value) = value % 256 ^ width := by
  induction width generalizing value with
  | zero => simp [encoding, network, Nat.mod_one]
  | succ n ih =>
    simp only [encoding, network_append, List.length_singleton, pow_one, network,
      List.length_nil, pow_zero, Nat.mul_one, Nat.add_zero, ih, U8.ofNatCore_val_eq]
    rw [pow_succ, Nat.mul_comm (256 ^ n), Nat.mod_mul]
    omega

/-- The specification's encoding parses back to every representable value,
with its chosen width and span; any following bytes are outside that span.
This statement uses the spec encoder, rather than translating the emitter. -/
theorem encoding_round_trip (width value : Nat) (suffix : List U8)
    (hw : 1 ≤ width ∧ width ≤ 4) (hv : value < 256 ^ width) :
    grammar width (encoding width value ++ suffix) = .ok (value, 0, width) := by
  have hlen := encoding_length width value
  have ht : (encoding width value ++ suffix).take width = encoding width value := by
    calc
      _ = (encoding width value ++ suffix).take (encoding width value).length :=
        congrArg (fun n => (encoding width value ++ suffix).take n) hlen.symm
      _ = _ := List.take_left
  simp only [grammar, show ¬(width < 1 ∨ 4 < width) by omega, ite_false,
    show ¬(encoding width value ++ suffix).length < width by simp [hlen], ht,
    encoding_value, Nat.mod_eq_of_lt hv]

end PacketNumberProofs

#print axioms PacketNumberProofs.constructor_refinement
#print axioms PacketNumberProofs.cut_invariance
#print axioms PacketNumberProofs.refinement
#print axioms PacketNumberProofs.encoding_round_trip
