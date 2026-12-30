import Dns.Spec.ZoneCutData
import ProtoDnsAcceptanceFields

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsAcceptance

set_option linter.unusedSimpArgs false

/-! ## Whole-message decoder (RFC 1035 4.1, RFC 3597, RFC 4034, RFC 6891, RFC 9460) -/

#rfc_acceptance DnsMessage.read_message_rfc
  (witness := ⟨zero12, by simp [zero12]; scalar_tac, trivial⟩)
  (mutant dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run :=
    fun m _ => ok (0#usize, { m with out := some (.Err (.Shape .Cut)) }))
  (refutes := by
    intro h
    obtain ⟨p0, posF, pF, evs, errOpt, -, hfold, -, -, ⟨res, -, hres, hdec⟩, -⟩ :=
      h zero12 (by simp [zero12]; scalar_tac)
    have hfold_step : ∀ (f : (Usize × dns_message.ReadMessage × List dns_message.Event ×
          Option dns_message.Error × Bool) → Nat → Result _)
        (st st' : _) (a : Nat) (tl : List Nat),
        f st a = ok st' →
        (∀ s x, s.2.2.2.2 = true → f s x = ok s) →
        st'.2.2.2.2 = true →
        List.foldlM f st (a :: tl) = ok st' := by
      intro f st st' a tl hfa hf hdone
      rw [List.foldlM_cons, hfa, bind_tc_ok]
      induction tl with
      | nil => rfl
      | cons hd rest ih =>
        rw [List.foldlM_cons, hf st' hd hdone, bind_tc_ok]
        exact ih
    have hlen12 : zero12.val.length + 2 = 14 := by simp [zero12]
    rw [hlen12, show List.range 14 = 0 :: List.range' 1 13 by decide] at hfold
    rw [hfold_step _ _ (core.num.Usize.saturating_add 0#usize 0#usize,
        { p0 with out := none }, [], some (.Shape .Cut), true) 0 (List.range' 1 13)
      (by simp [DnsMessage.next_eq,
            core.option.Option.take])
      (fun s _ hs => by simp [hs]) rfl] at hfold
    simp only [ok.injEq, Prod.mk.injEq] at hfold
    obtain ⟨-, -, -, rfl, -⟩ := hfold
    have hzero : match Dns.decodeLenient (List.map (fun b : U8 => UInt8.ofBitVec b.bv) zero12.val) with
        | .ok _ => True | .error _ => False := by
      simp [zero12, Dns.decodeLenient, Dns.decodeWith, Dns.be16, Dns.slice, Dns.beNat,
        Dns.decodeQuestions, Dns.decodeRecords, Dns.plainRRs, Dns.optCount,
        Bind.bind, Except.bind, pure, Except.pure]
    rw [← hres] at hzero
    cases res with
    | error _ => exact hzero
    | ok m => cases hdec.1)
  (pin := 16624847784714152463)

/-! ## Per-rule rows: what the reader accepts (RFC 6891 5, 6.1.1, 6.2.6, 7) -/

/-- Two zero octets: one field of the header. -/
def zeroU16 : fictionet_pz.byteorder.U16 := Std.Array.make 2#usize [0#u8, 0#u8] (by simp)

/-- The header the mutants give the reader: every field zero. -/
def h0 : dns_message.Header :=
  ⟨zeroU16, zeroU16, zeroU16, zeroU16, zeroU16, zeroU16⟩

/-- A loop step that sets the done flag stops the fold: the step gives `st'`,
and every later step on a state whose flag is set gives that state back. -/
theorem hfold_step (f : (Usize × dns_message.ReadMessage × List dns_message.Event ×
      Option dns_message.Error × Bool) → Nat → Result (Usize × dns_message.ReadMessage ×
      List dns_message.Event × Option dns_message.Error × Bool))
    (st st' : Usize × dns_message.ReadMessage × List dns_message.Event ×
      Option dns_message.Error × Bool)
    (a : Nat) (tl : List Nat) (hfa : f st a = ok st')
    (hf : ∀ s x, s.2.2.2.2 = true → f s x = ok s) (hdone : st'.2.2.2.2 = true) :
    List.foldlM f st (a :: tl) = ok st' := by
  rw [List.foldlM_cons, hfa, bind_tc_ok]
  induction tl with
  | nil => rfl
  | cons hd rest ih =>
    rw [List.foldlM_cons, hf st' hd hdone, bind_tc_ok]
    exact ih

/-- The reader's loop runs over `List.range (n + 2)`: its first index, then `n + 1` more. -/
theorem range_two_add (n : Nat) : List.range (n + 2) = 0 :: List.range' 1 (n + 1) := by
  rw [List.range_eq_range']; rfl

/-- The first step of the mutants, `Slice::len` of the whole slice, puts the
position at the end of the slice. -/
theorem sat_len (msg : Slice U8) (h : msg.val.length + 65600 ≤ Usize.max) :
    (core.num.Usize.saturating_add 0#usize (Slice.len (Slice.drop msg 0#usize))).val =
      msg.val.length := by
  have h1 : (Slice.len (Slice.drop msg 0#usize)).val = msg.val.length := by simp
  have h0' : (0#usize).val = 0 := by simp
  rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq, h1, h0', Nat.zero_add]
  exact Nat.min_eq_right (by omega)

/-- Octets that place a binary label: a header with one question, whose name
field starts with the label octet 0x41 (RFC 6891 5, RFC 1035 4.1.4). -/
def binLabelOctets : List U8 :=
  [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 65#u8]

/-- The octets above as a slice. -/
def binLabel : Slice U8 := sl binLabelOctets (by simp [binLabelOctets]; scalar_tac)

theorem binLabel_max : binLabel.val.length + 65600 ≤ Usize.max := by
  simp [binLabel, binLabelOctets]; scalar_tac

theorem binLabel_places :
    Dns.placesBinaryLabel (List.map (fun b : U8 => UInt8.ofBitVec b.bv) binLabelOctets) = true := by
  decide +kernel

/-- Twelve zero octets are a valid message (RFC 1035 4.1.1). -/
theorem zero12_valid : Dns.Valid (List.map (fun b : U8 => UInt8.ofBitVec b.bv) zero12.val) := by
  have hzero : match Dns.decode (List.map (fun b : U8 => UInt8.ofBitVec b.bv) zero12.val) with
      | .ok _ => True | .error _ => False := by
    simp [zero12, Dns.decode, Dns.decodeWith, Dns.be16, Dns.slice, Dns.beNat,
      Dns.decodeQuestions, Dns.decodeRecords, Dns.plainRRs, Dns.optCount,
      Bind.bind, Except.bind, pure, Except.pure]
  unfold Dns.Valid
  revert hzero
  cases Dns.decode (List.map (fun b : U8 => UInt8.ofBitVec b.bv) zero12.val) with
  | ok m => intro _; exact ⟨m, rfl⟩
  | error _ => intro h; exact False.elim h

theorem q3_len : (Dns.Satisfiable.b Dns.Satisfiable.q3).length ≤ 65536 := by
  decide +kernel

/-- The octets of `Dns.Satisfiable.q3`: a query with two OPT records, which
obliges a FORMERR (RFC 6891 6.1.1). -/
def q3s : Slice U8 :=
  sl ((Dns.Satisfiable.b Dns.Satisfiable.q3).map (fun x : UInt8 => (⟨x.toBitVec⟩ : U8)))
    (by have := q3_len; simp only [List.length_map]; scalar_tac)

theorem q3s_max : q3s.val.length + 65600 ≤ Usize.max := by
  have := q3_len
  simp only [q3s, sl_val, List.length_map]
  scalar_tac

theorem q3s_wire :
    List.map (fun b : U8 => UInt8.ofBitVec b.bv) q3s.val = Dns.Satisfiable.b Dns.Satisfiable.q3 := by
  simp [q3s, List.map_map, Function.comp_def]

theorem q3s_rule :
    Dns.MustReplyFormErr true (List.map (fun b : U8 => UInt8.ofBitVec b.bv) q3s.val) := by
  rw [q3s_wire]
  exact Dns.Satisfiable.mustReply_q3

/- RFC 6891 5: "implementations MUST NOT generate or pass Binary Labels in
their communications". The reader's mutant reads the whole slice and gives a
header, so every message passes; the octets above pass with it and place a
binary label. -/
#rfc_acceptance DnsRows.reader_no_binary_labels
  (witness := trivial)
  (mutant dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run :=
    fun m s => ok (Slice.len s, { m with out := some (.Ok (.Last (.Header h0))) }))
  (refutes := by
    intro h
    obtain ⟨p0, -, -, -, -, hp0, -⟩ := DnsMessage.parse_message_full binLabel binLabel_max
    refine absurd (h (List.map (fun b : U8 => UInt8.ofBitVec b.bv) binLabelOctets)
      ⟨binLabel, p0, core.num.Usize.saturating_add 0#usize (Slice.len (Slice.drop binLabel 0#usize)),
        { p0 with out := none }, [.Header h0], ?_, binLabel_max, hp0, ?_,
        sat_len binLabel binLabel_max, List.cons_ne_nil _ _⟩) ?_
    · simp [binLabel]
    · rw [range_two_add]
      apply hfold_step
      · simp [DnsMessage.next_eq,
          core.option.Option.take]
      · intro s _ hs
        simp [hs]
      · rfl
    · rw [binLabel_places]
      decide)
  (pin := 2715012221390242456)

/- RFC 6891 6.2.6: "Conformant middleboxes MUST NOT limit DNS messages over
UDP to 512 bytes". The mutant's reader refuses every message with a shape
error, so it refuses the twelve zero octets, which are valid and within 513
octets, and the rule forbids that. -/
#rfc_acceptance DnsRows.reader_middlebox_limit
  (witness := ⟨513, by norm_num, by scalar_tac, trivial⟩)
  (mutant dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run :=
    fun m _ => ok (0#usize, { m with out := some (.Err (.Shape .Cut)) }))
  (refutes := by
    intro h
    obtain ⟨-, hall⟩ := h 513 (by norm_num) (by scalar_tac)
    obtain ⟨msg, p0, posF, pF, evs, -, -, -, hfold, -, -⟩ :=
      hall (List.map (fun b : U8 => UInt8.ofBitVec b.bv) zero12.val) zero12_valid
        (by simp [zero12])
    rw [range_two_add] at hfold
    rw [hfold_step _ _ (core.num.Usize.saturating_add 0#usize 0#usize,
        { p0 with out := none }, [], some (.Shape .Cut), true) 0
      (List.range' 1 (msg.val.length + 1))
      (by simp [DnsMessage.next_eq,
            core.option.Option.take])
      (fun _ _ hs => by simp [hs]) rfl] at hfold
    simp at hfold)
  (pin := 4788141404556860469)

/- RFC 6891 6.1.1 and 7: "a FORMERR (RFC=1) MUST be returned". The mutant's
reader accepts every message whole, so `Dns.Satisfiable.q3`, which obliges a
FORMERR, is accepted with no error, which the rule forbids. -/
#rfc_acceptance DnsRows.reader_mustReply
  (witness := ⟨q3s, q3s_max, q3s_rule, trivial⟩)
  (mutant dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run :=
    fun m s => ok (Slice.len s, { m with out := some (.Ok (.Last (.Header h0))) }))
  (refutes := by
    intro h
    obtain ⟨p0, posF, pF, evs, errOpt, -, hfold, hdis⟩ := h q3s q3s_max q3s_rule
    rw [range_two_add] at hfold
    rw [hfold_step _ _ (core.num.Usize.saturating_add 0#usize (Slice.len (Slice.drop q3s 0#usize)),
        { p0 with out := none }, [.Header h0], none, true) 0
      (List.range' 1 (q3s.val.length + 1))
      (by simp [DnsMessage.next_eq,
            core.option.Option.take])
      (fun _ _ hs => by simp [hs]) rfl] at hfold
    simp only [ok.injEq, Prod.mk.injEq] at hfold
    obtain ⟨rfl, -, rfl, rfl, -⟩ := hfold
    rw [sat_len q3s q3s_max] at hdis
    simp at hdis)
  (pin := 2909264335880247590)

/-! ## The encoder: the empty message (RFC 1035 4.1.1, RFC 6891 6.1.1) -/

/-- The empty message: ID and flags zero, no entry in any section. -/
def emptyMsg : dns_message.Message :=
  { id := 0#u16, flags := 0#u16, questions := Slice.new dns_message.Question,
    answers := Slice.new dns_message.Record, authorities := Slice.new dns_message.Record,
    additionals := Slice.new dns_message.Record }

/-- Empty pointer-chain tables, as `Scratch::new` makes them. -/
def emptyScratch : dns_message.Scratch :=
  { chains := { last := Std.Array.repeat 16384#usize 0#u16, stop := 0#usize } }

/-- The empty message as the spec reads it: a zero header and no entries. -/
def emptyDns : Dns.Message :=
  { header := Dns.decodeHeader (Dns.beBytes 2 0 ++ Dns.beBytes 2 0), question := [],
    answer := [], authority := [], additional := [] }

theorem none0_bound : none0.length + 65600 ≤ Usize.max := by
  simp only [none0, sl_val, Slice.length, List.length_nil]
  scalar_tac

theorem emptyDns_fits : Dns.Wire.MessageFits emptyDns := by
  simp [Dns.Wire.MessageFits, emptyDns, Dns.optCount, Dns.CountsFit]

theorem emptyDns_sender : Dns.SenderRules emptyDns := by
  simp [Dns.SenderRules, emptyDns, Dns.Message.records, Dns.Message.additionalRRs,
    Dns.Message.opt?, Dns.Message.rcode, Dns.Header.zBit, Dns.Rcode.baseLimit,
    Dns.decodeHeader]
  decide

/- RFC 1035 4.1.1, RFC 6891 6.1.1: the encoder writes a message it accepts
within the field limits and the sender rules, and refuses the rest. The mutant
refuses every message (as if Z were set), so the empty message, which is
within the limits and meets the rules, is refused. -/

#rfc_acceptance DnsEncoder.emitter_rfc
  (witness := ⟨emptyMsg, none0, emptyScratch, emptyDns, none0_bound, rfl,
    List.Forall₂.nil, List.Forall₂.nil, List.Forall₂.nil, List.Forall₂.nil, trivial⟩)
  (mutant dns_message.Message.emitter := fun _ _ sc => ok (.Err .Flags, sc))
  (refutes := by
    intro h
    obtain ⟨res, sc', he, hres⟩ := h emptyMsg none0 emptyScratch emptyDns none0_bound rfl
      List.Forall₂.nil List.Forall₂.nil List.Forall₂.nil List.Forall₂.nil
    dsimp only at he
    simp only [Result.ok.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact hres ⟨emptyDns_fits, emptyDns_sender⟩)
  (pin := 10634740705296598932)

#rfc_acceptance DnsEncRows.emitter_fullEncoding
  (witness := ⟨emptyMsg, none0, emptyScratch, emptyDns, none0_bound, rfl,
    List.Forall₂.nil, List.Forall₂.nil, List.Forall₂.nil, List.Forall₂.nil, trivial⟩)
  (mutant dns_message.Message.emitter := fun _ _ sc => ok (.Err .Flags, sc))
  (refutes := by
    intro h
    obtain ⟨res, sc', he, hres⟩ := h emptyMsg none0 emptyScratch emptyDns none0_bound rfl
      List.Forall₂.nil List.Forall₂.nil List.Forall₂.nil List.Forall₂.nil
    dsimp only at he
    simp only [Result.ok.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact hres ⟨emptyDns_fits, emptyDns_sender⟩)
  (pin := 14047601008329252749)

#rfc_acceptance DnsEncRows.emitter_wireValid
  (witness := ⟨emptyMsg, none0, emptyScratch, emptyDns, none0_bound, rfl,
    List.Forall₂.nil, List.Forall₂.nil, List.Forall₂.nil, List.Forall₂.nil, trivial⟩)
  (mutant dns_message.Message.emitter := fun _ _ sc => ok (.Err .Flags, sc))
  (refutes := by
    intro h
    obtain ⟨res, sc', he, hres⟩ := h emptyMsg none0 emptyScratch emptyDns none0_bound rfl
      List.Forall₂.nil List.Forall₂.nil List.Forall₂.nil List.Forall₂.nil
    dsimp only at he
    simp only [Result.ok.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact hres ⟨emptyDns_fits, emptyDns_sender⟩)
  (pin := 16587151067217580411)

#rfc_acceptance DnsEncRows.emitter_transparent
  (witness := ⟨emptyMsg, none0, emptyScratch, emptyDns, none0_bound, rfl,
    List.Forall₂.nil, List.Forall₂.nil, List.Forall₂.nil, List.Forall₂.nil, trivial⟩)
  (mutant dns_message.Message.emitter := fun _ _ sc => ok (.Err .Flags, sc))
  (refutes := by
    intro h
    obtain ⟨res, sc', he, hres⟩ := h emptyMsg none0 emptyScratch emptyDns none0_bound rfl
      List.Forall₂.nil List.Forall₂.nil List.Forall₂.nil List.Forall₂.nil
    dsimp only at he
    simp only [Result.ok.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact hres ⟨emptyDns_fits, emptyDns_sender⟩)
  (pin := 11228655292552663092)

#rfc_acceptance DnsEncRows.emitter_tcpEncodes
  (witness := ⟨emptyMsg, none0, emptyScratch, emptyDns, none0_bound, rfl,
    List.Forall₂.nil, List.Forall₂.nil, List.Forall₂.nil, List.Forall₂.nil, trivial⟩)
  (mutant dns_message.Message.emitter := fun _ _ sc => ok (.Err .Flags, sc))
  (refutes := by
    intro h
    obtain ⟨res, sc', he, hres⟩ := h emptyMsg none0 emptyScratch emptyDns none0_bound rfl
      List.Forall₂.nil List.Forall₂.nil List.Forall₂.nil List.Forall₂.nil
    dsimp only at he
    simp only [Result.ok.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact hres ⟨emptyDns_fits, emptyDns_sender⟩)
  (pin := 16226893335305494349)

/-! ## Coverage -/

#rfc_coverage (spec := Dns.Spec.ProtoSpec, Dns.Spec.ZoneCutData)
  -- The codec: framing, the header, EDNS options.
  Dns.deframe => DnsFraming.parse_deframe
  Dns.readFrame => DnsFraming.parse_deframe
  Dns.tcpFrame => DnsFraming.write_tcpFrame
  Dns.frameOf => DnsFraming.write_frameOf
  Dns.decodeOptions => DnsFraming.options_step
  -- The Rust header keeps ID and the flag octets as read and has no flag
  -- accessors: `header_read` shows that decodeHeader of what it keeps is
  -- decodeHeader of the message.
  Dns.decodeHeader => DnsFraming.header_read
  -- The codec: names. `NameScan::run`, the loop the reader takes a name
  -- field with, against decodeName (`DnsNameRun`).
  Dns.decodeName => DnsNameRun.name_run
  Dns.readLabels => DnsNameRun.name_run
  Dns.suffixEntries => DnsNameRun.name_run
  Dns.Name.wireLength => DnsNameRun.name_run
  -- The codec: character-strings. `ReadMessage::run` over TXT and HINFO
  -- RDATA from the data stage, against decodeRData (`DnsData`).
  Dns.decodeCharStrings => DnsData.txt_read
  Dns.decodeCharString => DnsData.hinfo_read
  Dns.expectEnd => DnsData.hinfo_read
  -- The codec: the whole-message decoder (`Message::parser` and `ReadMessage`
  -- through header, questions, records, all RDATA layouts, and EDNS OPT),
  -- against `Dns.decodeLenient`, `Dns.decode`, `Dns.optScan`, `Dns.receivedQuestions`,
  -- and `Dns.recoveredOpt` (`DnsMessage`). The encoder's rows are below.
  Dns.decodeWith => DnsMessage.read_message_rfc
  Dns.decode => DnsMessage.read_message_rfc
  Dns.decodeLenient => DnsMessage.read_message_rfc
  Dns.decodeQuestion => DnsMessage.read_message_rfc
  Dns.decodeQuestions => DnsMessage.read_message_rfc
  Dns.rdataFormat => DnsMessage.read_message_rfc
  Dns.RDataFormat.legacy => DnsMessage.read_message_rfc
  Dns.extensionLayout => DnsMessage.read_message_rfc
  Dns.decodeRDataNames => DnsMessage.read_message_rfc
  Dns.typeBitmaps => DnsMessage.read_message_rfc
  Dns.svcParams => DnsTail.svc_params_rfc
  Dns.decodeExtension => DnsMessage.read_message_rfc
  Dns.decodeRData => DnsMessage.read_message_rfc
  Dns.decodeRecord => DnsMessage.read_message_rfc
  Dns.decodeRecords => DnsMessage.read_message_rfc
  Dns.plainRRs => DnsMessage.read_message_rfc
  Dns.optCount => DnsMessage.read_message_rfc
  Dns.optScan => DnsMessage.read_message_rfc
  Dns.scanSection => DnsMessage.read_message_rfc
  Dns.receivedQuestions => DnsMessage.read_message_rfc
  Dns.recoveredOpt => DnsMessage.read_message_rfc
  Dns.recoverAdditionalOpt => DnsMessage.read_message_rfc
  Dns.Valid => DnsMessage.read_message_rfc
  Dns.ReceiverDecodes => DnsMessage.read_message_rfc
  -- What the reader accepts as a name field is a valid name (RFC 1035 2.3.4).
  Dns.Label.Valid => DnsNameRun.name_run_valid
  Dns.Name.Valid => DnsNameRun.name_run_valid
  Dns.RR.RDataValid => DnsMessage.read_message_rfc
  Dns.ReceiverDecompressionRecommended => DnsMessage.read_message_rfc

  -- The codec, per-rule rows on the shape lemmas of `DnsRowsShape` (`DnsRows`).
  Dns.ForwarderNoBinaryLabels => DnsRows.reader_no_binary_labels
  Dns.MiddleboxUdpLimit => DnsRows.reader_middlebox_limit
  Dns.MustReplyFormErr => DnsRows.reader_mustReply
  Dns.PipelinedQueriesHandled => DnsRows.parse_pipelined
  Dns.TcpWritesRecommended => DnsRows.write_tcpWrites
  -- The codec's encoder, `Message::emitter` and `WriteMessage` (crates/protocols/dns/src/dns/message.rs),
  -- with `StreamMessage::write_to_prefix` for TCP. `emitter_rfc`: the emitter accepts exactly the
  -- messages within the field limits that meet the sender rules, and what it writes is the
  -- spec's uncompressed encoding, which decodes back to the message and keeps each literal
  -- spelling. `emitter_fullEncoding`, `emitter_wireValid`, `emitter_transparent` and
  -- `emitter_tcpEncodes` state the full encoding, the record validity, the RDATA transparency
  -- and the TCP frame of the same output.
  Dns.Message.literalSpelling => DnsEncoder.emitter_rfc
  Dns.Name.literalSpelling => DnsEncoder.emitter_rfc
  Dns.RData.literalSpelling => DnsEncoder.emitter_rfc
  Dns.Encodes => DnsEncoder.emitter_rfc
  Dns.TcpEncodes => DnsEncRows.emitter_tcpEncodes
  Dns.FullEncoding => DnsEncRows.emitter_fullEncoding
  Dns.CountsFit => DnsEncoder.emitter_rfc
  Dns.RR.WireValid => DnsEncRows.emitter_wireValid
  -- Queries the stack originates are built by crates/net/src/socket/dns.rs encode_query (QR 0, OPCODE 0,
  -- OPT version 0, no TSIG); the codec checks SenderRules, the query-only parts are the caller's.
  Dns.QuerySenderRules => not covered
  Dns.RDataTransparent => DnsEncRows.emitter_transparent
  Dns.SenderRules => DnsEncoder.emitter_rfc
  -- Engine rules covered in the engine's package, crates/engines/dns/verification/acceptance/EngineDnsAcceptance.lean
  -- (they need the engine's state across messages; no codec function decides them).
  Dns.AxfrQueryTransportOk => not covered
    -- crates/engines/dns/verification/acceptance/EngineDnsAcceptance.lean: DnsEngineRetry.lookup_valid_rfc
  Dns.ClientSessionIdle => not covered
    -- crates/engines/dns/verification/acceptance/EngineDnsAcceptance.lean: DnsEngineIdle.close_if_idle_rfc
  Dns.EdnsFallbackRecommended => not covered
    -- crates/engines/dns/verification/acceptance/EngineDnsAcceptance.lean: DnsEngineTakeReply.take_reply_rfc
  Dns.Pairwise₂ => not covered
    -- crates/engines/dns/verification/acceptance/EngineDnsAcceptance.lean: DnsEngineReply.question_fits_one_rfc
  Dns.PortExclusionsUnavailable => not covered
    -- crates/engines/dns/verification/acceptance/EngineDnsAcceptance.lean: DnsEngineConfig.usable_port_rfc
  Dns.QueryPortRange => not covered
    -- crates/engines/dns/verification/acceptance/EngineDnsAcceptance.lean: DnsEngineConfig.usable_port_rfc
  Dns.QuestionMatches => not covered
    -- crates/engines/dns/verification/acceptance/EngineDnsAcceptance.lean: DnsEngineReply.question_fits_one_rfc
  Dns.ResolverResponseMatches => not covered
    -- crates/engines/dns/verification/acceptance/EngineDnsAcceptance.lean: DnsEngineReplyLookup.reply_lookup_udp_rfc
  Dns.ResponseMatches => not covered
    -- crates/engines/dns/verification/acceptance/EngineDnsAcceptance.lean: DnsEngineReplyLookup.reply_lookup_udp_rfc
  Dns.StandardQuestionError => not covered
    -- crates/engines/dns/verification/acceptance/EngineDnsAcceptance.lean: DnsResponderOverflow.answer_overflow_rfc
  Dns.StandardQuestionOverflow => not covered
    -- crates/engines/dns/verification/acceptance/EngineDnsAcceptance.lean: DnsResponderOverflow.answer_overflow_rfc
  Dns.TcReplyHandling => not covered
    -- crates/engines/dns/verification/acceptance/EngineDnsAcceptance.lean: DnsEngineTakeReply.take_reply_rfc
  Dns.UdpReplyAddressing => not covered
    -- crates/engines/dns/verification/acceptance/EngineDnsAcceptance.lean: DnsResponderUdp.udp_reply_rfc
  Dns.UdpRequestFits => not covered
    -- crates/engines/dns/verification/acceptance/EngineDnsAcceptance.lean: DnsQueryWire.query_wire_fits_rfc
  Dns.Endpoint.SameFamily => not covered
    -- crates/engines/dns/verification/acceptance/EngineDnsAcceptance.lean: DnsEngineConfig.endpoint_same_addr_rfc
  Dns.Endpoint.Valid => not covered
    -- crates/engines/dns/verification/acceptance/EngineDnsAcceptance.lean: DnsEngineConfig.endpoint_valid_rfc
  Dns.Name.AtOrBelow => not covered
    -- crates/engines/dns/verification/acceptance/EngineDnsAcceptance.lean: DnsEngineNames.zones_below_rfc
  Dns.Name.Equiv => not covered
    -- crates/engines/dns/verification/acceptance/EngineDnsAcceptance.lean: DnsEngineNames.zones_same_name_rfc
  -- Engine rules the DNS engine implements (crates/engines/dns/src), not covered yet; owner
  -- named per row. They need a resolver's or server's state across messages.
  Dns.AxfrTransportOk => not covered
    -- crates/engines/dns/src/responder/resolve.rs:answer: AXFR and IXFR queries over UDP are dropped.
  Dns.ClientIdleCloseRecommended => not covered
    -- crates/engines/dns/src/tick.rs:close_if_idle: idle client connections closed next tick; negotiated
    -- idle timeout not read.
  Dns.ConcurrentConnectionsRecommended => not covered
    -- crates/engines/dns/src/tick.rs:open_choice: OpeningTo(remote) => Wait; never a second TCP
    -- connection to one server.
  Dns.ConnectionReuseRecommended => not covered
    -- crates/engines/dns/src/tick.rs:service_tcp: sends on an existing connection before open_choice.
  Dns.FormErrReply => not covered
    -- crates/engines/dns/src/responder/resolve.rs:malformed: FORMERR with ID, OPCODE and RD copied, the
    -- question echoed when read whole, and OPT when the query had one; no theorem yet.
  Dns.MatchOnConnection => not covered
    -- crates/engines/dns/src/reply.rs:reply_lookup: Answers::test checks id and route, question_fits;
    -- TCP reply path not wired (no Input::Message).
  Dns.MayIssueOnConnection => not covered
    -- crates/engines/dns/src/tick.rs:fresh: !lookups.any(Transmission{route,id}); tcp_connection picks a
    -- connection where the ID is fresh.
  Dns.NotImpResponse => not covered
    -- crates/engines/dns/src/responder/resolve.rs:answer: OPCODE other than 0 gets NOTIMP with ID,
    -- OPCODE and RD copied; no theorem yet.
  Dns.OptNotForwarded => not covered
    -- crates/engines/dns/src/tick.rs:send: OPT built from the lookup's udp_size, version 0 (net encodes
    -- it).
  Dns.OptProcessing => not covered
    -- crates/engines/dns/src/message.rs:opt_ttl: only the first OPT TTL is read; no option codes are
    -- read.
  Dns.OutstandingPortsDiffer => not covered
    -- crates/engines/dns/src/tick.rs:udp_route: PortTaken refuses a port used by another lookup, but
    -- skips the lookup's own handle: two attempts of one lookup can share a port.
  Dns.PayloadAdvertisementRecommended => not covered
    -- crates/engines/dns/src/lookup.rs:begin: row.udp_size = udp_receive.
  Dns.PipelinedQueriesAnsweredRecommended => not covered
    -- crates/engines/dns/src/responder/stream.rs:serve answers every whole frame of a stream in order;
    -- no theorem yet.
  Dns.PipeliningRecommended => not covered
    -- crates/engines/dns/src/tick.rs:service_tcp: sends on a connection with a fresh ID without waiting;
    -- TCP not wired in net.
  Dns.ResolverResponseValid => not covered
    -- crates/engines/dns/src/reply.rs:reply_lookup: QR, OPCODE 0, route, ID, size, deadline, question;
    -- TSIG/SIG(0) waiver absent.
  Dns.ResponseTransportOk => not covered
    -- crates/net/src/socket/dns_server.rs: a TCP reply goes back on its connection, a UDP reply to the
    -- datagram's endpoints; no theorem yet.
  Dns.RetryAfterCloseRecommended => not covered
    -- crates/engines/dns/src/lookup.rs:lose: removes attempts on the closed connection, next = now.
  Dns.SupportsBothTransports => not covered
    -- crates/engines/dns/src/tick.rs:service_one: engine has UDP and TCP; crates/net/src/socket/dns.rs ignores
    -- TCP outputs; retry_tcp only from tests.
  Dns.TcpCloseAllowed => not covered
    -- crates/engines/dns/src/lib.rs:Dns::step: Input::PartialRead => None.
  Dns.TcpCloseRecommended => not covered
    -- crates/engines/dns/src/tick.rs:close_if_idle: keeps busy connections open; only the dormant branch
    -- is coded.
  Dns.TcpResponseStep => not covered
    -- crates/engines/dns/src/reply.rs:reply_lookup: first_answered matches by route/ID/size/question;
    -- removal in retry.rs consume_attempt (tests only).
  Dns.TcpServerSchedulingRecommended => not covered
    -- crates/engines/dns/src/lib.rs:Dns::step: step never blocks; connection table of C rows.
  Dns.UdpResponseFits => not covered
    -- crates/engines/dns/src/reply.rs:Answers::test: received UDP reply size <= offered(opt); no code
    -- sends a UDP response with data.
  Dns.UnpredictableQueryIdentity => not covered
    -- crates/engines/dns/src/tick.rs:udp_route: takes the driver's (id, port) draw when usable and free;
    -- net supplies it from cx.rand_u32().
  Dns.UnsupportedQuestionError => not covered
    -- crates/engines/dns/src/responder/resolve.rs:answer: OPCODE other than 0 gets NOTIMP; no theorem
    -- yet.
  -- Rules no Rust in the SDK implements (finding): no zone loading or answering, no RR,
  -- negative or failure cache, no forwarder, no responder that writes records, AA, AD,
  -- CD or TC. What is absent, per row.
  Dns.A6PadsOnLoad => not covered
    -- no zone loader (Input::ReplaceZones unlanded, crates/engines/dns/src/zones.rs:9); codec a6_byte
    -- only checks byte > 128, not pad bits.
  Dns.AaOnlyForServedZones => not covered
    -- crates/engines/dns/src/responder: AA is set for the question's zone; no theorem yet.
  Dns.AdCdDisregarded => not covered
    -- no code reads AD or CD (crates/engines/dns/src/message.rs flag readers cover QR, AA, TC, opcode,
    -- RCODE).
  Dns.AdResponseRule => not covered
    -- no code sets AD.
  Dns.AdditionalAddresses => not covered
  Dns.AdditionalLocal => not covered
    -- crates/engines/dns/src/responder/resolve.rs:additional adds A and AAAA of NS, MX and SRV targets;
    -- no theorem yet.
  Dns.AnswerRRSetsComplete => not covered
    -- no server builds an answer section.
  Dns.BinaryLabelLoadPolicy => not covered
    -- no zone loading.
  Dns.CacheAnswerComplete => not covered
    -- no RR cache (only the RTT table, rtt.rs).
  Dns.CacheBelowAuthorityRecommended => not covered
    -- no RR cache.
  Dns.CacheServes => not covered
    -- never serves RRs from a cache.
  Dns.CacheSkipRecommended => not covered
    -- no RR cache.
  Dns.CacheUpdate => not covered
    -- no cache update; Input has no Message variant.
  Dns.CdCopied => not covered
    -- no reply writer copies CD.
  Dns.CnameExclusive => not covered
    -- no CNAME-exclusivity check (zones.rs checks names, class, TTL, fixed fields).
  Dns.CnameLoopSignalledRecommended => not covered
    -- Failure::AliasLoop never constructed; net extract_addresses caps hops silently.
  Dns.ConflictingZoneLoad => not covered
    -- no zone loading.
  Dns.DeadServerCacheUpdate => not covered
    -- no dead-server table.
  Dns.DeadServerIndication => not covered
    -- Input::ConnectFailed only calls remove_opening; no 120 s rule.
  Dns.ExternalTargetsValid => not covered
    -- no authority or glue data checked.
  Dns.ForwarderTransactions => not covered
    -- no forwarding path.
  Dns.IdleTimerResetRecommended => not covered
  Dns.ServerIdleTimeoutRecommended => not covered
    -- Input::PartialRead is a no-op; no engine or net code calls StreamMessage::parse to detect a
    -- complete message.
  Dns.LowestTtlFrom => not covered
    -- no response RRSet built.
  Dns.NegativeCacheAdmit => not covered
    -- no negative cache.
  Dns.NegativeCacheServes => not covered
    -- no negative cache.
  Dns.NegativeCacheServesRecommended => not covered
    -- no negative cache.
  Dns.NegativeCacheUpdate => not covered
    -- no negative cache (only the RTT cache).
  Dns.NegativeSoaTtl => not covered
    -- no authoritative NXDOMAIN/NODATA with SOA.
  Dns.NegativeTruncation => not covered
    -- no sent response sets TC.
  Dns.NonEdnsResponse => not covered
    -- no path answers an OPT query without OPT.
  Dns.NsMxTargetsHaveAddresses => not covered
    -- no NS/MX target check.
  Dns.NxDomainCutRecommended => not covered
    -- no NXDOMAIN cut.
  Dns.PureForwarder => not covered
    -- no forwarder or middlebox code.
  Dns.QueryAddressing => not covered
    -- engine accepts any nonzero server port; port 53 set only in net glue (crates/net/src/socket/dns.rs
    -- DNS_PORT).
  Dns.RDataOnLoad => not covered
    -- no zone loader (Input::ReplaceZones not landed, crates/engines/dns/src/zones.rs); the codec
    -- DataRule checks the RDATA layout only, not the CAA flags or NSEC pseudo-type bits
  Dns.RRSetTtl => not covered
    -- no lowest/differing TTL handling.
  Dns.ReacquireRejectedRRSet => not covered
    -- no rejected-RRSet state.
  Dns.RecursionResponseRules => not covered
    -- no recursion, RA never written.
  Dns.ReferralTruncation => not covered
    -- no referral built.
  Dns.RequestorPayloadState => not covered
    -- no stored requestor advertisement.
  Dns.ResponseRRSetRules => not covered
    -- no RRSet ordering/dedup; responses carry no records.
  Dns.SelectGlue => not covered
    -- no glue selection in crates/engines/dns/src, crates/protocols/dns, crates/net/src/socket/dns.rs; the engine
    -- keeps no RRSet cache from replies.
  Dns.ServerFailureCache => not covered
    -- no failure cache; crates/engines/dns lib.rs Failure enum records why a lookup ended and is never
    -- stored.
  Dns.ServerFailureCacheUpdate => not covered
    -- no FailureEntry table in crates/engines/dns/src.
  Dns.ServerResponseRules => not covered
    -- crates/engines/dns/src/responder: AD and RA stay clear, CD is copied; no theorem yet.
  Dns.SoaMnameRule => not covered
    -- zones.rs zone_fields_ok only checks primary != origin, never reads the origin SOA MNAME;
    -- test-only.
  Dns.SourceAddressUnpredictableRecommended => not covered
    -- tick.rs udp_source returns the first fresh source in table order.
  Dns.SrvTargetsValid => not covered
    -- nothing checks SRV targets.
  Dns.TargetRules => not covered
    -- no served-data target check; Failure::AliasLoop never constructed.
  Dns.TargetsNotAliases => not covered
    -- no NS/PTR/MX-not-CNAME check.
  Dns.TcpTruncation => not covered
    -- crates/engines/dns/src/responder/write.rs:finish truncates to the TCP message limit; no theorem
    -- yet.
  Dns.TerminalAnswer => not covered
    -- crates/engines/dns/src/responder/resolve.rs builds answer sections; no theorem yet.
  Dns.Truncates => not covered
    -- no code builds a sent message from a full one; TC only read.
  Dns.Truncation => not covered
    -- no responder sets TC.
  Dns.UdpTruncation => not covered
    -- no responder-side UDP truncation.
  Dns.WildcardSource => not covered
    -- no wildcard matching.
  Dns.ZoneAnswerComplete => not covered
    -- zones.rs is validation only and unwired.
  Dns.ZoneAvailableOnTwoServers => not covered
    -- no per-zone availability model.
  Dns.ZoneCutDataIgnored => not covered
  Dns.ZoneDataUsable => not covered
    -- no zone-cut handling.
  Dns.ZoneNxtUnique => not covered
    -- no NXT uniqueness check.
  Dns.ZoneResponseTtl => not covered
    -- server replies carry no records.
  Dns.ZoneStructure => not covered
    -- zones.rs has_apex_ns uncalled; zone_fields_ok test-only.
  Dns.ZoneTtlsUniform => not covered
    -- record_fields_ok checks only the TTL sign bit.
  Dns.ZoneWildcardRules => not covered
    -- no wildcard synthesis.
  -- Helper definitions of the spec, not requirements on behaviour: covered only through
  -- the rules that use them.
  Dns.AaCovers => not covered
    -- used by AuthoritativeSource, AaOnlyForServedZones.
  Dns.AuthenticByPolicy => not covered
    -- relation on the authentic set; no validator.
  Dns.AuthoritativeSource => not covered
    -- used by RRSetTtl, ReacquireRejectedRRSet.
  Dns.AuthorityRequired => not covered
    -- used by NeededInResponse, InDomainGlue, Exceeds paths; no authority section built.
  Dns.CacheCurrent => not covered
    -- used by CacheUpdate.
  Dns.CnameChainFrom => not covered
    -- used by CnameLoopIn.
  Dns.CnameLoopIn => not covered
    -- used by CnameLoopSignalledRecommended.
  Dns.CnameSynthesizable => not covered
    -- used by AdResponseRule, WildcardSource, ZoneWildcardRules; no DNAME synthesis.
  Dns.CutDataUsable => not covered
  Dns.UsableData => not covered
    -- used by ZoneCutDataIgnored.
  Dns.DeadServerCache => not covered
    -- used by DeadServerCacheUpdate.
  Dns.DeniedName => not covered
    -- used by Denies.
  Dns.Denies => not covered
    -- used by NegativeCacheAdmit, NegativeCacheUpdate.
  Dns.Exceeds => not covered
    -- used by Truncation; no Rust sets TC.
  Dns.FailureCacheAdmit => not covered
    -- used by DeadServerCacheUpdate, ServerFailureCacheUpdate.
  Dns.InDomainGlue => not covered
    -- used by NeededInResponse.
  Dns.NeededInResponse => not covered
    -- used by RequiredPart and TC rules; no response with records is built.
  Dns.QuestionSelectsType => not covered
    -- used by answer/negative-cache rules; Rust question_is matches QTYPE exactly.
  Dns.ResponseQuestions => not covered
    -- used by ResponseTo, NonEdnsResponse.
  Dns.ResponseTo => not covered
    -- used by NotImpResponse.
  Dns.SameData => not covered
    -- used by cache update rules.
  Dns.SameOwnerType => not covered
    -- used by SIG/ANY rules.
  Dns.SameRR => not covered
    -- used by ResponseRRSetRules and answer/cache rules.
  Dns.SameRRSet => not covered
    -- used by SameRR, ResponseRRSetRules.
  Dns.hasAddress => not covered
    -- used by SrvTargetsValid, TargetRules, NsMxTargetsHaveAddresses, ExternalTargetsValid.
  Dns.isAlias => not covered
    -- used by SrvTargetsValid, TargetRules, TargetsNotAliases, ExternalTargetsValid.
  Dns.serialLt => not covered
    -- no rule uses it; no DNS Rust compares SOA serials.
  Dns.FailureEntry.Applies => not covered
    -- no rule uses it.
  Dns.NegativeEntry.Covers => not covered
    -- used by NegativeCacheServes.
  Dns.Opt.SameMeaning => not covered
    -- no rule uses it.
  Dns.RR.Recased => not covered
    -- used only by symmetry lemmas.
  Dns.RR.TtlReadingAllowed => not covered
    -- no rule uses it.
  Dns.Zone.Contains => not covered
    -- used by zone/wildcard/negative-cache rules.
  Dns.Zone.DnameMatch => not covered
    -- used by ZoneWildcardRules.
  Dns.Zone.NameExists => not covered
    -- used by WildcardSource, ZoneWildcardRules.

end DnsAcceptance
