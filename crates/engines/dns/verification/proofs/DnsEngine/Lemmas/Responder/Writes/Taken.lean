import Dns.Facts.DecodedLength
import DnsEngine.Lemmas.Responder.Lookup.Start
import DnsEngine.Lemmas.Responder.UndecodedBase
import DnsEngine.Lemmas.Responder.Writes.Answer
import DnsEngine.Lemmas.Responder.Writes.Kind

/-! # The query that is looked up

`reply_to` looks up no message but one that decodes, is a query, and has one question. `question_taken` says what the server then knows of it. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupDone DnsEffect.Responder.Resolve

set_option autoImplicit false

namespace DnsResponderWrites

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {s : responder.Server M Z R B O S X}
  {on : responder.Transport} {query : Slice U8} {flags : U8} {Q : responder.read.Query}

/-- A message that is read whole decodes. -/
theorem whole_decodes (short : query.val.length + 65600 ≤ Usize.max) (head : ReplyTo.Head query flags Q) (whole : Q.whole = true) :
    ∃ m evs, Dns.decodeLenient (wireOf query.val) = .ok m ∧ m.header.qr = false ∧ DnsResponderBare.DecodedReadsAt query m Q evs := by
  obtain ⟨long, isQuery⟩ := DnsResponderAnswer.query_of_head head
  obtain ⟨_, _, reads⟩ := DnsResponderRead.read_events query short (by simpa [wireOf] using long)
  have same := reads.ok_eq
  rw [head.read, ok.injEq] at same
  subst same
  obtain ⟨m, decoded⟩ := reads.whole_iff.mp whole
  have qr : m.header.qr = false := by
    rw [(DnsResponderQuery.decoded_header _ _ _ decoded).2]
    show (Dns.octet (wireOf query.val) 2 / 128 % 2 == 1) = false
    rw [Nat.div_eq_of_lt isQuery]
    rfl
  obtain ⟨_, evs, reads⟩ := DnsResponderBare.decoded_reads query short m decoded qr
  have same := reads.ok_eq
  rw [head.read, ok.injEq] at same
  subst same
  exact ⟨m, evs, decoded, qr, reads⟩

/-- A query has an OPT record that the server keeps, or none at all. -/
theorem opt_kept {m : Dns.Message} {evs} (reads : DnsResponderBare.DecodedReadsAt query m Q evs) : Q.opt.isSome = Q.opt_present := by
  cases isOpt : m.opt? with
  | none => simp [reads.opt_none isOpt]
  | some o => obtain ⟨present, _, kept, -⟩ := reads.opt_some o isOpt; simp [present, kept]

theorem received_of_decoded {octets : Dns.Bytes} {m : Dns.Message} (decoded : Dns.decodeLenient octets = .ok m) :
    Dns.receivedQuestions octets = some m.question := by
  unfold Dns.decodeLenient Dns.decodeWith at decoded
  split at decoded
  · cases decoded
  obtain ⟨⟨_, _, _⟩, questions, decoded⟩ := Dns.ok_of_bind decoded
  obtain ⟨_, -, decoded⟩ := Dns.ok_of_bind decoded
  obtain ⟨_, -, decoded⟩ := Dns.ok_of_bind decoded
  obtain ⟨_, -, decoded⟩ := Dns.ok_of_bind decoded
  obtain ⟨_, -, decoded⟩ := Dns.ok_of_bind decoded
  obtain ⟨_, -, decoded⟩ := Dns.ok_of_bind decoded
  dsimp only at decoded
  split at decoded
  · cases decoded
  split at decoded
  · cases decoded
  cases decoded
  simp [Dns.receivedQuestions, questions]

/-- The one question of a query that decodes is echoed in an error reply. -/
theorem question_echoed (short : query.val.length + 65600 ≤ Usize.max) {m : Dns.Message} {evs}
    (decoded : Dns.decodeLenient (wireOf query.val) = .ok m) (reads : DnsResponderBare.DecodedReadsAt query m Q evs) (one : Q.qdcount = 1#u16) :
    echoB Q 0#u16 = true := by
  obtain ⟨_, _, events⟩ := DnsResponderRead.read_events query short reads.len12
  cases DnsEffect.Lib.ok_inj (reads.ok_eq.symm.trans events.ok_eq)
  have received := events.received_questions
  rw [show Dns.receivedQuestions (query.val.map fun b => UInt8.ofBitVec b.bv) = some m.question from received_of_decoded decoded] at received
  obtain ⟨_, _, _, rfl, asked, -, rest⟩ := received
  have count := (DnsResponderRead.kept_iff.mp events.kept).questions
  rw [DnsResponderUndecoded.count_received query m.question _ _ _ asked rest, ← reads.qdcount_val, one] at count
  have all : Q.questions = UScalar.cast .Usize 1#u16 := UScalar.eq_of_val_eq (count.trans (by simp))
  simp [echoB, one, all]

/-- A whole query with one question asks for a name that the server has read. -/
theorem question_asked (short : query.val.length + 65600 ≤ Usize.max) {op : U16} {opt : Option responder.read.Opt} {versionOk : Bool}
    (whole : ReplyTo.Whole query flags Q op opt versionOk) (one : Q.qdcount = 1#u16) :
    ∃ m evs q asked, Dns.decodeLenient (wireOf query.val) = .ok m ∧ m.header.qr = false ∧ DnsResponderBare.DecodedReadsAt query m Q evs ∧
      m.question = [q] ∧ DnsResponderEcho.FirstAskedAt query Q q asked := by
  obtain ⟨m, evs, decoded, qr, reads⟩ := whole_decodes short whole.head whole.whole
  obtain ⟨q, isOne⟩ := List.length_eq_one_iff.mp (reads.qdcount_val.symm.trans (congrArg UScalar.val one))
  obtain ⟨asked, first⟩ := DnsResponderEcho.first_asked query m decoded _ _ reads.kept reads.events q [] isOne
  exact ⟨m, evs, q, asked, decoded, qr, reads, isOne, first⟩

theorem question_taken (hlaw : DnsResponderArena.MemoryLawful MI) (good : DnsResponderStore.StoreGood MI config s)
    (short : query.val.length + 65600 ≤ Usize.max) {op : U16} {opt : Option responder.read.Opt} {versionOk : Bool}
    (whole : ReplyTo.Whole query flags Q op opt versionOk) (version : versionOk = true) {asked : responder.read.Asked} {r : responder.write.Reply}
    {any : responder.write.AnyAnswer} {st st1 : Slice U8} {back : Slice U8 → S} {len : Usize}
    (expanded : ReplyTo.Expanded MI s on query Q asked r any st back st1 (some len)) :
    ∃ m q, QuestionTaken MI config s query m q Q asked (back st1) len st1 := by
  obtain ⟨m, _, q, _, decoded, qr, reads, one, first⟩ := question_asked short whole expanded.one
  have same := first.first_eq
  rw [expanded.first, Option.some.injEq] at same
  subst same
  obtain ⟨_, view, long, few⟩ := (DnsResponderUndecoded.store_ready MI config s good).stage
  obtain ⟨_, _, lawful⟩ := hlaw.stage s.arenas.stage
  have same := lawful.as_ref
  rw [view, ok.injEq] at same
  subst same
  have same := lawful.as_mut
  rw [expanded.view, ok.injEq, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  obtain ⟨_, _, expand, length, sameLength, atFront⟩ := DnsResponderLookup.asked_staged first long few short
  rw [expanded.expand, ok.injEq, Prod.mk.injEq, Option.some.injEq] at expand
  obtain ⟨rfl, rfl⟩ := expand
  obtain ⟨_, opcode, isOpcode⟩ := DnsEffect.Responder.Read.opcode_answers Q
  rw [whole.opcode, ok.injEq] at opcode
  subst opcode
  exact ⟨m, q, {
    good, decode := decoded, qr_false := qr, question_eq := one, read_ok := whole.head.read
    opcode_zero := by rw [← reads.opcode_val, ← isOpcode, whole.isQuery]; rfl
    opt_version_zero := fun o some_ => by
      obtain ⟨-, op, isOpt, -, isVersion, -⟩ := reads.opt_some o some_
      cases whole.version with
      | none none_ => rw [none_] at isOpt; cases isOpt
      | some hasOpt read =>
        rw [hasOpt, Option.some.injEq] at isOpt
        subst isOpt
        obtain ⟨_, version_, value⟩ := DnsResponderBare.version_val _
        rw [read, ok.injEq] at version_
        subst version_
        rw [← isVersion, ← value, of_decide_eq_true version]
        rfl
    id_eq := reads.id_val, flags_eq := reads.flags_val, kind_eq := first.kind_eq, class_eq := first.class_eq
    opt_none := reads.opt_none, opt_some := reads.opt_some, stage_ref := lawful.write_back _ sameLength, qname_len := length
    stage_len_eq := fun _ isView => by rw [view, ok.injEq] at isView; exact isView ▸ sameLength
    qname_at := atFront }⟩

/-- What the server read shows nothing wrong with the form of the query. -/
structure WellFormed (Q : responder.read.Query) : Prop where
  whole : Q.whole = true
  opcode : responder.read.Query.opcode Q = ok 0#u16
  one : Q.qdcount = 1#u16
  version {opt versionOk} (version : Version Q opt versionOk) : versionOk = true

theorem Asks.wellFormed {m : Dns.Message} {qn : Dns.Question} (asks : Asks query m qn) (short : query.val.length + 65600 ≤ Usize.max)
    (read : responder.read.read query = ok Q) : WellFormed Q := by
  obtain ⟨_, _, reads⟩ := DnsResponderBare.decoded_reads query short m asks.read asks.qr
  cases DnsEffect.Lib.ok_inj (read.symm.trans reads.ok_eq)
  obtain ⟨op, opcode, isOpcode⟩ := DnsEffect.Responder.Read.opcode_answers Q
  obtain rfl : op = 0#u16 := UScalar.eq_of_val_eq (isOpcode.trans (reads.opcode_val.trans asks.standard))
  refine ⟨reads.whole_true, opcode, UScalar.eq_of_val_eq (reads.qdcount_val.trans (by rw [asks.one]; rfl)), fun version => ?_⟩
  cases version with
  | none => rfl
  | some hasOpt read =>
    cases isOpt : m.opt? with
    | none => rw [(reads.opt_none isOpt).2] at hasOpt; cases hasOpt
    | some o =>
      obtain ⟨-, _, isOpt', -, isVersion, -⟩ := reads.opt_some o isOpt
      cases hasOpt.symm.trans isOpt'
      obtain ⟨_, read', value⟩ := DnsResponderBare.version_val _
      cases DnsEffect.Lib.ok_inj (read.symm.trans read')
      exact decide_eq_true (UScalar.eq_of_val_eq (value.trans (isVersion.trans (asks.version o isOpt))))

theorem _root_.DnsResponderLookupDone.QuestionTaken.asks {m : Dns.Message} {q : Dns.Question} {asked : responder.read.Asked}
    {t : S} {len : Usize} {st : Slice U8} (taken : QuestionTaken MI config s query m q Q asked t len st) : Asks query m q :=
  ⟨taken.decode, taken.qr_false, taken.question_eq, taken.opcode_zero, taken.opt_version_zero⟩

end DnsResponderWrites
