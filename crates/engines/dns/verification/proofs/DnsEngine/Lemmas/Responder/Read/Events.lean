import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsMessage
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Responder.Read.Read
import DnsEngine.Lemmas.Responder.Read.Header
import DnsEngine.Lemmas.Responder.Read.Kept
import DnsEngine.Lemmas.Responder.Read.Fold

/-! # How the responder reads a query

`responder::read::read` runs the codec's reader the way
`DnsMessage.read_message_rfc` states it: `run` over what is left, `next`, and
`end` when `next` has nothing, for at most two turns more than the query has
octets.

* `read_events`: on any query of at least a header's 12 octets, `read`
  returns; what it keeps of the header, of OPT, whether it read the query
  whole, and what the reader's events were (`ReadEventsAt`).
* `read_rfc`: the header and whole-query facts alone: its ID, flag word and
  QDCOUNT are the header's (RFC 1035 4.1.1); it saw OPT exactly when the
  spec's `optScan` finds one; and it read the query whole exactly when the
  query decodes (`Dns.decodeLenient`).

Both read the call through `read_effect`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderRead

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

/-- RFC 1035 4.1.1, RFC 6891 6.1.1, the reader's events: what `read_rfc` states,
and what the query keeps of the reader's events (`Kept`): for a query that
decodes, the events of its questions and records; for a question section
that decodes, its question events; the OPT record recovered. -/
structure ReadEventsAt (q : Slice U8) (Q : responder.read.Query)
    (evs : List fictionet_proto_dns.dns_message.Event) : Prop where
  ok_eq : responder.read.read q = ok Q
  id_val : Q.id.val = Dns.be16 wire(q.val) 0
  flags_val : Q.flags.val = Dns.be16 wire(q.val) 2
  qdcount_val : Q.qdcount.val = Dns.be16 wire(q.val) 4
  opt_present : Q.opt_present = decide ((Dns.optScan true wire(q.val)).count > 0)
  whole_iff : Q.whole = true ↔ ∃ m, Dns.decodeLenient wire(q.val) = .ok m
  kept : Kept Q evs
  decoded_events : match Dns.decodeLenient wire(q.val) with
    | .ok m =>
      ∃ h evsQ evsAn evsNs evsAr,
        evs = .Header h :: (evsQ ++ evsAn ++ evsNs ++ evsAr) ∧
        DnsMessage.QuestionsMatch q evsQ m.question ∧
        (∀ qev rest, evsQ = .Question qev :: rest → qev.name.wire.start.val = 12) ∧
        DnsMessage.RecordsMatch q .Answer evsAn (m.answer.map .rr) ∧
        DnsMessage.RecordsMatch q .Authority evsNs (m.authority.map .rr) ∧
        DnsMessage.RecordsMatch q .Additional evsAr m.additional
    | .error _ => True
  received_questions : match Dns.receivedQuestions wire(q.val) with
    | some qs =>
      ∃ h evsQ rest, evs = .Header h :: (evsQ ++ rest) ∧
        DnsMessage.QuestionsMatch q evsQ qs ∧
        (∀ qev rest', evsQ = .Question qev :: rest' → qev.name.wire.start.val = 12) ∧
        (∀ e ∈ rest, match e with | .Record _ _ => True | _ => False)
    | none => (∀ e ∈ evs, match e with | .Record _ _ => False | _ => True) ∧
        evs.countP isQuestionEvent < Dns.be16 wire(q.val) 4
  recovered_opt : ∀ o, Dns.recoveredOpt true wire(q.val) = some o → DnsMessage.FirstOptRec q evs o

theorem read_events (q : Slice U8) (hmax : q.val.length + 65600 ≤ Usize.max)
    (h12 : 12 ≤ q.val.length) :
    ∃ Q evs, ReadEventsAt q Q evs := by
  obtain ⟨p0, posF, pF, _hr13⟩ := DnsMessage.parse_message_full q hmax
  obtain ⟨evs, errOpt, hp0, _hr14⟩ := _hr13; obtain ⟨hfold, hopt, hdec, _hr15⟩ := _hr14
  obtain ⟨hqsm, hrec⟩ := _hr15
  obtain ⟨Q0, hstart⟩ := start_total q h12
  have hs := start_reads h12 hstart
  have hid := hs.id_val; have hfl := hs.flags_val; have hqd := hs.qdcount_val
  have hqs := hs.questions_zero; have hos := hs.opts_zero; have hfirst0 := hs.first_none; have hopt0 := hs.opt_none
  obtain ⟨turns, -, hturnsv⟩ := DnsEffect.Lib.ok_of_spec (UScalar.add_spec (x := Slice.len q) (y := 2#usize)
    (by scalar_tac))
  have hturnsv' : turns.val = q.val.length + 2 := by simpa using hturnsv
  obtain ⟨fin, hl⟩ :=
    reads_fold q turns (by omega) (List.range (q.val.length + 2)) _ _
      (DnsEffect.Responder.Read.begin p0 Q0) 0#usize hfold (by simp [hturnsv'])
      { pos := rfl, reader := rfl, events := rfl, turn := .more rfl rfl rfl }
      (show Q0.questions.val ≤ (0#usize).val by simp [hqs])
      (show Q0.opts.val ≤ (0#usize).val by simp [hos])
      (show (0#usize).val ≤ (0#usize).val from le_refl _)
      (show Kept Q0 [] from ⟨by rw [hfirst0]; rfl, by rw [hqs]; rfl, by rw [hopt0]; rfl, by rw [hos]; rfl⟩)
  have hposF := hl.rel.pos; have hreadF := hl.rel.reader; have hev := hl.rel.events
  have hposF' : posF = fin.pos := hposF
  have hreadF' : pF = fin.reader := hreadF
  have hlast : DnsEffect.Responder.Read.lastTurn fin.ended = true ↔ errOpt = none := by
    cases hl.rel.turn with
    | more _ h _ => cases h
    | last h1 _ h2 => rw [h1]; exact ⟨fun _ => h2, fun _ => rfl⟩
    | failed h1 _ h2 =>
      rw [h1]
      constructor
      · intro h; cases h
      · intro h; cases errOpt <;> simp_all
  refine ⟨{ fin.query with
      whole := DnsEffect.Responder.Read.lastTurn fin.ended && decide (fin.pos = Slice.len q) &&
        decide (fin.events > 0#usize),
      opt_present := decide ((Dns.optScan true wire(q.val)).count > 0) }, evs, {
    ok_eq := ?_, id_val := ?_, flags_val := ?_, qdcount_val := ?_,
    opt_present := rfl, whole_iff := ?_, kept := hl.kept,
    decoded_events := ?_, received_questions := ?_,
    recovered_opt := fun o ho => (hrec o ho).2 }⟩
  · exact (DnsEffect.Responder.Read.read_effect q _).mpr
      (.run hp0 hstart hturnsv' hl.walk (by rw [← hreadF']; exact hopt) rfl)
  · show fin.query.id.val = _; rw [hl.id_eq]; exact hid
  · show fin.query.flags.val = _; rw [hl.flags_eq]; exact hfl
  · show fin.query.qdcount.val = _; rw [hl.qdcount_eq]; exact hqd
  · show (DnsEffect.Responder.Read.lastTurn fin.ended && decide (fin.pos = Slice.len q) &&
        decide (fin.events > 0#usize)) = true ↔ _
    simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt]
    rw [hlast, ← hposF']
    have hpos : posF = Slice.len q ↔ posF.val = q.val.length := by
      constructor
      · intro h; rw [h]; simp
      · intro h; scalar_tac
    have hevp : 0#usize < fin.events ↔ evs ≠ [] := by
      rw [ne_eq, ← List.length_eq_zero_iff]
      have hev' : fin.events.val = evs.length := hev
      constructor
      · intro h; scalar_tac
      · intro h; scalar_tac
    rw [hpos, hevp]
    cases hd : Dns.decodeLenient wire(q.val) with
    | ok m =>
      rw [hd] at hdec
      obtain ⟨he, hp, h, _hr11⟩ := hdec; obtain ⟨evsQ, evsAn, evsNs, _hr12⟩ := _hr11
      obtain ⟨evsAr, hevs, -⟩ := _hr12
      exact ⟨fun _ => ⟨m, rfl⟩, fun _ => ⟨⟨he, hp⟩, by rw [hevs]; simp⟩⟩
    | error e =>
      rw [hd] at hdec
      constructor
      · rintro ⟨⟨he, hp⟩, hne⟩
        rcases hdec with h | h | h
        · rw [he] at h; cases h
        · exact absurd hp h
        · exact absurd h hne
      · rintro ⟨m, hm⟩; cases hm
  · cases hd : Dns.decodeLenient wire(q.val) with
    | ok m =>
      rw [hd] at hdec
      obtain ⟨_, _, h, _hr7⟩ := hdec; obtain ⟨evsQ, evsAn, evsNs, _hr8⟩ := _hr7
      obtain ⟨evsAr, hevs, _, _hr9⟩ := _hr8; obtain ⟨hqm, hhd, han, _hr10⟩ := _hr9
      obtain ⟨hns, har, -⟩ := _hr10
      refine ⟨h, evsQ, evsAn, ?_⟩
      refine ⟨evsNs, evsAr, hevs, ?_⟩
      refine ⟨hqm, hhd, ?_⟩
      exact ⟨han, hns, har⟩
    | error e => trivial
  · have hq := hqsm h12
    cases hr : Dns.receivedQuestions wire(q.val) with
    | none =>
      rw [hr] at hq
      obtain ⟨_, hnr, -, h, _hr6⟩ := hq; obtain ⟨evsQ, hevs, hlen⟩ := _hr6
      refine ⟨hnr, ?_⟩
      rw [hevs]
      simp only [List.countP_cons, isQuestionEvent, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact lt_of_le_of_lt (List.countP_le_length) hlen
    | some qs =>
      rw [hr] at hq
      obtain ⟨h, evsQ, rest, _hr4⟩ := hq; obtain ⟨hevs, _, hqm, _hr5⟩ := _hr4
      obtain ⟨hhd, hrest⟩ := _hr5
      refine ⟨h, evsQ, rest, ?_⟩
      exact ⟨hevs, hqm, hhd, hrest⟩

/-- RFC 1035 4.1.1: `read` returns on every query of at least a header; the
query's ID, flag word and QDCOUNT are the header's; it saw OPT exactly when
`Dns.optScan` finds one (RFC 6891 6.1.1); it took the query whole exactly when
the query decodes. -/
structure ReadRfcAt (q : Slice U8) (Q : responder.read.Query) : Prop where
  ok_eq : responder.read.read q = ok Q
  id_val : Q.id.val = Dns.be16 wire(q.val) 0
  flags_val : Q.flags.val = Dns.be16 wire(q.val) 2
  qdcount_val : Q.qdcount.val = Dns.be16 wire(q.val) 4
  opt_present : Q.opt_present = decide ((Dns.optScan true wire(q.val)).count > 0)
  whole_iff : Q.whole = true ↔ ∃ m, Dns.decodeLenient wire(q.val) = .ok m

theorem read_rfc (q : Slice U8) (hmax : q.val.length + 65600 ≤ Usize.max)
    (h12 : 12 ≤ q.val.length) :
    ∃ Q, ReadRfcAt q Q := by
  obtain ⟨Q, _, hre⟩ := read_events q hmax h12
  exact ⟨Q, {
    ok_eq := hre.ok_eq, id_val := hre.id_val, flags_val := hre.flags_val,
    qdcount_val := hre.qdcount_val, opt_present := hre.opt_present, whole_iff := hre.whole_iff }⟩

end DnsResponderRead
