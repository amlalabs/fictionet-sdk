import DnsEngine.Effect.Responder.Read
import DnsEngine.Inv.Responder.Run
import DnsRowsShape

/-! # What the responder knows of a query that decodes, against `rfc/dns`

`DnsResponderRead.read_events` says what `read::read` keeps of the reader's
events, and which events a query that decodes gives. From these:

* `lenient_optCount`: the spec's `optScan` of a message `Dns.decodeLenient`
  decodes counts its OPT records (RFC 6891 6.1.1).
* `whole_opt`: for a query that decodes, the reader saw OPT exactly when the
  decoded message has one, and the OPT record it kept has the decoded OPT's
  payload size, VERSION and DO bit (RFC 6891 6.1.2, 6.1.3, RFC 3225 3).
* `query_header`: the header fields the query keeps are the decoded
  header's (RFC 1035 4.1.1). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRead DnsResponderRun

namespace DnsResponderQuery

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

/-! ## OPT records counted -/

/-- RFC 6891 6.1.1: `optScan` of a message `Dns.decodeLenient` decodes counts
the OPT records of its additional section. -/
theorem lenient_optCount (b : Dns.Bytes) (m : Dns.Message) (h : Dns.decodeLenient b = .ok m) :
    (Dns.optScan true b).count = Dns.optCount m.additional := by
  unfold Dns.decodeLenient Dns.decodeWith at h
  by_cases h12 : b.length < 12
  · simp [h12, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
  simp only [h12, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  cases hq : Dns.decodeQuestions b (Dns.be16 b 4) [] 12 with
  | error _ => rw [hq] at h; cases h
  | ok v1 =>
    obtain ⟨qs, p1, t1⟩ := v1
    rw [hq] at h; simp only at h
    cases han : Dns.decodeRecords b true (Dns.be16 b 6) t1 p1 with
    | error _ => rw [han] at h; cases h
    | ok v2 =>
      obtain ⟨an, p2, t2⟩ := v2
      rw [han] at h; simp only at h
      cases hpan : Dns.plainRRs an with
      | error _ => rw [hpan] at h; cases h
      | ok an' =>
        rw [hpan] at h; simp only at h
        cases hns : Dns.decodeRecords b true (Dns.be16 b 8) t2 p2 with
        | error _ => rw [hns] at h; cases h
        | ok v3 =>
          obtain ⟨ns, p3, t3⟩ := v3
          rw [hns] at h; simp only at h
          cases hpns : Dns.plainRRs ns with
          | error _ => rw [hpns] at h; cases h
          | ok ns' =>
            rw [hpns] at h; simp only at h
            cases har : Dns.decodeRecords b true (Dns.be16 b 10) t3 p3 with
            | error _ => rw [har] at h; cases h
            | ok v4 =>
              obtain ⟨ar, p4, t4⟩ := v4
              rw [har] at h; simp only at h
              have hm : m.additional = ar := by
                by_cases hc : Dns.optCount ar > 1
                · simp [hc, throw, throwThe, MonadExceptOf.throw] at h
                · simp only [hc, ↓reduceIte] at h
                  by_cases hp : p4 = b.length
                  · simp only [hp, ne_eq, not_true_eq_false, ↓reduceIte, Except.ok.injEq] at h
                    rw [← h]
                  · simp [hp, throw, throwThe, MonadExceptOf.throw] at h
              have h0an : Dns.optCount an = 0 := (DnsMessage.plainRRs_ok_iff an).mp ⟨an', hpan⟩
              have h0ns : Dns.optCount ns = 0 := (DnsMessage.plainRRs_ok_iff ns).mp ⟨ns', hpns⟩
              obtain ⟨hc1, hr1⟩ := DnsMessage.scanSection_of_ok b true false _ _ _ _ _ _ han
              obtain ⟨hc2, hr2⟩ := DnsMessage.scanSection_of_ok b true false _ _ _ _ _ _ hns
              obtain ⟨hc3, -⟩ := DnsMessage.scanSection_of_ok b true true _ _ _ _ _ _ har
              unfold Dns.optScan
              simp only [h12, ↓reduceIte, hq]
              rcases hs1 : Dns.scanSection b true false (Dns.be16 b 6) t1 p1 with ⟨n1, x1, o1⟩
              rw [hs1] at hc1 hr1
              simp only at hc1 hr1
              subst hr1
              dsimp only
              rcases hs2 : Dns.scanSection b true false (Dns.be16 b 8) t2 p2 with ⟨n2, x2, o2⟩
              rw [hs2] at hc2 hr2
              simp only at hc2 hr2
              subst hr2
              dsimp only
              rcases hs3 : Dns.scanSection b true true (Dns.be16 b 10) t3 p3 with ⟨n3, x3, o3⟩
              rw [hs3] at hc3
              simp only at hc3
              dsimp only
              rw [hc1, hc2, hc3, h0an, h0ns, hm]
              omega

/-- A message has OPT exactly when its additional section holds an OPT record. -/
theorem opt?_isSome_iff (m : Dns.Message) : m.opt?.isSome ↔ 0 < Dns.optCount m.additional := by
  unfold Dns.Message.opt?
  induction m.additional with
  | nil => simp [Dns.optCount]
  | cons a rest ih =>
    cases a with
    | opt o => simp [Dns.optCount]
    | rr r =>
      simp only [List.findSome?_cons] at ih ⊢
      simpa [Dns.optCount] using ih

/-! ## The first OPT event -/

theorem firstOpt_append' (a b : List fictionet_proto_dns.dns_message.Event) :
    firstOpt (a ++ b) = (firstOpt a).or (firstOpt b) := by
  unfold firstOpt
  rw [List.findSome?_append]

/-- Question events hold no OPT record. -/
theorem firstOpt_questions (msg : Slice U8) :
    ∀ evs qs, DnsMessage.QuestionsMatch msg evs qs → firstOpt evs = none := by
  intro evs
  induction evs with
  | nil => intro _ _; rfl
  | cons e es ih =>
    intro qs h
    cases e <;> cases qs <;> simp [DnsMessage.QuestionsMatch] at h
    simp only [firstOpt, List.findSome?_cons]
    obtain ⟨-, -, -, hrest⟩ := h
    exact ih _ hrest.2.2

/-- Record events of the answer or authority section hold no OPT record of
the additional section. -/
theorem firstOpt_plain (msg : Slice U8) (sec : fictionet_proto_dns.dns_message.Section)
    (hsec : sec ≠ .Additional) :
    ∀ evs rs, DnsMessage.RecordsMatch msg sec evs rs → firstOpt evs = none := by
  intro evs
  induction evs with
  | nil => intro _ _; rfl
  | cons e es ih =>
    intro rs h
    cases e with
    | Header _ => cases rs <;> simp [DnsMessage.RecordsMatch] at h
    | Question _ => cases rs <;> simp [DnsMessage.RecordsMatch] at h
    | Record s rec =>
      cases rs with
      | nil => simp [DnsMessage.RecordsMatch] at h
      | cons r rs =>
        cases r with
        | rr x =>
          simp only [DnsMessage.RecordsMatch] at h
          obtain ⟨rfl, _, _, _hr9⟩ := h; obtain ⟨-, -, hrest⟩ := _hr9
          have h1 := ih _ hrest
          cases s with
          | Answer => simpa [firstOpt, List.findSome?_cons] using h1
          | Authority => simpa [firstOpt, List.findSome?_cons] using h1
          | Additional => exact absurd rfl hsec
        | opt o =>
          simp only [DnsMessage.RecordsMatch] at h
          obtain ⟨rfl, hs, -⟩ := h
          exact absurd hs hsec

/-- The first OPT event of the additional section is the decoded section's
OPT record: its CLASS is the payload size, its TTL holds VERSION and DO. -/
theorem firstOpt_additional (msg : Slice U8) :
    ∀ evs (m : Dns.Message), DnsMessage.RecordsMatch msg .Additional evs m.additional →
      match m.opt? with
      | none => firstOpt evs = none
      | some o => ∃ op, firstOpt evs = some op ∧ op.1.val = o.udpPayloadSize.val ∧
          op.2.val / 2 ^ 16 % 256 = o.version.val ∧ (op.2.val / 2 ^ 15 % 2 == 1) = o.dnssecOk := by
  intro evs
  induction evs with
  | nil =>
    intro m h
    cases hadds : m.additional with
    | nil => simp [Dns.Message.opt?, hadds, firstOpt]
    | cons a rest => rw [hadds] at h; simp [DnsMessage.RecordsMatch] at h
  | cons e es ih =>
    intro m h
    cases e with
    | Header _ => cases hadds : m.additional <;> (rw [hadds] at h; simp [DnsMessage.RecordsMatch] at h)
    | Question _ => cases hadds : m.additional <;> (rw [hadds] at h; simp [DnsMessage.RecordsMatch] at h)
    | Record s rec =>
      cases hadds : m.additional with
      | nil => rw [hadds] at h; simp [DnsMessage.RecordsMatch] at h
      | cons a rest =>
        rw [hadds] at h
        cases a with
        | rr x =>
          simp only [DnsMessage.RecordsMatch] at h
          obtain ⟨rfl, hk, _, _hr6⟩ := h; obtain ⟨-, -, hrest⟩ := _hr6
          have h1 := ih { m with additional := rest } hrest
          have he : m.opt? = ({ m with additional := rest } : Dns.Message).opt? := by
            simp [Dns.Message.opt?, hadds, List.findSome?_cons]
          have hf : firstOpt (.Record .Additional rec :: es) = firstOpt es := by
            simp [firstOpt, List.findSome?_cons, hk]
          rw [he, hf]
          exact h1
        | opt o =>
          simp only [DnsMessage.RecordsMatch] at h
          obtain ⟨rfl, _, hk, _hr4⟩ := h; obtain ⟨hcl, _, hv, _hr5⟩ := _hr4; obtain ⟨hdo, -⟩ := _hr5
          have he : m.opt? = some o := by
            simp [Dns.Message.opt?, hadds, List.findSome?_cons]
          rw [he]
          refine ⟨(rec.class, rec.ttl), ?_, hcl, ⟨hv, hdo⟩⟩
          simp [firstOpt, List.findSome?_cons, hk]

/-! ## A query that decodes -/

/-- RFC 6891 6.1.1, 6.1.2, 6.1.3, RFC 3225 3: for a query that decodes, the
reader saw OPT exactly when the decoded message has it, and the OPT record
the query keeps has its payload size, VERSION and DO bit. -/
theorem whole_opt (q : Slice U8) (Q : responder.read.Query) (evs : List fictionet_proto_dns.dns_message.Event)
    (m : Dns.Message) (hd : Dns.decodeLenient wire(q.val) = .ok m)
    (hop : Q.opt_present = decide ((Dns.optScan true wire(q.val)).count > 0))
    (hk : Kept Q evs)
    (hev : ∃ h evsQ evsAn evsNs evsAr,
      evs = .Header h :: (evsQ ++ evsAn ++ evsNs ++ evsAr) ∧
      DnsMessage.QuestionsMatch q evsQ m.question ∧
      (∀ qev rest, evsQ = .Question qev :: rest → qev.name.wire.start.val = 12) ∧
      DnsMessage.RecordsMatch q .Answer evsAn (m.answer.map .rr) ∧
      DnsMessage.RecordsMatch q .Authority evsNs (m.authority.map .rr) ∧
      DnsMessage.RecordsMatch q .Additional evsAr m.additional) :
    (m.opt? = none → Q.opt_present = false ∧ Q.opt = none) ∧
    (∀ o, m.opt? = some o → Q.opt_present = true ∧ ∃ op, Q.opt = some op ∧
      op.payload.val = o.udpPayloadSize.val ∧
      op.ttl.val / 2 ^ 16 % 256 = o.version.val ∧ (op.ttl.val / 2 ^ 15 % 2 == 1) = o.dnssecOk) := by
  obtain ⟨h, evsQ, evsAn, _hr1⟩ := hev; obtain ⟨evsNs, evsAr, hevs, _hr2⟩ := _hr1
  obtain ⟨hq, _, han, _hr3⟩ := _hr2; obtain ⟨hns, har⟩ := _hr3
  have hcount := lenient_optCount _ m hd
  have hfirst : firstOpt evs = firstOpt evsAr := by
    have h1 : firstOpt evs = firstOpt (evsQ ++ evsAn ++ evsNs ++ evsAr) := by
      rw [hevs]; simp [firstOpt, List.findSome?_cons]
    rw [h1, firstOpt_append', firstOpt_append', firstOpt_append',
      firstOpt_questions q _ _ hq, firstOpt_plain q .Answer (by decide) _ _ han,
      firstOpt_plain q .Authority (by decide) _ _ hns]
    simp
  have hadd := firstOpt_additional q evsAr m har
  have hiff := opt?_isSome_iff m
  have hQo : Q.opt.map optFields = firstOpt evsAr := by rw [hk.2.2.1, hfirst]
  constructor
  · intro hn
    rw [hn] at hadd hiff
    rw [hadd, Option.map_eq_none_iff] at hQo
    refine ⟨?_, hQo⟩
    rw [hop, hcount]
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff] at hiff
    simp only [gt_iff_lt, decide_eq_false_iff_not]
    exact hiff
  · intro o ho
    rw [ho] at hadd hiff
    obtain ⟨p, hp, hpf⟩ := hadd
    rw [hp] at hQo
    obtain ⟨op, hQop, hfo⟩ := Option.map_eq_some_iff.mp hQo
    refine ⟨?_, op, hQop, ?_⟩
    · rw [hop, hcount]
      simp only [Option.isSome_some, true_iff] at hiff
      simpa using hiff
    · simp only [optFields] at hfo
      rw [← hfo] at hpf
      exact hpf

/-- RFC 1035 4.1.1: the decoded header of a query is the header the spec
reads from its octets. -/
theorem decoded_header (opq : Bool) (b : Dns.Bytes) (m : Dns.Message)
    (h : Dns.decodeWith opq b = .ok m) : 12 ≤ b.length ∧ m.header = Dns.decodeHeader b := by
  unfold Dns.decodeWith at h
  by_cases hl : b.length < 12
  · rw [ite_eq_left hl] at h; cases h
  rw [ite_eq_right hl] at h
  refine ⟨by omega, ?_⟩
  obtain ⟨qs, p1, t1, hxb⟩ := DnsResponderOverflow.except_bind_ok3 h
  have h := hxb.rest
  obtain ⟨an, p2, t2, hxb⟩ := DnsResponderOverflow.except_bind_ok3 h
  have h := hxb.rest
  obtain ⟨an', -, h⟩ := DnsResponderOverflow.except_bind_ok h
  obtain ⟨ns, p3, t3, hxb⟩ := DnsResponderOverflow.except_bind_ok3 h
  have h := hxb.rest
  obtain ⟨ns', -, h⟩ := DnsResponderOverflow.except_bind_ok h
  obtain ⟨ar, p4, t4, hxb⟩ := DnsResponderOverflow.except_bind_ok3 h
  have h := hxb.rest
  by_cases ho : Dns.optCount ar > 1
  · simp [ho] at h; cases h
  simp only [ho, ↓reduceIte] at h
  by_cases hp : p4 ≠ b.length
  · simp [hp] at h
  simp only [hp, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
  subst h
  rfl

end DnsResponderQuery
