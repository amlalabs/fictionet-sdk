import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Message.Truncated
import DnsEngine.Effect.Message.Rcode
import DnsEngine.Effect.Message.OptTtl
import DnsEngine.Effect.Message.HasOpt
import DnsEngine.Effect.Message.FullRcode
import DnsEngine.Effect.Reply.EdnsRefused
import DnsEngine.Effect.Reply.ClassifyHeader
import DnsEngine.Record.Notation

/-! # What a reply's header decides: `reply::classify_header`, read against `rfc/dns`

The engine reads a reply through `message::Message`: the header octets, and
the record rows the decoder found. The hypotheses `hfit`, `hadds` and
`hrows` of the theorems below say the rows of the additional section are the
decoded message `r`'s: as many, OPT (TYPE 41) exactly where `r` has its OPT
records, and the high octet of an OPT row's TTL is that record's extended
RCODE (RFC 6891 6.1.3). Read through the effect lemmas of `truncated`,
`rcode`, `opt_ttl`, `has_opt`, `full_rcode`, `edns_refused` and
`classify_header`:

* `opt_ttl_matches`: the engine finds OPT exactly when `Dns.Message.opt?`
  does, with that record's extended RCODE;
* `classify_header_spec`: the decision, as a function of TC, the channel the
  reply came on, `Dns.Message.rcode`, OPT and the lookup's EDNS mode. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

namespace DnsEngineTakeReplyHeader

variable {B : Type} {S A R : Std.Usize}

/-- What `Dns.Message.opt?` reads from one additional record. -/
def optOf : Dns.AdditionalRecord → Option Dns.Opt
  | .opt o => some o
  | .rr _ => none

theorem opt_eq (m : Dns.Message) : m.opt? = m.additional.findSome? optOf := by
  unfold Dns.Message.opt?
  congr 1

/-- Rows and records that match one for one: the first OPT row is found
exactly where the first OPT record is, with its extended RCODE. -/
private theorem find_opt (rows : List message.Record) (adds : List Dns.AdditionalRecord)
    (hlen : rows.length = adds.length)
    (hrel : ∀ (k : Nat) (row : message.Record), k < adds.length → rows[k]? = some row →
      (row.kind.val = 41 ↔ ∃ o, adds[k]? = some (.opt o)) ∧
      (∀ o, adds[k]? = some (.opt o) → row.ttl.val / 2 ^ 24 = o.extendedRcode.val)) :
    (((rows.find? (fun row => decide (row.kind = 41#u16))).map (·.ttl) = none ↔
        adds.findSome? optOf = none) ∧
      ∀ ttl o, (rows.find? (fun row => decide (row.kind = 41#u16))).map (·.ttl) = some ttl →
        adds.findSome? optOf = some o → ttl.val / 2 ^ 24 = o.extendedRcode.val) := by
  induction rows generalizing adds with
  | nil =>
    cases adds with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons row rows ih =>
    cases adds with
    | nil => simp at hlen
    | cons a adds =>
      have here := hrel 0 row (by simp) rfl
      have rest := ih adds (by simpa using hlen) (fun k x hk hx =>
        hrel (k + 1) x (by simpa using hk) (by simpa using hx))
      by_cases hk : row.kind = 41#u16
      · obtain ⟨o, ho⟩ := here.1.mp (by rw [hk]; rfl)
        have ha : a = .opt o := by simpa using ho
        subst ha
        refine ⟨by simp [hk, optOf], ?_⟩
        intro ttl o' h1 h2
        simp only [List.find?_cons, hk, decide_true, Option.map_some, Option.some.injEq] at h1
        simp only [List.findSome?_cons, optOf, Option.some.injEq] at h2
        rw [← h1, ← h2]
        exact here.2 o rfl
      · have hnot : optOf a = none := by
          cases a with
          | opt o =>
            exact absurd (UScalar.eq_of_val_eq (here.1.mpr ⟨o, rfl⟩)) hk
          | rr _ => rfl
        simp only [List.find?_cons, hk, decide_false, List.findSome?_cons, hnot]
        exact rest

/-- The OPT row `opt_ttl` finds is the decoded message's OPT: there is one
exactly when `Dns.Message.opt?` finds one, and its TTL's high octet is that
record's extended RCODE. -/
theorem opt_ttl_matches (msg : message.Message B R) (r : Dns.Message)
    (hfit : msg.answers.val + msg.authorities.val + r.additional.length ≤ R.val)
    (hadds : msg.additionals.val = r.additional.length)
    (hrows : ∀ (k : Nat) (row : message.Record), k < r.additional.length →
      msg.records.val[msg.answers.val + msg.authorities.val + k]? = some row →
      (row.kind.val = 41 ↔ ∃ o, r.additional[k]? = some (.opt o)) ∧
      (∀ o, r.additional[k]? = some (.opt o) → row.ttl.val / 2 ^ 24 = o.extendedRcode.val)) :
    (DnsEffect.Message.optTtlOf msg = none ↔ r.opt? = none) ∧
      ∀ ttl o, DnsEffect.Message.optTtlOf msg = some ttl → r.opt? = some o →
        ttl.val / 2 ^ 24 = o.extendedRcode.val := by
  have hrecs : msg.records.val.length = R.val := msg.records.property
  have hlen : (DnsEffect.Message.additionalRows msg).length = r.additional.length := by
    unfold DnsEffect.Message.additionalRows
    rw [List.length_take, List.length_drop, hrecs, hadds]
    omega
  have hat : ∀ (k : Nat) (row : message.Record), k < r.additional.length →
      (DnsEffect.Message.additionalRows msg)[k]? = some row →
      msg.records.val[msg.answers.val + msg.authorities.val + k]? = some row := by
    intro k row hk h
    unfold DnsEffect.Message.additionalRows at h
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop] at h
    exact h
  have found := find_opt (DnsEffect.Message.additionalRows msg) r.additional hlen
    (fun k row hk h => hrows k row hk (hat k row hk h))
  rw [opt_eq]
  exact found

/-- The decision of `reply::classify_header`, read against the decoded reply
`r`: a truncated reply goes to TCP when it came over UDP and fails over TCP
(RFC 2181 9); BADVERS to a query with OPT, or an EDNS query answered without
OPT with FORMERR, NOTIMP or where EDNS is required, is an extension failure
(RFC 6891 6.1.3, 6.2.2); any other RCODE but NOERROR and NXDOMAIN is a server
fault; NOERROR and NXDOMAIN go on to the answer section. -/
structure ClassifyHeaderSpec (octInst : message.Octets B) (p : Pending S A) (route : Route)
    (msg : message.Message B R) (r : Dns.Message) (act : reply.HeaderAction) : Prop where
  ok_eq : reply.classify_header octInst p route msg = ok act
  on_tc : r.header.tc = true → act = match route with
    | .Tcp _ => reply.HeaderAction.Truncated
    | .Udp _ _ => reply.HeaderAction.Tcp
  on_badvers : r.header.tc = false → r.rcode = 16 → p.edns = true → act = .EdnsFailure
  on_edns_fail : r.header.tc = false → ¬ (r.rcode = 16 ∧ p.edns = true) → p.edns = true → r.opt? = none →
    (r.rcode = 1 ∨ r.rcode = 4 ∨ p.request.edns = .Required) → act = .EdnsFailure
  on_server_fault : r.header.tc = false → ¬ (r.rcode = 16 ∧ p.edns = true) →
    ¬ (p.edns = true ∧ r.opt? = none ∧
      (r.rcode = 1 ∨ r.rcode = 4 ∨ p.request.edns = .Required)) →
    r.rcode ≠ 0 → r.rcode ≠ 3 → act = .ServerFault
  on_answer : r.header.tc = false → ¬ (r.rcode = 16 ∧ p.edns = true) →
    ¬ (p.edns = true ∧ r.opt? = none ∧
      (r.rcode = 1 ∨ r.rcode = 4 ∨ p.request.edns = .Required)) →
    (r.rcode = 0 ∨ r.rcode = 3) → act = .Answer

/-- What the header reads answer, against the decoded reply: TC, the 12-bit
RCODE and whether OPT is present. -/
private structure HeaderReads (octInst : message.Octets B) (msg : message.Message B R)
    (r : Dns.Message) : Type where
  rcode : Std.U16
  tc : message.Message.truncated octInst msg = ok r.header.tc
  full : message.Message.full_rcode octInst msg = ok rcode
  full_val : rcode.val = r.rcode
  has_opt : message.Message.has_opt octInst msg = ok r.opt?.isSome

private theorem header_reads (octInst : message.Octets B)
    (msg : message.Message B R) (bytes : Slice Std.U8) (r : Dns.Message)
    (hoct : octInst.octets msg.octets = ok bytes) (hlen : 12 ≤ bytes.length)
    (hdec : r.header = Dns.decodeHeader (wire(bytes.val)))
    (hfit : msg.answers.val + msg.authorities.val + r.additional.length ≤ R.val)
    (hadds : msg.additionals.val = r.additional.length)
    (hrows : ∀ (k : Nat) (row : message.Record), k < r.additional.length →
      msg.records.val[msg.answers.val + msg.authorities.val + k]? = some row →
      (row.kind.val = 41 ↔ ∃ o, r.additional[k]? = some (.opt o)) ∧
      (∀ o, r.additional[k]? = some (.opt o) → row.ttl.val / 2 ^ 24 = o.extendedRcode.val)) :
    Nonempty (HeaderReads octInst msg r) := by
  have h2lt : 2 < bytes.val.length := by change 2 < bytes.length; omega
  have h3lt : 3 < bytes.val.length := by change 3 < bytes.length; omega
  -- TC: bit 1 of octet 2
  have htcv : r.header.tc = ((bytes.val[2]'h2lt).val / 2 % 2 == 1) := by
    rw [hdec]
    simp [Dns.decodeHeader, Dns.octet, List.getD, List.getElem?_map,
      List.getElem?_eq_getElem h2lt]
  have htc : message.Message.truncated octInst msg = ok r.header.tc := by
    refine (DnsEffect.Message.truncated_effect octInst msg _).mpr ⟨bytes, hoct, ?_⟩
    rw [htcv, List.getElem?_eq_getElem h2lt, Option.getD_some]
    rcases Nat.mod_two_eq_zero_or_one ((bytes.val[2]'h2lt).val / 2) with h | h <;> simp [h]
  -- the header RCODE: the low four bits of octet 3
  have hrcv : r.header.rcode.val = (bytes.val[3]'h3lt).val % 16 := by
    rw [hdec]
    simp [Dns.decodeHeader, Dns.bits, Dns.octet, List.getD, List.getElem?_map,
      List.getElem?_eq_getElem h3lt]
  have hlowfits : (bytes.val[3]?.getD 0#u8).val % 16 < 2 ^ UScalarTy.U8.numBits := by
    simp only [UScalarTy.numBits]; omega
  let low : Std.U8 := UScalar.ofNatCore _ hlowfits
  have hlowv : low.val = (bytes.val[3]?.getD 0#u8).val % 16 := UScalar.ofNatCore_val_eq _
  have hlow : message.Message.rcode octInst msg = ok low :=
    (DnsEffect.Message.rcode_effect octInst msg low).mpr ⟨bytes, hoct, hlowv⟩
  have hlowr : low.val = r.header.rcode.val := by
    rw [hlowv, hrcv, List.getElem?_eq_getElem h3lt, Option.getD_some]
  -- OPT
  obtain ⟨hnone, httl⟩ := opt_ttl_matches msg r hfit hadds hrows
  have hopt : message.Message.has_opt octInst msg = ok r.opt?.isSome := by
    rw [DnsEffect.Message.has_opt_eq]
    congr 1
    cases ho : DnsEffect.Message.optTtlOf msg with
    | none => rw [hnone.mp ho]; rfl
    | some t =>
      cases hr : r.opt? with
      | none => rw [hnone.mpr hr] at ho; cases ho
      | some o => rfl
  -- the 12-bit RCODE
  have hfull : DnsEffect.Message.fullRcode low (DnsEffect.Message.optTtlOf msg) = r.rcode := by
    cases ho : DnsEffect.Message.optTtlOf msg with
    | none =>
      have hn := hnone.mp ho
      unfold DnsEffect.Message.fullRcode Dns.Message.rcode
      rw [hn]
      exact hlowr
    | some t =>
      cases hr : r.opt? with
      | none => rw [hnone.mpr hr] at ho; cases ho
      | some o =>
        have hgoal : t.val / 2 ^ 24 * 16 + low.val = o.extendedRcode.val * 16 + r.header.rcode.val := by
          rw [httl t o ho hr, hlowr]
        unfold DnsEffect.Message.fullRcode Dns.Message.rcode
        simp only [hr]
        exact hgoal
  have hrfits : r.rcode < 2 ^ UScalarTy.U16.numBits := by
    rw [← hfull]
    have hb := low.hBounds
    simp only [UScalarTy.numBits] at hb ⊢
    cases DnsEffect.Message.optTtlOf msg with
    | none => simp only [DnsEffect.Message.fullRcode]; omega
    | some t =>
      have ht := t.hBounds
      simp only [UScalarTy.numBits] at ht
      simp only [DnsEffect.Message.fullRcode]
      omega
  let rc : Std.U16 := UScalar.ofNatCore _ hrfits
  have hrc : message.Message.full_rcode octInst msg = ok rc :=
    (DnsEffect.Message.full_rcode_effect octInst msg rc).mpr
      (.run hlow (DnsEffect.Message.opt_ttl_eq octInst msg)
        ((UScalar.ofNatCore_val_eq _).trans hfull.symm))
  exact ⟨{
    rcode := rc
    tc := htc
    full := hrc
    full_val := UScalar.ofNatCore_val_eq _
    has_opt := hopt }⟩

/-- `edns_refused`, read against the decoded reply: it answers whether an
EDNS query was answered without OPT with FORMERR, NOTIMP or where EDNS is
required. -/
private theorem edns_refused_reads (octInst : message.Octets B) (p : Pending S A)
    (msg : message.Message B R) (r : Dns.Message) (rc : Std.U16) (hrc : rc.val = r.rcode)
    (hopt : message.Message.has_opt octInst msg = ok r.opt?.isSome) :
    ∃ refused, reply.edns_refused octInst p msg rc = ok refused ∧
      (refused = true ↔ (p.edns = true ∧ r.opt? = none ∧
        (r.rcode = 1 ∨ r.rcode = 4 ∨ p.request.edns = .Required))) := by
  have h1 : rc = 1#u16 ↔ r.rcode = 1 :=
    ⟨fun h => by rw [← hrc, h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [hrc, h]; rfl)⟩
  have h4 : rc = 4#u16 ↔ r.rcode = 4 :=
    ⟨fun h => by rw [← hrc, h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [hrc, h]; rfl)⟩
  cases hpe : p.edns with
  | false =>
    exact ⟨false, (DnsEffect.Reply.edns_refused_effect octInst p msg rc false).mpr (.plain hpe),
      by simp⟩
  | true =>
    cases ho : r.opt? with
    | some o =>
      rw [ho] at hopt
      exact ⟨false, (DnsEffect.Reply.edns_refused_effect octInst p msg rc false).mpr
        (.answered hpe hopt), by simp⟩
    | none =>
      rw [ho] at hopt
      refine ⟨_, (DnsEffect.Reply.edns_refused_effect octInst p msg rc _).mpr (.bare hpe hopt), ?_⟩
      rw [DnsEffect.Reply.ednsRefusal_true, h1, h4]
      simp

theorem classify_header_spec (octInst : message.Octets B)
    (p : Pending S A) (route : Route) (msg : message.Message B R) (bytes : Slice Std.U8)
    (r : Dns.Message)
    (hoct : octInst.octets msg.octets = ok bytes) (hlen : 12 ≤ bytes.length)
    (hdec : r.header = Dns.decodeHeader (wire(bytes.val)))
    (hfit : msg.answers.val + msg.authorities.val + r.additional.length ≤ R.val)
    (hadds : msg.additionals.val = r.additional.length)
    (hrows : ∀ (k : Nat) (row : message.Record), k < r.additional.length →
      msg.records.val[msg.answers.val + msg.authorities.val + k]? = some row →
      (row.kind.val = 41 ↔ ∃ o, r.additional[k]? = some (.opt o)) ∧
      (∀ o, r.additional[k]? = some (.opt o) → row.ttl.val / 2 ^ 24 = o.extendedRcode.val)) :
    ∃ act, ClassifyHeaderSpec octInst p route msg r act := by
  obtain ⟨reads⟩ := header_reads octInst msg bytes r hoct hlen hdec hfit hadds hrows
  have hrcv := reads.full_val
  have h16 : reads.rcode = 16#u16 ↔ r.rcode = 16 :=
    ⟨fun h => by rw [← hrcv, h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [hrcv, h]; rfl)⟩
  have h0 : reads.rcode = 0#u16 ↔ r.rcode = 0 :=
    ⟨fun h => by rw [← hrcv, h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [hrcv, h]; rfl)⟩
  have h3 : reads.rcode = 3#u16 ↔ r.rcode = 3 :=
    ⟨fun h => by rw [← hrcv, h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [hrcv, h]; rfl)⟩
  obtain ⟨refused, hrf, hrfiff⟩ :=
    edns_refused_reads octInst p msg r reads.rcode hrcv reads.has_opt
  cases ht : r.header.tc with
  | true =>
    have htc := reads.tc
    rw [ht] at htc
    refine ⟨DnsEffect.Reply.truncationOf route, {
      ok_eq := (DnsEffect.Reply.classify_header_effect octInst p route msg _).mpr (.truncated htc),
      on_tc := fun _ => by cases route <;> rfl,
      on_badvers := fun h => absurd (ht.symm.trans h) (by decide),
      on_edns_fail := fun h => absurd (ht.symm.trans h) (by decide),
      on_server_fault := fun h => absurd (ht.symm.trans h) (by decide),
      on_answer := fun h => absurd (ht.symm.trans h) (by decide) }⟩
  | false =>
    have htc := reads.tc
    rw [ht] at htc
    by_cases hb : r.rcode = 16 ∧ p.edns = true
    · exact ⟨.EdnsFailure, {
        ok_eq := (DnsEffect.Reply.classify_header_effect octInst p route msg _).mpr
          (.badvers htc reads.full (h16.mpr hb.1) hb.2),
        on_tc := fun h => absurd (ht.symm.trans h) (by decide), on_badvers := fun _ _ _ => rfl,
        on_edns_fail := fun _ h => absurd hb h, on_server_fault := fun _ h => absurd hb h,
        on_answer := fun _ h => absurd hb h }⟩
    · have notBad : ¬ (reads.rcode = 16#u16 ∧ p.edns = true) :=
        fun h => hb ⟨h16.mp h.1, h.2⟩
      cases refused with
      | true =>
        exact ⟨.EdnsFailure, {
          ok_eq := (DnsEffect.Reply.classify_header_effect octInst p route msg _).mpr
            (.refused htc reads.full notBad hrf),
          on_tc := fun h => absurd (ht.symm.trans h) (by decide),
          on_badvers := fun _ h1 h2 => absurd ⟨h1, h2⟩ hb, on_edns_fail := fun _ _ _ _ _ => rfl,
          on_server_fault := fun _ _ hn => absurd (hrfiff.mp rfl) hn,
          on_answer := fun _ _ hn => absurd (hrfiff.mp rfl) hn }⟩
      | false =>
        have hnr : ¬ (p.edns = true ∧ r.opt? = none ∧
            (r.rcode = 1 ∨ r.rcode = 4 ∨ p.request.edns = .Required)) :=
          fun h => Bool.false_ne_true (hrfiff.mpr h)
        by_cases hans : r.rcode = 0 ∨ r.rcode = 3
        · have fine : reads.rcode = 0#u16 ∨ reads.rcode = 3#u16 := by
            rcases hans with h | h
            · exact Or.inl (h0.mpr h)
            · exact Or.inr (h3.mpr h)
          exact ⟨.Answer, {
            ok_eq := (DnsEffect.Reply.classify_header_effect octInst p route msg _).mpr
              (.answer htc reads.full notBad hrf fine),
            on_tc := fun h => absurd (ht.symm.trans h) (by decide),
            on_badvers := fun _ h1 h2 => absurd ⟨h1, h2⟩ hb,
            on_edns_fail := fun _ _ hpe ho hx => absurd ⟨hpe, ho, hx⟩ hnr,
            on_server_fault := fun _ _ _ hne0 hne3 => by
              rcases hans with h | h
              · exact absurd h hne0
              · exact absurd h hne3,
            on_answer := fun _ _ _ _ => rfl }⟩
        · have error : reads.rcode ≠ 0#u16 ∧ reads.rcode ≠ 3#u16 :=
            ⟨fun h => hans (Or.inl (h0.mp h)), fun h => hans (Or.inr (h3.mp h))⟩
          exact ⟨.ServerFault, {
            ok_eq := (DnsEffect.Reply.classify_header_effect octInst p route msg _).mpr
              (.fault htc reads.full notBad hrf error),
            on_tc := fun h => absurd (ht.symm.trans h) (by decide),
            on_badvers := fun _ h1 h2 => absurd ⟨h1, h2⟩ hb,
            on_edns_fail := fun _ _ hpe ho hx => absurd ⟨hpe, ho, hx⟩ hnr,
            on_server_fault := fun _ _ _ _ _ => rfl,
            on_answer := fun _ _ _ hx => absurd hx hans }⟩

end DnsEngineTakeReplyHeader
