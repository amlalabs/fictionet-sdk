import Http1Engine.Effect.Fields.Part
import Http1Engine.Effect.Fields.MethodFacts
import Http1Engine.Effect.Rules.Owed
import Http1Engine.Effect.Rules.ErrorStatus
import Http1Engine.Effect.Http1.ServerHead
import Http1Engine.Effect.Http1.ServerRejected
import Http1Engine.Effect.Http1.ServerEof
import Http1Engine.Lemmas.Rules.Server
import Http1Engine.Lemmas.Rules.Client

/-! # The head report: a request head as the engine records it

`server_head` (`rules.rs`) reads the head the decoder just reported and enters
it in the rule state (`connection::Rules::receive_request`) as an `Info` row.
`server_head_report`: the row it enters is `Accepted` for the method, version
and field section the decoder read from the octets (`Http1Rfc.RequestHeadReads`,
the codec's account of a delivered head), with the body kind the RFC's framing
gives for those fields; and the rule state the call leaves is the one
`receive_request` returned. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec
open Http1EngineLengthBody (ok_eq_ok Ok)
open Http1Spec.Ref
open Http1ChunkLine (specBytes)

namespace Http1EngineRuns

set_option autoImplicit false

/-! ## Framing and method helpers -/

/-- A request's body is empty exactly when its framing shows no content
(`contentFollows`), for the kinds a request frames as (`request_kind`). -/
theorem empty_body_iff {ch : Choices} (hS : StrictServer ch) {fs : List Field} {kind : BodyKind}
    (hf : framingF ch ⟨true, [], 0, fs⟩ = .ok kind)
    (k : fictionet_proto_http1.http1.head.BodyKind) (hk : Http1Bridge.Head.KindAgrees k kind) :
    ∃ e, rules.empty_body k = ok e ∧ (e = true ↔ ¬ contentFollows kind) := by
  obtain ⟨e, he⟩ := Http1EngineRules.empty_body_exists k
  refine ⟨e, he, ?_⟩
  rw [Http1EngineRules.empty_body_iff k e he]
  rcases DecodeFacts.request_kind hS hf with ⟨o, rfl⟩ | ⟨n, rfl⟩ | rfl <;>
    cases k <;> simp only [Http1Bridge.Head.KindAgrees] at hk <;>
    simp [contentFollows]
  rename_i len
  constructor
  · intro h; subst h; simp at hk; omega
  · intro h; apply UScalar.eq_of_val_eq; simp; omega

/-- Case split on `empty_body` for a request whose framing agrees with `kind`. -/
theorem empty_body_request_kind {ch : Choices} (hS : StrictServer ch) {fs : List Field}
    {kind : BodyKind} (hf : framingF ch ⟨true, [], 0, fs⟩ = .ok kind)
    (k : fictionet_proto_http1.http1.head.BodyKind) (hk : Http1Bridge.Head.KindAgrees k kind)
    {e : Bool} (he : rules.empty_body k = ok e) :
    (e = true ∧ (k = .None ∨ k = .Length 0#u64)) ∨
    (e = false ∧ (k = .Chunked ∨ ∃ n, k = .Length n ∧ n ≠ 0#u64)) := by
  have hk_rfc := DecodeFacts.request_kind hS hf
  have hiff := Http1EngineRules.empty_body_iff k e he
  cases k with
  | «None» => exact Or.inl ⟨hiff.mpr (Or.inl rfl), Or.inl rfl⟩
  | Length len =>
    by_cases hz : len = 0#u64
    · subst hz; exact Or.inl ⟨hiff.mpr (Or.inr rfl), Or.inr rfl⟩
    · have hbf : e = false := by
        cases e
        · rfl
        · rcases hiff.mp rfl with h1 | h1
          · cases h1
          · cases h1; exact absurd rfl hz
      exact Or.inr ⟨hbf, Or.inr ⟨len, rfl, hz⟩⟩
  | Chunked =>
    have hbf : e = false := by
      cases e
      · rfl
      · rcases hiff.mp rfl with h1 | h1 <;> cases h1
    exact Or.inr ⟨hbf, Or.inl rfl⟩
  | Tunnel | Switched | UntilClose =>
    rcases hk_rfc with ⟨_, h⟩ | ⟨_, h⟩ | h <;> rw [h] at hk <;> simp [Http1Bridge.Head.KindAgrees] at hk

/-- Case split on `empty_body` for a non-tunnel, non-switched response body kind. -/
theorem empty_body_response_kind (k : fictionet_proto_http1.http1.head.BodyKind)
    (hnt : k ≠ .Tunnel) (hns : k ≠ .Switched) {e : Bool} (he : rules.empty_body k = ok e) :
    (e = true ∧ (k = .None ∨ k = .Length 0#u64)) ∨
    (e = false ∧ KindHasBody k) := by
  have hiff := Http1EngineRules.empty_body_iff k e he
  cases k with
  | «None» => exact Or.inl ⟨hiff.mpr (Or.inl rfl), Or.inl rfl⟩
  | Length len =>
    by_cases hz : len = 0#u64
    · subst hz; exact Or.inl ⟨hiff.mpr (Or.inr rfl), Or.inr rfl⟩
    · have hbf : e = false := by
        cases e
        · rfl
        · rcases hiff.mp rfl with h1 | h1
          · cases h1
          · cases h1; exact absurd rfl hz
      exact Or.inr ⟨hbf, .length len hz⟩
  | Chunked =>
    have hbf : e = false := by
      cases e
      · rfl
      · rcases hiff.mp rfl with h1 | h1 <;> cases h1
    exact Or.inr ⟨hbf, .chunked⟩
  | UntilClose =>
    have hbf : e = false := by
      cases e
      · rfl
      · rcases hiff.mp rfl with h1 | h1 <;> cases h1
    exact Or.inr ⟨hbf, .untilClose⟩
  | Tunnel => exact absurd rfl hnt
  | Switched => exact absurd rfl hns

/-- Client-side postcondition of `rules.method_facts` (including `AskedOf` and idempotency). -/
structure MethodFactsClientPost (m : Slice U8) where
  asked : fictionet_proto_http1.http1.head.Asked
  safe : Bool
  idem : Bool
  eq : rules.method_facts m = ok (asked, safe, idem)
  asked_of : Http1EngineRules.AskedOf (Http1Bridge.sb m) asked
  safe_eq : safe = safeMethodKnown (fun _ => false) (Http1Bridge.sb m)
  idem_eq : idem = idempotentMethodKnown (fun _ => false) (Http1Bridge.sb m)

def method_facts_client (m : Slice U8) : MethodFactsClientPost m := by
  have hmf := method_facts_spec m
  refine {
    asked := hmf.asked, safe := hmf.safe, idem := hmf.idem, eq := hmf.eq,
    asked_of := ?_, safe_eq := hmf.safe_eq, idem_eq := hmf.idem_eq
  }
  rw [hmf.asked_eq]
  constructor
  · by_cases hH : Http1Bridge.sb m = str "HEAD"
    · simp [hH]
    · by_cases hC : Http1Bridge.sb m = str "CONNECT"
      · simp [hC]
      · simp [hH, hC]
  · by_cases hH : Http1Bridge.sb m = str "HEAD"
    · have hne : str "HEAD" ≠ str "CONNECT" := by decide
      simp [hH, hne]
    · by_cases hC : Http1Bridge.sb m = str "CONNECT"
      · have hne : str "CONNECT" ≠ str "HEAD" := by decide
        simp [hC, hne]
      · simp [hH, hC]

/-! ## The row of an accepted head -/

/-- The method octets `server_head` reads (the decoder's method span of the
octets it was given) are the request-line's method. -/
theorem method_sb {ch : Choices} {bytes : Slice U8} {read : fictionet_proto_http1.http1.head.RequestHead}
    {rows : Slice fictionet_proto_http1.http1.lines.Row} {rl : RequestLine} {fs : List Field}
    {kind : BodyKind} (hR : Http1Rfc.RequestHeadReads ch bytes read rows rl fs kind) :
    ∃ m, fields.part bytes read.method.start read.method.end = ok m ∧ Http1Bridge.sb m = rl.method := by
  obtain ⟨m, hm, hmv⟩ := part_spec bytes read.method.start read.method.end hR.methodIn.1 hR.methodIn.2
  refine ⟨m, hm, ?_⟩
  rw [← hR.method]
  unfold Http1Bridge.sb specBytes Http1Rfc.spanOctets
  rw [hmv]
  rfl

/-- The row `server_head` enters for a head the decoder read as `rl` and `fs`,
framed as `kind`, is `Accepted` for that method, version and field section. -/
theorem accepted_of_reads {ch : Choices} {bytes : Slice U8}
    {read : fictionet_proto_http1.http1.head.RequestHead}
    {rows : Slice fictionet_proto_http1.http1.lines.Row} {rl : RequestLine} {fs : List Field}
    {kind : BodyKind} (hR : Http1Rfc.RequestHeadReads ch bytes read rows rl fs kind)
    (hf : framingF ch ⟨true, [], 0, fs⟩ = .ok kind) {m : Slice U8} (hm : Http1Bridge.sb m = rl.method)
    {empty : Bool} (hempty : empty = true ↔ ¬ contentFollows kind) (info : connection.Info)
    (hasked : info.asked = (if Http1Bridge.sb m = str "HEAD" then .Head
        else if Http1Bridge.sb m = str "CONNECT" then .Connect else .Other))
    (hsafe : info.traits.safe = safeMethodKnown (fun _ => false) (Http1Bridge.sb m))
    (hmodern : info.traits.modern = (Http1Bridge.Head.specVersion read.version).atLeast11)
    (hclose : info.close = read.close) (herr : info.error = none)
    (hwork : info.work = connection.Work.Waiting) (hsent : info.expect.sent100 = false)
    (hexp : info.expect.expects = read.expect_continue) (hup : info.upgrade = read.connection_upgrade)
    (hdue : info.expect.continue_due = true ↔
      (info.traits.modern = true ∧ read.expect_continue = true ∧ empty = false)) :
    Http1EngineRules.Accepted ch rl.method rl.version fs info := by
  have hv : Http1Bridge.Head.specVersion read.version = rl.version := hR.version
  rw [hm] at hasked hsafe
  rw [hv] at hmodern
  refine {
    error := herr, work := hwork, sent100 := hsent, connect := ?_, safe := hsafe, modern := hmodern
    close := by rw [hclose]; exact hR.close
    expects := by rw [hexp]; exact hR.expect_continue
    upgrade := by rw [hup]; exact hR.connection_upgrade
    due := ?_
  }
  · rw [hasked]
    by_cases hH : rl.method = str "HEAD"
    · simp only [hH, ↓reduceIte]
      constructor
      · intro h; cases h
      · intro h; exact absurd h (by decide)
    · by_cases hC : rl.method = str "CONNECT"
      · have hCH : ¬ str "CONNECT" = str "HEAD" := by decide
        simp [hC, hCH]
      · simp [hH, hC]
  · rw [hdue, hmodern]
    have hk : (∃ k, Framing ch ⟨true, [], 0, fs⟩ (.ok k) ∧ contentFollows k) ↔ contentFollows kind := by
      constructor
      · rintro ⟨k, hk, hc⟩
        rw [Http1Spec.Ref.framingF_iff, hf] at hk
        cases hk; exact hc
      · intro hc
        exact ⟨kind, (Http1Spec.Ref.framingF_iff _ _ _).mpr hf.symm, hc⟩
    rw [hk, ← hR.expect_continue]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      by_contra hn
      exact absurd (hempty.mpr hn) (by rw [h3]; simp)
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      cases he : empty
      · rfl
      · exact absurd h3 (hempty.mp he)

/-! ## `server_head` and `server_rejected` -/

section ServerHead

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- `server_head` enters the head in the rule state with one call of
`Rules::receive_request`, and the row it enters is `Accepted` for the head the
decoder read. -/
theorem server_head_report (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.server_head aR aM cB hH kK cC s) fun s' =>
      ∃ info o, connection.Rules.receive_request s.rules info = ok (o, s'.rules) ∧
        ∀ (ch : Choices) (bytes : Slice U8) (rows : Slice fictionet_proto_http1.http1.lines.Row)
          (rl : RequestLine) (fs : List Field) (kind : BodyKind),
          StrictServer ch → Http1.octets aR aM cB hH kK cC s = ok bytes →
          Http1Rfc.RequestHeadReads ch bytes s.decoder.request rows rl fs kind →
          framingF ch ⟨true, [], 0, fs⟩ = .ok kind →
          Http1EngineRules.Accepted ch rl.method rl.version fs info := by
  intro s' h
  obtain ⟨d, hd⟩ := server_head_full_effect aR aM cB hH kK cC s s' h
  have hrules : s'.rules = d.rr := by
    cases ho : d.o with
    | none => rw [hd.rules_after_eq.1 ho]
    | some number =>
      obtain ⟨ht⟩ := hd.rules_after_eq.2 number ho
      cases ho1 : ht.o1 with
      | none =>
        rw [ht.on_none ho1]
        exact insert_rules aR aM cB hH kK cC { s with rules := d.rr } number none
          (ht.o1, ht.s_ins) ht.insert_call
      | some row =>
        obtain ⟨hr⟩ := ht.on_some row ho1
        exact hr.rules
  refine ⟨d.info, d.o, hrules ▸ hd.receive_req, ?_⟩
  intro ch bytes rows rl fs kind hS hbytes hR hf
  have hbytes' := hd.octets
  rw [hbytes'] at hbytes
  simp only [ok_eq_ok] at hbytes
  subst hbytes
  obtain ⟨m, hm, hsb⟩ := method_sb hR
  have hs1 := hd.method_part
  rw [hm] at hs1
  simp only [ok_eq_ok] at hs1
  subst hs1
  have hmf' := method_facts_spec d.s1
  have hmf := hd.method_facts
  rw [hmf'.eq] at hmf
  simp only [ok_eq_ok, Prod.mk.injEq] at hmf
  obtain ⟨hask, hsafe, _⟩ := hmf
  have hmod := hd.at_least_11
  rw [at_least_11_spec] at hmod
  simp only [ok_eq_ok] at hmod
  obtain ⟨e, he, hee⟩ := empty_body_iff hS hf _ hR.body
  have hempty := hd.empty_body
  rw [he] at hempty
  simp only [ok_eq_ok] at hempty
  subst hempty
  exact accepted_of_reads hR hf hsb hee d.info
    (hd.asked_eq.trans (hask.symm.trans hmf'.asked_eq))
    (hd.safe_eq.trans (hsafe.symm.trans hmf'.safe_eq))
    (hd.modern_eq.trans hmod.symm)
    hd.close_eq hd.error_eq hd.work_eq hd.sent100_eq hd.expects_eq hd.upgrade_eq hd.due_iff

/-- Postcondition of `rules.Http1.server_rejected`. -/
structure ServerRejectedPost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (info : connection.Info) (o : Option U64) (r : connection.Rules PENDING) : Prop where
  receive_req : connection.Rules.receive_request s.rules info = ok (o, r)
  refused : Http1EngineRules.Refused info
  read_discard : s'.read = Read.Discard
  rules_after : (o ≠ none ∧ s'.rules = r) ∨ (o = none ∧ connection.Rules.end_requests r = ok s'.rules)

/-- `server_rejected` enters a refused head with one call of
`Rules::receive_request`, as a `Refused` row; when full, it follows with
`end_requests`. Nothing more is read. -/
theorem server_rejected_report (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (error : fictionet_proto_http1.http1.head.RequestError) :
    Ok (rules.Http1.server_rejected aR aM cB hH kK cC s error) fun s' =>
      ∃ info o r, ServerRejectedPost s s' info o r := by
  intro s' h
  obtain ⟨d, hp⟩ := server_rejected_full_effect aR aM cB hH kK cC s s' error h
  refine ⟨d.info, d.o, d.rr, {
    receive_req := hp.receive_req
    refused := { error := by rw [hp.info_error]; rfl, work := hp.info_work, sent100 := hp.info_sent100,
                 close := hp.info_close, due := hp.info_due }
    read_discard := ?_
    rules_after := ?_
  }⟩
  · cases ho : d.o with
    | none => obtain ⟨_, -, hs'⟩ := hp.on_none ho; rw [hs']
    | some number =>
      obtain ⟨ht⟩ := hp.on_some number ho
      cases ho1 : ht.o1 with
      | none => rw [ht.on_none ho1]
      | some row =>
        obtain ⟨hgm⟩ := ht.on_some row ho1
        rw [hgm.eq]
  · cases ho : d.o with
    | none =>
      obtain ⟨r_end, hrend, hs'⟩ := hp.on_none ho
      exact Or.inr ⟨rfl, by rw [hs']; exact hrend⟩
    | some number =>
      obtain ⟨ht⟩ := hp.on_some number ho
      have hr1 : ht.s_ins.rules = d.rr :=
        insert_rules aR aM cB hH kK cC { s with rules := d.rr } number none
          (ht.o1, ht.s_ins) ht.insert_call
      cases ho1 : ht.o1 with
      | none => rw [ht.on_none ho1]; exact Or.inl ⟨by simp, hr1⟩
      | some row =>
        obtain ⟨hgm⟩ := ht.on_some row ho1
        rw [hgm.eq]; exact Or.inl ⟨by simp, hr1⟩

end ServerHead

end Http1EngineRuns

#print axioms Http1EngineRuns.exact_spec
#print axioms Http1EngineRuns.method_facts_spec
#print axioms Http1EngineRuns.accepted_of_reads
#print axioms Http1EngineRuns.server_head_report
#print axioms Http1EngineRuns.server_rejected_report
