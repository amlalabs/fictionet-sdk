import DnsEngine.Lemmas.Responder.Bare
import DnsEngine.Lemmas.Responder.Echoed

/-! # `Server::answer`'s branches put together

`answer_of_branches` gives `AnswerContracts.answer`'s statement from the
branch theorems proved so far and, as named premises, the branches still
open:

* `LookupServes`: a standard query that decodes, with one question, EDNS
  VERSION 0 or no OPT, a QTYPE other than AXFR and IXFR and a QCLASS 1 to 253
  (the zone lookup of `resolve.rs`);
* `UndecodedServes`: a query of a header's octets with QR clear that does not
  decode (NOTIMP for an OPCODE other than QUERY, FORMERR otherwise).

The server premises are what the store invariant `Good` gives the branches:
lawful arenas aside, a stage of at least 262 octets far from the end of the
address space, a sections arena of at least one row, the frame keeping
`Good`, and the zones served structured and of a class 1 to 253. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift

namespace DnsResponderAnswerAll

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {M Z R B O S X : Type}

/-- What the answer branches need of a server state. -/
def Ready (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) : Prop :=
  (∃ st0, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st0 ∧
    262 ≤ st0.length ∧ st0.length + 65600 ≤ Usize.max) ∧
  (∃ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows) ∧
  (∀ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows →
    1 ≤ rows.length) ∧
  (∀ z ∈ (dataOf MI s).zones, Dns.ZoneStructure z.1 z.2.1 z.2.2 ∧ 1 ≤ z.2.1.val ∧ z.2.1.val ≤ 253)

/-- What one answer must show, for the invariant `Good`. -/
def Serves (MI : responder.Memory M Z R B O S X)
    (Good : responder.Config → responder.Server M Z R B O S X → Prop) (config : responder.Config)
    (s : responder.Server M Z R B O S X) (on : responder.Transport) (query out : Slice U8)
    (o : responder.Outcome) (s' : responder.Server M Z R B O S X) (out' : Slice U8) : Prop :=
  Good config s' ∧ dataOf MI s' = dataOf MI s ∧ out'.length = out.length ∧
    ∀ addresses conn, AnswerServes ((respOf config addresses).withData (dataOf MI s))
      (tOf on conn) (wireOf query.val) o out'

/-- The open lookup branch. -/
def LookupServes (MI : responder.Memory M Z R B O S X)
    (Good : responder.Config → responder.Server M Z R B O S X → Prop) : Prop :=
  ∀ config s on query out ask o s' out' (m : Dns.Message) (q : Dns.Question),
    Good config s → 65535 ≤ out.length → out.length + 65600 ≤ Usize.max →
    query.length + 65600 ≤ Usize.max →
    Dns.decodeLenient (wireOf query.val) = .ok m → m.header.qr = false → m.header.opcode.val = 0 →
    m.question = [q] → (∀ o, m.opt? = some o → o.version.val = 0) →
    ¬ (q.qtype.val = 251 ∨ q.qtype.val = 252) → ¬ (q.qclass.val = 0 ∨ 254 ≤ q.qclass.val) →
    responder.resolve.Server.answer MI s on query out ask = ok (o, s', out') →
    Serves MI Good config s on query out o s' out'

/-- The open branch of queries that do not decode. -/
def UndecodedServes (MI : responder.Memory M Z R B O S X)
    (Good : responder.Config → responder.Server M Z R B O S X → Prop) : Prop :=
  ∀ config s on query out ask o s' out' (err : Dns.DecodeError),
    Good config s → 65535 ≤ out.length → out.length + 65600 ≤ Usize.max →
    query.length + 65600 ≤ Usize.max →
    12 ≤ query.val.length → Dns.octet (wireOf query.val) 2 < 128 →
    Dns.decodeLenient (wireOf query.val) = .error err →
    responder.resolve.Server.answer MI s on query out ask = ok (o, s', out') →
    Serves MI Good config s on query out o s' out'

/-- A branch theorem's result, read against a given run of `answer`. -/
theorem of_branch (MI : responder.Memory M Z R B O S X)
    (Good : responder.Config → responder.Server M Z R B O S X → Prop) (config : responder.Config)
    (s : responder.Server M Z R B O S X) (on : responder.Transport) (query out : Slice U8)
    (ask : responder.Ask) (o : responder.Outcome) (s' : responder.Server M Z R B O S X) (out' : Slice U8)
    (hframe : ∀ s1, DnsResponderBare.Frame MI s s1 → Good config s1)
    (hrun : responder.resolve.Server.answer MI s on query out ask = ok (o, s', out'))
    (hb : ∃ o1 s1 out1, responder.resolve.Server.answer MI s on query out ask = ok (o1, s1, out1) ∧
      DnsResponderBare.Frame MI s s1 ∧ out1.length = out.length ∧
      ∀ addresses conn, AnswerServes ((respOf config addresses).withData (dataOf MI s))
        (tOf on conn) (wireOf query.val) o1 out1) :
    Serves MI Good config s on query out o s' out' := by
  obtain ⟨o1, s1, out1, _hr6⟩ := hb; obtain ⟨h1, hfr, hl, hserve⟩ := _hr6
  rw [hrun, ok.injEq] at h1
  obtain ⟨rfl, rfl, rfl⟩ := h1
  exact ⟨hframe s' hfr, hfr.data, hl, hserve⟩

/-- `respOf` reads as `Dns.decodeLenient` does, offers no recursion and
implements QUERY. -/
theorem resp_facts (config : responder.Config) (addresses : Slice Address) (d : Dns.Run.ServedData) :
    ((respOf config addresses).withData d).opq = true ∧
    ((respOf config addresses).withData d).recursionAvailable = false ∧
    ∀ op : Fin 16, op.val = 0 → ((respOf config addresses).withData d).supportedOpcode op = true := by
  refine ⟨rfl, rfl, fun op h => ?_⟩
  simp [respOf, Dns.Run.Responder.withData, h, Dns.Opcode.query]

/-- `AnswerContracts.answer` from the branches proved here and the two open
ones, for any invariant `Good` that gives `Ready` and survives the frame. -/
theorem answer_of_branches (MI : responder.Memory M Z R B O S X)
    (Good : responder.Config → responder.Server M Z R B O S X → Prop)
    (hready : ∀ config s, Good config s → Ready MI s)
    (hframe : ∀ config s s1, Good config s → DnsResponderBare.Frame MI s s1 → Good config s1)
    (hL : LookupServes MI Good) (hU : UndecodedServes MI Good) :
    DnsResponderArena.MemoryLawful MI → ∀ config s on query out ask o s' out',
      Good config s → 65535 ≤ out.length → out.length + 65600 ≤ Usize.max →
      query.length + 65600 ≤ Usize.max →
      responder.resolve.Server.answer MI s on query out ask = ok (o, s', out') →
      Good config s' ∧ dataOf MI s' = dataOf MI s ∧ out'.length = out.length ∧
      ∀ addresses conn, AnswerServes ((respOf config addresses).withData (dataOf MI s))
        (tOf on conn) (wireOf query.val) o out' := by
  intro hlaw config s on query out ask o s' out' hg hout hout' hq hrun
  obtain ⟨⟨st0, hst0, hstl, hmax0⟩, hsec, hrows1, hzones⟩ := hready config s hg
  have hmax : query.val.length + 65600 ≤ Usize.max := by simpa [Slice.length] using hq
  have hfr : ∀ s1, DnsResponderBare.Frame MI s s1 → Good config s1 := fun s1 h => hframe config s s1 hg h
  have hout512 : 512 ≤ out.length := by omega
  have hstage : ∃ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st ∧
      1 ≤ st.length ∧ st.length + 65600 ≤ Usize.max := ⟨st0, hst0, by omega, hmax0⟩
  have hsect : ∃ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows ∧
      1 ≤ rows.length := by
    obtain ⟨rows, h⟩ := hsec; exact ⟨rows, h, hrows1 rows h⟩
  -- short octets, or a response
  by_cases hsh : query.val.length < 12 ∨ 128 ≤ Dns.octet (wireOf query.val) 2
  · obtain ⟨hans, hserve⟩ := DnsResponderAnswer.answer_short_or_response MI s on query out ask hsh
    rw [hrun, ok.injEq] at hans
    obtain ⟨rfl, rfl, rfl⟩ := hans
    refine ⟨hg, rfl, rfl, fun addresses conn => fun src dst => hserve _ _ _ _⟩
  have h12 : 12 ≤ query.val.length := by omega
  have h128 : Dns.octet (wireOf query.val) 2 < 128 := by omega
  cases hd : Dns.decodeLenient (wireOf query.val) with
  | error err => exact hU config s on query out ask o s' out' err hg hout hout' hq h12 h128 hd hrun
  | ok m =>
    have hqr : m.header.qr = false := by
      obtain ⟨-, hhdr, -⟩ := DnsResponderAnswer.decodeWith_header true _ m hd
      rw [hhdr]
      simp only [Dns.decodeHeader]
      have : Dns.octet (wireOf query.val) 2 / 128 % 2 = 0 := by omega
      simp [this]
    by_cases hop : m.header.opcode.val = 0
    swap
    · exact of_branch MI Good config s on query out ask o s' out' hfr hrun (by
        obtain ⟨o1, s1, out1, _hr5⟩ := DnsResponderBare.answer_unsupported_whole MI s on query
          out ask hlaw hstage hsect hout512 hout' hmax m hd hqr hop
        obtain ⟨h1, hf, hl, hserve⟩ := _hr5
        exact ⟨o1, s1, out1, ⟨h1, hf, hl, fun addresses conn =>
          hserve _ _ (resp_facts config addresses _).1 (resp_facts config addresses _).2.1⟩⟩)
    by_cases hqd : m.question.length = 1
    swap
    · exact of_branch MI Good config s on query out ask o s' out' hfr hrun (by
        obtain ⟨o1, s1, out1, _hr4⟩ := DnsResponderBare.answer_count_whole MI s on query
          out ask hlaw hstage hsect hout512 hout' hmax m hd hqr hop hqd
        obtain ⟨h1, hf, hl, hserve⟩ := _hr4
        exact ⟨o1, s1, out1, ⟨h1, hf, hl, fun addresses conn =>
          hserve _ _ (resp_facts config addresses _).1 (resp_facts config addresses _).2.1
            ((resp_facts config addresses _).2.2 _ hop)
            (fun z hz => (hzones z hz).1)⟩⟩)
    obtain ⟨q, hq1⟩ : ∃ q, m.question = [q] := by
      cases hm : m.question with
      | nil => rw [hm] at hqd; cases hqd
      | cons q rest =>
        cases rest with
        | nil => exact ⟨q, rfl⟩
        | cons _ _ => rw [hm] at hqd; simp at hqd
    by_cases hver : ∃ o, m.opt? = some o ∧ o.version.val ≠ 0
    · exact of_branch MI Good config s on query out ask o s' out' hfr hrun (by
        obtain ⟨o1, s1, out1, _hr3⟩ := DnsResponderEchoed.answer_badvers_echo MI s on query
          out ask hlaw st0 hst0 hstl hmax0 hrows1 hsec hout hout' hmax m hd hqr hop q hq1 hver
        obtain ⟨h1, hf, hl, hserve⟩ := _hr3
        exact ⟨o1, s1, out1, ⟨h1, hf, hl, fun addresses conn =>
          hserve _ _ (resp_facts config addresses _).1 (resp_facts config addresses _).2.1
            ((resp_facts config addresses _).2.2 _ hop)⟩⟩)
    have hver0 : ∀ o, m.opt? = some o → o.version.val = 0 := by
      intro o ho; by_contra h; exact hver ⟨o, ho, h⟩
    by_cases hxfr : q.qtype.val = 251 ∨ q.qtype.val = 252
    · exact of_branch MI Good config s on query out ask o s' out' hfr hrun (by
        obtain ⟨o1, s1, out1, _hr2⟩ := DnsResponderEchoed.answer_refused_transfer MI s on query
          out ask hlaw st0 hst0 hstl hmax0 hrows1 hsec hout hout' hmax m hd hqr hop q hq1 hver0 hxfr
        obtain ⟨h1, hf, hl, hserve⟩ := _hr2
        exact ⟨o1, s1, out1, ⟨h1, hf, hl, fun addresses conn =>
          hserve _ _ (resp_facts config addresses _).1 (resp_facts config addresses _).2.1
            ((resp_facts config addresses _).2.2 _ hop)⟩⟩)
    by_cases hcls : q.qclass.val = 0 ∨ 254 ≤ q.qclass.val
    · exact of_branch MI Good config s on query out ask o s' out' hfr hrun (by
        obtain ⟨o1, s1, out1, _hr1⟩ := DnsResponderEchoed.answer_refused_class MI s on query
          out ask hlaw st0 hst0 hstl hmax0 hrows1 hsec hout hout' hmax m hd hqr hop q hq1 hver0 hxfr hcls
        obtain ⟨h1, hf, hl, hserve⟩ := _hr1
        exact ⟨o1, s1, out1, ⟨h1, hf, hl, fun addresses conn =>
          hserve _ _ (resp_facts config addresses _).1 (resp_facts config addresses _).2.1
            ((resp_facts config addresses _).2.2 _ hop) hzones⟩⟩)
    exact hL config s on query out ask o s' out' m q hg hout hout' hq hd hqr hop hq1 hver0 hxfr hcls hrun

end DnsResponderAnswerAll
