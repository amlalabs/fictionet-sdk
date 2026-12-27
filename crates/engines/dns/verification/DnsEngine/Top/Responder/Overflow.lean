import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEngine.Record.Clause.Overflow
import DnsEngine.Lemmas.Responder.Overflow
import DnsEngine.Lemmas.Responder.Error.Finish
import DnsEngine.Effect.Responder.Write.Rcodes

/-! # A standard query with more than one question, against `rfc/dns`

RFC 9619 4: "A DNS message with OPCODE = 0 and QDCOUNT > 1 MUST be treated as
an incorrectly formatted message. The value of the RCODE parameter in the
response message MUST be set to 1 (FORMERR)."

`answer_overflow_rfc`: every query that decodes as a standard query with more
than one question gets a reply, and the reply decodes to a message with RCODE
FORMERR (`Dns.StandardQuestionError`), QR set, the query's ID, no question,
and the sender rules met. Its proof reads the query
(`overflow_query_reads`), the answer (`answer_overflow_finish`) and the
header-only reply `finish` writes (`finish_header_only_rfc`), and names the
statement's conjunctions through `Record/Clause/Overflow.lean`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderOverflow

variable {M Z R B O S X : Type}

-- An arena whose `as_mut` hands out what `as_ref` reads and whose write-back
-- stores the slice written (`DnsResponderArena.Lawful`), spelled out so the
-- accepted statement names only the spec and the translation.
local macro "lawful(" r:term "," m:term ")" : term =>
  `(∀ x, ∃ s back, ($m).as_mut x = ok (s, back) ∧ ($r).as_ref x = ok s ∧
    ∀ s', Slice.length s' = Slice.length s → ($r).as_ref (back s') = ok s')

local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

/-- RFC 9619 4: "A DNS message with OPCODE = 0 and QDCOUNT > 1 MUST be treated
as an incorrectly formatted message. The value of the RCODE parameter in the
response message MUST be set to 1 (FORMERR)." For every query that decodes as
a standard query (QR clear) with more than one question, on either transport,
`Server::answer` replies, and its reply decodes to a message `r` with
`Dns.StandardQuestionError`: RCODE FORMERR. The reply is a response (QR set)
with the query's ID and no question (RFC 9619 4 forbids copying the questions),
and it meets the sender rules. The server's arenas are lawful, as arrays, `Vec`
and slices are, hold what `Server::new` gives them (a stage of at least one
octet, at least one section row), and the output buffer holds at least 512
octets. -/
theorem answer_overflow_rfc (MI : responder.Memory M Z R B O S X)
    (self : responder.Server M Z R B O S X) (on : responder.Transport) (query out : Slice U8)
    (ask : responder.Ask) (qm : Dns.Message)
    (hlaw :
      lawful(MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst,
        MI.coreconvertAsMutSelf_ZonesSliceZoneRowInst) ∧
      lawful(MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst,
        MI.coreconvertAsMutSelf_RecordsSliceRecordRowInst) ∧
      lawful(MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst,
        MI.coreconvertAsMutSelf_BlockedSliceBlockedRowInst) ∧
      lawful(MI.coreconvertAsRefSelf_OctetsSliceU8Inst, MI.coreconvertAsMutSelf_OctetsSliceU8Inst) ∧
      lawful(MI.coreconvertAsRefSelf_StageSliceU8Inst, MI.coreconvertAsMutSelf_StageSliceU8Inst) ∧
      lawful(MI.coreconvertAsRefSelf_SectionsSliceRecordInst,
        MI.coreconvertAsMutSelf_SectionsSliceRecordInst))
    (hstage : ∃ s, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok s ∧
      1 ≤ s.length ∧ s.length + 65600 ≤ Usize.max)
    (hsect : ∃ s, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections =
      ok s ∧ 1 ≤ s.length)
    (hout : 512 ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max)
    (hmax : query.val.length + 65600 ≤ Usize.max)
    (hdec : Dns.decode wire(query.val) = .ok qm) (hqr : qm.header.qr = false)
    (hov : Dns.StandardQuestionOverflow qm) :
    ∃ length self' out', responder.resolve.Server.answer MI self on query out ask =
        ok (.Reply length, self', out') ∧
      ∃ r, Dns.decode (wire(out'.val).take length.val) = .ok r ∧
        Dns.StandardQuestionError qm r ∧ r.header.qr = true ∧ r.header.id = qm.header.id ∧
        r.question = [] ∧ Dns.SenderRules r := by
  obtain ⟨h12, hb2, Q, hreads⟩ := overflow_query_reads query hmax qm hdec hqr hov
  obtain ⟨hread, hop, hqd, hid⟩ := hreads
  obtain ⟨b, r0, hr0, hans⟩ := answer_overflow_finish MI self on query out ask Q h12 hb2 hread hop hqd
  have hform := DnsEffect.Responder.Write.FORMERR_val
  have hml : DnsResponderArena.MemoryLawful MI := (arenas_lawful_iff MI).mp hlaw
  cases htr : self.truncate with
  | AsNeeded =>
    obtain ⟨length, self', out', hfinish⟩ := DnsResponderError.finish_header_only_rfc MI self Q b r0
      responder.write.FORMERR on out hr0 hml htr hstage hsect
      (Or.inl (by rw [hform]; unfold Dns.Rcode.yxDomain; omega)) hout hout'
    obtain ⟨r, hreply⟩ := hfinish.reply
    refine ⟨length, self', out', ?_⟩
    exact ⟨hans _ hfinish.finish, r, overflowReply_iff.mpr
      { decode := hreply.decode
        error := fun _ => by rw [hreply.rcode_val, hform]; rfl
        qr := hreply.qr
        id := Fin.ext (by rw [hreply.id_val, hid])
        question := hreply.question
        sender := hreply.sender }⟩
  | Always =>
    obtain ⟨length, self', out', hfinish⟩ := DnsResponderError.finish_header_only_always MI self Q b r0
      responder.write.FORMERR on out hr0 hml htr hstage hsect
      (Or.inl (by rw [hform]; unfold Dns.Rcode.yxDomain; omega)) hout hout'
    obtain ⟨r, hreply⟩ := hfinish.reply
    refine ⟨length, self', out', ?_⟩
    exact ⟨hans _ hfinish.finish, r, overflowReply_iff.mpr
      { decode := hreply.decode
        error := fun _ => by rw [hreply.rcode_val, hform]; rfl
        qr := hreply.qr
        id := Fin.ext (by rw [hreply.id_val, hid])
        question := hreply.question
        sender := hreply.sender }⟩

end DnsResponderOverflow
