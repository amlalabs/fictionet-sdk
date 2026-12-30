import DnsEngine.Lemmas.Responder.Lift
import DnsEngine.Lemmas.Responder.Decode
import DnsEngine.Lemmas.Responder.Error.Finish
import DnsEngine.Effect.Responder.Names.Octet
import DnsEngine.Effect.Responder.Write.Empty
import DnsEngine.Effect.Responder.Resolve.ReplyTo
import DnsEngine.Effect.Responder.Read.Opcode
import DnsEngine.Effect.Responder.Read.Version

/-! # `Server::answer` against `AnswerServes`, branch by branch

* `answer_short_or_response`: octets shorter than a header, or with QR set
  (a response, RFC 1035 4.1.1), are dropped, and a served query with no
  reply meets `Dns.Run.ServedOk` for them on any transport: the RFCs ask
  for a reply only to a query of a header's octets with QR clear (RFC 8906
  1, RFC 6891 6.1.1 and 7 through `MustReplyFormErr`), and octets that
  decode with QR set are never a query to answer.

A non-QUERY opcode reaches a header-only answer. A complete query with an
unsupported EDNS version selects BADVERS. The remaining requests select NOTIMP.
-/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift

namespace DnsResponderAnswer


variable {M Z R B O S X : Type}

/-- The spec's octet 2 of translated octets. -/
theorem octet_two (query : Slice U8) :
    Dns.octet (wireOf query.val) 2 =
      if h : 2 < query.val.length then (query.val[2]'h).val else 0 := by
  unfold Dns.octet wireOf
  split
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
    rfl
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (by omega)]
    rfl

/-- What `names::octet` reads at 2. -/
theorem names_octet_two (query : Slice U8) :
    responder.names.octet query 2#usize =
      ok (if h : 2 < query.val.length then query.val[2]'h else 0#u8) := by
  rw [DnsEffect.Responder.Names.octet_eq]
  by_cases h : 2 < query.val.length
  · simp [h]
  · simp [h]

/-- A query of a header's octets with QR clear, read as `Q`, passes the
header test of `Server::answer`. -/
theorem head_of_read (query : Slice U8) (Q : responder.read.Query) (hlen : 12 ≤ query.val.length)
    (hqr : Dns.octet (wireOf query.val) 2 < 128) (hread : responder.read.read query = ok Q) :
    DnsEffect.Responder.Resolve.ReplyTo.Head query
      (if h : 2 < query.val.length then query.val[2]'h else 0#u8) Q := by
  have h2 : 2 < query.val.length := by omega
  have hbyte : (query.val[2]'h2).val < 128 := by simpa [octet_two, h2] using hqr
  have hs : ¬ Slice.len query < 12#usize := by scalar_tac
  refine { octet := names_octet_two query, kept := ?_, read := hread }
  simp [DnsEffect.Responder.Resolve.shortB, h2, hs, Nat.not_le.mpr hbyte]

/-- Octets that pass the header test of `Server::answer` are a header's, with QR clear. -/
theorem query_of_head {query : Slice U8} {flags : U8} {Q : responder.read.Query}
    (head : DnsEffect.Responder.Resolve.ReplyTo.Head query flags Q) :
    12 ≤ (wireOf query.val).length ∧ Dns.octet (wireOf query.val) 2 < 128 := by
  have isOctet := head.octet
  rw [names_octet_two, ok.injEq] at isOctet
  have kept := head.kept
  simp only [DnsEffect.Responder.Resolve.shortB, Bool.or_eq_false_iff, decide_eq_false_iff_not] at kept
  have long : 12 ≤ query.val.length := by have := kept.1; scalar_tac
  have two : 2 < query.val.length := by omega
  rw [← isOctet, dite_eq_left two] at kept
  exact ⟨by simpa [wireOf] using long, by rw [octet_two, dite_eq_left two]; have := kept.2; scalar_tac⟩

/-- The OPT a `Version` names is the query's own, so setting it keeps the query. -/
theorem with_opt_of_version {Q : responder.read.Query} {o : Option responder.read.Opt} {vok : Bool}
    (ver : DnsEffect.Responder.Resolve.Version Q o vok) : { Q with opt := o } = Q := by
  cases ver with
  | none noOpt => rw [← noOpt]
  | some _ _ => rfl

/-- OPCODE `op` read from `Q`, other than QUERY. -/
theorem opcode_ne {Q : responder.read.Query} {op : Std.U16}
    (opval : op.val = Q.flags.val / 2048 % 16) (hop : Q.flags.val / 2048 % 16 ≠ 0) : op ≠ 0#u16 :=
  fun h => hop (by rw [← opval, h]; rfl)

/-- OPCODE `op` read from `Q`, QUERY. -/
theorem opcode_eq {Q : responder.read.Query} {op : Std.U16}
    (opval : op.val = Q.flags.val / 2048 % 16) (hop : Q.flags.val / 2048 % 16 = 0) : op = 0#u16 :=
  UScalar.eq_of_val_eq (by rw [opval, hop]; rfl)

/-- What `Dns.decodeWith` keeps of the header, in either receiver profile:
at least the 12 octets of a header, and the header the spec reads from its
octets. -/
theorem decodeWith_header (opq : Bool) (msg : Dns.Bytes) (m : Dns.Message)
    (h : Dns.decodeWith opq msg = .ok m) :
    12 ≤ msg.length ∧ m.header = Dns.decodeHeader msg ∧ m.question.length = Dns.be16 msg 4 := by
  unfold Dns.decodeWith at h
  by_cases hl : msg.length < 12
  · rw [ite_eq_left hl] at h; cases h
  rw [ite_eq_right hl] at h
  refine ⟨by omega, ?_⟩
  obtain ⟨qs, p1, t1, hxb⟩ := DnsResponderOverflow.except_bind_ok3 h
  have hq := hxb.run; have h := hxb.rest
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
  by_cases hp : p4 ≠ msg.length
  · simp [hp] at h
  simp only [hp, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨rfl, DnsResponderOverflow.decodeQuestions_length msg _ _ _ _ _ _ hq⟩

/-- RFC 1035 4.1.1, RFC 8906 1: octets shorter than a header, or a message
with QR set, are dropped by `Server::answer`, which leaves the server and
`out` as they were; with no reply the served octets meet `ServedOk` for any
responder, in either receiver profile, on any transport and between any
endpoints. -/
theorem answer_short_or_response (MI : responder.Memory M Z R B O S X)
    (self : responder.Server M Z R B O S X) (on : responder.Transport) (query out : Slice U8)
    (ask : responder.Ask)
    (h : query.val.length < 12 ∨ 128 ≤ Dns.octet (wireOf query.val) 2) :
    responder.resolve.Server.answer MI self on query out ask = ok (.Dropped, self, out) ∧
      ∀ (p : Dns.Run.Responder) t src dst,
        Dns.Run.ServedOk p {
          on := t,
          src := src,
          dst := dst,
          query := wireOf query.val,
          reply := none,
          sessionUnavailable := false } := by
  have hlenw : (wireOf query.val).length = query.val.length := by simp [wireOf]
  constructor
  · refine (DnsEffect.Responder.Resolve.reply_to_effect MI self on .AsNeeded query out ask _).mpr
      (.dropped (names_octet_two query) ?_)
    · simp only [DnsEffect.Responder.Resolve.shortB, Bool.or_eq_true, decide_eq_true_eq]
      rw [octet_two] at h
      rcases h with h | h
      · left; scalar_tac
      · right
        by_cases h2 : 2 < query.val.length
        · simp only [h2, ↓reduceDIte] at h ⊢
          simp only [ge_iff_le, UScalar.le_equiv]
          exact h
        · simp only [h2, ↓reduceDIte] at h; omega
  · intro p t src dst
    have hno : ∀ q, Dns.decodeWith p.opq (wireOf query.val) = .ok q → q.header.qr = false → False := by
      intro q hq hqr
      obtain ⟨h12, hh, -⟩ := decodeWith_header p.opq _ q hq
      rw [hh] at hqr
      simp only [Dns.decodeHeader] at hqr
      rcases h with h | h
      · omega
      · have : Dns.octet (wireOf query.val) 2 < 256 := by
          unfold Dns.octet; exact UInt8.toNat_lt _
        have h1 : Dns.octet (wireOf query.val) 2 / 128 % 2 = 1 := by omega
        simp [h1] at hqr
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ hreq
      dsimp only at hreq
      exfalso
      rcases hreq with ⟨h12, h0, -⟩ | ⟨h12, h0⟩ <;> rcases h with h | h <;> omega
    · intro _ q hq hqr _
      exact absurd (hno q hq hqr) id
    · intro _ q hq hqr _
      exact absurd (hno q hq hqr) id
    · intro rs rd rb hr
      cases hr

open DnsEffect.Responder.Resolve DnsEffect.Responder.Write in
theorem answer_unsupported_finish
    (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (on : responder.Transport) (query out : Slice U8) (ask : responder.Ask)
    (Q : responder.read.Query) (hlen : 12 ≤ query.val.length)
    (hqr : Dns.octet (wireOf query.val) 2 < 128)
    (hread : responder.read.read query = ok Q) (hop : Q.flags.val / 2048 % 16 ≠ 0) :
    ∃ r0, responder.write.Reply.empty Q.opt_present = ok r0 ∧
      ∃ rcode, responder.resolve.Server.answer MI self on query out ask =
        responder.write.Server.finish MI self Q { r0 with rcode } on .AsNeeded out ∧
      (rcode = responder.write.BADVERS ↔ Q.whole = true ∧
        ∃ opt version, Q.opt = some opt ∧ responder.read.Opt.version opt = ok version ∧
          version ≠ 0#u32) ∧
      (rcode = responder.write.NOTIMP ∨ rcode = responder.write.BADVERS) := by
  obtain ⟨opcode, rop, opval⟩ := DnsEffect.Responder.Read.opcode_answers Q
  have route : responder.resolve.Server.answer MI self on query out ask =
      responder.resolve.Server.unsupported MI self Q on .AsNeeded out :=
    ReplyTo.eq_unsupported (head_of_read query Q hlen hqr hread) rop (opcode_ne opval hop)
  obtain ⟨r0, empty⟩ := empty_ok Q.opt_present
  have hnb : responder.write.NOTIMP ≠ responder.write.BADVERS := by
    rw [NOTIMP_eq, BADVERS_eq]; decide
  refine ⟨r0, empty, ?_⟩
  cases opt : Q.opt with
  | none =>
    have ver : Version Q none true := .none opt
    have hq : { Q with opt := none } = Q := by rw [← opt]
    refine ⟨responder.write.NOTIMP, ?_, ?_, Or.inl rfl⟩
    · rw [route, Unsupported.eq_finish ver empty, hq]
      simp [unsupportedRcode]
    · simp [hnb]
  | some o =>
    obtain ⟨v, version, -⟩ := DnsEffect.Responder.Read.version_answers o
    have ver : Version Q Q.opt (v = 0#u32) := .some opt version
    refine ⟨unsupportedRcode Q.whole (v = 0#u32), ?_, ?_, ?_⟩
    · rw [route, Unsupported.eq_finish ver empty]
    · constructor
      · intro h
        unfold unsupportedRcode at h
        split at h
        · rename_i hb
          simp only [Bool.and_eq_true] at hb
          have facts : some o = some o ∧ responder.read.Opt.version o = ok v ∧ v ≠ 0#u32 :=
            ⟨rfl, version, by simpa using hb.2⟩
          exact ⟨hb.1, o, v, facts⟩
        · exact absurd h hnb
      · rintro ⟨hw, o', v', hrest⟩
        obtain ⟨ho', hv', hne⟩ := hrest
        cases ho'
        rw [version, ok.injEq] at hv'
        subst hv'
        simp [unsupportedRcode, hw, hne]
    · unfold unsupportedRcode; split <;> simp

/-- An unsupported opcode uses a header-only reply when the output arena has
room. Its decoded ID and opcode come from the query header. The response
always carries NOTIMP or the requested EDNS version error. -/
structure AnswerUnsupportedOut (MI : responder.Memory M Z R B O S X) (s0 : responder.Server M Z R B O S X)
    (on : responder.Transport) (query out : Slice U8) (ask : responder.Ask)
    (Q : responder.read.Query) : Type where
  length : Usize
  server' : responder.Server M Z R B O S X
  out' : Slice U8
  reply : Dns.Message
  ok_eq : responder.resolve.Server.answer MI s0 on query out ask = ok (.Reply length, server', out')
  decoded : Dns.decode ((wireOf out'.val).take length.val) = .ok reply
  badvers_iff : reply.rcode = Dns.Rcode.badVers ↔ Q.whole = true ∧
    ∃ opt version, Q.opt = some opt ∧ responder.read.Opt.version opt = ok version ∧
      version ≠ 0#u32
  rcode_choice : reply.rcode = Dns.Rcode.notImp ∨ reply.rcode = Dns.Rcode.badVers
  qr : reply.header.qr = true
  id_val : reply.header.id.val = Q.id.val
  opcode_val : reply.header.opcode.val = Q.flags.val / 2048 % 16
  question_empty : reply.question = []
  answer_empty : reply.answer = []
  authority_empty : reply.authority = []
  opt_present : reply.opt?.isSome = Q.opt_present
  sender_rules : Dns.SenderRules reply

theorem answer_unsupported_rfc
    (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (on : responder.Transport) (query out : Slice U8) (ask : responder.Ask)
    (Q : responder.read.Query) (hlen : 12 ≤ query.val.length)
    (hqr : Dns.octet (wireOf query.val) 2 < 128)
    (hread : responder.read.read query = ok Q) (hop : Q.flags.val / 2048 % 16 ≠ 0)
    (optSeen : Q.opt.isSome = true → Q.opt_present = true)
    (lawful : DnsResponderArena.MemoryLawful MI)
    (stage : ∃ s, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok s ∧
      1 ≤ s.length ∧ s.length + 65600 ≤ Usize.max)
    (sections : ∃ s, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok s ∧
      1 ≤ s.length)
    (room : 512 ≤ out.length) (limit : out.length + 65600 ≤ Usize.max) :
    Nonempty (AnswerUnsupportedOut MI self on query out ask Q) := by
  obtain ⟨r0, empty, rcode, _hr8⟩ := answer_unsupported_finish MI self on query out ask Q hlen hqr hread hop
  obtain ⟨route, version, allowed⟩ := _hr8
  have hrc : rcode.val ≤ Dns.Rcode.yxDomain ∨ rcode.val = 9 ∨
      (rcode.val = Dns.Rcode.badVers ∧ Q.opt_present = true) := by
    rcases allowed with rfl | bad
    · left
      simp [DnsEffect.Responder.Write.NOTIMP_val, Dns.Rcode.yxDomain]
    · obtain ⟨_, opt, _, _hr7⟩ := version.mp bad; obtain ⟨has, _, _⟩ := _hr7
      exact Or.inr (Or.inr ⟨by rw [bad, DnsEffect.Responder.Write.BADVERS_val]; rfl,
        optSeen (by simp [has])⟩)
  obtain ⟨length, self', out', HO31⟩ := DnsResponderError.finish_header_only_rfc MI self Q Q.opt_present r0 rcode on .AsNeeded out
      empty lawful stage sections hrc room limit
  have run := HO31.finish; obtain ⟨r, HR31⟩ := HO31.reply; have decoded := HR31.decode; have value := HR31.rcode_val
  have qr := HR31.qr; have id := HR31.id_val; have opcode := HR31.opcode_val; have question := HR31.question
  have answer := HR31.answer; have authority := HR31.authority; have opt := HR31.opt; have sender := HR31.sender
  have notImpVal : responder.write.NOTIMP.val = Dns.Rcode.notImp := by
    rw [DnsEffect.Responder.Write.NOTIMP_val]; rfl
  have badVersVal : responder.write.BADVERS.val = Dns.Rcode.badVers := by
    rw [DnsEffect.Responder.Write.BADVERS_val]; rfl
  have choice : r.rcode = Dns.Rcode.notImp ∨ r.rcode = Dns.Rcode.badVers := by
    rcases allowed with h | h
    · exact Or.inl (value.trans (congrArg UScalar.val h) |>.trans notImpVal)
    · exact Or.inr (value.trans (congrArg UScalar.val h) |>.trans badVersVal)
  have badVers_iff : r.rcode = Dns.Rcode.badVers ↔ rcode = responder.write.BADVERS := by
    rw [value, ← badVersVal]
    exact ⟨UScalar.eq_of_val_eq, congrArg UScalar.val⟩
  exact ⟨{
    length := length, server' := self', out' := out', reply := r,
    ok_eq := route.trans run, decoded := decoded, badvers_iff := badVers_iff.trans version,
    rcode_choice := choice, qr := qr, id_val := id, opcode_val := opcode,
    question_empty := question, answer_empty := answer, authority_empty := authority,
    opt_present := opt, sender_rules := sender }⟩

end DnsResponderAnswer
