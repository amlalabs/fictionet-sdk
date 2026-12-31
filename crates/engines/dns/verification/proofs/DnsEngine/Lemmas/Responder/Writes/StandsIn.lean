import DnsEngine.Lemmas.Responder.Writes.Ends

/-! # A server failure in the place of an answer

When an answer has no room, `answer_or_fail` sends a server failure. It has room only in the place of the answer to a standard query
(`stands_for_asked`), for any other error is as long. To such a query it is a reply that the RFCs allow (`failure_replies`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift DnsResponderStore DnsResponderFinish DnsResponderEchoed DnsEffect.Responder.Resolve

set_option autoImplicit false

namespace DnsResponderWrites

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {s s1 s2 : responder.Server M Z R B O S X}
  {query out out1 out2 : Slice U8} {q : responder.read.Query} {on : responder.Transport} {ask : responder.Ask} {length sent : Usize}

theorem servfail_small : responder.write.SERVFAIL.val ≤ Dns.Rcode.yxDomain := by rw [DnsEffect.Responder.Write.SERVFAIL_val]; decide

/-- `answer` had no room, and then the server failure had. -/
theorem stands_for_asked (hlaw : DnsResponderArena.MemoryLawful MI) (content : DnsResponderLookupDone.DoneContent MI) (good : StoreGood MI config s)
    (isQuery : query.val.length + 65600 ≤ Usize.max) (short : out.length + 65600 ≤ Usize.max)
    (answer : responder.resolve.Server.reply_to MI s on .AsNeeded query out ask = ok (.NoRoom length, s1, out1))
    (read : responder.read.read query = ok q)
    (error : responder.resolve.Server.error MI s1 q query responder.write.SERVFAIL on .AsNeeded out1 = ok (.Reply sent, s2, out2)) :
    ∃ m qn, Dns.decodeLenient (wireOf query.val) = .ok m ∧ m.header.qr = false ∧ m.question = [qn] ∧ m.header.opcode.val = 0 ∧
      ∀ opt, m.opt? = some opt → opt.version.val = 0 := by
  have writes := answer_writes hlaw (DnsResponderLookup.storeGood_rowsShort MI hlaw good) answer
  have wanted : 12 ≤ (wireOf query.val).length ∧ Dns.octet (wireOf query.val) 2 < 128 := by
    by_contra not
    cases DnsEffect.Lib.ok_inj ((not_query_dropped not).symm.trans answer)
  cases reply_ends hlaw content good isQuery wanted answer with
  | missing missing => cases DnsEffect.Lib.ok_inj (missing.symm.trans answer)
  | replies sends _ kind =>
  cases kind with
  | asked read qr one standard version => exact ⟨_, _, read, qr, one, standard, version⟩
  | form read' unblocked size =>
    cases DnsEffect.Lib.ok_inj (read.symm.trans read')
    obtain ⟨_, _, _, finish, said⟩ := bare_finish hlaw (on := on) sends.sendable unblocked short
    cases DnsEffect.Lib.ok_inj ((sends.run finish).symm.trans answer)
    obtain ⟨_, _, _, _, sends', -, unblocked', -, size'⟩ := error_sends (q := q) (on := on) hlaw (writes.frame.good good) (query := query)
      (by simp only [Slice.length]; omega) servfail_small
    obtain ⟨_, _, _, finish', said'⟩ := bare_finish hlaw (on := on) sends'.sendable unblocked' (writes.length ▸ short)
    cases DnsEffect.Lib.ok_inj ((sends'.run finish').symm.trans error)
    have same := (bare_length sends.sendable unblocked).trans
      ((size.unique writes.frame size').trans (bare_length sends'.sendable unblocked').symm)
    cases said with | noRoom isLength over =>
    cases said' with | whole wrote =>
    have inside := congrArg List.length wrote.octets
    have kept := (error_writes hlaw error).length.trans writes.length
    simp only [wireOf_length, List.length_take, Slice.length] at inside kept over
    omega

/-- The octets of the server failure are a reply that the RFCs allow, and say SERVFAIL. -/
theorem failure_replies (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s)
    (isQuery : query.val.length + 65600 ≤ Usize.max) (short : out.length + 65600 ≤ Usize.max) (read : responder.read.read query = ok q)
    (error : responder.resolve.Server.error MI s q query responder.write.SERVFAIL on .AsNeeded out = ok (.Reply sent, s1, out1))
    {m : Dns.Message} {qn : Dns.Question} (decoded : Dns.decodeLenient (wireOf query.val) = .ok m) (qr : m.header.qr = false)
    (one : m.question = [qn]) (standard : m.header.opcode.val = 0) (version : ∀ opt, m.opt? = some opt → opt.version.val = 0) :
    ∃ failure, Dns.Wire.MessageFits failure ∧ failure.rcode = Dns.Rcode.servFail ∧ wireOf (out1.val.take sent.val) = Dns.Encode.message failure ∧
      ∀ addresses data on, Replies ((respOf config addresses).withData data) on (wireOf query.val) (wireOf (out1.val.take sent.val)) := by
  obtain ⟨_, _, reads⟩ := DnsResponderBare.decoded_reads query isQuery m decoded qr
  cases DnsEffect.Lib.ok_inj (read.symm.trans reads.ok_eq)
  obtain ⟨_, first⟩ := DnsResponderEcho.first_asked query m decoded _ _ reads.kept reads.events qn [] one
  obtain ⟨_, view, long, few⟩ := (DnsResponderUndecoded.store_ready MI config s good).stage
  obtain ⟨_, _, lawful⟩ := hlaw.stage s.arenas.stage
  cases DnsEffect.Lib.ok_inj (view.symm.trans lawful.as_ref)
  obtain ⟨_, st1, expand, isLength, sameLength, atFront⟩ := DnsResponderLookup.asked_staged first long few isQuery
  have good := (expanded_frame hlaw lawful.as_mut expand).1.good good
  obtain ⟨r, empty⟩ := DnsEffect.Responder.Write.empty_ok q.opt_present
  obtain ⟨op, opcode, isOpcode⟩ := DnsEffect.Responder.Read.opcode_answers q
  obtain rfl : op = 0#u16 := UScalar.eq_of_val_eq (isOpcode.trans (reads.opcode_val.trans standard))
  have echo := question_echoed isQuery decoded reads (UScalar.eq_of_val_eq (reads.qdcount_val.trans (by rw [one]; rfl)))
  have is := sendable_echoed (q := q) (rcode := responder.write.SERVFAIL) (opt := q.opt_present) (any := r.any) hlaw good
    (lawful.write_back st1 sameLength) first.name_valid isLength atFront first.kind_eq.symm first.class_eq.symm
    (.inl (by rw [echoReply, DnsBuild.reply]; exact servfail_small))
  obtain ⟨_, _, _, finish, said⟩ := bare_finish hlaw (on := on) is rfl short
  have again := (error_effect ..).mpr
    (.echoed empty opcode echo first.first_eq lawful.as_mut expand (by rw [echoReply_of_empty empty]; exact finish))
  cases DnsEffect.Lib.ok_inj (again.symm.trans error)
  cases said with | whole wrote =>
  have rcode := messageOf_rcode (payload := s.config.udp_payload) (Q := q) (qs := [qn]) (an := []) (ns := []) (ar := []) is.rcode
  have few := is.question_few rfl
  have fits := is.fits
  have rules := is.rules
  rw [← opt_kept reads] at rcode few fits rules wrote
  refine ⟨_, fits, rcode.trans DnsEffect.Responder.Write.SERVFAIL_val, wrote.octets, fun addresses data on => ?_⟩
  exact (DnsResponderLookup.failure_serves (addresses := addresses) (data := data) (on := on) decoded qr standard one version reads.id_val
    reads.flags_val reads.opt_none reads.opt_some wrote fits rules rcode few).2

end DnsResponderWrites
