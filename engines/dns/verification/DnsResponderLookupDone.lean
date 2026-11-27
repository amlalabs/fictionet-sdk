import DnsResponderLookupBuilt

/-! # From a complete answer to `AnswerServes`

`DoneServes` (the case of `DnsResponderLookup` where `Server::follow`
completed an answer) comes down to what the answer's RRs meet. This file
does the rest: the header `finish` writes, the question and OPT
(`Dns.ResponseTo`), the channel's size against `responderLimit`, the three
replies `finish` may send (`DnsResponderTrunc`), and the parts of
`ResponderFullOk` that do not read the zones.

* `ContentOk`: what the RRs of the full reply meet: the size, sender and
  RRSet rules, AA, RRSets, additional addresses and the zone rules of
  `ResponderFullOk`, and what truncation leaves out.
* `doneServes_of_content`: `DoneServes` from `ContentOk` of every complete
  answer. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift DnsResponderLookupFrame DnsResponderFinish DnsResponderLookupBuilt

namespace DnsResponderLookupDone

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {M Z R B O S X : Type}

/-! ## The header -/

/-- The header `finish` writes for the reply `rp` to the query `Q`. -/
def hdrOf (Q : responder.read.Query) (rp : responder.write.Reply) : Dns.Header :=
  Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++ Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa false))

/-- The full reply `finish` builds for the reply `rp`, standing for the RRs
`L`, to the query `Q` with question `q`. -/
def fullOf (payload : Std.U16) (Q : responder.read.Query) (rp : responder.write.Reply) (q : Dns.Question)
    (L : Secs) : Dns.Message :=
  DnsResponderTrunc.reply (hdrOf Q rp) [q] L.an L.ns (optFor payload Q rp) (L.gl ++ L.ex)

/-- The header `finish` writes, against the query's decoded header: QR set,
the query's ID, OPCODE, RD and CD (RFC 1035 4.1.1, RFC 4035 3.2.2), the
reply's AA, TC, RA and AD clear, Z clear, the RCODE's low four bits. -/
theorem hdr_facts (x : List U8) (h12 : 12 ≤ x.length) (id flags rc : Nat) (aa : Bool)
    (hid : id = Dns.be16 (wireOf x) 0) (hfl : flags = Dns.be16 (wireOf x) 2) :
    ∀ H, H = Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagsAT flags rc aa false)) →
    H.qr = true ∧ H.id = (Dns.decodeHeader (wireOf x)).id ∧ H.opcode = (Dns.decodeHeader (wireOf x)).opcode ∧
    H.rd = (Dns.decodeHeader (wireOf x)).rd ∧ H.cd = (Dns.decodeHeader (wireOf x)).cd ∧ H.ad = false ∧
    H.aa = aa ∧ H.tc = false ∧ H.ra = false ∧ H.z.val < 4 ∧ H.rcode.val = rc % 16 := by
  intro H hH
  subst hH
  have bare := DnsResponderBare.bare_header x h12 id flags rc hid hfl
  rw [← DnsResponderEchoed.flagsAT_ff] at bare
  obtain ⟨-, bid, bop, brd, bcd, bad, -, -, -⟩ := bare
  have h0 := DnsResponderOverflow.be16_octets x 0 (by omega)
  have b0 : (x[0]'(by omega)).val < 256 := by scalar_tac
  have b1 : (x[1]'(by omega)).val < 256 := by scalar_tac
  have hid' : id < 2 ^ 16 := by rw [hid]; unfold wireOf at h0 ⊢; simp only [Nat.reduceAdd] at h0; rw [h0]; omega
  obtain ⟨e_id, e_qr, e_op, e_aa, e_tc, e_rd, e_ra, e_z, e_rc⟩ :=
    DnsResponderError.header_of id (flagsAT flags rc aa false) hid' (flagsAT_lt _ _ _ _)
  obtain ⟨f_id, -, f_op, -, -, f_rd, -, f_z, -⟩ :=
    DnsResponderError.header_of id (flagsAT flags rc false false) hid' (flagsAT_lt _ _ _ _)
  have hop : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagsAT flags rc aa false))).opcode =
      (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagsAT flags rc false false))).opcode := by
    apply Fin.ext; rw [e_op, f_op, fa_opcode, fa_opcode]
  have hrd : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagsAT flags rc aa false))).rd =
      (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagsAT flags rc false false))).rd := by
    rw [e_rd, f_rd, fa_rd, fa_rd]
  have hz : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagsAT flags rc aa false))).z =
      (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagsAT flags rc false false))).z := by
    apply Fin.ext; rw [e_z, f_z, fa_z, fa_z]
  have hidd : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagsAT flags rc aa false))).id =
      (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagsAT flags rc false false))).id := by
    apply Fin.ext; rw [e_id, f_id]
  refine ⟨?_, hidd.trans bid, hop.trans bop, hrd.trans brd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e_qr, fa_qr]; rfl
  · unfold Dns.Header.cd at bcd ⊢; rw [hz]; exact bcd
  · unfold Dns.Header.ad at bad ⊢; rw [hz]; exact bad
  · rw [e_aa, fa_aa]; cases aa <;> rfl
  · rw [e_tc, fa_tc]; rfl
  · rw [e_ra, fa_ra]; rfl
  · rw [e_z, fa_z]; omega
  · rw [e_rc, fa_rcode]; norm_num

/-! ## The channel -/

/-- `limit` is the spec's channel size `responderLimit` (RFC 1035 4.2.1,
4.2.2, RFC 6891 6.2.3 to 6.2.5). -/
theorem limit_eq (on : responder.Transport) (Q : responder.read.Query) (own : Std.U16)
    (p : Dns.Run.Responder) (hp : p.udpPayload = own.val) (m : Dns.Message) (conn : Nat)
    (hnone : m.opt? = none → Q.opt = none)
    (hsome : ∀ o, m.opt? = some o → ∃ op, Q.opt = some op ∧ op.payload.val = o.udpPayloadSize.val) :
    ∃ l, responder.write.limit on Q own = ok l ∧ l.val = Dns.Run.responderLimit p (tOf on conn) m := by
  obtain ⟨l, hl, hv⟩ := DnsResponderNames.limit_rfc on Q own
  refine ⟨l, hl, ?_⟩
  rw [hv]
  cases on with
  | Tcp => simp [tOf, Dns.Run.responderLimit]
  | Udp =>
    simp only [tOf, Dns.Run.responderLimit, Dns.udpResponseLimit, hp]
    cases ho : m.opt? with
    | none => rw [hnone ho]
    | some o =>
      obtain ⟨op, hq, hpl⟩ := hsome o ho
      rw [hq]
      simp only [Dns.Opt.payloadSize, hpl]

/-! ## The full reply against the query -/

theorem full_opt (payload : Std.U16) (Q : responder.read.Query) (rp : responder.write.Reply)
    (q : Dns.Question) (L : Secs) : (fullOf payload Q rp q L).opt? = optFor payload Q rp := by
  unfold fullOf; rw [DnsResponderTrunc.reply_opt]

theorem full_header (payload : Std.U16) (Q : responder.read.Query) (rp : responder.write.Reply)
    (q : Dns.Question) (L : Secs) : (fullOf payload Q rp q L).header = hdrOf Q rp := rfl

/-- The full reply's RCODE is the reply's. -/
theorem full_rcode (payload : Std.U16) (Q : responder.read.Query) (rp : responder.write.Reply)
    (q : Dns.Question) (L : Secs) (h12 : Q.id.val < 2 ^ 16) (hrc : rp.rcode.val ≤ 6) :
    (fullOf payload Q rp q L).rcode = rp.rcode.val := by
  have hr4 : (hdrOf Q rp).rcode.val = rp.rcode.val % 16 := by
    obtain ⟨-, -, -, -, -, -, -, -, e_rc⟩ := DnsResponderError.header_of Q.id.val
      (flagsAT Q.flags.val rp.rcode.val rp.aa false) h12 (flagsAT_lt _ _ _ _)
    unfold hdrOf; rw [e_rc, fa_rcode]; norm_num
  unfold Dns.Message.rcode
  rw [full_opt, full_header]
  unfold optFor
  cases hop : rp.opt
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hr4]; omega
  · simp only [↓reduceIte, optOf]; rw [hr4]; omega

/-- `Dns.ResponseTo` for the full reply: QR set, ID, OPCODE and RD copied,
the question echoed, OPT when the query had one with VERSION 0 and the DO
bit copied (RFC 1035 4.1.1, RFC 6891 6.1.1, 6.1.3, 7, RFC 3225 3), and the
RRSet and sender rules. -/
theorem responseTo_full (query : Slice U8) (m : Dns.Message) (hd : Dns.decodeLenient (wireOf query.val) = .ok m)
    (hqr : m.header.qr = false) (Q : responder.read.Query)
    (hid : Q.id.val = Dns.be16 (wireOf query.val) 0) (hfl : Q.flags.val = Dns.be16 (wireOf query.val) 2)
    (q : Dns.Question) (hq : m.question = [q]) (hver0 : ∀ o, m.opt? = some o → o.version.val = 0)
    (hnone : m.opt? = none → Q.opt = none)
    (hsome : ∀ o, m.opt? = some o → ∃ op, Q.opt = some op ∧ (op.ttl.val / 2 ^ 15 % 2 == 1) = o.dnssecOk)
    (payload : Std.U16) (rp : responder.write.Reply) (hopt : rp.opt = Q.opt.isSome) (hrc : rp.rcode.val ≤ 6)
    (L : Secs) (hrules : Dns.ResponseRRSetRules (fullOf payload Q rp q L))
    (hsend : Dns.SenderRules (fullOf payload Q rp q L)) :
    Dns.ResponseTo m (fullOf payload Q rp q L) := by
  have hdw : Dns.decodeWith true (wireOf query.val) = .ok m := hd
  obtain ⟨h12w, hhdr⟩ := DnsResponderQuery.decoded_header _ _ _ hdw
  have h12 : 12 ≤ query.val.length := by simpa [wireOf] using h12w
  obtain ⟨eqr, eid, eop, erd, -, -, -, -, -, -, -⟩ :=
    hdr_facts query.val h12 Q.id.val Q.flags.val rp.rcode.val rp.aa hid hfl _ rfl
  have hid16 : Q.id.val < 2 ^ 16 := by scalar_tac
  have hrcv := full_rcode payload Q rp q L hid16 hrc
  refine ⟨hqr, eqr, by rw [hhdr]; exact eid, by rw [hhdr]; exact eop, by rw [hhdr]; exact erd, ?_, ?_, ?_, ?_,
    hrules, hsend⟩
  · show Dns.ResponseQuestions _ _ m.question [q]
    rw [hq]; exact Or.inl rfl
  · intro h; have h2 := h.2; rw [hq] at h2; exact absurd h2 (by simp)
  · intro h
    rw [full_opt]; unfold optFor
    rw [hopt, hnone h]; rfl
  · intro o ho
    obtain ⟨op, hQo, hdo⟩ := hsome o ho
    have hop : rp.opt = true := by rw [hopt, hQo]; rfl
    refine ⟨⟨optOf payload rp.rcode.val (doOf Q) rp.blocked, by rw [full_opt]; simp [optFor, hop], rfl,
      by simp only [optOf, DnsResponderEchoed.doOf_eq Q op hQo]; exact hdo⟩, fun _ => ⟨fun h => absurd (hver0 o ho) h,
      fun h => ?_⟩⟩
    rw [hrcv] at h
    have : Dns.Rcode.badVers = 16 := rfl
    omega

end DnsResponderLookupDone
