import DnsEngine.Lemmas.Responder.Lookup
import DnsEngine.Lemmas.Responder.Lookup.Start
import DnsEngine.Lemmas.Responder.Undecoded
import DnsEngine.Lemmas.Responder.RunFields
import DnsEngine.Lemmas.Responder.MessageFields
import DnsEngine.Lemmas.Responder.Decode
import DnsEngine.Lemmas.Responder.Error.Header
import DnsEngine.Lemmas.Responder.Error.Message
import DnsEngine.Lemmas.Responder.Names.Limit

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
open fictionet_core.addresses
open DnsResponderRun DnsResponderLift DnsResponderLookupFrame DnsResponderFinish DnsResponderLookupBuilt
open DnsResponderEchoed (echoReply)

namespace DnsResponderLookupDone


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
structure HdrFacts (x : List U8) (rc : Nat) (aa : Bool) (H : Dns.Header) : Prop where
  qr : H.qr = true
  id_eq : H.id = (Dns.decodeHeader (wireOf x)).id
  opcode_eq : H.opcode = (Dns.decodeHeader (wireOf x)).opcode
  rd_eq : H.rd = (Dns.decodeHeader (wireOf x)).rd
  cd_eq : H.cd = (Dns.decodeHeader (wireOf x)).cd
  ad : H.ad = false
  aa_eq : H.aa = aa
  tc : H.tc = false
  ra : H.ra = false
  z_lt : H.z.val < 4
  rcode_val : H.rcode.val = rc % 16

theorem hdr_facts (x : List U8) (h12 : 12 ≤ x.length) (id flags rc : Nat) (aa : Bool)
    (hid : id = Dns.be16 (wireOf x) 0) (hfl : flags = Dns.be16 (wireOf x) 2) :
    ∀ H, H = Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagsAT flags rc aa false)) →
    HdrFacts x rc aa H := by
  intro H hH
  subst hH
  have bare := DnsResponderBare.bare_header x h12 id flags rc hid hfl
  have bid := bare.id_eq; have bop := bare.opcode_eq; have brd := bare.rd_eq
  have bcd := bare.cd_eq; have bad := bare.ad
  rw [← DnsResponderEchoed.flagsAT_ff] at bid bop brd bcd bad
  have h0 := DnsResponderOverflow.be16_octets x 0 (by omega)
  have b0 : (x[0]'(by omega)).val < 256 := by scalar_tac
  have b1 : (x[1]'(by omega)).val < 256 := by scalar_tac
  have hid' : id < 2 ^ 16 := by rw [hid]; unfold wireOf at h0 ⊢; simp only [Nat.reduceAdd] at h0; rw [h0]; omega
  have _he := DnsResponderError.header_of id (flagsAT flags rc aa false) hid' (flagsAT_lt _ _ _ _)
  have e_id := _he.id_val; have e_qr := _he.qr; have e_op := _he.opcode_val
  have e_aa := _he.aa; have e_tc := _he.tc; have e_rd := _he.rd; have e_ra := _he.ra
  have e_z := _he.z_val; have e_rc := _he.rcode_val
  have _hf := DnsResponderError.header_of id (flagsAT flags rc false false) hid' (flagsAT_lt _ _ _ _)
  have f_id := _hf.id_val; have f_op := _hf.opcode_val; have f_rd := _hf.rd; have f_z := _hf.z_val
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
  refine {
    qr := ?_, id_eq := hidd.trans bid, opcode_eq := hop.trans bop, rd_eq := hrd.trans brd,
    cd_eq := ?_, ad := ?_, aa_eq := ?_, tc := ?_, ra := ?_, z_lt := ?_, rcode_val := ?_ }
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
4.2.2, RFC 6891 6.2.3 to 6.2.5), bounded by the no-cookie cap. -/
theorem limit_eq (on : responder.Transport) (Q : responder.read.Query) (own nocookie : Std.U16)
    (p : Dns.Run.Responder) (hp : p.udpPayload = min own.val nocookie.val) (m : Dns.Message) (conn : Nat)
    (hnone : m.opt? = none → Q.opt = none)
    (hsome : ∀ o, m.opt? = some o → ∃ op, Q.opt = some op ∧ op.payload.val = o.udpPayloadSize.val) :
    ∃ l, responder.write.limit on Q own nocookie = ok l ∧ l.val = Dns.Run.responderLimit p (tOf on conn) m := by
  obtain ⟨l, hl, hv⟩ := DnsResponderNames.limit_rfc on Q own nocookie
  refine ⟨l, hl, ?_⟩
  rw [hv]
  cases on with
  | Tcp => simp [tOf, Dns.Run.responderLimit]
  | Udp =>
    simp only [tOf, Dns.Run.responderLimit, Dns.udpResponseLimit, hp]
    cases ho : m.opt? with
    | none => rw [hnone ho]; dsimp only; omega
    | some o =>
      obtain ⟨op, hq, hpl⟩ := hsome o ho
      rw [hq]
      simp only [Dns.Opt.payloadSize, hpl]
      omega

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
    have _hhdr := DnsResponderError.header_of Q.id.val
      (flagsAT Q.flags.val rp.rcode.val rp.aa false) h12 (flagsAT_lt _ _ _ _)
    have e_rc := _hhdr.rcode_val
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
  have _hhf := hdr_facts query.val h12 Q.id.val Q.flags.val rp.rcode.val rp.aa hid hfl _ rfl
  have eqr := _hhf.qr; have eid := _hhf.id_eq; have eop := _hhf.opcode_eq; have erd := _hhf.rd_eq
  have hid16 : Q.id.val < 2 ^ 16 := by scalar_tac
  have hrcv := full_rcode payload Q rp q L hid16 hrc
  refine DnsResponderSpec.responseTo_iff.mpr
    { query := hqr, response := eqr, id := (by rw [hhdr]; exact eid), opcode := (by rw [hhdr]; exact eop),
      rd := (by rw [hhdr]; exact erd), questions := ?_, overflow := ?_, no_opt := ?_, opt := ?_,
      rrsets := hrules, sender := hsend }
  · show Dns.ResponseQuestions _ _ m.question [q]
    rw [hq]; exact DnsResponderSpec.responseQuestions_iff.mpr (.echoed rfl)
  · intro h; have h2 := h.2; rw [hq] at h2; exact absurd h2 (by simp)
  · intro h
    rw [full_opt]; unfold optFor
    rw [hopt, hnone h]; rfl
  · intro o ho
    obtain ⟨op, hQo, hdo⟩ := hsome o ho
    have hop : rp.opt = true := by rw [hopt, hQo]; rfl
    refine
      { echo := ⟨optOf payload rp.rcode.val (doOf Q) rp.blocked, (by rw [full_opt]; simp [optFor, hop]), rfl,
          (by simp only [optOf, DnsResponderEchoed.doOf_eq Q op hQo]; exact hdo)⟩,
        badvers := fun _ => ⟨fun h => absurd (hver0 o ho) h, fun h => ?_⟩ }
    rw [hrcv] at h
    have : Dns.Rcode.badVers = 16 := rfl
    omega

/-! ## What the RRs meet -/

/-- What the RRs of the full reply `M` to the query `m`, standing for `L`,
meet for responder `p`: the size, sender and RRSet rules (RFC 1035 4.1.3,
RFC 2181 5, 8), AA only for served zones (RFC 2181 6.1), whole RRSets and
the additional addresses (RFC 2181 5.1, RFC 3596 3), the zone rules (RFC
1034 4.3.2, RFC 2308, RFC 4592, RFC 6672), and what a truncated reply may
leave out: the other addresses are not in-domain glue and share no RRSet
with what stays, every authority RR is required, every glue RR is in-domain
glue (RFC 2181 9, RFC 9471 3.1). -/
structure ContentOk (p : Dns.Run.Responder) (m M : Dns.Message) (L : Secs) (minimalAny : Bool := false) : Prop where
  fits : Dns.Wire.MessageFits M
  send : Dns.SenderRules M
  rules : Dns.ResponseRRSetRules M
  aa : Dns.AaOnlyForServedZones (p.zones.map fun z => (z.1, z.2.1)) M
  rrsets : Dns.AnswerRRSetsComplete p.held m M
  addrs : Dns.AdditionalAddresses p.held M
  zones : ∀ z ∈ p.zones, Dns.Run.ServedZoneRules p.zones m M z minimalAny
  extraNotGlue : ∀ r ∈ L.ex, ¬ Dns.InDomainGlue m M r
  extraSep : ∀ r ∈ L.ex, ∀ x ∈ L.an ++ L.ns ++ L.gl, ¬ Dns.SameRRSet x r
  auth : ∀ r ∈ L.ns, Dns.AuthorityRequired m M r
  glue : ∀ r ∈ L.gl, Dns.InDomainGlue m M r
  loop : Dns.CnameLoopSignalledRecommended m M

/-- `ResponderFullOk` of the full reply from what its RRs meet: CD copied,
RA clear, QUERY implemented, no AXFR asked. -/
theorem fullOk_of_content (p : Dns.Run.Responder) (hra : p.recursionAvailable = false)
    (hsup : p.supportedOpcode = fun op => op.val == Dns.Opcode.query)
    (query : Slice U8) (m : Dns.Message) (hd : Dns.decodeLenient (wireOf query.val) = .ok m)
    (Q : responder.read.Query)
    (hid : Q.id.val = Dns.be16 (wireOf query.val) 0) (hfl : Q.flags.val = Dns.be16 (wireOf query.val) 2)
    (hop : m.header.opcode.val = 0) (q : Dns.Question) (hq : m.question = [q])
    (hxfr : ¬ (q.qtype.val = 251 ∨ q.qtype.val = 252))
    (payload : Std.U16) (rp : responder.write.Reply) (L : Secs) (on : Dns.Transport)
    (hc : ContentOk p m (fullOf payload Q rp q L) L ((on == .udp) && p.minimalAnyOnUdp)) :
    Dns.Run.ResponderFullOk p m (fullOf payload Q rp q L) on := by
  have hdw : Dns.decodeWith true (wireOf query.val) = .ok m := hd
  obtain ⟨h12w, hhdr⟩ := DnsResponderQuery.decoded_header _ _ _ hdw
  have h12 : 12 ≤ query.val.length := by simpa [wireOf] using h12w
  have _hhf := hdr_facts query.val h12 Q.id.val Q.flags.val rp.rcode.val rp.aa hid hfl _ rfl
  have ecd := _hhf.cd_eq; have era := _hhf.ra
  refine DnsResponderSpec.responderFullOk_iff.mpr
    { cd := ?_, recursion := ⟨false, ?_, ?_⟩, aa := hc.aa, answers := ⟨hc.rrsets, ?_⟩,
      addresses := hc.addrs, notimp := ?_, zones := fun _ _ _ _ _ => hc.zones, cname_loop := hc.loop }
  · show (hdrOf Q rp).cd = m.header.cd
    rw [hhdr]; exact ecd
  · show (hdrOf Q rp).ra = p.recursionAvailable
    rw [hra]; exact era
  · intro _ _ h; rw [hra] at h; cases h
  · apply Dns.Run.axfrAnswerOk_of_not
    intro qn hqn; rw [hq] at hqn; simp only [List.mem_singleton] at hqn; subst hqn
    intro h; exact hxfr (Or.inr h)
  · intro h; rw [hsup] at h; simp [hop, Dns.Opcode.query] at h

/-! ## The three replies -/

/-- The header of the reply with TC set is the full reply's with TC set. -/
theorem hdr_tc (Q : responder.read.Query) (rp : responder.write.Reply) :
    Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++ Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa true)) =
      { hdrOf Q rp with tc := true } := by
  have hid : Q.id.val < 2 ^ 16 := by scalar_tac
  have _hhdr := DnsResponderError.header_of Q.id.val
    (flagsAT Q.flags.val rp.rcode.val rp.aa true) hid (flagsAT_lt _ _ _ _)
  have a1 := _hhdr.id_val; have a2 := _hhdr.qr; have a3 := _hhdr.opcode_val; have a4 := _hhdr.aa
  have a5 := _hhdr.tc; have a6 := _hhdr.rd; have a7 := _hhdr.ra; have a8 := _hhdr.z_val
  have a9 := _hhdr.rcode_val
  have _hhdr := DnsResponderError.header_of Q.id.val
    (flagsAT Q.flags.val rp.rcode.val rp.aa false) hid (flagsAT_lt _ _ _ _)
  have b1 := _hhdr.id_val; have b2 := _hhdr.qr; have b3 := _hhdr.opcode_val; have b4 := _hhdr.aa
  have b5 := _hhdr.tc; have b6 := _hhdr.rd; have b7 := _hhdr.ra; have b8 := _hhdr.z_val
  have b9 := _hhdr.rcode_val
  unfold hdrOf
  generalize hA : Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
    Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa true)) = A at *
  generalize hB : Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
    Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa false)) = B at *
  cases A; cases B
  simp only at *
  rw [fa_qr] at a2 b2; rw [fa_opcode] at a3 b3; rw [fa_aa] at a4 b4; rw [fa_tc] at a5; rw [fa_rd] at a6 b6
  rw [fa_ra] at a7 b7; rw [fa_z] at a8 b8; rw [fa_rcode] at a9 b9
  simp only at a5
  congr 1 <;> first
    | exact Fin.ext (by omega)
    | simp only [a2, b2, a4, b4, a6, b6, a7, b7]

theorem hdr_tc_ad (Q : responder.read.Query) (rp : responder.write.Reply) :
    (hdrOf Q rp).tc = false ∧ (hdrOf Q rp).ad = false := by
  have hid : Q.id.val < 2 ^ 16 := by scalar_tac
  have _hhdr := DnsResponderError.header_of Q.id.val
    (flagsAT Q.flags.val rp.rcode.val rp.aa false) hid (flagsAT_lt _ _ _ _)
  have b5 := _hhdr.tc; have b8 := _hhdr.z_val
  refine ⟨?_, ?_⟩
  · unfold hdrOf; rw [b5, fa_tc]; rfl
  · unfold hdrOf Dns.Header.ad; rw [b8, fa_z]
    have : Q.flags.val / 2 ^ 4 % 2 ^ 1 / 2 % 2 = 0 := by omega
    rw [this]; rfl

theorem wrote_eq {len : Usize} {out' : Slice U8} {msg : Dns.Message} (h : Wrote len out' msg) :
    wireOf (out'.val.take len.val) = Dns.Encode.message msg := by
  obtain ⟨-, h⟩ := h
  rw [← h]; simp [wireOf, List.map_take]

/-- What `finish` sent is a `Truncation` of the full reply at the channel's
size: the full reply when it fits, else the reply without the other
addresses, else the header, question and OPT with TC set (RFC 1035 4.2.1,
RFC 2181 9, RFC 6891 7). -/
theorem truncation_of_sent (p : Dns.Run.Responder) (room : Nat) (len : Usize) (out' : Slice U8)
    (m : Dns.Message) (payload : Std.U16) (Q : responder.read.Query) (rp : responder.write.Reply)
    (q : Dns.Question) (L : Secs) {minimalAny : Bool}
    (hresp : Dns.ResponseTo m (fullOf payload Q rp q L)) (hc : ContentOk p m (fullOf payload Q rp q L) L minimalAny)
    (hsent : SentOneOf room len out' (fullOf payload Q rp q L)
      (DnsResponderTrunc.reply (hdrOf Q rp) [q] L.an L.ns (optFor payload Q rp) L.gl)
      (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
        Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa true))) [q] [] [] (optFor payload Q rp) [])) :
    ∃ fb r, Dns.Truncation room m (fullOf payload Q rp q L) fb r (wireOf (out'.val.take len.val)) ∧
      r.header.ad = false := by
  obtain ⟨htc, had⟩ := hdr_tc_ad Q rp
  rw [hdr_tc] at hsent
  rcases hsent with ⟨hle, hw⟩ | ⟨hbig, hpart, hw⟩ | ⟨hbig, hpart, hmin, hw⟩
  · rw [wrote_eq hw]
    exact ⟨_, _, DnsResponderTrunc.truncation_whole_reply room m _ hresp htc hc.fits hle, had⟩
  · rw [wrote_eq hw]
    exact ⟨_, _, DnsResponderTrunc.truncation_partial room m _ [q] L.an L.ns _ L.gl L.ex hresp htc hc.fits
      hbig hpart hc.extraNotGlue hc.extraSep, had⟩
  · rw [wrote_eq hw]
    exact ⟨_, _, DnsResponderTrunc.truncation_minimal room m _ [q] L.an L.ns _ L.gl L.ex hresp htc hc.fits
      hbig hpart hmin hc.auth hc.glue hc.extraNotGlue, had⟩

/-! ## `finish` on a complete answer -/

theorem forall₂_append' {α β : Type} {R : α → β → Prop} {a b : List α} {c d : List β}
    (h1 : List.Forall₂ R a c) (h2 : List.Forall₂ R b d) : List.Forall₂ R (a ++ b) (c ++ d) := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact List.Forall₂.cons h ih

/-- The question `q`, its name at the front of the staged octets `st` of
the reply `rp`. -/
structure QAt (st : Slice U8) (rp : responder.write.Reply) (q : Dns.Question) : Prop where
  name_at : Dns.Wire.At (wireOf (st.val.take rp.staged.val)) 0 q.qname.flat
  name_len : rp.qname_len.val = q.qname.flat.length
  valid : q.qname.Valid
  qtype : q.qtype.val = rp.qtype.val
  qclass : q.qclass.val = rp.qclass.val

/-- The question of a reply that echoes it, staged at the stage's front. -/
structure QStaged (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (q : Dns.Question) : Prop where
  echo : rp.echo = true
  staged : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st → QAt st rp q

/-- A complete answer with no OPT is staged for `finish`. -/
theorem staged_of_built {MI : responder.Memory M Z R B O S X} {self : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {q : Dns.Question} {L : Secs} (hb : Built MI self rp L)
    (hqs : QStaged MI self rp q) (hopt : rp.opt = false)
    (hmax : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st →
      st.length + 65600 ≤ Usize.max) :
    Staged MI self rp [q] L.an L.ns none (L.gl ++ L.ex) := by
  obtain ⟨st, rows, _hba⟩ := hb
  have hst := _hba.stage_ref; have hrows := _hba.sections_ref; have hstg := _hba.staged_le; have hA := _hba.answers_len
  have hN := _hba.authorities_len; have hG := _hba.glue_len; have hE := _hba.extra_len; have hcnt := _hba.sections_fit
  have fA := _hba.answers_flat; have fN := _hba.authorities_flat; have fG := _hba.glue_flat; have fE := _hba.extra_flat
  have hecho := hqs.echo
  have hqa := hqs.staged st hst
  have hat := hqa.name_at; have hql := hqa.name_len; have hqv := hqa.valid
  have hqt := hqa.qtype; have hqc := hqa.qclass
  obtain ⟨hq, hqlen⟩ := question_parts (bytesOf st rp.staged.val) rp [q]
    (fun _ => ⟨q.qname, q.qtype, q.qclass, ⟨rfl, by simpa using hat, hql, ⟨hqv, hqt, hqc⟩⟩⟩)
    (fun h => by rw [hecho] at h; cases h)
  have hopt0 : optN rp = 0 := by simp [optN, hopt]
  have hR : List.Forall₂ (RowFlat (st.val.take rp.staged.val))
      (rows.val.slice (rp.answers.val + rp.authorities.val + (if rp.opt then 1 else 0))
        (rp.answers.val + rp.authorities.val + (if rp.opt then 1 else 0) + rp.glue.val + rp.extra.val))
      (L.gl ++ L.ex) := by
    have e : (if rp.opt then 1 else 0) = optN rp := rfl
    rw [e, slice_append _ _ (rp.answers.val + rp.authorities.val + optN rp + rp.glue.val) _ (by omega) (by omega)]
    exact forall₂_append' fG fE
  exact ⟨st, rows, {
    stage_ref := hst, sections_ref := hrows, staged_le := hstg, stage_max := hmax st hst,
    answers_len := hA, authorities_len := hN, additional_len := by simp [hG, hE], opt_eq := by simp [hopt],
    sections_fit := by have e : (if rp.opt then 1 else 0) = optN rp := rfl; rw [e]; exact hcnt,
    question_mean := hq, question_len := hqlen, answers_flat := fA, authorities_flat := fN,
    opt_row := (fun o h => by cases h), additional_flat := hR }⟩

/-- `finish` on a complete answer with no OPT: one of the three replies. -/
theorem finish_noopt (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (self : responder.Server M Z R B O S X) (htr : self.truncate = .AsNeeded)
    (Q : responder.read.Query) (rp : responder.write.Reply)
    (on : responder.Transport) (q : Dns.Question) (L : Secs) (hb : Built MI self rp L)
    (hqs : QStaged MI self rp q) (hopt : rp.opt = false)
    (hmax : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st →
      st.length + 65600 ≤ Usize.max)
    (hrows1 : ∀ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows →
      1 ≤ rows.length)
    (hfits : Dns.Wire.MessageFits (fullOf self.config.udp_payload Q rp q L))
    (hsend : Dns.SenderRules (fullOf self.config.udp_payload Q rp q L))
    (hrules : Dns.ResponseRRSetRules (fullOf self.config.udp_payload Q rp q L))
    (out : Slice Std.U8) (hout : 65535 ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max) :
    ∃ room : Std.Usize, responder.write.limit on Q self.config.udp_payload self.config.udp_reply_bytes = ok room ∧
      ∃ len self' out', responder.write.Server.finish MI self Q rp on out = ok (.Reply len, self', out') ∧
        DnsResponderBare.Frame MI self self' ∧ out'.length = out.length ∧
        SentOneOf room.val len out' (fullOf self.config.udp_payload Q rp q L)
          (DnsResponderTrunc.reply (hdrOf Q rp) [q] L.an L.ns (optFor self.config.udp_payload Q rp) L.gl)
          (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
            Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa true))) [q] [] []
            (optFor self.config.udp_payload Q rp) []) := by
  have hls := hlaw.stage; have hlx := hlaw.sections
  have hoo : optFor self.config.udp_payload Q rp = none := by simp [optFor, hopt]
  have hs := staged_of_built hb hqs hopt hmax
  obtain ⟨st, rows, _hba⟩ := hb
  have hG := _hba.glue_len; have hE := _hba.extra_len
  have hqv := (hqs.staged st _hba.stage_ref).valid
  have hmini : (Dns.Encode.message (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
      Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa true))) [q] [] [] none [])).length ≤ 512 := by
    rw [message_length]
    have h1 := hqv.2
    rw [← Dns.Wire.length_flat] at h1
    have h2 := question_length q.qname q.qtype q.qclass
    have e : Dns.Encode.question q = Dns.Encode.question ⟨q.qname, q.qtype, q.qclass⟩ := rfl
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, e, h2, DnsResponderError.addsOf,
      List.length_nil]
    omega
  unfold fullOf hdrOf at *
  rw [hoo] at hfits hsend hrules ⊢
  obtain ⟨ft⟩ := finish_tail MI self Q rp on [q] L.an L.ns none L.gl L.ex hlx hs hrows1 hG hE hfits hsend
    hrules hmini out hout hout'
  exact ⟨ft.room, ft.limit, ft.len, ⟨ft.server, ft.out',
    (DnsEffect.Responder.Write.finish_effect MI _ _ _ _ _ _ _ _).mpr
      ⟨_, _, (DnsEffect.Responder.Write.room_effect ..).mpr (.asNeeded htr ft.limit), .plain hopt ft.sized⟩,
    ⟨ft.frame, ft.out_len, ft.sent⟩⟩⟩

/-- `finish` on a complete answer: one of the three replies. -/
theorem finish_of_built (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (self : responder.Server M Z R B O S X) (htr : self.truncate = .AsNeeded)
    (Q : responder.read.Query) (rp : responder.write.Reply)
    (on : responder.Transport) (q : Dns.Question) (L : Secs) (hb : Built MI self rp L)
    (hqs : QStaged MI self rp q)
    (hroom : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st →
      rp.opt = true → rp.staged.val + 7 ≤ st.length)
    (hmax : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st →
      st.length + 65600 ≤ Usize.max)
    (hrows1 : ∀ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows →
      1 ≤ rows.length) (hrc : rp.rcode.val ≤ 16)
    (hfits : Dns.Wire.MessageFits (fullOf self.config.udp_payload Q rp q L))
    (hsend : Dns.SenderRules (fullOf self.config.udp_payload Q rp q L))
    (hrules : Dns.ResponseRRSetRules (fullOf self.config.udp_payload Q rp q L))
    (out : Slice Std.U8) (hout : 65535 ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max) :
    ∃ room : Std.Usize, responder.write.limit on Q self.config.udp_payload self.config.udp_reply_bytes = ok room ∧
      ∃ len self' out', responder.write.Server.finish MI self Q rp on out = ok (.Reply len, self', out') ∧
        DnsResponderBare.Frame MI self self' ∧ out'.length = out.length ∧
        SentOneOf room.val len out' (fullOf self.config.udp_payload Q rp q L)
          (DnsResponderTrunc.reply (hdrOf Q rp) [q] L.an L.ns (optFor self.config.udp_payload Q rp) L.gl)
          (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
            Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa true))) [q] [] []
            (optFor self.config.udp_payload Q rp) []) := by
  cases hopt : rp.opt with
  | false => exact finish_noopt MI hlaw self htr Q rp on q L hb hqs hopt hmax hrows1 hfits hsend hrules out hout hout'
  | true =>
    obtain ⟨st, rows, _hba⟩ := hb
    have hst := _hba.stage_ref; have hrows := _hba.sections_ref; have hstg := _hba.staged_le; have hA := _hba.answers_len
    have hN := _hba.authorities_len; have hG := _hba.glue_len; have hE := _hba.extra_len; have hcnt := _hba.sections_fit
    have fA := _hba.answers_flat; have fN := _hba.authorities_flat; have fG := _hba.glue_flat; have fE := _hba.extra_flat
    have hecho := hqs.echo
    have hqa := hqs.staged st hst
    have hat := hqa.name_at; have hql := hqa.name_len; have hqv := hqa.valid
    have hqt := hqa.qtype; have hqc := hqa.qclass
    have hpre : PreStaged MI self rp [q] L.an L.ns (L.gl ++ L.ex) := by
      refine ⟨st, rows, {
        stage_ref := hst, sections_ref := hrows, staged_room := hroom st hst hopt,
        stage_max := hmax st hst, sections_pos := hrows1 rows hrows, answers_len := hA,
        authorities_len := hN, additional_len := by simp [hG, hE],
        sections_fit := by have e : (if rp.opt then 1 else 0) = optN rp := rfl; rw [e]; exact hcnt,
        echo_true := fun _ => ⟨q.qname, q.qtype, q.qclass, ⟨rfl, hat, hql, ⟨hqv, hqt, hqc⟩⟩⟩,
        echo_false := (fun h => by rw [hecho] at h; cases h), answers_flat := fA,
        authorities_flat := fN, additional_flat := ?_ }⟩
      have e : (if rp.opt then 1 else 0) = optN rp := rfl
      rw [e, slice_append _ _ (rp.answers.val + rp.authorities.val + optN rp + rp.glue.val) _ (by omega)
        (by omega)]
      exact forall₂_append' fG fE
    exact finish_gen MI self Q rp on [q] L.an L.ns L.gl L.ex hlaw htr hpre hG hE hrc hfits hsend hrules out hout hout'

/-! ## `DoneServes` -/

open DnsResponderLookup in
/-- What every complete answer of the zone lookup must meet: when
`Server::follow` completes an answer to a standard query from the reply
echoing its question, and the reply's rows stand for RRs `L` of the zones
held, its RCODE is one the lookup gives (at most YXDOMAIN) and its full
reply meets `ContentOk`. -/
def DoneContent (MI : responder.Memory M Z R B O S X) : Prop :=
  ∀ config (s : responder.Server M Z R B O S X) (on : responder.Transport) (query : Slice U8)
    (ask : responder.Ask) (m : Dns.Message)
    (q : Dns.Question) (Q : responder.read.Query) (asked : responder.read.Asked) (t : S) (len1 : Usize)
    (s1 : Slice U8) (self1 : responder.Server M Z R B O S X) (rp1 : responder.write.Reply) (L : Secs),
    DnsResponderStore.StoreGood MI config s →
    Dns.decodeLenient (wireOf query.val) = .ok m → m.header.qr = false → m.header.opcode.val = 0 →
    m.question = [q] → (∀ o, m.opt? = some o → o.version.val = 0) →
    ¬ (q.qtype.val = 251 ∨ q.qtype.val = 252) → ¬ (q.qclass.val = 0 ∨ 254 ≤ q.qclass.val) →
    responder.read.read query = ok Q →
    Q.id.val = Dns.be16 (wireOf query.val) 0 → Q.flags.val = Dns.be16 (wireOf query.val) 2 →
    asked.kind.val = q.qtype.val → asked.class.val = q.qclass.val →
    (m.opt? = none → Q.opt_present = false ∧ Q.opt = none) →
    (∀ o, m.opt? = some o → Q.opt_present = true ∧ ∃ op, Q.opt = some op ∧
      op.payload.val = o.udpPayloadSize.val ∧
      op.ttl.val / 2 ^ 16 % 256 = o.version.val ∧ (op.ttl.val / 2 ^ 15 % 2 == 1) = o.dnssecOk) →
    MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok s1 →
    len1.val = q.qname.flat.length →
    (∀ st0, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st0 → s1.length = st0.length) →
    Dns.Wire.At (wireOf (s1.val.take len1.val)) 0 q.qname.flat →
    responder.resolve.Server.follow MI (staged0 s t)
      (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on))
      ask = ok (.Ok .Done, self1, rp1) →
    Built MI self1 rp1 L → AllFrom (dataOf MI s).held L →
    rp1.rcode.val ≤ 6 ∧ ∀ addresses, ContentOk ((respOf config addresses).withData (dataOf MI s)) m
      (fullOf config.udp_payload Q rp1 q L) L (DnsResponderEchoed.isUdp on)

/-- What `follow` leaves of the server `s` and of the question `q` that it was asked: all that `finish` needs beside the records.
`opt` says whether the query had an OPT record. -/
structure Followed (MI : responder.Memory M Z R B O S X) (config : responder.Config) (s : responder.Server M Z R B O S X)
    (q : Dns.Question) (opt : Bool) (self1 : responder.Server M Z R B O S X) (rp1 : responder.write.Reply) : Prop where
  frame : DnsResponderBare.Frame MI s self1
  config_eq : self1.config = config
  truncate : self1.truncate = .AsNeeded
  opt_eq : rp1.opt = opt
  question : QStaged MI self1 rp1 q
  stage_max : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self1.arenas.stage = ok st → st.length + 65600 ≤ Usize.max
  rows_pos : ∀ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self1.arenas.sections = ok rows → 1 ≤ rows.length

open DnsResponderLookup in
/-- `follow` from the reply that echoes the question. -/
theorem followed (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s self1 : responder.Server M Z R B O S X} {q : Dns.Question} {opt : Bool}
    {asked : responder.read.Asked} {any : responder.write.AnyAnswer} {ask : responder.Ask} {t : S} {len1 : Usize}
    {s1 : Slice U8} {rp1 : responder.write.Reply} {r} (hg : DnsResponderStore.StoreGood MI config s) (hv : q.qname.Valid)
    (hkind : asked.kind.val = q.qtype.val) (hclass : asked.class.val = q.qclass.val)
    (ht : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok s1) (hlen1 : len1.val = q.qname.flat.length)
    (hl1 : ∀ st0, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st0 → s1.length = st0.length)
    (hat1 : Dns.Wire.At (wireOf (s1.val.take len1.val)) 0 q.qname.flat)
    (hfol : responder.resolve.Server.follow MI (staged0 s t) (echoReply opt responder.write.NOERROR len1 asked any) ask =
      ok (r, self1, rp1)) : Followed MI config s q opt self1 rp1 := by
  have hrd := DnsResponderUndecoded.store_ready MI config s hg
  obtain ⟨st0, hst0, hstl, hmax0⟩ := hrd.stage
  obtain ⟨rows, hrows⟩ := hrd.sections
  have hrows1 := hrd.rows_pos
  have hl1' := hl1 st0 hst0
  have hL0 : StageLen MI (staged0 s t) st0.length := by
    intro x hx; rw [ht, ok.injEq] at hx; subst hx; exact hl1'
  have hfl1 : q.qname.flat.length ≤ 255 := by rw [Dns.Wire.length_flat]; exact hv.2
  obtain ⟨hmv, -, -⟩ := follow_moves MI hlaw len1.val st0.length (staged0 s t)
    (echoReply opt responder.write.NOERROR len1 asked any)
    ask (by simp [echoReply, DnsBuild.reply]) hL0
    (rowsShort_staged MI s _ (storeGood_rowsShort MI hlaw hg)) (by simp only [echoReply, DnsBuild.reply]; omega) hfol
  have hcfg : self1.config = config := by
    obtain ⟨t', t2, hkeep7⟩ := hmv.keeps; have he := hkeep7.eq; rw [he]; exact hg.sizes.sameConfig
  have hqs : QStaged MI self1 rp1 q := by
    refine { echo := by rw [hmv.echo]; rfl, staged := fun st h => ?_ }
    obtain ⟨st', h', -, htk⟩ := hmv.keeps.stage ht
    rw [h, ok.injEq] at h'; subst h'
    refine {
      name_at := ?_, name_len := by rw [hmv.qname_len]; exact hlen1, valid := hv,
      qtype := by rw [hmv.qtype]; exact hkind.symm, qclass := by rw [hmv.qclass]; exact hclass.symm }
    apply at_take_mono hmv.staged
    rw [htk]; exact hat1
  have hmax1 : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self1.arenas.stage = ok st →
      st.length + 65600 ≤ Usize.max := by
    intro st h
    obtain ⟨st', h', hl', -⟩ := hmv.keeps.stage ht
    rw [h, ok.injEq] at h'; subst h'
    rw [hl', hl1']; exact hmax0
  have hrows1' : ∀ rs, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self1.arenas.sections = ok rs →
      1 ≤ rs.length := by
    intro rs h
    obtain ⟨t', t2, hkeep6⟩ := hmv.keeps; have he := hkeep6.eq; have hsec := hkeep6.kept.sections
    obtain ⟨rs', h', hl'⟩ := hsec rows hrows
    rw [he] at h; simp only at h; rw [h', ok.injEq] at h; subst h
    rw [hl']; exact hrows1 rows hrows
  have htr1 : self1.truncate = .AsNeeded := by
    obtain ⟨t', t2, hkeep7⟩ := hmv.keeps; have he := hkeep7.eq; rw [he]; exact hg.sizes.truncate_as_needed
  exact {
    frame := DnsResponderBare.Frame.trans (frame_staged MI s st0 s1 t hst0 ht hl1') hmv.keeps.frame, config_eq := hcfg
    truncate := htr1, opt_eq := hmv.opt, question := hqs, stage_max := hmax1, rows_pos := hrows1' }

open DnsResponderLookup in
/-- `DoneServes` from what every complete answer meets (`DoneContent`). -/
theorem doneServes_of_content (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (hc : DoneContent MI) : DoneServes MI (DnsResponderStore.StoreGood MI) := by
  intro config s on query out ask o s' out' m q Q asked t len1 s1 self1 rp1 hg hout hout' hql hd hqr hop hq1
    hver0 hxfr hcls hread hid hfl hkind hclass hn hs ht hlen1 hl1 hat1 hfol hroom hfin
  have hmax : query.val.length + 65600 ≤ Usize.max := by simpa [Slice.length] using hql
  have hv : q.qname.Valid := by
    obtain ⟨Q', evs, _hdr⟩ := DnsResponderBare.decoded_reads query hmax m hd hqr
    have hread' := _hdr.ok_eq; have hk := _hdr.kept; have hev := _hdr.events
    obtain ⟨_, _hfa⟩ := DnsResponderEcho.first_asked query m hd Q' evs hk hev q [] hq1
    have hv := _hfa.name_valid
    exact hv
  obtain ⟨hg0, hb0, hn0⟩ :=
    lookup_start MI hg hv ht hlen1 hl1 hat1 Q.opt.isSome asked (DnsResponderEchoed.anyOf on)
  obtain ⟨g1, d1, L, _hr8⟩ := follow_from_zones MI hlaw hg0 _ ask hb0 hn0 hfol; obtain ⟨hb1, hf1⟩ := _hr8
  obtain ⟨hrc6, hcont⟩ := hc config s on query ask m q Q asked t len1 s1 self1 rp1 L hg hd hqr hop hq1 hver0 hxfr hcls
    hread hid hfl hkind hclass hn hs ht hlen1 hl1 hat1 hfol hb1 hf1
  have after := followed MI hlaw hg hv hkind hclass ht hlen1 hl1 hat1 hfol
  have hcfg := after.config_eq
  have hcf0 := hcont (Slice.from ([] : List Address) (by simp))
  rw [← hcfg] at hcf0
  obtain ⟨room, hlim, len, _hr4⟩ := finish_of_built MI hlaw self1 after.truncate Q rp1 on q L hb1
    after.question hroom after.stage_max after.rows_pos (by omega) hcf0.fits hcf0.send hcf0.rules out hout hout'
  obtain ⟨self', out'', hfin', _hr5⟩ := _hr4; obtain ⟨hfr, hol, hsent⟩ := _hr5
  rw [hfin', ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at hfin
  obtain ⟨rfl, rfl, rfl⟩ := hfin
  refine ⟨DnsResponderBare.Frame.trans after.frame hfr, hol,
    fun addresses conn => ?_⟩
  have hcf : ContentOk ((respOf config addresses).withData (dataOf MI s)) m
      (fullOf self1.config.udp_payload Q rp1 q L) L (DnsResponderEchoed.isUdp on) := by rw [hcfg]; exact hcont addresses
  obtain ⟨hopq, hra, hsup⟩ := DnsResponderAnswerAll.resp_facts config addresses (dataOf MI s)
  have hp : ((respOf config addresses).withData (dataOf MI s)).udpPayload =
      min self1.config.udp_payload.val self1.config.udp_reply_bytes.val := by
    rw [hcfg]; rfl
  obtain ⟨l, hl, hlv⟩ := limit_eq on Q self1.config.udp_payload self1.config.udp_reply_bytes _ hp m conn
    (fun h => (hn h).2)
    (fun o h => by obtain ⟨_, op, hQo, _hr3⟩ := hs o h; obtain ⟨hpl, -⟩ := _hr3; exact ⟨op, hQo, hpl⟩)
  rw [hlim, ok.injEq] at hl; subst hl
  have hresp := responseTo_full query m hd hqr Q hid hfl q hq1 hver0 (fun h => (hn h).2)
    (fun o h => by obtain ⟨_, op, hQo, _hr2⟩ := hs o h; obtain ⟨-, -, hdo⟩ := _hr2; exact ⟨op, hQo, hdo⟩)
    self1.config.udp_payload rp1 after.opt_eq hrc6 L hcf.rules hcf.send
  obtain ⟨fb, r, htr, had⟩ := truncation_of_sent _ room.val len out'' m self1.config.udp_payload Q rp1 q L hresp hcf hsent
  rw [hlv] at htr
  have hlen : len.val ≤ out''.length := by
    have hw : Wrote len out'' (fullOf self1.config.udp_payload Q rp1 q L) ∨
        Wrote len out'' (DnsResponderTrunc.reply (hdrOf Q rp1) [q] L.an L.ns (optFor self1.config.udp_payload Q rp1) L.gl) ∨
        Wrote len out'' (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
            Dns.beBytes 2 (flagsAT Q.flags.val rp1.rcode.val rp1.aa true))) [q] [] []
            (optFor self1.config.udp_payload Q rp1) []) := by
      rcases hsent with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, -, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have key : ∀ msg, Wrote len out'' msg → len.val ≤ out''.length := by
      intro msg ⟨h1, h2⟩
      have := congrArg List.length h2
      rw [List.length_take, ← h1] at this
      simp [Slice.length] at this ⊢; omega
    rcases hw with h | h | h <;> exact key _ h
  refine ⟨hlen, fun src dst rs rd haddr htcp => ?_⟩
  refine DnsResponderServed.servedOk_decoded _ (tOf on conn) src dst rs rd (wireOf query.val) _ m
    (by rw [hopq]; exact hd) haddr htcp ⟨_, fb, r, ⟨htr, (fun _ h => by rw [had] at h; cases h), ?_⟩⟩
  have hminEq : ((tOf on conn == .udp) && ((respOf config addresses).withData (dataOf MI s)).minimalAnyOnUdp) =
      (DnsResponderEchoed.isUdp on) := by cases on <;> rfl
  exact fullOk_of_content _ hra rfl query m hd Q hid hfl hop q hq1 hxfr self1.config.udp_payload rp1 L (tOf on conn)
    (by rw [hminEq]; exact hcf)

/-! ## The responder's runs -/

/-- The contracts of the responder's calls, given that every complete answer of the zone lookup meets `ContentOk` (`DoneContent`). -/
def contracts_of_content (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) (hc : DoneContent MI) :
    AnswerContracts MI :=
  DnsResponderUndecoded.contracts_of_lookup MI
    (DnsResponderLookup.lookupServes_of_done MI _ hlaw (DnsResponderUndecoded.store_ready MI)
      (fun config s s' good frame => by
        obtain ⟨stage, sections, scratch, F⟩ := frame
        rw [F.eq]; exact good.frame MI stage sections scratch F.stage F.sections)
      (fun config s hg => DnsResponderLookup.storeGood_rowsShort MI hlaw hg)
      (missing_named MI hlaw) (doneServes_of_content MI hlaw hc))

end DnsResponderLookupDone

