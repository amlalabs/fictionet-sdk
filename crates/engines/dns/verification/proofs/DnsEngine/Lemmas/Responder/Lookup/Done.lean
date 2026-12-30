import DnsEngine.Lemmas.Responder.Lookup
import DnsEngine.Lemmas.Responder.Lookup.Start
import DnsEngine.Lemmas.Responder.Undecoded
import DnsEngine.Lemmas.Responder.RunFields
import DnsEngine.Lemmas.Responder.MessageFields
import DnsEngine.Lemmas.Responder.Decode
import DnsEngine.Lemmas.Responder.Error.Header
import DnsEngine.Lemmas.Responder.Error.Message
import DnsEngine.Lemmas.Responder.Names.Limit
import DnsEngine.Lemmas.Responder.Finish.Opt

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
open DnsEffect.Responder.Store (DataClass)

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

theorem full_aa (payload : Std.U16) (Q : responder.read.Query) (rp : responder.write.Reply) (q : Dns.Question) (L : Secs) :
    (fullOf payload Q rp q L).header.aa = rp.aa := by
  have header := DnsResponderError.header_of Q.id.val (flagsAT Q.flags.val rp.rcode.val rp.aa false) (by scalar_tac) (flagsAT_lt _ _ _ _)
  exact header.aa.trans (by rw [fa_aa]; cases rp.aa <;> rfl)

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
  addrs : Dns.AdditionalAddresses (Dns.UsableData p.zones p.held) M ∧
    Dns.AdditionalLocal (Dns.UsableData p.zones p.held) M
  zones : ∀ z ∈ p.zones, Dns.Run.ServedZoneRules p.zones m M z minimalAny
  extraNotGlue : ∀ r ∈ L.ex, ¬ Dns.InDomainGlue m M r
  extraSep : ∀ r ∈ L.ex, ∀ x ∈ L.an ++ L.ns ++ L.gl, ¬ Dns.SameRRSet x r
  auth : ∀ r ∈ L.ns, Dns.AuthorityRequired m M r
  glue : ∀ r ∈ L.gl, Dns.InDomainGlue m M r
  loop : Dns.CnameLoopSignalledRecommended m M
  tells : OnlyTells p m M

/-- An address of a name server is there for its NS record. -/
theorem ContentOk.referral {p : Dns.Run.Responder} {m : Dns.Message} {payload : Std.U16} {Q : responder.read.Query} {rp : responder.write.Reply}
    {q : Dns.Question} {L : Secs} {minimalAny : Bool} (is : ContentOk p m (fullOf payload Q rp q L) L minimalAny) (none_ : L.ns = []) : L.gl = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun r mem => by
    obtain ⟨-, x, inAuthority, -⟩ := is.glue r mem
    rw [fullOf, DnsResponderTrunc.reply, none_] at inAuthority
    cases inAuthority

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

/-- The reply that is chosen is a `Truncation` of the full reply at the channel's size: the full reply when it fits, else the reply without the
other addresses, else the header, question and OPT with TC set (RFC 1035 4.2.1, RFC 2181 9, RFC 6891 7). -/
theorem truncation_of_chosen (p : Dns.Run.Responder) {room : Nat} (m : Dns.Message) (payload : Std.U16) (Q : responder.read.Query)
    (rp : responder.write.Reply) (q : Dns.Question) (L : Secs) {minimalAny : Bool} (hresp : Dns.ResponseTo m (fullOf payload Q rp q L))
    (hc : ContentOk p m (fullOf payload Q rp q L) L minimalAny) (enough : 512 ≤ room) {sent : Dns.Message}
    (chosen : Chosen room (fullOf payload Q rp q L) (messageOf payload Q rp [q] L.an L.ns L.gl) (truncatedOf payload Q rp [q]) sent) :
    ∃ fb, Dns.Truncation room m (fullOf payload Q rp q L) fb sent (Dns.Encode.message sent) ∧ sent.header.ad = false := by
  obtain ⟨htc, had⟩ := hdr_tc_ad Q rp
  have mini : truncatedOf payload Q rp [q] = DnsResponderTrunc.reply { hdrOf Q rp with tc := true } [q] [] [] (optFor payload Q rp) [] := by
    rw [truncatedOf, replyHeader_tc _ _ true]; rfl
  have few := (truncated_short (Q := Q) (rp := rp) payload (qs := [q]) le_rfl hc.fits.1).trans enough
  rw [mini] at chosen few
  cases chosen with
  | whole fits => exact ⟨_, DnsResponderTrunc.truncation_whole_reply room m _ hresp htc hc.fits fits, had⟩
  | required over fits =>
    exact ⟨_, DnsResponderTrunc.truncation_partial room m _ [q] L.an L.ns _ L.gl L.ex hresp htc hc.fits over fits hc.extraNotGlue hc.extraSep, had⟩
  | truncated over partOver =>
    exact ⟨_, DnsResponderTrunc.truncation_minimal room m _ [q] L.an L.ns _ L.gl L.ex hresp htc hc.fits over partOver few hc.auth hc.glue
      hc.extraNotGlue, had⟩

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

/-- `finish` can send a complete answer. -/
theorem sendable_of_built {MI : responder.Memory M Z R B O S X} (hlaw : DnsResponderArena.MemoryLawful MI) {self : responder.Server M Z R B O S X}
    {Q : responder.read.Query} {rp : responder.write.Reply} {q : Dns.Question} {L : Secs} (built : Built MI self rp L) (hqs : QStaged MI self rp q)
    (hroom : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st → rp.opt = true → rp.staged.val + 7 ≤ st.length)
    (hmax : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st → st.length + 65600 ≤ Usize.max)
    (hrows1 : ∀ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows → 1 ≤ rows.length)
    (hrc : rp.rcode.val ≤ 6) (referral : L.ns = [] → L.gl = []) (fits : Dns.Wire.MessageFits (fullOf self.config.udp_payload Q rp q L))
    (rules : Dns.SenderRules (fullOf self.config.udp_payload Q rp q L)) (sets : Dns.ResponseRRSetRules (fullOf self.config.udp_payload Q rp q L)) :
    Sendable MI self Q rp [q] L.an L.ns L.gl L.ex := by
  obtain ⟨st, rows, is⟩ := built
  have asked := hqs.staged st is.stage_ref
  have fit := is.sections_fit
  refine sendable_of_pre hlaw ⟨st, rows, {
    stage_ref := is.stage_ref, sections_ref := is.sections_ref, staged_le := is.staged_le, staged_room := hroom st is.stage_ref
    stage_max := hmax st is.stage_ref, sections_pos := hrows1 rows is.sections_ref, answers_len := is.answers_len
    authorities_len := is.authorities_len, additional_len := by rw [List.length_append, is.glue_len, is.extra_len], sections_fit := fit
    echo_true := fun _ => ⟨_, _, _, rfl, asked.name_at, asked.name_len, asked.valid, asked.qtype, asked.qclass⟩
    echo_false := fun echo => by simp [hqs.echo] at echo
    answers_flat := is.answers_flat, authorities_flat := is.authorities_flat
    additional_flat := ?_ }⟩ is.glue_len is.extra_len referral (.inl hrc) fits rules sets
  show List.Forall₂ _ (rows.val.slice (_ + optN rp) (_ + optN rp + _ + _)) _
  rw [slice_append _ _ (rp.answers.val + rp.authorities.val + optN rp + rp.glue.val) _ (by omega) (by omega)]
  exact forall₂_append' is.glue_flat is.extra_flat

/-! ## `DoneServes` -/

open DnsResponderLookup in
/-- A complete answer of the zone lookup: `Server::follow` completes an answer to a standard query from the reply that echoes its question, and the
rows of the reply stand for RRs `L` of the zones held. -/
structure DoneGiven (MI : responder.Memory M Z R B O S X) (config : responder.Config)
    (s : responder.Server M Z R B O S X) (on : responder.Transport) (query : Slice U8)
    (ask : responder.Ask) (m : Dns.Message)
    (q : Dns.Question) (Q : responder.read.Query) (asked : responder.read.Asked) (t : S) (len1 : Usize)
    (s1 : Slice U8) (self1 : responder.Server M Z R B O S X) (rp1 : responder.write.Reply) (L : Secs) :
    Prop extends QuestionTaken MI config s query m q Q asked t len1 s1 where
  not_xfr : ¬ (q.qtype.val = 251 ∨ q.qtype.val = 252)
  class_ok : DataClass q.qclass.val
  follow_ok : responder.resolve.Server.follow MI (staged0 s t)
    (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on))
    ask = ok (.Ok .Done, self1, rp1)
  built : Built MI self1 rp1 L
  all_from : AllFrom (dataOf MI s).held L

/-- What every complete answer of the zone lookup must meet: its RCODE is one the lookup gives (at most YXDOMAIN) and its full reply meets
`ContentOk`. -/
def DoneContent (MI : responder.Memory M Z R B O S X) : Prop :=
  ∀ {config s on query ask m q Q asked t len1 s1 self1 rp1 L}, DoneGiven MI config s on query ask m q Q asked t len1 s1 self1 rp1 L →
    rp1.rcode.val ≤ 6 ∧ ∀ addresses, ContentOk ((respOf config addresses).withData (dataOf MI s)) m
      (fullOf config.udp_payload Q rp1 q L) L (DnsResponderEchoed.isUdp on)

/-- What `follow` leaves of the server `s` and of the question `q` that it was asked: all that `finish` needs beside the records.
`opt` says whether the query had an OPT record. -/
structure Followed (MI : responder.Memory M Z R B O S X) (config : responder.Config) (s : responder.Server M Z R B O S X)
    (q : Dns.Question) (opt : Bool) (self1 : responder.Server M Z R B O S X) (rp1 : responder.write.Reply) : Prop where
  frame : DnsResponderBare.Frame MI s self1
  config_eq : self1.config = config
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
  exact {
    frame := DnsResponderBare.Frame.trans (frame_staged MI s st0 s1 t hst0 ht hl1') hmv.keeps.frame, config_eq := hcfg
    opt_eq := hmv.opt, question := hqs, stage_max := hmax1, rows_pos := hrows1' }

open DnsResponderLookup in
/-- `DoneServes` from what every complete answer meets (`DoneContent`). -/
theorem doneServes_of_content (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (hc : DoneContent MI) : DoneServes MI (DnsResponderStore.StoreGood MI) := by
  intro config s on query out ask m q Q asked t len1 s1 self1 rp1 hg hout hout' hql hd hqr hop hq1
    hver0 hxfr hcls hread hid hfl hkind hclass hn hs ht hlen1 hl1 hat1 hfol hroom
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
  obtain ⟨hrc6, hcont⟩ := hc {
    good := hg, decode := hd, qr_false := hqr, opcode_zero := hop, question_eq := hq1, opt_version_zero := hver0, not_xfr := hxfr
    class_ok := hcls, read_ok := hread, id_eq := hid, flags_eq := hfl, kind_eq := hkind, class_eq := hclass, opt_none := hn, opt_some := hs
    stage_ref := ht, qname_len := hlen1, stage_len_eq := hl1, qname_at := hat1, follow_ok := hfol, built := hb1, all_from := hf1 }
  have after := followed MI hlaw hg hv hkind hclass ht hlen1 hl1 hat1 hfol
  have hcfg := after.config_eq
  have hcf0 := hcont (Slice.from ([] : List Address) (by simp))
  rw [← hcfg] at hcf0
  obtain ⟨room, sent, hlim, enough, chosen, -, sends⟩ := (sendable_of_built hlaw hb1 after.question hroom after.stage_max after.rows_pos
    hrc6 hcf0.referral hcf0.fits hcf0.send hcf0.rules).as_needed hlaw on
  obtain ⟨_, self', out'', hfin', said, whole⟩ := sends hout'
  obtain ⟨len, rfl⟩ := whole hout
  cases said with | whole wrote =>
  have writes := DnsResponderWrites.finish_writes hlaw hfin'
  refine ⟨_, _, _, hfin', DnsResponderBare.Frame.trans after.frame writes.frame, writes.length,
    fun addresses conn => ⟨wrote.length_le, ?_⟩⟩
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
  obtain ⟨fb, htr, had⟩ := truncation_of_chosen _ m self1.config.udp_payload Q rp1 q L hresp hcf enough chosen
  rw [hlv, ← wrote.octets] at htr
  have uncut := chosen.eq_whole
  rw [hlv] at uncut
  have hdw : Dns.decodeWith ((respOf config addresses).withData (dataOf MI s)).opq (wireOf query.val) = .ok m := by rw [hopq]; exact hd
  refine ⟨fun _ read => (nomatch hdw.symm.trans read), fun m' read => ?_⟩
  obtain rfl := Except.ok.inj (hdw.symm.trans read)
  refine ⟨_, sent, { rules := ?_, tells := hcf.tells, cut := ⟨fb, htr⟩, uncut }, had⟩
  have hminEq : ((tOf on conn == .udp) && ((respOf config addresses).withData (dataOf MI s)).minimalAnyOnUdp) =
      (DnsResponderEchoed.isUdp on) := by cases on <;> rfl
  exact fullOk_of_content _ hra rfl query m hd Q hid hfl hop q hq1 hxfr self1.config.udp_payload rp1 L (tOf on conn)
    (by rw [hminEq]; exact hcf)

/-! ## The responder's runs -/

/-- The contracts of the responder's calls, given that the zone lookup returns (`FollowReturns`) and that every complete answer of it meets
`ContentOk` (`DoneContent`). -/
def contracts_of_content (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (follows : DnsResponderLookup.FollowReturns MI (DnsResponderStore.StoreGood MI)) (hc : DoneContent MI) :
    AnswerContracts MI :=
  DnsResponderUndecoded.contracts_of_lookup MI
    (DnsResponderLookup.lookupServes_of_done MI _ hlaw (DnsResponderUndecoded.store_ready MI)
      (fun _ _ _ good frame => frame.good good)
      (fun _ _ hg => DnsResponderLookup.storeGood_rowsShort MI hlaw hg)
      follows (missing_named MI hlaw) (doneServes_of_content MI hlaw hc))

end DnsResponderLookupDone

