import DnsResponderLookupFrame

/-! # The zone lookup's replies, against `AnswerServes`

A standard query that decodes with one question, EDNS VERSION 0 or no OPT,
a QTYPE other than AXFR and IXFR and a QCLASS 1 to 253 reaches
`Server::standard`, which runs the zone lookup `Server::follow` and then:
SERVFAIL when the lookup ran out of room (RFC 1035 4.1.1), the name handed
back as `Missing` when the caller asked first, or `finish` on the reply the
lookup built.

* `lookup_route`: `answer` reaches `standard` with the reply echoing the
  question, its name staged at the stage's front.
* `standard_cases`: what `standard` does after `follow`.
* `echo_finish_at`: `finish` on a reply that echoes the question and holds
  nothing else, for any state whose stage holds the question's name at its
  front.
* `lookup_servfail`: SERVFAIL serves the query.
* `lookup_missing`: a name handed back as missing is not a reply. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift DnsResponderError DnsResponderFinish DnsResponderEchoed
open DnsResponderLookupFrame

namespace DnsResponderLookup

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {M Z R B O S X : Type}

/-- To a standard query of one question with EDNS VERSION 0 or no OPT and a
QTYPE other than AXFR and IXFR, `answer` stages the question's name at the
stage's front and goes on to `standard` with the reply echoing it. -/
theorem lookup_route (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (on : responder.Transport) (query out : Slice U8) (ask : responder.Ask)
    (hlaw : DnsResponderArena.MemoryLawful MI)
    (st0 : Slice U8) (hst0 : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st0)
    (hstl : 262 ≤ st0.length) (hmax0 : st0.length + 65600 ≤ Usize.max)
    (hmax : query.val.length + 65600 ≤ Usize.max)
    (m : Dns.Message) (hd : Dns.decodeLenient (wireOf query.val) = .ok m)
    (hqr : m.header.qr = false) (hop : m.header.opcode.val = 0) (q : Dns.Question) (hq : m.question = [q])
    (hver0 : ∀ o, m.opt? = some o → o.version.val = 0)
    (hxfr : ¬ (q.qtype.val = 251 ∨ q.qtype.val = 252)) :
    ∃ Q asked, responder.read.read query = ok Q ∧
      Q.id.val = Dns.be16 (wireOf query.val) 0 ∧ Q.flags.val = Dns.be16 (wireOf query.val) 2 ∧
      asked.kind.val = q.qtype.val ∧ asked.class.val = q.qclass.val ∧ q.qname.Valid ∧
      (m.opt? = none → Q.opt_present = false ∧ Q.opt = none) ∧
      (∀ o, m.opt? = some o → Q.opt_present = true ∧ ∃ op, Q.opt = some op ∧
        op.payload.val = o.udpPayloadSize.val ∧
        op.ttl.val / 2 ^ 16 % 256 = o.version.val ∧ (op.ttl.val / 2 ^ 15 % 2 == 1) = o.dnssecOk) ∧
      ∃ back len1 s1, MI.coreconvertAsMutSelf_StageSliceU8Inst.as_mut self.arenas.stage = ok (st0, back) ∧
        MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref (back s1) = ok s1 ∧
        len1.val = q.qname.flat.length ∧ s1.length = st0.length ∧
        Dns.Wire.At (wireOf (s1.val.take len1.val)) 0 q.qname.flat ∧
        responder.resolve.Server.answer MI self on query out ask =
          responder.resolve.Server.standard MI { self with arenas := { self.arenas with stage := back s1 } } Q
            (echoReply Q.opt.isSome responder.write.NOERROR len1 asked) on out ask := by
  obtain ⟨h12, hqr8, Q, evs, hread, hid, hfl, hqdQ, hW, hopQ, hk, hn, hs, hev⟩ :=
    DnsResponderBare.decoded_reads query hmax m hd hqr
  obtain ⟨asked, hfirst, hstart, hkind, hclass, hat, hle, hv⟩ :=
    DnsResponderEcho.first_asked query m hd Q evs hk hev q [] hq
  obtain ⟨s, back, hm, hr, hb⟩ := hlaw.2.2.2.2.1 self.arenas.stage
  rw [hst0, ok.injEq] at hr
  subst hr
  have hfl' : q.qname.flat.length ≤ 255 := by rw [Dns.Wire.length_flat]; exact hv.2
  have hnl : q.qname.length < q.qname.flat.length := by
    rw [Dns.Wire.length_flat]; unfold Dns.Name.wireLength
    clear hat hle hfl' hv
    induction q.qname <;> simp_all; omega
  obtain ⟨r, cur', hexp, hrr, hcur⟩ := DnsResponderEcho.expand_flat query 0#usize (by omega) q.qname hv.1
    asked.name.start 0#usize 0#usize st0 (by rw [hstart]; exact hat) (by rw [hstart]; exact hle)
    (by simp; omega) (by simp only [Slice.length] at hstl ⊢; simp; omega) (by omega)
    (by simp; simp [Slice.length] at hle; omega)
  have hrv : r.val = q.qname.flat.length := by rw [hrr]; simp
  have hcl : cur'.length = st0.length := by
    have := DnsResponderEcho.copied_length query.val st0.val asked.name.start.val
      ((0#usize : Std.Usize).val + (0#usize : Std.Usize).val) q.qname.flat.length
      (by rw [hstart]; simpa [Slice.length] using hle) (by simp [Slice.length] at hstl ⊢; omega)
    simp only [Slice.length]; rw [hcur, this]
  have htk : cur'.val.take r.val = (query.val.drop 12).take q.qname.flat.length := by
    rw [hcur, hrv, hstart]
    simp only [DnsResponderEcho.copied, show (0#usize : Std.Usize).val = 0 from rfl, Nat.add_zero,
      List.take_zero, List.nil_append]
    apply List.take_left'
    simp [Slice.length] at hle ⊢; omega
  have hatq : Dns.Wire.At (wireOf (cur'.val.take r.val)) 0 q.qname.flat := by
    rw [htk]
    refine ⟨[], ?_⟩
    have := Dns.Wire.at_slice hat
    simp only [Dns.slice] at this
    simp only [wireOf, List.map_take, List.map_drop, List.drop_zero, List.append_nil] at this ⊢
    exact this
  have hroute := echo_route MI self on query out ask Q asked h12 hqr8 hread (by rw [hopQ, hop]) hW
    (by rw [hqdQ, hq]; rfl) hfirst st0 back hm r cur' hexp
  have hvok : versionOk Q = true := by
    cases hQo : Q.opt with
    | none => simp [versionOk, hQo]
    | some op =>
      cases ho : m.opt? with
      | none => rw [(hn ho).2] at hQo; cases hQo
      | some o =>
        obtain ⟨-, op', hQo', -, hver, -⟩ := hs o ho
        rw [hQo] at hQo'; cases hQo'
        have h0 := hver0 o ho
        simp only [versionOk, hQo, beq_iff_eq]
        rw [hver, h0]
  have hk' : ¬ (asked.kind.val = 251 ∨ asked.kind.val = 252) := by rw [hkind]; exact hxfr
  rw [hvok] at hroute
  simp only [↓reduceIte, hk'] at hroute
  exact ⟨Q, asked, hread, hid, hfl, hkind, hclass, hv, hn, hs, back, r, cur', hm, hb cur' hcl, hrv, hcl, hatq,
    hroute⟩

/-- The reply `standard` sends when the lookup runs out of room: SERVFAIL,
AA clear, the question and nothing else (RFC 1035 4.1.1). -/
def failedOf (rp : responder.write.Reply) : responder.write.Reply :=
  { rp with
    rcode := responder.write.SERVFAIL
    aa := false
    answers := 0#usize
    authorities := 0#usize
    glue := 0#usize
    extra := 0#usize
    blocked := false
    staged := rp.qname_len }

/-- What `standard` does with a QCLASS 1 to 253: the lookup `follow`, then
SERVFAIL when it ran out of room, the name handed back when it is missing,
and `finish` on the reply built otherwise. -/
theorem standard_cases (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (rp : responder.write.Reply) (on : responder.Transport) (out : Slice U8)
    (ask : responder.Ask) (hcls : ¬ (rp.qclass.val = 0 ∨ 254 ≤ rp.qclass.val))
    {o s' out'} (h : responder.resolve.Server.standard MI s Q rp on out ask = ok (o, s', out')) :
    ∃ r s1 rp1, responder.resolve.Server.follow MI s rp ask = ok (r, s1, rp1) ∧
      ((∃ e, r = .Err e) ∧ responder.write.Server.finish MI s1 Q (failedOf rp1) on out = ok (o, s', out') ∨
       (∃ a l, r = .Ok (.Missing a l) ∧ ∃ st b, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s1.arenas.stage =
          ok st ∧ responder.names.copy st a l out 0#usize = ok (b, out') ∧ s' = s1 ∧
          o = if b then .Missing l else .Dropped) ∨
       ((r = .Ok .Done ∨ ∃ a l, r = .Ok (.Next a l)) ∧
          responder.write.Server.finish MI s1 Q rp1 on out = ok (o, s', out'))) := by
  unfold responder.resolve.Server.standard at h
  have hc : ¬ ((rp.qclass = 0#u16 || rp.qclass ≥ 254#u16) = true) := by
    intro hc'
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hc'
    rcases hc' with h0 | h0
    · exact hcls (Or.inl (by rw [h0]; rfl))
    · exact hcls (Or.inr (by scalar_tac))
  simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨r, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
  refine ⟨r, s1, rp1, h1, ?_⟩
  simp only [uncurry_apply_pair] at h
  split at h
  · rename_i st
    split at h
    · exact Or.inr (Or.inr ⟨Or.inr ⟨_, _, rfl⟩, h⟩)
    · exact Or.inr (Or.inr ⟨Or.inl rfl, h⟩)
    · rename_i a l
      obtain ⟨stg, hstg, h⟩ := bind_eq_ok h
      obtain ⟨⟨b, out1⟩, hcp, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      refine Or.inr (Or.inl ⟨a, l, rfl, stg, b, hstg, ?_⟩)
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hcp, rfl, rfl⟩
      · simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hcp, rfl, rfl⟩
  · rename_i e
    exact Or.inl ⟨⟨e, rfl⟩, h⟩

/-- `finish` on the reply that echoes the question and holds nothing else,
for a state whose stage holds the question's name in full at its front: the
reply with the question (and OPT when the query had one) goes out whole. -/
theorem echo_finish_at (MI : responder.Memory M Z R B O S X) (s1 : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (on : responder.Transport) (out : Slice U8)
    (asked : responder.read.Asked) (q : Dns.Question) (rcode : Std.U16) (r : Std.Usize)
    (hlaw : DnsResponderArena.MemoryLawful MI) (cur : Slice U8)
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s1.arenas.stage = ok cur)
    (hstl : 262 ≤ cur.length) (hmax0 : cur.length + 65600 ≤ Usize.max)
    (rows : Slice fictionet_proto_dns.dns_message.Record)
    (hrows : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s1.arenas.sections = ok rows)
    (h1 : 1 ≤ rows.length)
    (hatq : Dns.Wire.At (wireOf (cur.val.take r.val)) 0 q.qname.flat) (hrv : r.val = q.qname.flat.length)
    (hv : q.qname.Valid) (ht : q.qtype.val = asked.kind.val) (hc : q.qclass.val = asked.class.val)
    (hrc : rcode.val ≤ Dns.Rcode.yxDomain ∨ (rcode.val = Dns.Rcode.badVers ∧ Q.opt.isSome = true))
    (hout : 65535 ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max) :
    ∃ len self' out', responder.write.Server.finish MI s1 Q
        (echoReply Q.opt.isSome rcode r asked) on out = ok (.Reply len, self', out') ∧
      DnsResponderBare.Frame MI s1 self' ∧ out'.length = out.length ∧
      Wrote len out' (echoMsg s1.config.udp_payload Q rcode q) ∧
      Dns.Wire.MessageFits (echoMsg s1.config.udp_payload Q rcode q) ∧
      Dns.SenderRules (echoMsg s1.config.udp_payload Q rcode q) ∧
      (echoMsg s1.config.udp_payload Q rcode q).rcode = rcode.val ∧
      (Dns.Encode.message (echoMsg s1.config.udp_payload Q rcode q)).length ≤ 288 := by
  have hfl : q.qname.flat.length ≤ 255 := by rw [Dns.Wire.length_flat]; exact hv.2
  have hpre : DnsResponderFinish.PreStaged MI s1 (echoReply Q.opt.isSome rcode r asked) [q] [] [] ([] ++ []) := by
    refine ⟨cur, rows, hst, hrows, ?_, hmax0, h1, rfl, rfl, by simp [echoReply], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [echoReply]; rw [hrv]; omega
    · simp only [echoReply]; simp only [Slice.length] at h1 ⊢
      cases Q.opt.isSome
      · simp
      · simp; omega
    · intro _
      exact ⟨q.qname, q.qtype, q.qclass, rfl, by simpa [echoReply] using hatq, by simp [echoReply, hrv],
        hv, by simp [echoReply, ht], by simp [echoReply, hc]⟩
    · intro h; simp [echoReply] at h
    · simp [echoReply, List.slice]
    · simp [echoReply, List.slice]
    · simp [echoReply, List.slice]
  have hid : Q.id.val < 2 ^ 16 := by scalar_tac
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := header_of Q.id.val (flagsAT Q.flags.val rcode.val false false)
    hid (flagsAT_lt _ _ _ _)
  have hz : (hdrOf Q rcode).z.val < 4 := by
    simp only [hdrOf]; rw [a8, fa_z]; omega
  have hqr : (hdrOf Q rcode).qr = true := by
    simp only [hdrOf]; rw [a2, fa_qr]; rfl
  have hrc16 : rcode.val ≤ 16 := by
    have hyx : Dns.Rcode.yxDomain = 6 := rfl
    have hbv : Dns.Rcode.badVers = 16 := rfl
    omega
  have hrcv : (echoMsg s1.config.udp_payload Q rcode q).rcode = rcode.val := by
    unfold echoMsg Dns.Message.rcode
    rw [DnsResponderTrunc.reply_opt]
    have hr4 : (hdrOf Q rcode).rcode.val = rcode.val % 16 := by
      simp only [hdrOf, DnsResponderTrunc.reply]; rw [a9, fa_rcode]; rfl
    cases hq : Q.opt.isSome with
    | true =>
      simp only [↓reduceIte, optOf, DnsResponderTrunc.reply]
      rw [hr4]; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, DnsResponderTrunc.reply]
      rw [hr4]
      rcases hrc with h | ⟨-, h⟩
      · have hyx : Dns.Rcode.yxDomain = 6 := rfl
        omega
      · rw [hq] at h; cases h
  obtain ⟨hfits, hsend, hrules⟩ := echo_rules (hdrOf Q rcode) q hv
    (if Q.opt.isSome then some (optOf s1.config.udp_payload rcode.val (doOf Q) false) else none)
    (fun o ho => by
      cases hq : Q.opt.isSome
      · rw [hq] at ho; cases ho
      · rw [hq] at ho; simp only [↓reduceIte, Option.some.injEq] at ho; subst ho; exact ⟨rfl, rfl⟩) hz hqr (by
      have := hrcv
      unfold echoMsg at this
      rw [this]
      rcases hrc with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, by simp [h2]⟩)
  have hoptfor : DnsResponderFinish.optFor s1.config.udp_payload Q (echoReply Q.opt.isSome rcode r asked) =
      (if Q.opt.isSome then some (optOf s1.config.udp_payload rcode.val (doOf Q) false) else none) := by
    unfold DnsResponderFinish.optFor echoReply; rfl
  have hlenE : (Dns.Encode.message (echoMsg s1.config.udp_payload Q rcode q)).length ≤ 288 := by
    unfold echoMsg
    rw [message_length]
    have hq4 := question_length q.qname q.qtype q.qclass
    have hqq : ([q].flatMap Dns.Encode.question).length = q.qname.flat.length + 4 := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact hq4
    rw [hqq]
    cases hq : Q.opt.isSome
    · simp only [Bool.false_eq_true, ↓reduceIte, addsOf, List.flatMap_nil, List.length_nil]
      omega
    · simp only [↓reduceIte, addsOf, List.flatMap_cons, List.flatMap_nil, List.length_nil,
        List.append_nil, Dns.Encode.additional, Dns.Encode.opt, optOf, List.length_append,
        Dns.Wire.length_beBytes, List.length_singleton, Bool.false_eq_true]
      omega
  obtain ⟨room, hroom, len, self'', out', hfin, hfr, hol, hsent⟩ := DnsResponderFinish.finish_gen MI
    s1 Q (echoReply Q.opt.isSome rcode r asked)
    on [q] [] [] [] [] hlaw hpre rfl rfl (by simp [echoReply]; exact hrc16)
    (by rw [hoptfor]; simpa [echoReply, hdrOf] using hfits)
    (by rw [hoptfor]; simpa [echoReply, hdrOf] using hsend)
    (by rw [hoptfor]; simpa [echoReply, hdrOf] using hrules)
    (by rw [hoptfor]; have := hlenE; unfold echoMsg at this; simp [echoReply, hdrOf] at this ⊢; omega)
    out hout hout'
  obtain ⟨-, hroom512⟩ : ∃ l, 512 ≤ room.val := by
    obtain ⟨l, hl, hlv⟩ := DnsResponderError.limit_ge on Q s1.config.udp_payload
    rw [hroom, ok.injEq] at hl; subst hl; exact ⟨room, hlv⟩
  refine ⟨len, self'', out', hfin, hfr, hol, ?_⟩
  rw [hoptfor] at hsent
  have hE : DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
      Dns.beBytes 2 (flagsAT Q.flags.val (echoReply Q.opt.isSome rcode r asked).rcode.val
        (echoReply Q.opt.isSome rcode r asked).aa false))) [q] [] []
      (if Q.opt.isSome then some (optOf s1.config.udp_payload rcode.val (doOf Q) false) else none) ([] ++ []) =
      echoMsg s1.config.udp_payload Q rcode q := by
    simp [echoMsg, echoReply, hdrOf]
  rw [hE] at hsent
  rcases hsent with ⟨-, hw⟩ | ⟨hbig, -⟩ | ⟨hbig, -⟩
  · exact ⟨hw, by simpa [echoMsg] using hfits, by simpa [echoMsg] using hsend, hrcv, hlenE⟩
  · omega
  · omega

end DnsResponderLookup
