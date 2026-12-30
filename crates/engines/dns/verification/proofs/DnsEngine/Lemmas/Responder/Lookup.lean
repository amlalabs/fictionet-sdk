import DnsEngine.Lemmas.Responder.AnswerAll
import DnsEngine.Lemmas.Responder.Lookup.Frame.Follow
import DnsEngine.Effect.Responder.Write.Rcodes
import DnsEngine.Effect.Responder.Resolve.Standard
import DnsEngine.Effect.Responder.Resolve.OptRoom
import DnsEngine.Lemmas.Responder.Error.Header
import DnsEngine.Lemmas.Responder.Error.Message
import DnsEngine.Lemmas.Responder.Names.Limit

/-! # The zone lookup's replies, against `AnswerServes`

A standard query that decodes with one question, EDNS VERSION 0 or no OPT,
a QTYPE other than AXFR and IXFR and a QCLASS 1 to 253 reaches
`Server::standard`, which runs the zone lookup `Server::follow` and then:
SERVFAIL when the lookup ran out of room (RFC 1035 4.1.1), the name handed
back as `Missing` when the caller asked first, or `finish` on the reply the
lookup built.

* `lookup_route`: `answer` reaches `standard` with the reply echoing the
  question, its name staged at the stage's front.
* `after_follow`: what `standard` does after `follow`.
* `echo_finish_at`: `finish` on a reply that echoes the question and holds
  nothing else, for any state whose stage holds the question's name at its
  front.
* `FollowReturns`, `DoneServes`, `MissingNamed`: the lookup returns, and the
  cases of a finished reply and of a name handed back as missing.
* `lookupServes_of_done`: the lookup serves the query, given those three. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift DnsResponderError DnsResponderFinish DnsResponderEchoed
open DnsResponderLookupFrame

namespace DnsResponderLookup


variable {M Z R B O S X : Type}

/-- The name of the first question is expanded to the front of the stage. -/
theorem asked_staged {query st0 : Slice U8} {Q : responder.read.Query} {q : Dns.Question} {asked : responder.read.Asked}
    (first : DnsResponderEcho.FirstAskedAt query Q q asked) (hstl : 262 ≤ st0.length) (hmax0 : st0.length + 65600 ≤ Usize.max)
    (hmax : query.val.length + 65600 ≤ Usize.max) :
    ∃ len1 s1, responder.read.expand query asked.name.start st0 0#usize = ok (some len1, s1) ∧ len1.val = q.qname.flat.length ∧
      s1.length = st0.length ∧ Dns.Wire.At (wireOf (s1.val.take len1.val)) 0 q.qname.flat := by
  have hstart := first.start_12; have hat := first.name_at; have hle := first.name_fits; have hv := first.name_valid
  have hfl' : q.qname.flat.length ≤ 255 := by rw [Dns.Wire.length_flat]; exact hv.2
  have hnl : q.qname.length < q.qname.flat.length := by
    rw [Dns.Wire.length_flat]; unfold Dns.Name.wireLength
    clear hat hle hfl' hv
    induction q.qname <;> simp_all; omega
  obtain ⟨r, cur', hwalk, _hr10⟩ := DnsResponderEcho.expand_flat query 0#usize (by omega) q.qname hv.1
    asked.name.start 0#usize 0#usize st0 (by rw [hstart]; exact hat) (by rw [hstart]; exact hle)
    (by simp; omega) (by simp only [Slice.length] at hstl ⊢; simp; omega) (by omega)
    (by simp; simp [Slice.length] at hle; omega)
  obtain ⟨hrr, hcur⟩ := _hr10
  have hexp : responder.read.expand query asked.name.start st0 0#usize = ok (some r, cur') :=
    (DnsEffect.Responder.Read.expand_effect query asked.name.start st0 0#usize (some r, cur')).mpr
      ⟨by simp only [Slice.length] at *; omega, hwalk⟩
  have hrv : r.val = q.qname.flat.length := by rw [hrr]; simp
  have hcl : cur'.length = st0.length := by
    have := DnsEffect.Responder.Names.copied_length query.val st0.val asked.name.start.val
      ((0#usize : Std.Usize).val + (0#usize : Std.Usize).val) q.qname.flat.length
      (by rw [hstart]; simpa [Slice.length] using hle) (by simp [Slice.length] at hstl ⊢; omega)
    simp only [Slice.length]; rw [hcur, this]
  have htk : cur'.val.take r.val = (query.val.drop 12).take q.qname.flat.length := by
    rw [hcur, hrv, hstart]
    simp only [DnsEffect.Responder.Names.copied, show (0#usize : Std.Usize).val = 0 from rfl, Nat.add_zero,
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
  exact ⟨r, cur', hexp, hrv, hcl, hatq⟩

/-- To a standard query of one question with EDNS VERSION 0 or no OPT and a
QTYPE other than AXFR and IXFR, `answer` stages the question's name at the
stage's front and goes on to `standard` with the reply echoing it. -/
structure LookupRouteAt (MI : responder.Memory M Z R B O S X) (s0 : responder.Server M Z R B O S X)
    (on : responder.Transport) (query out : Slice U8) (ask : responder.Ask) (st0 : Slice U8)
    (m : Dns.Message) (q : Dns.Question) (Q : responder.read.Query) (asked : responder.read.Asked) : Prop where
  read_ok : responder.read.read query = ok Q
  id_val : Q.id.val = Dns.be16 (wireOf query.val) 0
  flags_val : Q.flags.val = Dns.be16 (wireOf query.val) 2
  kind_eq : asked.kind.val = q.qtype.val
  class_eq : asked.class.val = q.qclass.val
  name_valid : q.qname.Valid
  opt_none : m.opt? = none → Q.opt_present = false ∧ Q.opt = none
  opt_some : ∀ o, m.opt? = some o → Q.opt_present = true ∧ ∃ op, Q.opt = some op ∧
    op.payload.val = o.udpPayloadSize.val ∧
    op.ttl.val / 2 ^ 16 % 256 = o.version.val ∧ (op.ttl.val / 2 ^ 15 % 2 == 1) = o.dnssecOk
  staged : ∃ back len1 s1, MI.coreconvertAsMutSelf_StageSliceU8Inst.as_mut s0.arenas.stage = ok (st0, back) ∧
    MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref (back s1) = ok s1 ∧
    len1.val = q.qname.flat.length ∧ s1.length = st0.length ∧
    Dns.Wire.At (wireOf (s1.val.take len1.val)) 0 q.qname.flat ∧
    responder.resolve.Server.answer MI s0 on query out ask =
      responder.resolve.Server.standard MI { s0 with arenas := { s0.arenas with stage := back s1 } } Q
        (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (anyOf on)) on out ask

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
    ∃ Q asked, LookupRouteAt MI self on query out ask st0 m q Q asked := by
  obtain ⟨Q, evs, _hdr⟩ := DnsResponderBare.decoded_reads query hmax m hd hqr
  have h12 := _hdr.len12; have hqr8 := _hdr.qr_octet; have hread := _hdr.ok_eq; have hid := _hdr.id_val
  have hfl := _hdr.flags_val; have hqdQ := _hdr.qdcount_val; have hW := _hdr.whole_true; have hopQ := _hdr.opcode_val
  have hk := _hdr.kept; have hn := _hdr.opt_none; have hs := _hdr.opt_some; have hev := _hdr.events
  obtain ⟨asked, _hfa⟩ := DnsResponderEcho.first_asked query m hd Q evs hk hev q [] hq
  have hfirst := _hfa.first_eq; have hstart := _hfa.start_12; have hkind := _hfa.kind_eq; have hclass := _hfa.class_eq
  have hat := _hfa.name_at; have hle := _hfa.name_fits; have hv := _hfa.name_valid
  obtain ⟨s, back, hLw5⟩ := hlaw.stage self.arenas.stage; have hm := hLw5.as_mut; have hr := hLw5.as_ref; have hb := hLw5.write_back
  rw [hst0, ok.injEq] at hr
  subst hr
  obtain ⟨r, cur', hexp, hrv, hcl, hatq⟩ := asked_staged _hfa hstl hmax0 hmax
  have hroute := echo_route MI self on query out ask Q asked h12 hqr8 hread (by rw [hopQ, hop]) hW
    (by rw [hqdQ, hq]; rfl) hfirst st0 back hm r cur' hexp
  have hvok : versionOk Q = true := by
    cases hQo : Q.opt with
    | none => simp [versionOk, hQo]
    | some op =>
      cases ho : m.opt? with
      | none => rw [(hn ho).2] at hQo; cases hQo
      | some o =>
        obtain ⟨_, op', hQo', _hr9⟩ := hs o ho; obtain ⟨-, hver, -⟩ := _hr9
        rw [hQo] at hQo'; cases hQo'
        have h0 := hver0 o ho
        simp only [versionOk, hQo, beq_iff_eq]
        rw [hver, h0]
  have hk' : ¬ (asked.kind.val = 251 ∨ asked.kind.val = 252) := by rw [hkind]; exact hxfr
  rw [hvok] at hroute
  simp only [↓reduceIte, hk'] at hroute
  exact ⟨Q, asked, {
    read_ok := hread, id_val := hid, flags_val := hfl, kind_eq := hkind, class_eq := hclass,
    name_valid := hv, opt_none := hn, opt_some := hs,
    staged := ⟨back, r, cur', ⟨hm, hb cur' hcl, hrv, ⟨hcl, hatq, hroute⟩⟩⟩ }⟩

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

/-- What `standard` does with a QCLASS 1 to 253 after the lookup `follow`: it hands the name back when it is missing, sends SERVFAIL when the
lookup ran out of room (in the sections, or in the stage for the OPT record), and otherwise finishes the reply built, which leaves the OPT
record its 7 octets. -/
inductive AfterFollow (MI : responder.Memory M Z R B O S X) (s s1 : responder.Server M Z R B O S X) (Q : responder.read.Query)
    (rp rp1 : responder.write.Reply) (on : responder.Transport) (out st : Slice U8) (ask : responder.Ask) :
    core.result.Result responder.resolve.Step responder.resolve.Full → Prop
  | missing {a l : Usize} (hands : ∀ nm, names.Name.copied st a l = ok nm →
      responder.resolve.Server.standard MI s Q rp on out ask = ok (.Missing nm, s1, out)) :
      AfterFollow MI s s1 Q rp rp1 on out st ask (.Ok (.Missing a l))
  | failed {r} (sends : ∀ res, responder.write.Server.finish MI s1 Q (failedOf rp1) on out = ok res →
      responder.resolve.Server.standard MI s Q rp on out ask = ok res) : AfterFollow MI s s1 Q rp rp1 on out st ask r
  | built {step : responder.resolve.Step} (ends : DnsEffect.Responder.Resolve.Ends step)
      (room : rp1.opt = true → rp1.staged.val + 7 ≤ st.length)
      (sends : ∀ res, responder.write.Server.finish MI s1 Q rp1 on out = ok res →
        responder.resolve.Server.standard MI s Q rp on out ask = ok res) : AfterFollow MI s s1 Q rp rp1 on out st ask (.Ok step)

theorem after_follow {MI : responder.Memory M Z R B O S X} {s s1 : responder.Server M Z R B O S X} (Q : responder.read.Query)
    {rp rp1 : responder.write.Reply} (on : responder.Transport) (out : Slice U8) {st : Slice U8} {ask : responder.Ask} {r}
    (hcls : ¬ (rp.qclass.val = 0 ∨ 254 ≤ rp.qclass.val)) (follow : responder.resolve.Server.follow MI s rp ask = ok (r, s1, rp1))
    (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s1.arenas.stage = ok st) :
    AfterFollow MI s s1 Q rp rp1 on out st ask r := by
  have good : DnsEffect.Responder.Resolve.badClassB rp = false := by
    simp only [DnsEffect.Responder.Resolve.badClassB, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨fun h => hcls (.inl (by rw [h]; rfl)), fun h => hcls (.inr (by scalar_tac))⟩
  have run {res} := (DnsEffect.Responder.Resolve.standard_effect MI s Q rp on out ask res).mpr
  have ended {step : responder.resolve.Step} (ends : DnsEffect.Responder.Resolve.Ends step)
      (follow : responder.resolve.Server.follow MI s rp ask = ok (.Ok step, s1, rp1)) : AfterFollow MI s s1 Q rp rp1 on out st ask (.Ok step) := by
    cases room : DnsEffect.Responder.Resolve.noRoomB rp1 st with
    | true => exact .failed fun _ finish => run (.noRoom good follow ends view room finish)
    | false =>
      refine .built ends (fun opt => ?_) fun _ finish => run (.ended good follow ends view room finish)
      simp only [DnsEffect.Responder.Resolve.noRoomB, opt, Bool.true_and, decide_eq_false_iff_not, not_lt] at room
      have := (UScalar.le_equiv _ _).mp room
      rw [DnsEncWalk.usize_sat_val, DnsEffect.Responder.Resolve.OPT_ROOM_val, Slice.len_val] at this
      omega
  match r, follow with
  | .Err (), follow => exact .failed fun _ finish => run (.full good follow finish)
  | .Ok (.Missing a l), follow => exact .missing fun _ copied => run (.missing good follow view copied)
  | .Ok .Done, follow => exact ended trivial follow
  | .Ok (.Next a l), follow => exact ended trivial follow

/-- `finish` on the reply that echoes the question and holds nothing else,
for a state whose stage holds the question's name in full at its front: the
reply with the question (and OPT when the query had one) goes out whole. -/
structure EchoFinishAt (MI : responder.Memory M Z R B O S X) (s1 : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (on : responder.Transport) (out : Slice U8)
    (asked : responder.read.Asked) (q : Dns.Question) (rcode : Std.U16) (r : Std.Usize)
    (len : Std.Usize) (s' : responder.Server M Z R B O S X) (out' : Slice U8) : Prop where
  finish_ok : responder.write.Server.finish MI s1 Q
    (echoReply Q.opt.isSome rcode r asked (anyOf on)) on out = ok (.Reply len, s', out')
  frame : DnsResponderBare.Frame MI s1 s'
  out_len : out'.length = out.length
  wrote : Wrote len out' (echoMsg s1.config.udp_payload Q rcode q)
  fits : Dns.Wire.MessageFits (echoMsg s1.config.udp_payload Q rcode q)
  sender_rules : Dns.SenderRules (echoMsg s1.config.udp_payload Q rcode q)
  rcode_val : (echoMsg s1.config.udp_payload Q rcode q).rcode = rcode.val
  len_le : (Dns.Encode.message (echoMsg s1.config.udp_payload Q rcode q)).length ≤ 288

theorem echo_finish_at (MI : responder.Memory M Z R B O S X) (s1 : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (on : responder.Transport) (out : Slice U8)
    (asked : responder.read.Asked) (q : Dns.Question) (rcode : Std.U16) (r : Std.Usize)
    (hlaw : DnsResponderArena.MemoryLawful MI) (htr : s1.truncate = .AsNeeded) (cur : Slice U8)
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s1.arenas.stage = ok cur)
    (hstl : 262 ≤ cur.length) (hmax0 : cur.length + 65600 ≤ Usize.max)
    (rows : Slice fictionet_proto_dns.dns_message.Record)
    (hrows : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s1.arenas.sections = ok rows)
    (h1 : 1 ≤ rows.length)
    (hatq : Dns.Wire.At (wireOf (cur.val.take r.val)) 0 q.qname.flat) (hrv : r.val = q.qname.flat.length)
    (hv : q.qname.Valid) (ht : q.qtype.val = asked.kind.val) (hc : q.qclass.val = asked.class.val)
    (hrc : rcode.val ≤ Dns.Rcode.yxDomain ∨ (rcode.val = Dns.Rcode.badVers ∧ Q.opt.isSome = true))
    (hout : 65535 ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max) :
    ∃ len s' out', EchoFinishAt MI s1 Q on out asked q rcode r len s' out' := by
  have hfl : q.qname.flat.length ≤ 255 := by rw [Dns.Wire.length_flat]; exact hv.2
  have hpre : DnsResponderFinish.PreStaged MI s1
      (echoReply Q.opt.isSome rcode r asked (anyOf on)) [q] [] [] ([] ++ []) := by
    refine ⟨cur, rows, {
      stage_ref := hst, sections_ref := hrows, staged_room := ?_, stage_max := hmax0,
      sections_pos := h1, answers_len := rfl, authorities_len := rfl, additional_len := by simp [echoReply, DnsBuild.reply],
      sections_fit := ?_, echo_true := ?_, echo_false := ?_, answers_flat := ?_, authorities_flat := ?_,
      additional_flat := ?_ }⟩
    · simp only [echoReply, DnsBuild.reply]; rw [hrv]; omega
    · simp only [echoReply, DnsBuild.reply]; simp only [Slice.length] at h1 ⊢
      cases Q.opt.isSome
      · simp
      · simp; omega
    · intro _
      exact ⟨q.qname, q.qtype, q.qclass, ⟨rfl, by simpa [echoReply, DnsBuild.reply] using hatq, by simp [echoReply, DnsBuild.reply, hrv], ⟨hv, by simp [echoReply, DnsBuild.reply, ht], by simp [echoReply, DnsBuild.reply, hc]⟩⟩⟩
    · intro h; simp [echoReply, DnsBuild.reply] at h
    · simp [echoReply, DnsBuild.reply, List.slice]
    · simp [echoReply, DnsBuild.reply, List.slice]
    · simp [echoReply, DnsBuild.reply, List.slice]
  have hid : Q.id.val < 2 ^ 16 := by scalar_tac
  have _hhdr := header_of Q.id.val (flagsAT Q.flags.val rcode.val false false)
    hid (flagsAT_lt _ _ _ _)
  have a1 := _hhdr.id_val; have a2 := _hhdr.qr; have a3 := _hhdr.opcode_val; have a4 := _hhdr.aa
  have a5 := _hhdr.tc; have a6 := _hhdr.rd; have a7 := _hhdr.ra; have a8 := _hhdr.z_val
  have a9 := _hhdr.rcode_val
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
      simp only [hdrOf]; rw [a9, fa_rcode]; rfl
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
  obtain ⟨hfits, hsend, hrules⟩ := echo_rules (hdrOf Q rcode) [q] (by simp) (by simpa using hv)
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
  have hoptfor : DnsResponderFinish.optFor s1.config.udp_payload Q
      (echoReply Q.opt.isSome rcode r asked (anyOf on)) =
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
  obtain ⟨room, hroom, len, _hr7⟩ := DnsResponderFinish.finish_gen MI
    s1 Q (echoReply Q.opt.isSome rcode r asked (anyOf on))
    on [q] [] [] [] [] hlaw htr hpre rfl rfl (by simp [echoReply, DnsBuild.reply]; exact hrc16)
    (by rw [hoptfor]; simpa [echoReply, DnsBuild.reply, hdrOf] using hfits)
    (by rw [hoptfor]; simpa [echoReply, DnsBuild.reply, hdrOf] using hsend)
    (by rw [hoptfor]; simpa [echoReply, DnsBuild.reply, hdrOf] using hrules)
    out hout hout'
  obtain ⟨self'', out', hfin, _hr8⟩ := _hr7; obtain ⟨hfr, hol, hsent⟩ := _hr8
  obtain ⟨-, hroom512⟩ : ∃ l, 512 ≤ room.val := by
    obtain ⟨l, hl, hlv⟩ :=
      DnsResponderError.limit_ge on Q s1.config.udp_payload s1.config.udp_reply_bytes
    rw [hroom, ok.injEq] at hl; subst hl; exact ⟨room, hlv⟩
  rw [hoptfor] at hsent
  have hE : DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
      Dns.beBytes 2 (flagsAT Q.flags.val (echoReply Q.opt.isSome rcode r asked (anyOf on)).rcode.val
        (echoReply Q.opt.isSome rcode r asked (anyOf on)).aa false))) [q] [] []
      (if Q.opt.isSome then some (optOf s1.config.udp_payload rcode.val (doOf Q) false) else none) ([] ++ []) =
      echoMsg s1.config.udp_payload Q rcode q := by
    simp [echoMsg, echoReply, DnsBuild.reply, hdrOf]
  rw [hE] at hsent
  rcases hsent with ⟨-, hw⟩ | ⟨hbig, -⟩ | ⟨hbig, -⟩
  · exact ⟨len, self'', out', {
      finish_ok := hfin, frame := hfr, out_len := hol, wrote := hw,
      fits := by simpa [echoMsg] using hfits,
      sender_rules := by simpa [echoMsg] using hsend,
      rcode_val := hrcv, len_le := hlenE }⟩
  · omega
  · omega

/-- The state `answer` hands the lookup: the stage holding the question. -/
abbrev staged0 (self : responder.Server M Z R B O S X) (t : S) : responder.Server M Z R B O S X :=
  { self with arenas := { self.arenas with stage := t } }

theorem frame_staged (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (st0 s1 : Slice U8) (t : S)
    (hst0 : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st0)
    (ht : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok s1) (hl : s1.length = st0.length) :
    DnsResponderBare.Frame MI self (staged0 self t) :=
  ⟨t, self.arenas.sections, self.scratch, { eq := rfl, stage := fun x hx => by rw [hst0, ok.injEq] at hx; subst hx; exact ⟨s1, ht, hl⟩, sections := fun x hx => ⟨x, hx, rfl⟩ }⟩

theorem rowsShort_staged (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X) (t : S)
    (h : RowsShort MI self) : RowsShort MI (staged0 self t) := fun i row hr => h i row hr

/-- Under the store invariant every zone row's RDATA is at most 65,535
octets. -/
theorem storeGood_rowsShort (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) :
    RowsShort MI s := by
  intro i row hi hrow
  obtain ⟨hil, y, hrec, hok⟩ := DnsResponderStore.row_view MI hlaw (hg.toW MI none) i hi
  rw [hrec, ok.injEq] at hrow; subst hrow
  have := hok.rdlen; omega

/-- The last case of the lookup: what `finish` sends after `follow` built a
reply. -/
def DoneServes (MI : responder.Memory M Z R B O S X)
    (Good : responder.Config → responder.Server M Z R B O S X → Prop) : Prop :=
  ∀ config s on query out ask (m : Dns.Message) (q : Dns.Question) (Q : responder.read.Query)
    (asked : responder.read.Asked) (t : S) (len1 : Usize) (s1 : Slice U8)
    (self1 : responder.Server M Z R B O S X) (rp1 : responder.write.Reply),
    Good config s → 65535 ≤ out.length → out.length + 65600 ≤ Usize.max →
    query.length + 65600 ≤ Usize.max →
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
      (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (anyOf on)) ask =
      ok (.Ok .Done, self1, rp1) →
    (∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self1.arenas.stage = ok st →
      rp1.opt = true → rp1.staged.val + 7 ≤ st.length) →
    ∃ o s' out', responder.write.Server.finish MI self1 Q rp1 on out = ok (o, s', out') ∧
      DnsResponderBare.Frame MI s s' ∧ out'.length = out.length ∧
      ∀ addresses conn, AnswerServes ((respOf config addresses).withData (dataOf MI s))
        (tOf on conn) (wireOf query.val) o out'

/-- `follow` returns, from a stage with a valid question's name at its front. -/
def FollowReturns (MI : responder.Memory M Z R B O S X)
    (Good : responder.Config → responder.Server M Z R B O S X → Prop) : Prop :=
  ∀ config s ask (t : S) (len1 : Usize) (s1 : Slice U8) (n : Dns.Name) (opt : Bool)
    (asked : responder.read.Asked) (any : responder.write.AnyAnswer),
    Good config s → n.Valid → MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok s1 →
    len1.val = n.flat.length →
    (∀ st0, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st0 →
      s1.length = st0.length) →
    Dns.Wire.At (wireOf (s1.val.take len1.val)) 0 n.flat →
    ∃ r self1 rp1, responder.resolve.Server.follow MI (staged0 s t)
      (echoReply opt responder.write.NOERROR len1 asked any) ask = ok (r, self1, rp1)

/-- A name that `follow` hands back as missing, from a stage with a valid
question's name at its front, can be copied out of the stage and is a valid
name. -/
def MissingNamed (MI : responder.Memory M Z R B O S X)
    (Good : responder.Config → responder.Server M Z R B O S X → Prop) : Prop :=
  ∀ config s ask (t : S) (len1 : Usize) (s1 : Slice U8) (n : Dns.Name) (opt : Bool)
    (asked : responder.read.Asked) (any : responder.write.AnyAnswer)
    (self1 : responder.Server M Z R B O S X) (rp1 : responder.write.Reply) (a l : Usize) (st : Slice U8),
    Good config s → n.Valid → MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok s1 →
    len1.val = n.flat.length →
    (∀ st0, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st0 →
      s1.length = st0.length) →
    Dns.Wire.At (wireOf (s1.val.take len1.val)) 0 n.flat →
    responder.resolve.Server.follow MI (staged0 s t)
      (echoReply opt responder.write.NOERROR len1 asked any) ask = ok (.Ok (.Missing a l), self1, rp1) →
    MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self1.arenas.stage = ok st →
    ∃ nm, names.Name.copied st a l = ok nm ∧ NameOk nm

/-- `LookupServes` from the case where `follow` built a reply (`DoneServes`)
and the one where a name is missing (`MissingNamed`). When the lookup ran out
of room, SERVFAIL serves the query (RFC 1035 4.1.1, `ServerFailure`). -/
theorem lookupServes_of_done (MI : responder.Memory M Z R B O S X)
    (Good : responder.Config → responder.Server M Z R B O S X → Prop)
    (hlaw : DnsResponderArena.MemoryLawful MI)
    (hready : ∀ config s, Good config s → DnsResponderAnswerAll.Ready MI s)
    (hframe : ∀ config s s1, Good config s → DnsResponderBare.Frame MI s s1 → Good config s1)
    (hshort : ∀ config s, Good config s → RowsShort MI s)
    (hF : FollowReturns MI Good) (hN : MissingNamed MI Good) (hD : DoneServes MI Good) : DnsResponderAnswerAll.LookupServes MI Good := by
  intro config s on query out ask m q hg hout hout' hq hd hqr hop hq1 hver0 hxfr hcls
  have hrd := hready config s hg
  obtain ⟨st0, hst0, hstl, hmax0⟩ := hrd.stage
  obtain ⟨rows, hrows⟩ := hrd.sections
  have hrows1 := hrd.rows_pos
  have hzones := hrd.zones
  have hmax : query.val.length + 65600 ≤ Usize.max := by simpa [Slice.length] using hq
  obtain ⟨Q, asked, _hlr⟩ :=
    lookup_route MI s on query out ask hlaw st0 hst0 hstl hmax0 hmax m hd hqr hop q hq1 hver0 hxfr
  have hread := _hlr.read_ok; have hid := _hlr.id_val; have hfl := _hlr.flags_val
  have hkind := _hlr.kind_eq; have hclass := _hlr.class_eq; have hv := _hlr.name_valid
  have hn := _hlr.opt_none; have hs := _hlr.opt_some
  obtain ⟨back, len1, s1, _hst⟩ := _hlr.staged
  obtain ⟨hm, hb, hlen1, _hst2⟩ := _hst
  obtain ⟨hl1, hat1, hroute⟩ := _hst2
  unfold Serves
  rw [hroute]
  have hcls' : ¬ ((echoReply Q.opt.isSome responder.write.NOERROR len1 asked (anyOf on)).qclass.val = 0 ∨
      254 ≤ (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (anyOf on)).qclass.val) := by
    simp only [echoReply, DnsBuild.reply]; rw [hclass]; exact hcls
  have hl1' : ∀ x, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok x → s1.length = x.length :=
    fun x hx => by rw [hst0, ok.injEq] at hx; exact hx ▸ hl1
  obtain ⟨r, self1, rp1, hfol⟩ := hF config s ask (back s1) len1 s1 q.qname Q.opt.isSome asked (anyOf on) hg hv hb hlen1 hl1' hat1
  have hfr0 := frame_staged MI s st0 s1 (back s1) hst0 hb hl1
  have hL0 : StageLen MI (staged0 s (back s1)) st0.length := by
    intro x hx; rw [hb, ok.injEq] at hx; subst hx; exact hl1
  have hfl1 : q.qname.flat.length ≤ 255 := by rw [Dns.Wire.length_flat]; exact hv.2
  obtain ⟨hmv, hstep, hnext⟩ := follow_moves MI hlaw len1.val st0.length (staged0 s (back s1))
    (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (anyOf on)) ask
    (by simp [echoReply, DnsBuild.reply]) hL0
    (rowsShort_staged MI s _ (hshort config s hg)) (by simp only [echoReply, DnsBuild.reply]; omega) hfol
  obtain ⟨cur, hcur, hcl, hctk⟩ := hmv.keeps.stage hb
  have hfr1 := DnsResponderBare.Frame.trans hfr0 hmv.keeps.frame
  have hgood : ∀ s2, DnsResponderBare.Frame MI s s2 → Good config s2 := fun s2 h => hframe config s s2 hg h
  cases after_follow Q on out hcls' hfol hcur with
  | failed sends =>
    -- SERVFAIL
    have hrp : failedOf rp1 = echoReply Q.opt.isSome responder.write.SERVFAIL len1 asked (anyOf on) := by
      have _hs5 := hmv; have hq' := _hs5.qname_len; have he' := _hs5.echo; have ht' := _hs5.qtype
      have hc' := _hs5.qclass; have ho' := _hs5.opt; have ha' := _hs5.any
      cases rp1; simp only [echoReply, DnsBuild.reply] at hq' he' ht' hc' ho' ha'
      simp [failedOf, echoReply, DnsBuild.reply, hq', he', ht', hc', ho', ha']
    obtain ⟨rows1, hrows1', hrl⟩ : ∃ rows1, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref
        self1.arenas.sections = ok rows1 ∧ rows1.length = rows.length := by
      obtain ⟨t, t2, hkeep4⟩ := hmv.keeps; have he := hkeep4.eq; have hsec := hkeep4.kept.sections
      obtain ⟨rs', h', hl'⟩ := hsec rows hrows
      exact ⟨rs', by rw [he]; exact h', hl'⟩
    have hcfg : self1.config = s.config := by obtain ⟨t, t2, hkeep3⟩ := hmv.keeps
                                              have he := hkeep3.eq; rw [he]
    have htr1 : self1.truncate = .AsNeeded := by
      obtain ⟨t, t2, hkeep3⟩ := hmv.keeps; have he := hkeep3.eq; rw [he]; exact hrd.truncate_as_needed
    obtain ⟨len, self', out1, _hef⟩ := echo_finish_at MI self1 Q on out
      asked q responder.write.SERVFAIL len1 hlaw htr1 cur hcur (by omega) (by omega) rows1 hrows1'
      (by rw [hrl]; exact hrows1 rows hrows) (by rw [hctk]; exact hat1) hlen1 hv hkind.symm hclass.symm
      (Or.inl (by
        have h2 : responder.write.SERVFAIL.val = 2 := DnsEffect.Responder.Write.SERVFAIL_val
        have hyx : Dns.Rcode.yxDomain = 6 := rfl
        omega)) hout hout'
    have hfin' := _hef.finish_ok; have hfr2 := _hef.frame; have hol := _hef.out_len; have hw := _hef.wrote
    have hfits := _hef.fits; have hsend := _hef.sender_rules; have hrcv := _hef.rcode_val; have hlenE := _hef.len_le
    have hfr3 := DnsResponderBare.Frame.trans hfr1 hfr2
    refine ⟨_, _, _, sends _ (hrp ▸ hfin'), hgood _ hfr3, hfr3.data, hol, fun addresses conn => ?_⟩
    have hsf : responder.write.SERVFAIL.val = Dns.Rcode.servFail := by
      rw [DnsEffect.Responder.Write.SERVFAIL_val]; rfl
    rw [hcfg] at hw hfits hsend hrcv hlenE
    have haa : (echoMsg s.config.udp_payload Q responder.write.SERVFAIL q).header.aa = false := by
      have hid' : Q.id.val < 2 ^ 16 := by scalar_tac
      have _hhdr := header_of Q.id.val
        (flagsAT Q.flags.val responder.write.SERVFAIL.val false false) hid' (flagsAT_lt _ _ _ _)
      have a4 := _hhdr.aa
      simp only [echoMsg, hdrOf, DnsResponderTrunc.reply]
      rw [a4, fa_aa]; rfl
    obtain ⟨hopq, hra, hsup⟩ := DnsResponderAnswerAll.resp_facts config addresses (dataOf MI s)
    refine echo_served _ hopq hra _ query m hd hqr Q hid hfl q hq1 s.config.udp_payload
      responder.write.SERVFAIL hfits hsend len out1 hw (by omega) (by rw [hrcv, hsf]; decide) ?_ ?_ ?_ ?_
    · intro h; rw [(hn h).2]; rfl
    · intro o ho
      obtain ⟨hpres, op, hQo, _hr2⟩ := hs o ho; obtain ⟨-, hver, hdo⟩ := _hr2
      refine ⟨by simp [hQo], by rw [doOf_eq Q op hQo]; exact hdo,
        ⟨fun h => absurd (hver0 o ho) h, fun h => ?_⟩⟩
      rw [hrcv, hsf] at h; exact absurd h (by decide)
    · intro h; rw [hsup _ hop] at h; cases h
    · intro _ _ _ _ hSF
      exact absurd ⟨by rw [hrcv, hsf], haa, by simp [echoMsg, DnsResponderTrunc.reply],
        by simp [echoMsg, DnsResponderTrunc.reply]⟩ hSF
  | missing hands =>
    obtain ⟨nm, hcp, hnm⟩ := hN config s ask (back s1) len1 s1 q.qname _ asked _ self1 rp1 _ _ cur hg hv hb hlen1 hl1' hat1 hfol hcur
    exact ⟨_, _, _, hands nm hcp, hgood _ hfr1, hfr1.data, rfl, fun _ _ => hnm⟩
  | @built step ends hroom sends =>
    cases step with
    | Missing => exact ends.elim
    | Next a l => exact absurd rfl (hnext a l)
    | Done =>
      obtain ⟨o, s', out', hfin, hfr', hol, hserve⟩ := hD config s on query out ask m q Q asked (back s1) len1 s1
        self1 rp1 hg hout hout' hq hd hqr hop hq1 hver0 hxfr hcls hread hid hfl hkind hclass hn hs hb hlen1 hl1' hat1 hfol
        (fun x hx => by rw [hcur, ok.injEq] at hx; exact hx ▸ hroom)
      exact ⟨_, _, _, sends _ hfin, hgood _ hfr', hfr'.data, hol, hserve⟩

end DnsResponderLookup
