import DnsEngine.Lemmas.Responder.Error.Flags
import DnsEngine.Lemmas.Responder.Error.Header
import DnsEngine.Lemmas.Responder.Error.Message
import DnsEngine.Lemmas.Responder.Names.Limit
import DnsEngine.Record.Clause.Encoder.MessageFits
import DnsEngine.Lemmas.Responder.Finish.Emit
import DnsEngine.Lemmas.Responder.Bare
import DnsEngine.Lemmas.Responder.MessageFields
import DnsEngine.Effect.Responder.Write.Rcodes
import DnsEngine.Effect.Responder.Write.AnyAnswerOn
import DnsEngine.Effect.Responder.Resolve.Standard
import DnsEngine.Record.Build
import DnsEngine.Effect.Responder.Read.Opcode

/-! # The error replies that echo the question, against `AnswerServes`

A standard query that decodes with one question has its question's name
staged by `read::expand`; then `Server::answer` replies BADVERS when its OPT
asks for a VERSION other than 0 (RFC 6891 6.1.3), REFUSED to a zone transfer
(QTYPE AXFR or IXFR, RFC 1034 4.3.5), and REFUSED for QCLASS 0, NONE or ANY,
each with the question and nothing else (OPT when the query had one).

* `echo_route`: `answer` reaches `finish` (or `standard`) with the echoing
  reply.
* `served_echo`: such a reply, sent whole, serves the query.
* `answer_badvers_echo`, `answer_refused_transfer`, `answer_refused_class`:
  the three branches against `AnswerServes`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift DnsResponderError DnsResponderFinish

namespace DnsResponderEchoed


private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

variable {M Z R B O S X : Type}

/-- The QTYPE ANY policy for transport `on`: one RRset over UDP, every RRset
over TCP. -/
def anyOf (on : responder.Transport) : responder.write.AnyAnswer :=
  match on with
  | .Udp => .First
  | .Tcp => .All

/-- Whether transport `on` is UDP. -/
def isUdp (on : responder.Transport) : Bool :=
  match on with
  | .Udp => true
  | .Tcp => false

/-- The reply that echoes the first question, staged `len` octets long. -/
def echoReply (b : Bool) (rcode : Std.U16) (len : Std.Usize) (asked : responder.read.Asked)
    (any : responder.write.AnyAnswer := .All) : responder.write.Reply :=
  DnsBuild.reply (rcode := rcode) (echo := true) (qname_len := len) (qtype := asked.kind)
    (qclass := asked.class) (opt := b) (staged := len) (any := any)

/-- The empty reply with the question echoed and RCODE `rcode` is `echoReply`. -/
theorem echoReply_of_empty {b : Bool} {r : responder.write.Reply}
    (empty : responder.write.Reply.empty b = ok r) {rcode : Std.U16} {len : Std.Usize}
    {asked : responder.read.Asked} {aa : responder.write.AnyAnswer} :
    { r with
        rcode := rcode,
        echo := true,
        qname_len := len,
        qtype := asked.kind,
        qclass := asked.class,
        staged := len,
        any := aa } = echoReply b rcode len asked aa := by
  have e := (DnsEffect.Responder.Write.empty_effect b r).mp empty
  cases r
  cases e
  simp_all [echoReply, DnsBuild.reply]

/-- The empty reply with the question echoed is `echoReply` with NOERROR. -/
theorem echoReply_noerror_of_empty {b : Bool} {r : responder.write.Reply}
    (empty : responder.write.Reply.empty b = ok r) {len : Std.Usize}
    {asked : responder.read.Asked} {aa : responder.write.AnyAnswer} :
    { r with
        echo := true,
        qname_len := len,
        qtype := asked.kind,
        qclass := asked.class,
        staged := len,
        any := aa } = echoReply b responder.write.NOERROR len asked aa := by
  have e := (DnsEffect.Responder.Write.empty_effect b r).mp empty
  cases r
  cases e
  simp_all [echoReply, DnsBuild.reply]

/-- Whether the query's OPT, if any, asks for VERSION 0. -/
def versionOk (Q : responder.read.Query) : Bool :=
  match Q.opt with
  | none => true
  | some o => (o.ttl.val / 2 ^ 16 % 256 == 0)

/-- A query read whole with OPCODE 0 and one question, whose first question's
name `expand` stages: `answer` replies BADVERS to an unsupported VERSION,
REFUSED to a transfer, and goes on to `standard` otherwise, each with the
reply echoing the question. -/
theorem echo_route (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (on : responder.Transport) (query out : Slice U8) (ask : responder.Ask) (Q : responder.read.Query)
    (asked : responder.read.Asked) (hlen : 12 ≤ query.val.length)
    (hqr : Dns.octet (wireOf query.val) 2 < 128)
    (hread : responder.read.read query = ok Q) (hop : Q.flags.val / 2048 % 16 = 0)
    (hW : Q.whole = true) (hqd : Q.qdcount.val = 1) (hfirst : Q.first = some asked)
    (s : Slice U8) (back : Slice U8 → S)
    (hm : MI.coreconvertAsMutSelf_StageSliceU8Inst.as_mut self.arenas.stage = ok (s, back))
    (len : Std.Usize) (s1 : Slice U8)
    (hexp : responder.read.expand query asked.name.start s 0#usize = ok (some len, s1)) :
    responder.resolve.Server.answer MI self on query out ask =
      if versionOk Q = true then
        (if asked.kind.val = 251 ∨ asked.kind.val = 252 then
          responder.write.Server.finish MI { self with arenas := { self.arenas with stage := back s1 } } Q
            (echoReply Q.opt.isSome responder.write.REFUSED len asked (anyOf on)) on out
        else
          responder.resolve.Server.standard MI { self with arenas := { self.arenas with stage := back s1 } } Q
            (echoReply Q.opt.isSome responder.write.NOERROR len asked (anyOf on)) on out ask)
      else
        responder.write.Server.finish MI { self with arenas := { self.arenas with stage := back s1 } } Q
          (echoReply Q.opt.isSome responder.write.BADVERS len asked (anyOf on)) on out := by
  obtain ⟨opcode, rop, opval⟩ := DnsEffect.Responder.Read.opcode_answers Q
  have hq1 : Q.qdcount = 1#u16 := UScalar.eq_of_val_eq (by rw [hqd]; rfl)
  obtain ⟨r0, empty⟩ := DnsEffect.Responder.Write.empty_ok Q.opt.isSome
  have expanded : DnsEffect.Responder.Resolve.Answer.Expanded MI self on query Q asked r0 (anyOf on)
      s back s1 (some len) :=
    { one := hq1, first := hfirst, empty := empty,
      any := DnsEffect.Responder.Write.anyAnswer_on_eq on, view := hm, expand := hexp }
  have hk : ∀ k : Std.U16, DnsEffect.Responder.Resolve.transferB k = true ↔
      (k.val = 251 ∨ k.val = 252) := by
    intro k
    simp only [DnsEffect.Responder.Resolve.transferB, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (h | h) <;> simp [h]
    · rintro (h | h)
      · exact Or.inl (UScalar.eq_of_val_eq (by rw [h]; rfl))
      · exact Or.inr (UScalar.eq_of_val_eq (by rw [h]; rfl))
  have tail : ∀ (o : Option responder.read.Opt) (vok : Bool),
      DnsEffect.Responder.Resolve.Version Q o vok → versionOk Q = vok →
      responder.resolve.Server.answer MI self on query out ask =
        if versionOk Q = true then
          (if asked.kind.val = 251 ∨ asked.kind.val = 252 then
            responder.write.Server.finish MI { self with arenas := { self.arenas with stage := back s1 } } Q
              (echoReply Q.opt.isSome responder.write.REFUSED len asked (anyOf on)) on out
          else
            responder.resolve.Server.standard MI { self with arenas := { self.arenas with stage := back s1 } } Q
              (echoReply Q.opt.isSome responder.write.NOERROR len asked (anyOf on)) on out ask)
        else
          responder.write.Server.finish MI { self with arenas := { self.arenas with stage := back s1 } } Q
            (echoReply Q.opt.isSome responder.write.BADVERS len asked (anyOf on)) on out := by
    intro o vok ver hvok
    have whole : DnsEffect.Responder.Resolve.Answer.Whole query _ Q opcode o vok :=
      { head := DnsResponderAnswer.head_of_read query Q hlen hqr hread, opcode := rop,
        isQuery := DnsResponderAnswer.opcode_eq opval hop, whole := hW, version := ver }
    have hQ := DnsResponderAnswer.with_opt_of_version ver
    rw [hvok]
    cases vok
    · rw [DnsEffect.Responder.Resolve.Answer.eq_badVersion whole rfl expanded, hQ,
        echoReply_of_empty empty]
      rfl
    · simp only [↓reduceIte]
      by_cases hkd : asked.kind.val = 251 ∨ asked.kind.val = 252
      · simp only [hkd, ↓reduceIte]
        rw [DnsEffect.Responder.Resolve.Answer.eq_transfer whole rfl expanded
          ((hk _).mpr hkd), hQ, echoReply_of_empty empty]
      · have nx : DnsEffect.Responder.Resolve.transferB asked.kind = false := by
          cases h : DnsEffect.Responder.Resolve.transferB asked.kind
          · rfl
          · exact absurd ((hk _).mp h) hkd
        simp only [hkd, ↓reduceIte]
        rw [DnsEffect.Responder.Resolve.Answer.eq_standard whole rfl expanded nx, hQ,
          echoReply_noerror_of_empty empty]
  rcases Option.eq_none_or_eq_some Q.opt with hoq | ⟨o, hoq⟩
  · exact tail none true (.none hoq) (by simp [versionOk, hoq])
  · obtain ⟨v, version, hvv⟩ := DnsResponderBare.version_val o
    refine tail Q.opt (v = 0#u32) (.some hoq version) ?_
    simp only [versionOk, hoq]
    rw [← hvv]
    by_cases hv0 : v = 0#u32
    · simp [hv0]
    · have : v.val ≠ 0 := fun h => hv0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      simp [hv0, this]

/-! ## The echoing reply's message -/

/-- A reply with the question, no RR and OPT with no option is within the field
limits, meets the sender rules (given its RCODE is a response's, or BADVERS with
OPT) and the RRSet rules. -/
theorem echo_rules (H : Dns.Header) (q : Dns.Question) (hv : q.qname.Valid) (oo : Option Dns.Opt)
    (hoo : ∀ o, oo = some o → o.options = [] ∧ o.z.val = 0) (hz : H.z.val < 4) (hqr : H.qr = true)
    (hrc : (DnsResponderTrunc.reply H [q] [] [] oo []).rcode ≤ Dns.Rcode.yxDomain ∨
      ((DnsResponderTrunc.reply H [q] [] [] oo []).rcode = Dns.Rcode.badVers ∧ oo.isSome = true)) :
    Dns.Wire.MessageFits (DnsResponderTrunc.reply H [q] [] [] oo []) ∧
    Dns.SenderRules (DnsResponderTrunc.reply H [q] [] [] oo []) ∧
    Dns.ResponseRRSetRules (DnsResponderTrunc.reply H [q] [] [] oo []) := by
  have hrecs : (DnsResponderTrunc.reply H [q] [] [] oo []).records = [] := by
    rw [DnsResponderTrunc.reply_records]; rfl
  have hadd : (DnsResponderTrunc.reply H [q] [] [] oo []).additionalRRs = [] := by
    rw [DnsResponderTrunc.reply_additionalRRs]
  have hopt := DnsResponderTrunc.reply_opt H [q] [] [] oo []
  refine ⟨DnsEncoderFields.messageFits_iff.mpr
      { questions := ?_, answers := ?_, authorities := ?_, additionals := ?_, opt_count := ?_, counts := ?_ },
    DnsResponderSpec.senderRules_iff.mpr
      { z := ?_, rcode := ?_, ttl := ?_, not_query_only := ?_, srv := ?_, any_class_add := ?_,
        not_any_class := ?_, not_tsig := ?_, tsig_form := ?_, opt_form := ?_, tsig_last := ?_,
        one_question := ?_ },
    DnsResponderSpec.responseRRSetRules_iff.mpr
      { ttls := ?_, no_dup := ?_, answer_sep := ?_, authority_sep := ?_, no_soa := ?_ }⟩
  · intro x hx; simp [DnsResponderTrunc.reply] at hx; subst hx; exact hv
  · intro r hr; simp [DnsResponderTrunc.reply] at hr
  · intro r hr; simp [DnsResponderTrunc.reply] at hr
  · intro a ha
    cases oo with
    | none => simp [DnsResponderTrunc.reply, addsOf] at ha
    | some o =>
      simp [DnsResponderTrunc.reply, addsOf] at ha
      subst ha
      simp [Dns.Wire.AddFits, Dns.Wire.OptFits, (hoo o rfl).1]
  · cases oo <;> simp [DnsResponderTrunc.reply, addsOf, Dns.optCount]
  · cases oo <;> simp [DnsResponderTrunc.reply, addsOf, Dns.CountsFit]
  · exact hz
  · rcases hrc with h | ⟨h1, h2⟩
    · left; simp only [DnsResponderTrunc.reply, hqr, Dns.Rcode.baseLimit, ↓reduceIte] at h ⊢; exact h
    · right; right
      refine ⟨hqr, h1, ?_⟩
      rw [hopt]; exact h2
  · intro r hr; rw [hrecs] at hr; cases hr
  · intro r hr; rw [hrecs] at hr; cases hr
  · intro r hr; rw [hrecs] at hr; cases hr
  · intro r hr x hx
    cases oo with
    | none => simp [DnsResponderTrunc.reply, addsOf] at hr
    | some o => simp [DnsResponderTrunc.reply, addsOf] at hr; subst hr; cases hx
  · intro r hr; simp [DnsResponderTrunc.reply] at hr
  · intro r hr; simp [DnsResponderTrunc.reply] at hr
  · intro r hr; rw [hadd] at hr; cases hr
  · intro o ho
    rw [hopt] at ho
    obtain ⟨h1, h2⟩ := hoo o ho
    exact ⟨h2, by simp [h1]⟩
  · intro pre x post h ht
    cases oo with
    | none => simp [DnsResponderTrunc.reply, addsOf] at h
    | some o =>
      simp only [DnsResponderTrunc.reply, addsOf, List.map_nil, List.append_nil] at h
      cases pre with
      | nil =>
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
      | cons p ps => simp at h
  · intro _; simp [DnsResponderTrunc.reply]
  · intro a ha; rw [hrecs] at ha; cases ha
  · rw [hrecs]; exact List.Pairwise.nil
  · intro a ha; simp [DnsResponderTrunc.reply] at ha
  · intro a ha; simp [DnsResponderTrunc.reply] at ha
  · intro r hr; rw [hadd] at hr; cases hr

/-- The header of a reply with AA and TC clear. -/
def hdrOf (Q : responder.read.Query) (rcode : Std.U16) : Dns.Header :=
  Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++ Dns.beBytes 2 (flagsAT Q.flags.val rcode.val false false))

theorem flagsAT_ff (q r : Nat) : flagsAT q r false false = flagWord q r := by
  simp [flagsAT, flagWord]

/-- The question reply's spec message. -/
def echoMsg (payload : Std.U16) (Q : responder.read.Query) (rcode : Std.U16) (q : Dns.Question) : Dns.Message :=
  DnsResponderTrunc.reply (hdrOf Q rcode) [q] [] []
    (if Q.opt.isSome then some (optOf payload rcode.val (doOf Q) false) else none) []

/-- `finish` on the reply echoing a question staged in full by `expand`: the
reply with the question and nothing else (OPT when the query had one) goes
out whole. -/
theorem echo_finish (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (on : responder.Transport) (query out : Slice U8)
    (asked : responder.read.Asked) (q : Dns.Question) (rcode : Std.U16)
    (hlaw : DnsResponderArena.MemoryLawful MI)
    (htr : self.truncate = .AsNeeded)
    (st0 : Slice U8) (hst0 : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st0)
    (hstl : 262 ≤ st0.length) (hmax0 : st0.length + 65600 ≤ Usize.max)
    (hrows1 : ∀ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows →
      1 ≤ rows.length)
    (hsec : ∃ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows)
    (hqm : query.val.length + 65600 ≤ Usize.max)
    (hat : Dns.Wire.At (wireOf query.val) 12 q.qname.flat) (hle : 12 + q.qname.flat.length ≤ query.length)
    (hv : q.qname.Valid) (hstart : asked.name.start.val = 12) (ht : q.qtype.val = asked.kind.val)
    (hc : q.qclass.val = asked.class.val)
    (hrc : rcode.val ≤ Dns.Rcode.yxDomain ∨ (rcode.val = Dns.Rcode.badVers ∧ Q.opt.isSome = true))
    (hout : 65535 ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max) :
    ∃ s back, MI.coreconvertAsMutSelf_StageSliceU8Inst.as_mut self.arenas.stage = ok (s, back) ∧
    ∃ len1 s1, responder.read.expand query asked.name.start s 0#usize = ok (some len1, s1) ∧
      ∃ len self' out', responder.write.Server.finish MI
          { self with arenas := { self.arenas with stage := back s1 } } Q
          (echoReply Q.opt.isSome rcode len1 asked (anyOf on)) on out = ok (.Reply len, self', out') ∧
        DnsResponderBare.Frame MI self self' ∧ out'.length = out.length ∧
        Wrote len out' (echoMsg self.config.udp_payload Q rcode q) ∧
        Dns.Wire.MessageFits (echoMsg self.config.udp_payload Q rcode q) ∧
        Dns.SenderRules (echoMsg self.config.udp_payload Q rcode q) ∧
        (echoMsg self.config.udp_payload Q rcode q).rcode = rcode.val ∧
        (Dns.Encode.message (echoMsg self.config.udp_payload Q rcode q)).length ≤ 288 := by
  have hls := hlaw.stage; have hlx := hlaw.sections
  obtain ⟨s, back, hLw3⟩ := hls self.arenas.stage; have hm := hLw3.as_mut; have hr := hLw3.as_ref; have hb := hLw3.write_back
  rw [hst0, ok.injEq] at hr
  subst hr
  refine ⟨st0, back, hm, ?_⟩
  have hfl : q.qname.flat.length ≤ 255 := by rw [Dns.Wire.length_flat]; exact hv.2
  have hnl : q.qname.length < q.qname.flat.length := by
    rw [Dns.Wire.length_flat]; unfold Dns.Name.wireLength
    clear hat hle hfl hv
    induction q.qname <;> simp_all; omega
  obtain ⟨r, cur', hwalk, _hr17⟩ := DnsResponderEcho.expand_flat query 0#usize (by omega) q.qname hv.1
    asked.name.start 0#usize 0#usize st0 (by rw [hstart]; exact hat) (by rw [hstart]; exact hle)
    (by simp; omega) (by simp only [Slice.length] at hstl ⊢; simp; omega) (by omega)
    (by simp; simp [Slice.length] at hle; omega)
  obtain ⟨hr, hcur⟩ := _hr17
  have hexp : responder.read.expand query asked.name.start st0 0#usize = ok (some r, cur') :=
    (DnsEffect.Responder.Read.expand_effect query asked.name.start st0 0#usize (some r, cur')).mpr
      ⟨by simp only [Slice.length] at *; omega, hwalk⟩
  refine ⟨r, cur', hexp, ?_⟩
  have hrv : r.val = q.qname.flat.length := by rw [hr]; simp
  have hcl : cur'.length = st0.length := by
    have := DnsEffect.Responder.Names.copied_length query.val st0.val asked.name.start.val
      ((0#usize : Std.Usize).val + (0#usize : Std.Usize).val) q.qname.flat.length
      (by rw [hstart]; simpa [Slice.length] using hle) (by simp [Slice.length] at hstl ⊢; omega)
    simp only [Slice.length]; rw [hcur, this]
  have hst' := hb cur' hcl
  obtain ⟨rows, hrows⟩ := hsec
  have h1 := hrows1 rows hrows
  -- the question staged in full at the front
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
  have hpre : DnsResponderFinish.PreStaged MI { self with arenas := { self.arenas with stage := back cur' } }
      (echoReply Q.opt.isSome rcode r asked (anyOf on)) [q] [] [] ([] ++ []) := by
    refine ⟨cur', rows, {
      stage_ref := hst', sections_ref := hrows, staged_room := ?_,
      stage_max := by rw [hcl]; exact hmax0, sections_pos := h1, answers_len := rfl, authorities_len := rfl,
      additional_len := by simp [echoReply, DnsBuild.reply], sections_fit := ?_, echo_true := ?_, echo_false := ?_,
      answers_flat := ?_, authorities_flat := ?_, additional_flat := ?_ }⟩
    · simp only [echoReply, DnsBuild.reply]; rw [hrv, hcl]; omega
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
  have hrcv : (echoMsg self.config.udp_payload Q rcode q).rcode = rcode.val := by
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
  obtain ⟨hfits, hsend, hrules⟩ := echo_rules (hdrOf Q rcode) q hv
    (if Q.opt.isSome then some (optOf self.config.udp_payload rcode.val (doOf Q) false) else none)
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
  have hoptfor : DnsResponderFinish.optFor
      ({ self with arenas := { self.arenas with stage := back cur' } } : responder.Server M Z R B O S X).config.udp_payload
      Q (echoReply Q.opt.isSome rcode r asked (anyOf on)) =
      (if Q.opt.isSome then some (optOf self.config.udp_payload rcode.val (doOf Q) false) else none) := by
    unfold DnsResponderFinish.optFor echoReply; rfl
  have hlenE : (Dns.Encode.message (echoMsg self.config.udp_payload Q rcode q)).length ≤ 288 := by
    unfold echoMsg
    rw [message_length]
    have hq4 := question_length q.qname q.qtype q.qclass
    have hfl' : q.qname.flat.length ≤ 255 := hfl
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
  obtain ⟨room, hroom, len, _hr15⟩ := DnsResponderFinish.finish_gen MI
    { self with arenas := { self.arenas with stage := back cur' } } Q
    (echoReply Q.opt.isSome rcode r asked (anyOf on))
    on [q] [] [] [] [] hlaw htr hpre rfl rfl (by simp [echoReply, DnsBuild.reply]; exact hrc16)
    (by rw [hoptfor]; simpa [echoReply, DnsBuild.reply, hdrOf] using hfits)
    (by rw [hoptfor]; simpa [echoReply, DnsBuild.reply, hdrOf] using hsend)
    (by rw [hoptfor]; simpa [echoReply, DnsBuild.reply, hdrOf] using hrules)
    out hout hout'
  obtain ⟨self'', out', hfin, _hr16⟩ := _hr15; obtain ⟨hfr, hol, hsent⟩ := _hr16
  obtain ⟨-, hroom512⟩ : ∃ l, 512 ≤ room.val := by
    obtain ⟨l, hl, hlv⟩ :=
      DnsResponderError.limit_ge on Q self.config.udp_payload self.config.nocookie_udp_bytes_max
    rw [hroom, ok.injEq] at hl; subst hl; exact ⟨room, hlv⟩
  refine ⟨len, self'', out', ⟨hfin, DnsResponderFinish.Frame.trans ⟨back cur', self.arenas.sections, self.scratch, { eq := rfl, stage := fun x hx => by rw [hst0, ok.injEq] at hx; subst hx; exact ⟨cur', hst', hcl⟩, sections := fun x hx => ⟨x, hx, rfl⟩ }⟩ hfr, hol, ?_⟩⟩
  have hlenE' := hlenE
  rw [hoptfor] at hsent
  have hE : DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
      Dns.beBytes 2 (flagsAT Q.flags.val (echoReply Q.opt.isSome rcode r asked (anyOf on)).rcode.val
        (echoReply Q.opt.isSome rcode r asked (anyOf on)).aa false))) [q] [] []
      (if Q.opt.isSome then some (optOf self.config.udp_payload rcode.val (doOf Q) false) else none) ([] ++ []) =
      echoMsg self.config.udp_payload Q rcode q := by
    simp [echoMsg, echoReply, DnsBuild.reply, hdrOf]
  rw [hE] at hsent
  rcases hsent with ⟨-, hw⟩ | ⟨hbig, -⟩ | ⟨hbig, -⟩
  · exact ⟨hw, by simpa [echoMsg] using hfits, by simpa [echoMsg] using hsend, ⟨hrcv, hlenE'⟩⟩
  · omega
  · omega

/-! ## The echoing reply serves its query -/

/-- `AnswerServes` of the reply echoing the question that `finish` wrote, to a
query that decodes with QR clear and that one question: from the reply's
RCODE (an error), its OPT rules, the NOTIMP rule and the zone rules where
they apply. -/
theorem echo_served (p : Dns.Run.Responder) (hopq : p.opq = true)
    (hra : p.recursionAvailable = false) (on : Dns.Transport)
    (query : Slice U8) (m : Dns.Message) (hd : Dns.decodeLenient (wireOf query.val) = .ok m)
    (hqr : m.header.qr = false) (Q : responder.read.Query)
    (hid : Q.id.val = Dns.be16 (wireOf query.val) 0) (hfl : Q.flags.val = Dns.be16 (wireOf query.val) 2)
    (q : Dns.Question) (hq : m.question = [q]) (payload rcode : Std.U16)
    (hfits : Dns.Wire.MessageFits (echoMsg payload Q rcode q))
    (hsend : Dns.SenderRules (echoMsg payload Q rcode q))
    (len : Std.Usize) (out' : Slice U8) (hw : Wrote len out' (echoMsg payload Q rcode q))
    (hle : (Dns.Encode.message (echoMsg payload Q rcode q)).length ≤ 512)
    (hrc : (echoMsg payload Q rcode q).rcode ≠ Dns.Rcode.noError)
    (hnone : m.opt? = none → Q.opt.isSome = false)
    (hsome : ∀ o, m.opt? = some o → Q.opt.isSome = true ∧ doOf Q = o.dnssecOk ∧
      (o.version.val ≠ 0 ↔ (echoMsg payload Q rcode q).rcode = Dns.Rcode.badVers))
    (hni : p.supportedOpcode m.header.opcode = false → ¬ Dns.StandardQuestionOverflow m →
      ((∃ o, m.opt? = some o ∧ o.version.val ≠ 0) → (echoMsg payload Q rcode q).rcode = Dns.Rcode.badVers) ∧
      ((¬ ∃ o, m.opt? = some o ∧ o.version.val ≠ 0) → (echoMsg payload Q rcode q).rcode = Dns.Rcode.notImp))
    (hzone : m.header.opcode.val = Dns.Opcode.query → ¬ Dns.StandardQuestionOverflow m →
      (∀ o, m.opt? = some o → o.version.val = 0) →
      ¬ Dns.Run.TransferRefusal m (echoMsg payload Q rcode q) →
      ¬ Dns.Run.ServerFailure (echoMsg payload Q rcode q) →
      ∀ z ∈ p.zones, Dns.Run.ServedZoneRules p.zones m (echoMsg payload Q rcode q) z) :
    AnswerServes p on (wireOf query.val) (.Reply len) out' := by
  obtain ⟨hlen, htake⟩ := hw
  have hdw : Dns.decodeWith p.opq (wireOf query.val) = .ok m := by rw [hopq]; exact hd
  obtain ⟨h12w, hhdr⟩ := DnsResponderQuery.decoded_header _ _ _ hdw
  have h12 : 12 ≤ query.val.length := by simpa [wireOf] using h12w
  have _hbh := DnsResponderBare.bare_header query.val h12 Q.id.val Q.flags.val rcode.val hid hfl
  have eqr := _hbh.qr; have eid := _hbh.id_eq; have eop := _hbh.opcode_eq; have erd := _hbh.rd_eq
  have ecd := _hbh.cd_eq; have ead := _hbh.ad; have eaa := _hbh.aa; have etc := _hbh.tc; have era := _hbh.ra
  have hH : (echoMsg payload Q rcode q).header =
      Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++ Dns.beBytes 2 (flagWord Q.flags.val rcode.val)) := by
    simp [echoMsg, hdrOf, DnsResponderTrunc.reply, flagsAT_ff]
  have hwt : wireOf (out'.val.take len.val) =
      (out'.val.map (fun x : U8 => UInt8.ofBitVec x.bv)).take len.val := by
    simp [wireOf, List.map_take]
  have hopt : (echoMsg payload Q rcode q).opt? =
      (if Q.opt.isSome then some (optOf payload rcode.val (doOf Q) false) else none) := by
    unfold echoMsg; rw [DnsResponderTrunc.reply_opt]
  refine ⟨?_, ?_⟩
  · have hl := congrArg List.length htake
    rw [List.length_take, ← hlen] at hl
    have : (out'.val.map (fun x : U8 => UInt8.ofBitVec x.bv)).length = out'.length := by
      simp [Slice.length]
    omega
  · intro src dst rs rd haddr htcp
    rw [hwt, htake]
    refine DnsResponderServed.servedOk_bare p on src dst rs rd (wireOf query.val) _ m _ hdw hqr
      haddr htcp (Dns.Spelling.encodes_message hfits hsend) hle hra
      (by rw [hH]; exact eqr) (by rw [hH, hhdr]; exact eid) (by rw [hH, hhdr]; exact eop)
      (by rw [hH, hhdr]; exact erd) (by rw [hH, hhdr]; exact ecd) (by rw [hH]; exact ead)
      (by rw [hH]; exact eaa) (by rw [hH]; exact etc) (by rw [hH]; exact era) rfl rfl
      (by unfold echoMsg; rw [DnsResponderTrunc.reply_additionalRRs]) hrc ?_ ?_ ?_ ?_ hsend hni hzone
    · rw [hq]; exact Or.inl rfl
    · intro h; have h2 := h.2; rw [hq] at h2; exact absurd h2 (by simp)
    · intro h; rw [hopt, hnone h]; rfl
    · intro o ho
      obtain ⟨hs, hdo, hiff⟩ := hsome o ho
      refine ⟨⟨optOf payload rcode.val (doOf Q) false, by rw [hopt, hs]; rfl, rfl, by simp [optOf, hdo]⟩,
        fun _ => hiff⟩

/-! ## The three branches -/

/-- What the three branches share: the reader's view of a query that decodes
with one question, staged by `expand`, and `finish` on the echoing reply. -/
structure EchoCommonAt (MI : responder.Memory M Z R B O S X) (s0 : responder.Server M Z R B O S X)
    (on : responder.Transport) (query out : Slice U8) (m : Dns.Message) (q : Dns.Question)
    (rcode : Std.U16) (Q : responder.read.Query) (asked : responder.read.Asked) : Prop where
  read_ok : responder.read.read query = ok Q
  id_val : Q.id.val = Dns.be16 (wireOf query.val) 0
  flags_val : Q.flags.val = Dns.be16 (wireOf query.val) 2
  len_ge12 : 12 ≤ query.val.length
  qr_clear : Dns.octet (wireOf query.val) 2 < 128
  opcode_zero : Q.flags.val / 2048 % 16 = 0
  whole_true : Q.whole = true
  qdcount_one : Q.qdcount.val = 1
  first_eq : Q.first = some asked
  kind_eq : asked.kind.val = q.qtype.val
  class_eq : asked.class.val = q.qclass.val
  opt_none : m.opt? = none → Q.opt_present = false ∧ Q.opt = none
  opt_some : ∀ o, m.opt? = some o → Q.opt_present = true ∧ ∃ op, Q.opt = some op ∧
    op.payload.val = o.udpPayloadSize.val ∧
    op.ttl.val / 2 ^ 16 % 256 = o.version.val ∧ (op.ttl.val / 2 ^ 15 % 2 == 1) = o.dnssecOk
  finish_stage : ∃ s back, MI.coreconvertAsMutSelf_StageSliceU8Inst.as_mut s0.arenas.stage = ok (s, back) ∧
    ∃ len1 s1, responder.read.expand query asked.name.start s 0#usize = ok (some len1, s1) ∧
    ∃ len s' out', responder.write.Server.finish MI
        { s0 with arenas := { s0.arenas with stage := back s1 } } Q
        (echoReply Q.opt.isSome rcode len1 asked (anyOf on)) on out = ok (.Reply len, s', out') ∧
      DnsResponderBare.Frame MI s0 s' ∧ out'.length = out.length ∧
      Wrote len out' (echoMsg s0.config.udp_payload Q rcode q) ∧
      Dns.Wire.MessageFits (echoMsg s0.config.udp_payload Q rcode q) ∧
      Dns.SenderRules (echoMsg s0.config.udp_payload Q rcode q) ∧
      (echoMsg s0.config.udp_payload Q rcode q).rcode = rcode.val ∧
      (Dns.Encode.message (echoMsg s0.config.udp_payload Q rcode q)).length ≤ 288

theorem echo_common (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (on : responder.Transport) (query out : Slice U8) (hlaw : DnsResponderArena.MemoryLawful MI)
    (htr : self.truncate = .AsNeeded)
    (st0 : Slice U8) (hst0 : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st0)
    (hstl : 262 ≤ st0.length) (hmax0 : st0.length + 65600 ≤ Usize.max)
    (hrows1 : ∀ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows →
      1 ≤ rows.length)
    (hsec : ∃ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows)
    (hout : 65535 ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max)
    (hmax : query.val.length + 65600 ≤ Usize.max)
    (m : Dns.Message) (hd : Dns.decodeLenient (wireOf query.val) = .ok m)
    (hqr : m.header.qr = false) (hop : m.header.opcode.val = 0) (q : Dns.Question) (hq : m.question = [q])
    (rcode : Std.U16)
    (hrc : rcode.val ≤ Dns.Rcode.yxDomain ∨ (rcode.val = Dns.Rcode.badVers ∧ ∃ o, m.opt? = some o)) :
    ∃ Q asked, EchoCommonAt MI self on query out m q rcode Q asked := by
  obtain ⟨Q, evs, _hdr⟩ := DnsResponderBare.decoded_reads query hmax m hd hqr
  have h12 := _hdr.len12; have hqr8 := _hdr.qr_octet; have hread := _hdr.ok_eq; have hid := _hdr.id_val
  have hfl := _hdr.flags_val; have hqdQ := _hdr.qdcount_val; have hW := _hdr.whole_true; have hopQ := _hdr.opcode_val
  have hk := _hdr.kept; have hn := _hdr.opt_none; have hs := _hdr.opt_some; have hev := _hdr.events
  obtain ⟨asked, _hfa⟩ := DnsResponderEcho.first_asked query m hd Q evs hk hev q [] hq
  have hfirst := _hfa.first_eq; have hstart := _hfa.start_12; have hkind := _hfa.kind_eq; have hclass := _hfa.class_eq
  have hat := _hfa.name_at; have hle := _hfa.name_fits; have hv := _hfa.name_valid
  have hrc' : rcode.val ≤ Dns.Rcode.yxDomain ∨ (rcode.val = Dns.Rcode.badVers ∧ Q.opt.isSome = true) := by
    rcases hrc with h | ⟨h1, o, ho⟩
    · exact Or.inl h
    · obtain ⟨-, op, hQo, -⟩ := hs o ho
      exact Or.inr ⟨h1, by simp [hQo]⟩
  obtain ⟨s, back, hm, _hr6⟩ := echo_finish MI self Q on query out asked q rcode hlaw htr st0 hst0 hstl hmax0 hrows1 hsec hmax hat hle hv
      hstart hkind.symm hclass.symm hrc' hout hout'
  obtain ⟨len1, s1, hexp, _hr7⟩ := _hr6; obtain ⟨len, self', out', _hr8⟩ := _hr7
  obtain ⟨hfin, hfr, hol, _hr9⟩ := _hr8; obtain ⟨hw, hfits, hsend, _hr10⟩ := _hr9
  obtain ⟨hrcv, hlenE⟩ := _hr10
  exact ⟨Q, asked, {
    read_ok := hread, id_val := hid, flags_val := hfl, len_ge12 := h12, qr_clear := hqr8,
    opcode_zero := by rw [hopQ, hop], whole_true := hW, qdcount_one := by rw [hqdQ, hq]; rfl,
    first_eq := hfirst, kind_eq := hkind, class_eq := hclass, opt_none := hn, opt_some := hs,
    finish_stage := ⟨s, back, hm, ⟨len1, s1, hexp, ⟨len, self', out', ⟨hfin, hfr, hol, ⟨hw, hfits, hsend, ⟨hrcv, hlenE⟩⟩⟩⟩⟩⟩ }⟩

theorem doOf_eq (Q : responder.read.Query) (op : responder.read.Opt) (h : Q.opt = some op) :
    doOf Q = (op.ttl.val / 2 ^ 15 % 2 == 1) := by
  simp [doOf, h]

/-- RFC 6891 6.1.3: to a standard query that decodes with QR clear and one
question, whose OPT asks for a VERSION other than 0, `Server::answer`
replies BADVERS with the question (and OPT, VERSION 0), changing only the
frame; the reply serves the query for every responder reading as
`Dns.decodeLenient` does, offering no recursion and implementing QUERY. -/
theorem answer_badvers_echo (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (on : responder.Transport) (query out : Slice U8) (ask : responder.Ask)
    (hlaw : DnsResponderArena.MemoryLawful MI)
    (htr : self.truncate = .AsNeeded)
    (st0 : Slice U8) (hst0 : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st0)
    (hstl : 262 ≤ st0.length) (hmax0 : st0.length + 65600 ≤ Usize.max)
    (hrows1 : ∀ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows →
      1 ≤ rows.length)
    (hsec : ∃ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows)
    (hout : 65535 ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max)
    (hmax : query.val.length + 65600 ≤ Usize.max)
    (m : Dns.Message) (hd : Dns.decodeLenient (wireOf query.val) = .ok m)
    (hqr : m.header.qr = false) (hop : m.header.opcode.val = 0) (q : Dns.Question) (hq : m.question = [q])
    (hbad : ∃ o, m.opt? = some o ∧ o.version.val ≠ 0) :
    Nonempty (DnsResponderBare.Answered MI self on query out ask fun o out' =>
      ∀ (p : Dns.Run.Responder) (t : Dns.Transport), p.opq = true → p.recursionAvailable = false →
        p.supportedOpcode m.header.opcode = true →
        AnswerServes p t (wireOf query.val) o out') := by
  obtain ⟨o0, ho0, hv0⟩ := hbad
  have hbv : responder.write.BADVERS.val = Dns.Rcode.badVers := by
    rw [DnsEffect.Responder.Write.BADVERS_val]; rfl
  obtain ⟨Q, asked, _hec⟩ :=
    echo_common MI self on query out hlaw htr st0 hst0 hstl hmax0 hrows1 hsec hout hout' hmax m hd hqr hop q hq
      responder.write.BADVERS (Or.inr ⟨hbv, o0, ho0⟩)
  have hread := _hec.read_ok; have hid := _hec.id_val; have hfl := _hec.flags_val; have h12 := _hec.len_ge12
  have hqr8 := _hec.qr_clear; have hopQ := _hec.opcode_zero; have hW := _hec.whole_true; have hqd := _hec.qdcount_one
  have hfirst := _hec.first_eq; have hkind := _hec.kind_eq; have hclass := _hec.class_eq
  have hn := _hec.opt_none; have hs := _hec.opt_some
  obtain ⟨s, back, hm, _he1⟩ := _hec.finish_stage
  obtain ⟨len1, s1, hexp, _he2⟩ := _he1
  obtain ⟨len, self', out', _he3⟩ := _he2
  obtain ⟨hfin, hfr, hol, _he4⟩ := _he3
  obtain ⟨hw, hfits, hsend, _he5⟩ := _he4; obtain ⟨hrcv, hlenE⟩ := _he5
  have hroute := echo_route MI self on query out ask Q asked h12 hqr8 hread hopQ hW hqd hfirst s back hm
    len1 s1 hexp
  obtain ⟨_, op, hQo, _hr5⟩ := hs o0 ho0; obtain ⟨-, hver, hdo⟩ := _hr5
  have hvok : versionOk Q = false := by
    simp only [versionOk, hQo, beq_eq_false_iff_ne, ne_eq]
    rw [hver]; exact hv0
  rw [hvok] at hroute
  simp only [Bool.false_eq_true, ↓reduceIte] at hroute
  refine ⟨{
    outcome := .Reply len, server := self', out' := out', run := by rw [hroute]; exact hfin,
    frame := hfr, out_len := hol, serves := fun p t hopq hra hsup => ?_ }⟩
  refine echo_served p hopq hra t query m hd hqr Q hid hfl q hq self.config.udp_payload responder.write.BADVERS
    hfits hsend len out' hw (by omega) (by rw [hrcv, hbv]; decide) ?_ ?_ ?_ ?_
  · intro h; rw [h] at ho0; cases ho0
  · intro o ho
    rw [ho0] at ho; cases ho
    exact ⟨by simp [hQo], by rw [doOf_eq Q op hQo]; exact hdo, ⟨fun _ => by rw [hrcv, hbv], fun _ => hv0⟩⟩
  · intro h; rw [hsup] at h; cases h
  · intro _ _ hall; exact absurd (hall o0 ho0) hv0

/-- RFC 1034 4.3.5, "The AXFR may cause an error, such as refused": to a
standard query that decodes with QR clear and one question of QTYPE AXFR or
IXFR, with EDNS VERSION 0 or no OPT, `Server::answer` replies REFUSED with the
question and AA clear (`TransferRefusal`), changing only the frame; the reply
serves the query for every responder reading as `Dns.decodeLenient` does,
offering no recursion and implementing QUERY. -/
theorem answer_refused_transfer (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (on : responder.Transport) (query out : Slice U8) (ask : responder.Ask)
    (hlaw : DnsResponderArena.MemoryLawful MI)
    (htr : self.truncate = .AsNeeded)
    (st0 : Slice U8) (hst0 : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st0)
    (hstl : 262 ≤ st0.length) (hmax0 : st0.length + 65600 ≤ Usize.max)
    (hrows1 : ∀ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows →
      1 ≤ rows.length)
    (hsec : ∃ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows)
    (hout : 65535 ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max)
    (hmax : query.val.length + 65600 ≤ Usize.max)
    (m : Dns.Message) (hd : Dns.decodeLenient (wireOf query.val) = .ok m)
    (hqr : m.header.qr = false) (hop : m.header.opcode.val = 0) (q : Dns.Question) (hq : m.question = [q])
    (hver0 : ∀ o, m.opt? = some o → o.version.val = 0)
    (hxfr : q.qtype.val = 251 ∨ q.qtype.val = 252) :
    Nonempty (DnsResponderBare.Answered MI self on query out ask fun o out' =>
      ∀ (p : Dns.Run.Responder) (t : Dns.Transport), p.opq = true → p.recursionAvailable = false →
        p.supportedOpcode m.header.opcode = true →
        AnswerServes p t (wireOf query.val) o out') := by
  have hrf : responder.write.REFUSED.val = Dns.Rcode.refused := by
    rw [DnsEffect.Responder.Write.REFUSED_val]; rfl
  obtain ⟨Q, asked, _hec⟩ :=
    echo_common MI self on query out hlaw htr st0 hst0 hstl hmax0 hrows1 hsec hout hout' hmax m hd hqr hop q hq
      responder.write.REFUSED (Or.inl (by rw [hrf]; decide))
  have hread := _hec.read_ok; have hid := _hec.id_val; have hfl := _hec.flags_val; have h12 := _hec.len_ge12
  have hqr8 := _hec.qr_clear; have hopQ := _hec.opcode_zero; have hW := _hec.whole_true; have hqd := _hec.qdcount_one
  have hfirst := _hec.first_eq; have hkind := _hec.kind_eq; have hclass := _hec.class_eq
  have hn := _hec.opt_none; have hs := _hec.opt_some
  obtain ⟨s, back, hm, _he1⟩ := _hec.finish_stage
  obtain ⟨len1, s1, hexp, _he2⟩ := _he1
  obtain ⟨len, self', out', _he3⟩ := _he2
  obtain ⟨hfin, hfr, hol, _he4⟩ := _he3
  obtain ⟨hw, hfits, hsend, _he5⟩ := _he4; obtain ⟨hrcv, hlenE⟩ := _he5
  have hroute := echo_route MI self on query out ask Q asked h12 hqr8 hread hopQ hW hqd hfirst s back hm
    len1 s1 hexp
  have hvok : versionOk Q = true := by
    cases hQo : Q.opt with
    | none => simp [versionOk, hQo]
    | some op =>
      cases ho : m.opt? with
      | none => rw [(hn ho).2] at hQo; cases hQo
      | some o =>
        obtain ⟨_, op', hQo', _hr4⟩ := hs o ho; obtain ⟨-, hver, -⟩ := _hr4
        rw [hQo] at hQo'; cases hQo'
        have h0 := hver0 o ho
        simp only [versionOk, hQo, beq_iff_eq]
        rw [hver, h0]
  have hk : asked.kind.val = 251 ∨ asked.kind.val = 252 := by rw [hkind]; exact hxfr
  rw [hvok] at hroute
  simp only [↓reduceIte, hk] at hroute
  refine ⟨{
    outcome := .Reply len, server := self', out' := out', run := by rw [hroute]; exact hfin,
    frame := hfr, out_len := hol, serves := fun p t hopq hra hsup => ?_ }⟩
  have haa : (echoMsg self.config.udp_payload Q responder.write.REFUSED q).header.aa = false := by
    have hid' : Q.id.val < 2 ^ 16 := by scalar_tac
    have _hhdr := header_of Q.id.val (flagsAT Q.flags.val responder.write.REFUSED.val false false)
      hid' (flagsAT_lt _ _ _ _)
    have a4 := _hhdr.aa
    simp only [echoMsg, hdrOf, DnsResponderTrunc.reply]
    rw [a4, fa_aa]; rfl
  refine echo_served p hopq hra t query m hd hqr Q hid hfl q hq self.config.udp_payload responder.write.REFUSED
    hfits hsend len out' hw (by omega) (by rw [hrcv, hrf]; decide) ?_ ?_ ?_ ?_
  · intro h; rw [(hn h).2]; rfl
  · intro o ho
    obtain ⟨hpres, op, hQo, _hr3⟩ := hs o ho; obtain ⟨-, hver, hdo⟩ := _hr3
    refine ⟨by simp [hQo], by rw [doOf_eq Q op hQo]; exact hdo, ⟨fun h => absurd (hver0 o ho) h, fun h => ?_⟩⟩
    rw [hrcv, hrf] at h; exact absurd h (by decide)
  · intro h; rw [hsup] at h; cases h
  · intro _ _ _ hT
    have hx : q.qtype.val = Dns.RRType.axfr ∨ q.qtype.val = 251 := by
      have : Dns.RRType.axfr = 252 := rfl
      omega
    exact absurd ⟨⟨q, by rw [hq]; simp, hx⟩, by rw [hrcv, hrf], haa⟩ hT

/-- `standard` refuses QCLASS 0, NONE and ANY at once. -/
theorem standard_refused_class (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (b : Bool) (len : Std.Usize) (asked : responder.read.Asked)
    (on : responder.Transport) (out : Slice U8) (ask : responder.Ask)
    (any : responder.write.AnyAnswer := .All)
    (hcls : asked.class.val = 0 ∨ 254 ≤ asked.class.val) :
    responder.resolve.Server.standard MI self Q (echoReply b responder.write.NOERROR len asked any) on out ask =
      responder.write.Server.finish MI self Q (echoReply b responder.write.REFUSED len asked any) on out := by
  have hc : DnsEffect.Responder.Resolve.badClassB (echoReply b responder.write.NOERROR len asked any) =
      true := by
    simp only [DnsEffect.Responder.Resolve.badClassB, Bool.or_eq_true, decide_eq_true_eq]
    rcases hcls with h | h
    · have h0 : asked.class = 0#u16 := UScalar.eq_of_val_eq (by rw [h]; rfl)
      simp [echoReply, DnsBuild.reply, h0]
    · have h0 : 254#u16 ≤ asked.class := by scalar_tac
      simp [echoReply, DnsBuild.reply, h0]
  rw [DnsEffect.Responder.Resolve.Standard.eq_refused hc]
  rfl

/-- RFC 1034 3.7.1, RFC 1035 3.2.5: to a standard query that decodes with QR
clear and one question of QCLASS 0, NONE or ANY, of a QTYPE other than AXFR and
IXFR, with EDNS VERSION 0 or no OPT, `Server::answer` replies REFUSED with the
question, changing only the frame; the reply serves the query for every
responder reading as `Dns.decodeLenient` does, offering no recursion,
implementing QUERY, whose zones are structured and of a class 1 to 253. -/
theorem answer_refused_class (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (on : responder.Transport) (query out : Slice U8) (ask : responder.Ask)
    (hlaw : DnsResponderArena.MemoryLawful MI)
    (htr : self.truncate = .AsNeeded)
    (st0 : Slice U8) (hst0 : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st0)
    (hstl : 262 ≤ st0.length) (hmax0 : st0.length + 65600 ≤ Usize.max)
    (hrows1 : ∀ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows →
      1 ≤ rows.length)
    (hsec : ∃ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows)
    (hout : 65535 ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max)
    (hmax : query.val.length + 65600 ≤ Usize.max)
    (m : Dns.Message) (hd : Dns.decodeLenient (wireOf query.val) = .ok m)
    (hqr : m.header.qr = false) (hop : m.header.opcode.val = 0) (q : Dns.Question) (hq : m.question = [q])
    (hver0 : ∀ o, m.opt? = some o → o.version.val = 0)
    (hxfr : ¬ (q.qtype.val = 251 ∨ q.qtype.val = 252))
    (hcls : q.qclass.val = 0 ∨ 254 ≤ q.qclass.val) :
    Nonempty (DnsResponderBare.Answered MI self on query out ask fun o out' =>
      ∀ (p : Dns.Run.Responder) (t : Dns.Transport), p.opq = true → p.recursionAvailable = false →
        p.supportedOpcode m.header.opcode = true →
        (∀ z ∈ p.zones, Dns.ZoneStructure z.1 z.2.1 z.2.2 ∧ 1 ≤ z.2.1.val ∧ z.2.1.val ≤ 253) →
        AnswerServes p t (wireOf query.val) o out') := by
  have hrf : responder.write.REFUSED.val = Dns.Rcode.refused := by
    rw [DnsEffect.Responder.Write.REFUSED_val]; rfl
  obtain ⟨Q, asked, _hec⟩ :=
    echo_common MI self on query out hlaw htr st0 hst0 hstl hmax0 hrows1 hsec hout hout' hmax m hd hqr hop q hq
      responder.write.REFUSED (Or.inl (by rw [hrf]; decide))
  have hread := _hec.read_ok; have hid := _hec.id_val; have hfl := _hec.flags_val; have h12 := _hec.len_ge12
  have hqr8 := _hec.qr_clear; have hopQ := _hec.opcode_zero; have hW := _hec.whole_true; have hqd := _hec.qdcount_one
  have hfirst := _hec.first_eq; have hkind := _hec.kind_eq; have hclass := _hec.class_eq
  have hn := _hec.opt_none; have hs := _hec.opt_some
  obtain ⟨s, back, hm, _he1⟩ := _hec.finish_stage
  obtain ⟨len1, s1, hexp, _he2⟩ := _he1
  obtain ⟨len, self', out', _he3⟩ := _he2
  obtain ⟨hfin, hfr, hol, _he4⟩ := _he3
  obtain ⟨hw, hfits, hsend, _he5⟩ := _he4; obtain ⟨hrcv, hlenE⟩ := _he5
  have hroute := echo_route MI self on query out ask Q asked h12 hqr8 hread hopQ hW hqd hfirst s back hm
    len1 s1 hexp
  have hvok : versionOk Q = true := by
    cases hQo : Q.opt with
    | none => simp [versionOk, hQo]
    | some op =>
      cases ho : m.opt? with
      | none => rw [(hn ho).2] at hQo; cases hQo
      | some o =>
        obtain ⟨_, op', hQo', _hr2⟩ := hs o ho; obtain ⟨-, hver, -⟩ := _hr2
        rw [hQo] at hQo'; cases hQo'
        have h0 := hver0 o ho
        simp only [versionOk, hQo, beq_iff_eq]
        rw [hver, h0]
  have hk : ¬ (asked.kind.val = 251 ∨ asked.kind.val = 252) := by rw [hkind]; exact hxfr
  rw [hvok] at hroute
  simp only [↓reduceIte, hk] at hroute
  rw [standard_refused_class MI _ Q _ len1 asked on out ask (anyOf on) (by rw [hclass]; exact hcls)] at hroute
  refine ⟨{
    outcome := .Reply len, server := self', out' := out', run := by rw [hroute]; exact hfin,
    frame := hfr, out_len := hol, serves := fun p t hopq hra hsup hzs => ?_ }⟩
  refine echo_served p hopq hra t query m hd hqr Q hid hfl q hq self.config.udp_payload responder.write.REFUSED
    hfits hsend len out' hw (by omega) (by rw [hrcv, hrf]; decide) ?_ ?_ ?_ ?_
  · intro h; rw [(hn h).2]; rfl
  · intro o ho
    obtain ⟨hpres, op, hQo, _hr1⟩ := hs o ho; obtain ⟨-, hver, hdo⟩ := _hr1
    refine ⟨by simp [hQo], by rw [doOf_eq Q op hQo]; exact hdo, ⟨fun h => absurd (hver0 o ho) h, fun h => ?_⟩⟩
    rw [hrcv, hrf] at h; exact absurd h (by decide)
  · intro h; rw [hsup] at h; cases h
  · intro _ _ _ _ _ z hz
    obtain ⟨hzs1, hc1, hc2⟩ := hzs z hz
    refine DnsResponderBare.zone_rules_error z.1 z.2.1 z.2.2 m _ hzs1 (by rw [hrcv, hrf]; decide)
      (by rw [hrcv, hrf]; decide) (by rw [hrcv, hrf]; decide) ?_
    intro qn hqn heq
    rw [hq, List.mem_singleton] at hqn
    subst hqn
    have := congrArg Fin.val heq
    omega

end DnsResponderEchoed
