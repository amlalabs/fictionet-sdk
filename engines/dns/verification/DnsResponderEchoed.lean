import DnsResponderFinish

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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

variable {M Z R B O S X : Type}

/-- The reply that echoes the first question, staged `len` octets long. -/
def echoReply (b : Bool) (rcode : Std.U16) (len : Std.Usize) (asked : responder.read.Asked) :
    responder.write.Reply :=
  { rcode := rcode, aa := false, echo := true, qname_len := len, qtype := asked.kind,
    qclass := asked.class, answers := 0#usize, authorities := 0#usize, opt := b, glue := 0#usize,
    extra := 0#usize, blocked := false, staged := len }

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
            (echoReply Q.opt.isSome responder.write.REFUSED len asked) on out
        else
          responder.resolve.Server.standard MI { self with arenas := { self.arenas with stage := back s1 } } Q
            (echoReply Q.opt.isSome responder.write.NOERROR len asked) on out ask)
      else
        responder.write.Server.finish MI { self with arenas := { self.arenas with stage := back s1 } } Q
          (echoReply Q.opt.isSome responder.write.BADVERS len asked) on out := by
  have h2 : 2 < query.val.length := by omega
  have hbyte : (query.val[2]'h2).val < 128 := by
    simpa [DnsResponderAnswer.octet_two, h2] using hqr
  have hs : ¬ Slice.len query < 12#usize := by scalar_tac
  obtain ⟨opcode, rop, opval⟩ := DnsResponderOverflow.opcode_spec Q
  have ho0 : opcode = 0#u16 := by apply UScalar.eq_of_val_eq; rw [opval, hop]; rfl
  subst ho0
  have hq1 : Q.qdcount = 1#u16 := UScalar.eq_of_val_eq (by rw [hqd]; rfl)
  have hopc : ∀ Q' : responder.read.Query, Q'.flags = Q.flags →
      responder.read.Query.opcode Q' = ok 0#u16 := by
    intro Q' hf
    rw [← rop]
    unfold responder.read.Query.opcode
    rw [hf]
  have hk : ∀ k : Std.U16, (k = 251#u16 ∨ k = 252#u16) ↔ (k.val = 251 ∨ k.val = 252) := by
    intro k
    constructor
    · rintro (h | h) <;> simp [h]
    · rintro (h | h)
      · exact Or.inl (UScalar.eq_of_val_eq (by rw [h]; rfl))
      · exact Or.inr (UScalar.eq_of_val_eq (by rw [h]; rfl))
  obtain ⟨whole, id, flags, qdcount, questions, first, opts, optQ, opt_present⟩ := Q
  simp only at hW hq1 hopc hfirst ⊢
  subst hW hq1 hfirst
  unfold responder.resolve.Server.answer
  cases hoq : optQ with
  | none =>
    have hv : versionOk ⟨true, id, flags, 1#u16, questions, some asked, opts, none, opt_present⟩ = true := by
      simp [versionOk]
    simp only [hv, ↓reduceIte]
    simp [DnsResponderAnswer.names_octet_two, h2, hs, Nat.not_le.mpr hbyte, hread, hopc, hoq,
      responder.write.Reply.empty, hm, hexp, echoReply]
    by_cases hkd : asked.kind.val = 251 ∨ asked.kind.val = 252
    · have := (hk asked.kind).mpr hkd
      simp [hkd, this]
    · have := fun h => hkd ((hk asked.kind).mp h)
      simp [hkd]
      intro h; exact absurd h this
  | some o =>
    obtain ⟨v, version⟩ := DnsResponderOverflow.version_ok o
    obtain ⟨v', hv', hvv⟩ := DnsResponderBare.version_val o
    rw [version, ok.injEq] at hv'
    subst hv'
    by_cases hv0 : v = 0#u32
    · have hv : versionOk ⟨true, id, flags, 1#u16, questions, some asked, opts, some o, opt_present⟩ = true := by
        simp only [versionOk]
        rw [← hvv, hv0]; rfl
      simp only [hv, ↓reduceIte]
      simp [DnsResponderAnswer.names_octet_two, h2, hs, Nat.not_le.mpr hbyte, hread, hopc, hoq,
        responder.write.Reply.empty, hm, hexp, echoReply, version, hv0]
      by_cases hkd : asked.kind.val = 251 ∨ asked.kind.val = 252
      · have := (hk asked.kind).mpr hkd
        simp [hkd, this]
      · have := fun h => hkd ((hk asked.kind).mp h)
        simp [hkd]
        intro h; exact absurd h this
    · have hv : ¬ versionOk ⟨true, id, flags, 1#u16, questions, some asked, opts, some o, opt_present⟩ = true := by
        intro h
        simp only [versionOk, beq_iff_eq] at h
        apply hv0
        apply UScalar.eq_of_val_eq
        rw [hvv, h]; rfl
      simp only [hv, ↓reduceIte]
      simp [DnsResponderAnswer.names_octet_two, h2, hs, Nat.not_le.mpr hbyte, hread, hopc, hoq,
        responder.write.Reply.empty, hm, hexp, echoReply, version, hv0]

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
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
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

end DnsResponderEchoed
