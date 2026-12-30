import DnsEngine.Lemmas.Responder.Finish.Opt
import DnsEngine.Lemmas.Responder.MessageFields
import DnsEngine.Record.Clause.Encoder.MessageFits

/-! # `finish` on a reply without records

Such a reply has a header, the question if it was read, and an OPT record if the query has one. A server may always send it
(`sendable_question`), and it has 282 octets at most, so it is never truncated (`question_sent`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderError

namespace DnsResponderFinish

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X} {Q : responder.read.Query}
  {rp : responder.write.Reply} {qs : List Dns.Question} {on : responder.Transport} {out : Slice U8}

/-- A reply with one question or none, no RR and OPT with no option is within the field
limits, meets the sender rules (given its RCODE is a response's, or BADVERS with
OPT) and the RRSet rules. -/
theorem question_rules (H : Dns.Header) (qs : List Dns.Question) (one : qs.length ≤ 1) (valid : ∀ q ∈ qs, q.qname.Valid) (oo : Option Dns.Opt)
    (hoo : ∀ o, oo = some o → o.options = [] ∧ o.z.val = 0) (hz : H.z.val < 4) (hqr : H.qr = true)
    (hrc : (DnsResponderTrunc.reply H qs [] [] oo []).rcode ≤ Dns.Rcode.yxDomain ∨
      ((DnsResponderTrunc.reply H qs [] [] oo []).rcode = Dns.Rcode.badVers ∧ oo.isSome = true)) :
    Dns.Wire.MessageFits (DnsResponderTrunc.reply H qs [] [] oo []) ∧
    Dns.SenderRules (DnsResponderTrunc.reply H qs [] [] oo []) ∧
    Dns.ResponseRRSetRules (DnsResponderTrunc.reply H qs [] [] oo []) := by
  have hrecs : (DnsResponderTrunc.reply H qs [] [] oo []).records = [] := by
    rw [DnsResponderTrunc.reply_records]; rfl
  have hadd : (DnsResponderTrunc.reply H qs [] [] oo []).additionalRRs = [] := by
    rw [DnsResponderTrunc.reply_additionalRRs]
  have hopt := DnsResponderTrunc.reply_opt H qs [] [] oo []
  refine ⟨DnsEncoderFields.messageFits_iff.mpr
      { questions := ?_, answers := ?_, authorities := ?_, additionals := ?_, opt_count := ?_, counts := ?_ },
    DnsResponderSpec.senderRules_iff.mpr
      { z := ?_, rcode := ?_, ttl := ?_, not_query_only := ?_, srv := ?_, any_class_add := ?_,
        not_any_class := ?_, not_tsig := ?_, tsig_form := ?_, opt_form := ?_, tsig_last := ?_,
        one_question := ?_ },
    DnsResponderSpec.responseRRSetRules_iff.mpr
      { ttls := ?_, no_dup := ?_, answer_sep := ?_, authority_sep := ?_, no_soa := ?_ }⟩
  · exact valid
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
  · cases oo <;> simp [DnsResponderTrunc.reply, addsOf, Dns.CountsFit] <;> omega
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
  · exact fun _ => one
  · intro a ha; rw [hrecs] at ha; cases ha
  · rw [hrecs]; exact List.Pairwise.nil
  · intro a ha; simp [DnsResponderTrunc.reply] at ha
  · intro a ha; simp [DnsResponderTrunc.reply] at ha
  · intro r hr; rw [hadd] at hr; cases hr

/-- The RCODE of a message is the one of the reply. -/
theorem messageOf_rcode {payload : Std.U16} {an ns ar : List Dns.RR} (rcode : RcodeAllowed rp) :
    (messageOf payload Q rp qs an ns ar).rcode = rp.rcode.val := by
  replace rcode : rp.rcode.val ≤ 6 ∨ (rp.rcode.val = 16 ∧ rp.opt = true) := rcode
  have low : (replyHeader Q rp false).rcode.val = rp.rcode.val % 16 := by
    rw [replyHeader, (header_of Q.id.val _ (by scalar_tac) (flagsAT_lt _ _ _ _)).rcode_val, fa_rcode]
    rfl
  rw [Dns.Message.rcode, messageOf, DnsResponderTrunc.reply_opt, optFor]
  cases opt : rp.opt with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, DnsResponderTrunc.reply, low]
    simp only [opt, Bool.false_eq_true, and_false, or_false] at rcode
    omega
  | true => simp only [↓reduceIte, optOf, DnsResponderTrunc.reply, low]; omega

/-- A server may send such a reply, with TC set or clear. -/
theorem question_allowed (payload : Std.U16) (one : qs.length ≤ 1) (valid : ∀ q ∈ qs, q.qname.Valid) (rcode : RcodeAllowed rp)
    (unblocked : rp.blocked = false) (tc : Bool) : let sent := DnsResponderTrunc.reply (replyHeader Q rp tc) qs [] [] (optFor payload Q rp) []
    Dns.Wire.MessageFits sent ∧ Dns.SenderRules sent ∧ Dns.ResponseRRSetRules sent := by
  have header := header_of Q.id.val (flagsAT Q.flags.val rp.rcode.val rp.aa tc) (by scalar_tac) (flagsAT_lt _ _ _ _)
  have isRcode : (DnsResponderTrunc.reply (replyHeader Q rp tc) qs [] [] (optFor payload Q rp) []).rcode = rp.rcode.val := by
    rw [← messageOf_rcode (Q := Q) (payload := payload) (qs := qs) (an := []) (ns := []) (ar := []) rcode]
    cases tc with
    | false => rfl
    | true => rw [replyHeader_tc _ _ true]; rfl
  refine question_rules (replyHeader Q rp tc) qs one valid (optFor payload Q rp)
    (fun o some_ => by
      simp only [optFor, optOf, unblocked] at some_
      split at some_ <;> cases some_
      exact ⟨rfl, rfl⟩)
    (by rw [replyHeader, header.z_val, fa_z]; omega) (by rw [replyHeader, header.qr, fa_qr]; rfl) (by
      rw [isRcode]
      exact rcode.imp_right fun ⟨bad, opt⟩ => ⟨bad, by simp [optFor, opt]⟩)

theorem sendable_question (hlaw : DnsResponderArena.MemoryLawful MI) (staged : PreStaged MI s rp qs [] [] [])
    (rcode : RcodeAllowed rp) (unblocked : rp.blocked = false) : Sendable MI s Q rp qs [] [] [] [] := by
  have none_ : 0 = rp.glue.val ∧ 0 = rp.extra.val := by
    obtain ⟨_, _, at_⟩ := staged
    have := at_.additional_len
    simp only [List.length_nil] at this
    omega
  have questions : qs.length ≤ 1 ∧ ∀ q ∈ qs, q.qname.Valid := by
    obtain ⟨_, _, at_⟩ := staged
    cases echo : rp.echo with
    | false => simp [at_.echo_false echo]
    | true =>
      obtain ⟨_, _, _, rfl, -, -, valid, -⟩ := at_.echo_true echo
      simpa using valid
  obtain ⟨fits, rules, sets⟩ := question_allowed (Q := Q) s.config.udp_payload questions.1 questions.2 rcode unblocked false
  exact sendable_of_pre hlaw staged none_.1 none_.2 (fun _ => rfl) rcode fits rules sets

/-- A reply without records and without an extended error has few octets. -/
theorem Sendable.question_few (is : Sendable MI s Q rp qs [] [] [] []) (unblocked : rp.blocked = false) :
    (Dns.Encode.message (messageOf s.config.udp_payload Q rp qs [] [] [])).length ≤ 282 := by
  have few := truncated_few (Q := Q) (rp := rp) s.config.udp_payload is.one is.valid
  rw [unblocked, truncatedOf, DnsResponderTrunc.message_length_header (replyHeader Q rp false)] at few
  exact few

/-- `finish` wrote the message `full` for the reply `rp`, which has no records, as `len` octets of `out'`. -/
structure QuestionSent (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (Q : responder.read.Query)
    (rp : responder.write.Reply) (on : responder.Transport) (out : Slice U8) (full : Dns.Message) (len : Usize)
    (s' : responder.Server M Z R B O S X) (out' : Slice U8) : Prop where
  run : responder.write.Server.finish MI s Q rp on .AsNeeded out = ok (.Reply len, s', out')
  frame : DnsResponderBare.Frame MI s s'
  out_len : out'.length = out.length
  wrote : Wrote len out' full
  fits : Dns.Wire.MessageFits full
  rules : Dns.SenderRules full
  rcode : full.rcode = rp.rcode.val
  few : (Dns.Encode.message full).length ≤ 282

theorem question_sent (hlaw : DnsResponderArena.MemoryLawful MI) (staged : PreStaged MI s rp qs [] [] [])
    (rcode : RcodeAllowed rp) (unblocked : rp.blocked = false)
    {full : Dns.Message} (isFull : messageOf s.config.udp_payload Q rp qs [] [] [] = full) (long : 65535 ≤ out.length)
    (short : out.length + 65600 ≤ Usize.max) : ∃ len s' out', QuestionSent MI s Q rp on out full len s' out' := by
  subst isFull
  have is := sendable_question (Q := Q) hlaw staged rcode unblocked
  have few := is.question_few unblocked
  obtain ⟨room, _, -, enough, chosen, -, sends⟩ := is.as_needed hlaw on
  obtain rfl := chosen.eq_whole (few.trans (by omega))
  obtain ⟨_, _, _, run, said, whole⟩ := sends short
  obtain ⟨len, rfl⟩ := whole long
  cases said with
  | whole wrote =>
    have writes := DnsResponderWrites.finish_writes hlaw run
    exact ⟨len, _, _, run, writes.frame, writes.length, wrote, is.fits, is.rules, messageOf_rcode rcode, few⟩

end DnsResponderFinish
