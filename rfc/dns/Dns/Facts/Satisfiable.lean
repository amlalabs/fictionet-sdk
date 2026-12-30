import Dns.Facts.Run
import Dns.Spec.Satisfiable

section

namespace Dns.Satisfiable
open Dns.Encode Dns.Run Dns.Resolver

/-! ## Deciding a decode -/

/-- Whether a decode produced exactly `t`. -/
def okIs {ε α : Type} [DecidableEq α] (d : Except ε α) (t : α) : Bool :=
  match d with
  | .ok m => decide (m = t)
  | .error _ => false

theorem of_okIs {ε α : Type} [DecidableEq α] {d : Except ε α} {t : α} (h : okIs d t = true) :
    d = .ok t := by
  unfold okIs at h
  split at h <;> simp_all

/-- Whether a decode failed. -/
def isError {ε α : Type} (d : Except ε α) : Bool :=
  match d with
  | .ok _ => false
  | .error _ => true

theorem of_isError {ε α : Type} {d : Except ε α} (h : isError d = true) : ∃ e, d = .error e := by
  unfold isError at h
  split at h
  · cases h
  · exact ⟨_, rfl⟩

/-- The TCP connection: both queries, framed and pipelined. -/
def stream : Bytes := tcpFrame (b q6) ++ tcpFrame (b q7)

/-! ### The run -/

/-- The authoritative server: decodes with the RFC 3597 4 recommended
profile, vouches for nothing (it validates nothing), may reply from any of
its addresses, and serves the authoritative zone `ex.` (`configured`). -/
def responder : Responder :=
  { opq := true
    authentic := fun _ => False
    permitted := fun _ => True
    addresses := [server.addr]
    zones := [(zone, 1, configured)]
    held := configured
    recursionAvailable := false }

def s1 : Served := ⟨.udp, client 40000, server, b q1, some (server, client 40000, b r1), false⟩
def s2 : Served := ⟨.udp, client 40001, server, b q2, some (server, client 40001, b r2), false⟩
def s3 : Served := ⟨.udp, other, server, b q3, some (server, other, b r3), false⟩
def s4 : Served := ⟨.udp, other, server, b q4, some (server, other, b r4), false⟩
def s5 : Served := ⟨.udp, client 40002, server, b q5, some (server, client 40002, b r5), false⟩
def s6 : Served := ⟨.tcp 1, client 40100, server, b q6, some (server, client 40100, b r6), false⟩
def s7 : Served := ⟨.tcp 1, client 40100, server, b q7, some (server, client 40100, b r7), false⟩
def s8 : Served := ⟨.udp, other, server, b q8, some (server, other, b r8), false⟩

def responderRun : ResponderRun := ⟨[s1, s2, s3, s4, s5, s6, s7, s8], [(1, stream)]⟩

def requestor : Requestor :=
  { opq := true, limits := limits, configured := false, learnedPayload := none, caching := true }

set_option linter.unusedSimpArgs false
-- The big TXT record keeps its two character-strings as `List.replicate`:
-- simp does not write out their 510 octets.
attribute [-simp] List.reduceReplicate
attribute [local simp] Message.records Message.additionalRRs Message.opt? Message.rcode isTsigOrSig0 Rcode.baseLimit RRType.isQueryOnly RRClass.any Rcode.formErr Rcode.badVers Rcode.noError Rcode.nxDomain Rcode.notImp StandardQuestionOverflow RRType.axfr Opt.dnssecOk RRType.a RRType.ns RRType.cname RRType.soa RRType.mx RRType.aaaa RRType.md RRType.mf RRType.mb RRType.mg RRType.mr RRType.any RRType.mailb RRType.maila Opcode.query
/-- The TSIG/SIG(0)-last rule holds when no entry before the last is one. -/
theorem tail_of_dropLast {α : Type} (l : List α) (p : α → Bool)
    (h : ∀ x ∈ l.dropLast, p x = false) :
    ∀ pre x post, l = pre ++ x :: post → p x = true → post = [] := by
  intro pre x post hl hx
  cases post with
  | nil => rfl
  | cons y ys =>
    have : x ∈ l.dropLast := by
      rw [hl, List.dropLast_append_cons, List.dropLast_cons_cons]
      simp
    simp [h x this] at hx

/-- The rules of `SenderRules`, with the TSIG-last rule in a form `decide`
reads. -/
theorem senderRules_of {m : Message} (h1 : m.header.z.val < 4)
    (h2 : m.rcode ≤ Rcode.baseLimit m.header.qr ∨
      (m.header.qr = true ∧ m.rcode = 9) ∨
      (m.header.qr = true ∧ m.rcode = Rcode.badVers ∧ m.opt?.isSome))
    (h3 : ∀ r ∈ m.records, r.ttlRaw.val < 2 ^ 31)
    (h4 : ∀ r ∈ m.records, RRType.isQueryOnly r.type.val = false)
    (h5 : ∀ r ∈ m.records, r.type.val ≠ 33)
    (h6 : ∀ r ∈ m.additional, ∀ x, r = .rr x → x.rclass.val ≠ RRClass.any)
    (h7 : ∀ r ∈ m.answer ++ m.authority, r.rclass.val ≠ RRClass.any)
    (h7a : ∀ r ∈ m.answer ++ m.authority, r.type.val ≠ 250)
    (h7b : ∀ r ∈ m.additionalRRs, r.type.val ≠ 250)
    (h8 : ∀ o ∈ m.opt?.toList, o.z.val = 0 ∧ ∀ op ∈ o.options, op.code.val ≠ 65535)
    (h9 : ∀ x ∈ m.additional.dropLast, isTsigOrSig0 x = false)
    (h10 : m.header.opcode.val = 0 → m.question.length ≤ 1) : SenderRules m :=
  ⟨h1, h2, h3, h4, fun r hr h _ => absurd h (h5 r hr),
    fun r hr x hx hc => absurd hc (h6 r hr x hx), h7, h7a,
    fun r hr h => absurd h (h7b r hr),
    fun o ho => h8 o (by rw [ho]; exact List.mem_singleton.mpr rfl), tail_of_dropLast _ _ h9, h10⟩

macro "sender_rules" : tactic =>
  `(tactic| (apply senderRules_of <;> simp +decide))


theorem decT_q1 : decodeWith true (b q1) = .ok q1 := of_okIs (by decide +kernel)
theorem dec_r1 : decode (b r1) = .ok r1 := of_okIs (by decide +kernel)
theorem lit_r1 : r1.literalSpelling (b r1) = true := by decide +kernel
theorem dec_q2 : decode (b q2) = .ok q2 := of_okIs (by decide +kernel)
theorem decT_q2 : decodeWith true (b q2) = .ok q2 := of_okIs (by decide +kernel)
theorem dec_r2 : decode (b r2) = .ok r2 := of_okIs (by decide +kernel)
theorem lit_r2 : r2.literalSpelling (b r2) = true := by decide +kernel
theorem dec_r3 : decode (b r3) = .ok r3 := of_okIs (by decide +kernel)
theorem lit_r3 : r3.literalSpelling (b r3) = true := by decide +kernel
theorem decT_q4 : decodeWith true (b q4) = .ok q4 := of_okIs (by decide +kernel)
theorem dec_r4 : decode (b r4) = .ok r4 := of_okIs (by decide +kernel)
theorem lit_r4 : r4.literalSpelling (b r4) = true := by decide +kernel
theorem dec_q5 : decode (b q5) = .ok q5 := of_okIs (by decide +kernel)
theorem decT_q5 : decodeWith true (b q5) = .ok q5 := of_okIs (by decide +kernel)
theorem lit_q5 : q5.literalSpelling (b q5) = true := by decide +kernel
theorem dec_full5 : decode (b full5) = .ok full5 := of_okIs (by decide +kernel)
theorem lit_full5 : full5.literalSpelling (b full5) = true := by decide +kernel
theorem dec_r5 : decode (b r5) = .ok r5 := of_okIs (by decide +kernel)
theorem lit_r5 : r5.literalSpelling (b r5) = true := by decide +kernel
theorem decT_q6 : decodeWith true (b q6) = .ok q6 := of_okIs (by decide +kernel)
theorem dec_r6 : decode (b r6) = .ok r6 := of_okIs (by decide +kernel)
theorem lit_r6 : r6.literalSpelling (b r6) = true := by decide +kernel
theorem decT_q7 : decodeWith true (b q7) = .ok q7 := of_okIs (by decide +kernel)
theorem dec_r7 : decode (b r7) = .ok r7 := of_okIs (by decide +kernel)
theorem lit_r7 : r7.literalSpelling (b r7) = true := by decide +kernel
theorem decT_q8 : decodeWith true (b q8) = .ok q8 := of_okIs (by decide +kernel)
theorem dec_r8 : decode (b r8) = .ok r8 := of_okIs (by decide +kernel)
theorem lit_r8 : r8.literalSpelling (b r8) = true := by decide +kernel
theorem dec_q9 : decode (b q9) = .ok q9 := of_okIs (by decide +kernel)
theorem lit_q9 : q9.literalSpelling (b q9) = true := by decide +kernel
theorem decT_q3 : ∃ e, decodeWith true (b q3) = .error e := of_isError (by decide +kernel)

theorem sr_r1 : SenderRules r1 := by sender_rules
theorem enc_r1 : Encodes r1 (b r1) := ⟨⟨r1, dec_r1, rfl⟩, lit_r1, sr_r1⟩
theorem sr_r2 : SenderRules r2 := by sender_rules
theorem enc_r2 : Encodes r2 (b r2) := ⟨⟨r2, dec_r2, rfl⟩, lit_r2, sr_r2⟩
theorem sr_r3 : SenderRules r3 := by sender_rules
theorem enc_r3 : Encodes r3 (b r3) := ⟨⟨r3, dec_r3, rfl⟩, lit_r3, sr_r3⟩
theorem sr_r4 : SenderRules r4 := by sender_rules
theorem enc_r4 : Encodes r4 (b r4) := ⟨⟨r4, dec_r4, rfl⟩, lit_r4, sr_r4⟩
theorem sr_q5 : SenderRules q5 := by sender_rules
theorem enc_q5 : Encodes q5 (b q5) := ⟨⟨q5, dec_q5, rfl⟩, lit_q5, sr_q5⟩
theorem sr_full5 : SenderRules full5 := by sender_rules
theorem enc_full5 : Encodes full5 (b full5) := ⟨⟨full5, dec_full5, rfl⟩, lit_full5, sr_full5⟩
theorem sr_r5 : SenderRules r5 := by sender_rules
theorem enc_r5 : Encodes r5 (b r5) := ⟨⟨r5, dec_r5, rfl⟩, lit_r5, sr_r5⟩
theorem sr_r6 : SenderRules r6 := by sender_rules
theorem enc_r6 : Encodes r6 (b r6) := ⟨⟨r6, dec_r6, rfl⟩, lit_r6, sr_r6⟩
theorem sr_r7 : SenderRules r7 := by sender_rules
theorem enc_r7 : Encodes r7 (b r7) := ⟨⟨r7, dec_r7, rfl⟩, lit_r7, sr_r7⟩
theorem sr_r8 : SenderRules r8 := by sender_rules
theorem enc_r8 : Encodes r8 (b r8) := ⟨⟨r8, dec_r8, rfl⟩, lit_r8, sr_r8⟩
theorem sr_q9 : SenderRules q9 := by sender_rules
theorem enc_q9 : Encodes q9 (b q9) := ⟨⟨q9, dec_q9, rfl⟩, lit_q9, sr_q9⟩
/-! ## Responses -/

theorem rt_q1_r1 : ResponseTo q1 r1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sr_r1⟩ <;>
    simp +decide [ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]
theorem rt_q2_r2 : ResponseTo q2 r2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sr_r2⟩ <;>
    simp +decide [ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]
theorem rt_q4_r4 : ResponseTo q4 r4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sr_r4⟩ <;>
    simp +decide [ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]
theorem rt_q5_full5 : ResponseTo q5 full5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sr_full5⟩ <;>
    simp +decide [ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]
theorem rt_q5_r5 : ResponseTo q5 r5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sr_r5⟩ <;>
    simp +decide [ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]
theorem rt_q6_r6 : ResponseTo q6 r6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sr_r6⟩ <;>
    simp +decide [ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]
theorem rt_q7_r7 : ResponseTo q7 r7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sr_r7⟩ <;>
    simp +decide [ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]
theorem rt_q8_r8 : ResponseTo q8 r8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sr_r8⟩ <;>
    simp +decide [ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]
/-- A response that fits goes out whole with TC clear (RFC 1035 4.2.1, RFC
2181 9). -/
theorem truncation_whole {limit : Nat} {q full : Message} {fb : Bytes}
    (hr : ResponseTo q full) (htc : full.header.tc = false) (he : Encodes full fb)
    (hl : fb.length ≤ limit) : Truncation limit q full (some fb) full fb := by
  refine ⟨hr, htc, he, hr, he, hl, fun _ _ _ => rfl, fun h => by simp [htc] at h,
    ⟨rfl, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _,
      ⟨List.Sublist.refl _, fun o ho => ⟨o, ho, rfl, rfl, rfl, rfl, rfl, List.Sublist.refl _⟩⟩⟩,
    ?_, fun r hr hn => absurd hr hn⟩
  simp only [htc, Bool.false_eq_true, false_iff, not_exists, not_and]
  intro r hr _ hn
  exact hn hr

theorem tr_q1 : Truncation 1232 q1 r1 (some (b r1)) r1 (b r1) :=
  truncation_whole rt_q1_r1 (by decide) enc_r1 (by decide +kernel)
theorem tr_q2 : Truncation 512 q2 r2 (some (b r2)) r2 (b r2) :=
  truncation_whole rt_q2_r2 (by decide) enc_r2 (by decide +kernel)
theorem tr_q4 : Truncation 1232 q4 r4 (some (b r4)) r4 (b r4) :=
  truncation_whole rt_q4_r4 (by decide) enc_r4 (by decide +kernel)
theorem tr_q6 : Truncation tcpMessageLimit q6 r6 (some (b r6)) r6 (b r6) :=
  truncation_whole rt_q6_r6 (by decide) enc_r6 (by decide +kernel)
theorem tr_q7 : Truncation tcpMessageLimit q7 r7 (some (b r7)) r7 (b r7) :=
  truncation_whole rt_q7_r7 (by decide) enc_r7 (by decide +kernel)
theorem tr_q8 : Truncation 512 q8 r8 (some (b r8)) r8 (b r8) :=
  truncation_whole rt_q8_r8 (by decide) enc_r8 (by decide +kernel)
/-- The `big.ex. TXT` answer is 554 octets: over UDP without EDNS the reply
keeps the header and question and sets TC (RFC 1035 4.2.1, RFC 2181 9). -/
theorem tr_q5 : Truncation 512 q5 full5 (some (b full5)) r5 (b r5) := by
  refine ⟨rt_q5_full5, by decide, enc_full5, rt_q5_r5, enc_r5, by decide +kernel,
    fun x hx hl => ?_, fun _ => ?_, ?_, ?_, ?_⟩
  · cases hx
    exact absurd hl (by decide +kernel)
  · have : RequiredPart q5 full5 = full5 := by simp [RequiredPart]
    rw [this]
    exact Or.inr ⟨b full5, enc_full5, by decide +kernel⟩
  · refine ⟨rfl, by simp, by simp, by simp, ⟨by simp, by simp⟩⟩
  · simp only [r5, hdr, true_iff]
    exact ⟨bigTxt, by simp, Or.inl (by simp), by simp⟩
  · intro r _ _
    left
    simp

/-! ## The FORMERR for two OPT records (RFC 6891 6.1.1) -/

theorem count_q3 : (optScan true (b q3)).count = 2 := by decide +kernel
theorem rq_q3 : receivedQuestions (b q3) = some [wwwQ] := by decide +kernel
theorem recOpt_q3 : recoveredOpt true (b q3) = none := by decide +kernel

theorem mustReply_q3 : MustReplyFormErr true (b q3) :=
  ⟨by decide +kernel, by decide +kernel, Or.inl (by rw [count_q3])⟩

theorem formErr_q3 : FormErrReply true (b q3) r3 := by
  refine ⟨by decide +kernel, by decide +kernel, decT_q3, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide, ?_, ?_, ?_, ?_, sr_r3⟩
  · intro qs h
    rw [rq_q3] at h
    cases h
    exact Or.inl (by decide)
  · intro _
    exact ⟨⟨1232, 0, 0, false, 0, []⟩, by simp, rfl⟩
  · intro qo h
    rw [recOpt_q3] at h
    cases h
  · intro h
    rw [count_q3] at h
    cases h

/-- `Lookup.Answers` as a computation: the query and reply it pairs. -/
def answersB (opq : Bool) (l : Lookup) (i j : Nat) : Option (Message × Message) :=
  if j < i then
    match l.queryAt j, l.replyAt opq i with
    | some (on, qs, qd, q), some (on', rs, rd, r) =>
      if on = on' ∧ ResolverResponseMatches qs qd rs rd q r then some (q, r) else none
    | _, _ => none
  else none

theorem answers_of {opq : Bool} {l : Lookup} {i j : Nat} {q r : Message}
    (h : answersB opq l i j = some (q, r)) : l.Answers opq i j q r := by
  unfold answersB at h
  split at h
  · rename_i hji
    split at h
    · rename_i on qs qd q' on' rs rd r' hq hr
      split at h
      · rename_i hc
        obtain ⟨rfl, hm⟩ := hc
        cases h
        exact ⟨hji, on, qs, qd, rs, rd, hq, hr, hm⟩
      · cases h
    · cases h
  · cases h

theorem answersB_of {opq : Bool} {l : Lookup} {i j : Nat} {q r : Message}
    (h : l.Answers opq i j q r) : answersB opq l i j = some (q, r) := by
  obtain ⟨hji, on, qs, qd, rs, rd, hq, hr, hm⟩ := h
  simp [answersB, hji, hq, hr, hm]

theorem replyAt_lt {opq : Bool} {l : Lookup} {i : Nat} {x} (h : l.replyAt opq i = some x) :
    i < l.log.length := by
  unfold Lookup.replyAt at h
  split at h
  · rename_i hi
    exact (List.getElem?_eq_some_iff.mp hi).1
  · cases h

/-- What a lookup's replies answer, from a table over its log. -/
theorem answers_table {opq : Bool} {l : Lookup} {n : Nat}
    {t : Nat → Nat → Option (Message × Message)} (hn : l.log.length ≤ n)
    (ht : ∀ i < n, ∀ j < n, answersB opq l i j = t i j) {i j : Nat} {q r : Message}
    (h : l.Answers opq i j q r) : t i j = some (q, r) := by
  have hi : i < n := Nat.lt_of_lt_of_le (by
    obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := h
    exact replyAt_lt hr) hn
  rw [← ht i hi j (Nat.lt_trans h.1 hi)]
  exact answersB_of h

/-- An `AnswerName` with no CNAME RRs in `ans` is the question's name. -/
theorem answerName_no_cname {qn : Question} {ans : List RR} {cls : Fin (2 ^ 16)} {n : Name}
    (hno : ∀ r ∈ ans, r.type.val ≠ RRType.cname)
    (h : AnswerName qn ans cls n) : Name.Equiv n qn.qname := by
  induction h with
  | question _ he => exact he
  | cname r _ hr _ ht => exact absurd ht (hno r hr)
  | equiv _ _ _ he ih => exact he.symm.trans ih

/-- An `AnswerName` with no answer RRs is the question's name. -/
theorem answerName_nil {qn : Question} {cls : Fin (2 ^ 16)} {n : Name}
    (h : AnswerName qn [] cls n) : Name.Equiv n qn.qname :=
  answerName_no_cname (fun _ hr => by cases hr) h

theorem sameRR_refl (a : RR) : SameRR a a := ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩

theorem qsr_q5 : QuerySenderRules q5 :=
  ⟨sr_q5, rfl, by decide, fun o h => by simp at h, fun r hr => by simp at hr⟩
theorem qsr_q9 : QuerySenderRules q9 :=
  ⟨sr_q9, rfl, by decide, fun o h => by simp at h, fun r hr => by simp at hr⟩

theorem sendOk_of {q : Message} {qn : Question} {on : Transport} {src dst : Endpoint} {bs : Bytes}
    (he : Encodes q bs) (hs : QuerySenderRules q) (hq : q.question = [qn])
    {servers : List Endpoint} (hd : QueryAddressing servers dst) (hp : QueryPortRange src.port) (hax : qn.qtype.val ≠ RRType.axfr)
    (hu : on = .udp → UdpRequestFits none bs) :
    ∃ q', Encodes q' bs ∧ QuerySenderRules q' ∧ q'.question = [qn] ∧ QueryAddressing servers dst ∧
      QueryPortRange src.port ∧ ¬ (fun _ => False) src.port ∧ AxfrQueryTransportOk q' on ∧
      (on = .udp → UdpRequestFits none bs) := by
  refine ⟨q, he, hs, hq, hd, hp, id, ?_, hu⟩
  rintro ⟨x, hx, ht⟩
  rw [hq] at hx
  simp only [List.mem_singleton] at hx
  subst hx
  exact absurd ht hax

/-- One query's transmissions to a destination are among all transmissions. -/
theorem sendsTo_le (l : Lookup) (on : Transport) (dst : Endpoint) (qn : Question) :
    l.sendsTo on dst qn ≤ l.transmissions := by
  unfold Lookup.sendsTo Lookup.transmissions
  generalize l.log = es
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    cases e with
    | sent t on' src dst' b' =>
      simp only [List.filter_cons, Event.isSent, ↓reduceIte]
      split
      · exact Nat.succ_le_succ ih
      · exact Nat.le_succ_of_le ih
    | received => simpa [List.filter_cons, Event.isSent] using ih

theorem requestor_timing_and_ports :
    MinIntervalOk requestor.rate requestor.minInterval ∧
    TimeoutOk requestor.minInterval requestor.noHistoryRtt (requestor.backoff 0) ∧
    BackoffOk requestor.minInterval requestor.maxInterval requestor.backoff ∧
    PortExclusionsUnavailable requestor.excludedPorts requestor.unavailablePort ∧
    UnpredictableQueryIdentity requestor.unavailablePort requestor.idPortWeight := by
  refine ⟨by decide, by decide, ?_, fun _ h => absurd h List.not_mem_nil, ?_⟩
  · refine ⟨by decide, fun k => ⟨?_, Nat.min_le_right _ _⟩, 2, 1, by decide, by decide, fun k => ?_⟩
    · have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      dsimp only [requestor]
      omega
    · dsimp only [requestor]
      rw [Nat.pow_succ]
      omega
  · intro _
    refine ⟨1, by decide, fun id port => ⟨fun ⟨h, _⟩ => ?_, fun h => ?_⟩⟩
    · simp only [QueryPortRange] at h
      simp [requestor, h]
    · simp only [QueryPortRange, requestor, not_false_eq_true, and_true] at h
      simp [requestor, h]

theorem udpSendTimes_short {l : Lookup} (h : ∀ dst, (l.udpSendTimes dst).length ≤ 1) :
    ∀ dst k t1 t2, (l.udpSendTimes dst)[k]? = some t1 →
      (l.udpSendTimes dst)[k + 1]? = some t2 → requestor.backoff k ≤ t2 - t1 := by
  intro dst k t1 t2 _ h2
  have hlt := (List.getElem?_eq_some_iff.mp h2).1
  have := h dst
  omega

/-- A one-question query whose answer holds an RR of the question's name,
type and class is a completed answer in every class (RFC 1034 4.3.2). -/
theorem terminal_of {q m : Message} {qn : Question} {a : RR} (hq : q.question = [qn])
    (ha : a ∈ m.answer) (hc : a.rclass = qn.qclass) (hn : a.name = qn.qname)
    (ht : qn.qtype.val = a.type.val) (hany : qn.qclass.val ≠ RRClass.any)
    (hno : ∀ c ∈ m.answer, c.type.val ≠ RRType.cname)
    (cls : Fin (2 ^ 16)) : TerminalAnswer q m cls := by
  intro x hx hcls
  rw [hq, List.mem_singleton] at hx
  subst hx
  rcases hcls with hcls | hcls
  · subst hcls
    exact ⟨a, ha, hc, .question _ (by rw [hn]; rfl), Or.inl ht,
      Or.inr fun ⟨c, hcm, _, hct, _⟩ => hno c hcm hct⟩
  · exact absurd hcls hany

/-! ## The zone -/

theorem zoneStructure : ZoneStructure zone 1 configured := by
  refine ⟨by decide, ⟨ns1RR, by simp, rfl, rfl, rfl⟩, ⟨soaRR, by simp, rfl, rfl, rfl, ?_⟩,
    fun c hc => by simp at hc, List.Pairwise.nil, ?_, ?_, ?_⟩
  · intro r hr _ _ ht
    simp [configured] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
    exact sameRR_refl _
  · intro r hr _ ht hb hne
    simp [configured] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht <;> exact absurd rfl hne
  · intro a ha ht
    simp [configured] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
  · intro a ha _ ht
    simp [configured] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht

/-! ## The answers -/

/-- No RR of the zone is a wildcard, so no name has a wildcard source
(RFC 1034 4.3.3). -/
theorem no_wildcard (n src : Name) : ¬ WildcardSource zone 1 configured n src := by
  rintro ⟨-, -, k, -, -, -, -, rfl, w, hw, -, -, hab⟩
  have hmem : Label.canon wildcardLabel ∈ Name.canon w.name :=
    hab.subset (List.mem_cons_self ..)
  simp [configured] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert hmem <;> decide

theorem nameExists_congr {z : Zone} {cls : Fin (2 ^ 16)} {conf : List RR} {m n : Name}
    (heq : Name.Equiv m n) : z.NameExists cls conf m ↔ z.NameExists cls conf n := by
  have h1 : ∀ a b, Name.Equiv a b → z.NameExists cls conf a → z.NameExists cls conf b := by
    intro a b hab ⟨r, hr, hc, ho, hba⟩
    refine ⟨r, hr, hc, ho, ?_⟩
    unfold Name.AtOrBelow at hba ⊢
    rw [← hab]
    exact hba
  exact ⟨h1 m n heq, h1 n m heq.symm⟩

theorem zoneAnswer_of_no_cname {q r : Message} {qn : Question} (hq : q.question = [qn])
    (hno : ∀ x ∈ r.answer, x.type.val ≠ RRType.cname)
    (haa : (r.rcode = Rcode.noError ∨ r.rcode = Rcode.nxDomain ∨ r.rcode = Rcode.yxDomain) →
      zone.Contains qn.qname → qn.qclass = 1 → r.header.aa = true)
    (hnx : qn.qclass = 1 → zone.Contains qn.qname → zone.NameExists 1 configured qn.qname →
      r.rcode ≠ Rcode.nxDomain ∧ r.rcode ≠ Rcode.yxDomain)
    (hdir : r.rcode = Rcode.noError → zone.Contains qn.qname →
      (qn.qclass = 1 ∨ qn.qclass.val = RRClass.any) →
      ∀ a ∈ configured, a.rclass = 1 → Name.Equiv a.name qn.qname →
        QuestionSelectsType qn.qtype.val a.type.val → ∃ x ∈ r.answer, SameRR x a) :
    ZoneAnswerComplete zone 1 configured q r := by
  have hnc : ∀ c ∈ configured, c.type.val ≠ RRType.cname := by decide
  refine ⟨zoneStructure, ?_, ?_, ?_, ?_, fun _ _ _ _ _ _ _ _ x hx _ _ => hno x hx⟩
  · rintro hrc ⟨qn', hqn', hz, hc⟩
    rw [hq, List.mem_singleton] at hqn'; subst hqn'
    exact haa hrc hz hc
  · intro qn' hqn' hcls n han hz hex _
    rw [hq, List.mem_singleton] at hqn'; subst hqn'
    have heq := answerName_no_cname hno han
    have hz' : zone.Contains qn'.qname := by
      refine ⟨?_, fun c hc => by simp at hc⟩
      unfold Name.AtOrBelow; rw [← heq]; exact hz.1.1
    exact hnx hcls hz' ((nameExists_congr heq).mp hex)
  · intro _ qn' _ _ _ _ _ _ _ c hc _ _ hct
    exact absurd hct (hnc c hc)
  · intro hrc qn' hqn' hcls n han hz _ a ha hac hanm hsel
    rw [hq, List.mem_singleton] at hqn'; subst hqn'
    have heq := answerName_no_cname hno han
    have hz' : zone.Contains qn'.qname := by
      refine ⟨?_, fun c hc => by simp at hc⟩
      unfold Name.AtOrBelow; rw [← heq]; exact hz.1.1
    exact hdir hrc hz' hcls a ha hac (hanm.trans heq) hsel

theorem wildcard_of {q r : Message} {qn : Question} (hq : q.question = [qn])
    (hno : ∀ x ∈ r.answer, x.type.val ≠ RRType.cname)
    (habsent : ¬ zone.NameExists 1 configured qn.qname → r.rcode = Rcode.nxDomain ∧ r.header.aa = true)
    (hexist : zone.NameExists 1 configured qn.qname → r.rcode ≠ Rcode.nxDomain ∧ r.rcode ≠ Rcode.yxDomain)
    (hfrom : ∀ x ∈ r.answer, Name.Equiv x.name qn.qname → x.rclass = 1 → ∃ a ∈ configured, SameRR a x) :
    ZoneWildcardRules zone 1 configured q r := by
  have hnd : ∀ d ∈ configured, d.type.val ≠ 39 := by decide
  intro qn' hqn' _ n han _
  rw [hq, List.mem_singleton] at hqn'
  subst hqn'
  have heq := answerName_no_cname hno han
  refine ⟨fun _ d hd _ hdt => absurd hdt (hnd d hd),
    fun hne _ => ⟨fun ⟨src, hw, _⟩ => absurd hw (no_wildcard _ _),
      fun src hw => absurd hw (no_wildcard _ _),
      fun src hw => absurd hw (no_wildcard _ _),
      fun src hw => absurd hw (no_wildcard _ _),
      fun _ => habsent (fun h => hne ((nameExists_congr heq).mpr h))⟩,
    fun he => ⟨fun _ => hexist ((nameExists_congr heq).mp he),
      fun x hx heqx hc => Or.inl (hfrom x hx (heqx.trans heq) hc)⟩⟩

/-- The negative SOA rule binds only negative answers (RFC 2308 3): a reply
that is neither NXDOMAIN nor NODATA in any class, or the NXDOMAIN of `r2`
with its SOA, meets it. -/
theorem negSoa_of_not {q r : Message} (hn : r.rcode ≠ Rcode.nxDomain)
    (ht : ∀ c, TerminalAnswer q r c ∨ r.rcode ≠ Rcode.noError) : NegativeSoaTtl zone configured q r := by
  intro source _ _ _ hneg
  rcases hneg with h | ⟨h0, hnt⟩
  · exact absurd h hn
  · rcases ht source.rclass with h | h
    · exact absurd h hnt
    · exact absurd h0 h

theorem aaOnly_of {r : Message}
    (hq : ∀ q ∈ r.question, zone.Contains q.qname ∧ q.qclass = 1)
    (ha : ∀ a ∈ r.answer, zone.Contains a.name ∧ a.rclass = 1) :
    AaOnlyForServedZones [(zone, 1)] r :=
  fun _ => ⟨fun q h => ⟨(zone, 1), List.mem_singleton_self _, Or.inl (hq q h).1, (hq q h).2⟩,
    fun a h _ => ⟨(zone, 1), List.mem_singleton_self _, Or.inl (ha a h).1, (ha a h).2⟩⟩

/-- A response with no additional record, whose records ask for none, obeys the
rules on the additional section, whatever data is available. -/
theorem additional_none {available : RR → Prop} {r : Message}
    (h : ∀ x ∈ r.answer ++ r.authority, additionalTarget x = none) (none_ : r.additionalRRs = []) :
    AdditionalAddresses available r ∧ AdditionalLocal available r :=
  ⟨fun x hx _ _ ht => (by rw [h x hx] at ht; cases ht), fun x hx => by rw [none_] at hx; cases hx⟩

theorem zoneAnswer_r1 : ZoneAnswerComplete zone 1 configured q1 r1 :=
  zoneAnswer_of_no_cname rfl (by decide) (by decide) (by decide) (by decide)

theorem wildcard_r1 : ZoneWildcardRules zone 1 configured q1 r1 :=
  wildcard_of rfl (by decide) (by decide) (by decide) (by decide)

theorem negSoa_r1 : NegativeSoaTtl zone configured q1 r1 := negSoa_of_not (by decide)
  (fun c => Or.inl (terminal_of rfl (List.mem_cons_self ..) rfl rfl rfl (by decide) (by decide) c))

theorem aaOnly_r1 : AaOnlyForServedZones [(zone, 1)] r1 := aaOnly_of (by decide) (by decide)

theorem complete_r1 : AnswerRRSetsComplete configured q1 r1 := by
  unfold AnswerRRSetsComplete; decide

theorem recursion_r1 : RecursionResponseRules false false q1 r1 := by
  unfold RecursionResponseRules; decide

theorem zoneAnswer_r2 : ZoneAnswerComplete zone 1 configured q2 r2 :=
  zoneAnswer_of_no_cname rfl (by decide) (by decide) (by decide) (by decide)

theorem wildcard_r2 : ZoneWildcardRules zone 1 configured q2 r2 :=
  wildcard_of rfl (by decide) (by decide) (by decide) (by decide)

theorem aaOnly_r2 : AaOnlyForServedZones [(zone, 1)] r2 := aaOnly_of (by decide) (by decide)

theorem complete_r2 : AnswerRRSetsComplete configured q2 r2 := by
  unfold AnswerRRSetsComplete; decide

theorem recursion_r2 : RecursionResponseRules false false q2 r2 := by
  unfold RecursionResponseRules; decide

theorem zoneAnswer_r4 : ZoneAnswerComplete zone 1 configured q4 r4 :=
  zoneAnswer_of_no_cname rfl (by decide) (by decide) (by decide) (by decide)

theorem wildcard_r4 : ZoneWildcardRules zone 1 configured q4 r4 :=
  wildcard_of rfl (by decide) (by decide) (by decide) (by decide)

theorem negSoa_r4 : NegativeSoaTtl zone configured q4 r4 := negSoa_of_not (by decide)
  (fun _ => Or.inr (by decide))

theorem aaOnly_r4 : AaOnlyForServedZones [(zone, 1)] r4 := aaOnly_of (by decide) (by decide)

theorem complete_r4 : AnswerRRSetsComplete configured q4 r4 := by
  unfold AnswerRRSetsComplete; decide

theorem recursion_r4 : RecursionResponseRules false false q4 r4 := by
  unfold RecursionResponseRules; decide

theorem zoneAnswer_full5 : ZoneAnswerComplete zone 1 configured q5 full5 :=
  zoneAnswer_of_no_cname rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem wildcard_full5 : ZoneWildcardRules zone 1 configured q5 full5 :=
  wildcard_of rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem negSoa_full5 : NegativeSoaTtl zone configured q5 full5 := negSoa_of_not (by decide +kernel)
  (fun c => Or.inl (terminal_of rfl (List.mem_cons_self ..) rfl rfl rfl (by decide +kernel) (by decide +kernel) c))

theorem aaOnly_full5 : AaOnlyForServedZones [(zone, 1)] full5 := aaOnly_of (by decide) (by decide)

theorem complete_full5 : AnswerRRSetsComplete configured q5 full5 := by
  unfold AnswerRRSetsComplete; decide +kernel

theorem recursion_full5 : RecursionResponseRules false false q5 full5 := by
  unfold RecursionResponseRules; decide

theorem zoneAnswer_r6 : ZoneAnswerComplete zone 1 configured q6 r6 :=
  zoneAnswer_of_no_cname rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem wildcard_r6 : ZoneWildcardRules zone 1 configured q6 r6 :=
  wildcard_of rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem negSoa_r6 : NegativeSoaTtl zone configured q6 r6 := negSoa_of_not (by decide +kernel)
  (fun c => Or.inl (terminal_of rfl (List.mem_cons_self ..) rfl rfl rfl (by decide +kernel) (by decide +kernel) c))

theorem aaOnly_r6 : AaOnlyForServedZones [(zone, 1)] r6 := aaOnly_of (by decide) (by decide)

theorem complete_r6 : AnswerRRSetsComplete configured q6 r6 := by
  unfold AnswerRRSetsComplete; decide +kernel

theorem recursion_r6 : RecursionResponseRules false false q6 r6 := by
  unfold RecursionResponseRules; decide

theorem zoneAnswer_r7 : ZoneAnswerComplete zone 1 configured q7 r7 :=
  zoneAnswer_of_no_cname rfl (by decide) (by decide) (by decide) (by decide)

theorem wildcard_r7 : ZoneWildcardRules zone 1 configured q7 r7 :=
  wildcard_of rfl (by decide) (by decide) (by decide) (by decide)

theorem negSoa_r7 : NegativeSoaTtl zone configured q7 r7 := negSoa_of_not (by decide)
  (fun c => Or.inl (terminal_of rfl (List.mem_cons_self ..) rfl rfl rfl (by decide) (by decide) c))

theorem aaOnly_r7 : AaOnlyForServedZones [(zone, 1)] r7 := aaOnly_of (by decide) (by decide)

theorem complete_r7 : AnswerRRSetsComplete configured q7 r7 := by
  unfold AnswerRRSetsComplete; decide

theorem recursion_r7 : RecursionResponseRules false false q7 r7 := by
  unfold RecursionResponseRules; decide

theorem zoneAnswer_r8 : ZoneAnswerComplete zone 1 configured q8 r8 :=
  zoneAnswer_of_no_cname rfl (by decide) (by decide) (by decide) (by decide)

theorem wildcard_r8 : ZoneWildcardRules zone 1 configured q8 r8 :=
  wildcard_of rfl (by decide) (by decide) (by decide) (by decide)

theorem negSoa_r8 : NegativeSoaTtl zone configured q8 r8 := negSoa_of_not (by decide)
  (fun _ => Or.inr (by decide))

theorem aaOnly_r8 : AaOnlyForServedZones [(zone, 1)] r8 := aaOnly_of (by decide) (by decide)

theorem complete_r8 : AnswerRRSetsComplete configured q8 r8 := by
  unfold AnswerRRSetsComplete; decide

theorem recursion_r8 : RecursionResponseRules false false q8 r8 := by
  unfold RecursionResponseRules; decide

theorem negSoa_r2 : NegativeSoaTtl zone configured q2 r2 := by
  intro source hs ht _ _ _
  simp [configured] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
  exact ⟨_, _, _, _, _, _, _, rfl, soaSent, by simp, ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩,
    by decide⟩

theorem notImp_q8 : NotImpResponse q8 r8 :=
  ⟨rt_q8_r8, fun ⟨o, h, _⟩ => by simp at h, fun _ => by decide⟩

/-! ## The responder's run -/

theorem responderFull_of {q full : Message}
    (hcd : CdCopied q full) (hrec : RecursionResponseRules false false q full)
    (haa : AaOnlyForServedZones [(zone, 1)] full) (hcomp : AnswerRRSetsComplete configured q full)
    (haxfr : AxfrAnswerOk q full)
    (hadd : AdditionalAddresses (UsableData responder.zones responder.held) full ∧
      AdditionalLocal (UsableData responder.zones responder.held) full)
    (hnotimp : responder.supportedOpcode q.header.opcode = false → ¬ StandardQuestionOverflow q →
      NotImpResponse q full)
    (hza : ZoneAnswerComplete zone 1 configured q full)
    (hwc : ZoneWildcardRules zone 1 configured q full)
    (hns : NegativeSoaTtl zone configured q full)
    (hnc : ∀ x ∈ full.answer, x.type.val ≠ RRType.cname) (hlast : RcodeOfLastName responder.zones [] q full) :
    ResponderFullOk responder q full :=
  ⟨hcd, ⟨false, hrec⟩, haa, ⟨hcomp, haxfr⟩, hadd, hnotimp,
    fun _ _ _ _ _ z hz => by
      simp [responder] at hz; subst hz
      exact servedZoneRules_of ⟨hza, hwc, hns⟩ (dsAtCutRules_of_no_cuts rfl) (referralRules_of_no_cuts rfl),
    cnameLoopSignalled_of_no_cname hnc, hlast⟩

/-- The name that is asked for is not in the zone. -/
theorem lastName_r2 : RcodeOfLastName responder.zones [] q2 r2 :=
  ⟨fun _ => ⟨nxQ, by simp, nxQ.qname, ⟨.question _ rfl, by simp⟩,
    .inl ⟨_, List.mem_singleton_self _, rfl, by decide, by decide⟩⟩, (absurd · (by decide))⟩

theorem served_s1 : ServedOk responder s1 := by
  refine ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro rs rd rb h
  simp only [s1, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨⟨rfl, fun _ h => by cases h⟩,
    (fun _ => by simp +decide [UdpReplyAddressing, responder]), (fun _ h => by cases h),
    fun err h => (by simp only [responder, s1, decT_q1] at h; cases h), ?_⟩
  intro q h
  simp only [responder, s1, decT_q1, Except.ok.injEq] at h
  subst h
  have hl : responderLimit responder s1.on q1 = 1232 := by decide
  rw [hl]
  exact ⟨r1, some (b r1), r1, tr_q1, adResponseRule_of_ad_false _ rfl,
    responderFull_of rfl recursion_r1 aaOnly_r1 complete_r1 (axfrAnswerOk_of_not (by decide)) (additional_none (by decide) rfl)
      (fun h => by simp [responder] at h) zoneAnswer_r1 wildcard_r1 negSoa_r1
      (by decide) (rcodeOfLastName_of_not (by decide) (by decide))⟩

theorem served_s2 : ServedOk responder s2 := by
  refine ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro rs rd rb h
  simp only [s2, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨⟨rfl, fun _ h => by cases h⟩,
    (fun _ => by simp +decide [UdpReplyAddressing, responder]), (fun _ h => by cases h),
    fun err h => (by simp only [responder, s2, decT_q2] at h; cases h), ?_⟩
  intro q h
  simp only [responder, s2, decT_q2, Except.ok.injEq] at h
  subst h
  have hl : responderLimit responder s2.on q2 = 512 := by decide
  rw [hl]
  exact ⟨r2, some (b r2), r2, tr_q2, adResponseRule_of_ad_false _ rfl,
    responderFull_of rfl recursion_r2 aaOnly_r2 complete_r2 (axfrAnswerOk_of_not (by decide)) (additional_none (by decide) rfl)
      (fun h => by simp [responder] at h) zoneAnswer_r2 wildcard_r2 negSoa_r2
      (by decide) lastName_r2⟩

theorem served_s4 : ServedOk responder s4 := by
  refine ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro rs rd rb h
  simp only [s4, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨⟨rfl, fun _ h => by cases h⟩,
    (fun _ => by simp +decide [UdpReplyAddressing, responder]), (fun _ h => by cases h),
    fun err h => (by simp only [responder, s4, decT_q4] at h; cases h), ?_⟩
  intro q h
  simp only [responder, s4, decT_q4, Except.ok.injEq] at h
  subst h
  have hl : responderLimit responder s4.on q4 = 1232 := by decide
  rw [hl]
  exact ⟨r4, some (b r4), r4, tr_q4, adResponseRule_of_ad_false _ rfl,
    responderFull_of rfl recursion_r4 aaOnly_r4 complete_r4 (axfrAnswerOk_of_not (by decide)) (additional_none (by decide) rfl)
      (fun h => by simp [responder] at h) zoneAnswer_r4 wildcard_r4 negSoa_r4
      (by decide) (rcodeOfLastName_of_not (by decide) (by decide))⟩

theorem served_s5 : ServedOk responder s5 := by
  refine ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro rs rd rb h
  simp only [s5, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨⟨rfl, fun _ h => by cases h⟩,
    (fun _ => by simp +decide [UdpReplyAddressing, responder]), (fun _ h => by cases h),
    fun err h => (by simp only [responder, s5, decT_q5] at h; cases h), ?_⟩
  intro q h
  simp only [responder, s5, decT_q5, Except.ok.injEq] at h
  subst h
  have hl : responderLimit responder s5.on q5 = 512 := by decide
  rw [hl]
  exact ⟨full5, some (b full5), r5, tr_q5, adResponseRule_of_ad_false _ rfl,
    responderFull_of rfl recursion_full5 aaOnly_full5 complete_full5 (axfrAnswerOk_of_not (by decide))
      (additional_none (by decide) rfl)
      (fun h => by simp [responder] at h) zoneAnswer_full5 wildcard_full5 negSoa_full5
      (by decide) (rcodeOfLastName_of_not (by decide) (by decide))⟩

theorem served_s6 : ServedOk responder s6 := by
  refine ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro rs rd rb h
  simp only [s6, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨⟨rfl, fun _ _ => rfl⟩,
    (fun h => by cases h), (fun _ _ => ⟨rfl, rfl⟩),
    fun err h => (by simp only [responder, s6, decT_q6] at h; cases h), ?_⟩
  intro q h
  simp only [responder, s6, decT_q6, Except.ok.injEq] at h
  subst h
  have hl : responderLimit responder s6.on q6 = tcpMessageLimit := by decide
  rw [hl]
  exact ⟨r6, some (b r6), r6, tr_q6, adResponseRule_of_ad_false _ rfl,
    responderFull_of rfl recursion_r6 aaOnly_r6 complete_r6 (axfrAnswerOk_of_not (by decide)) (additional_none (by decide) rfl)
      (fun h => by simp [responder] at h) zoneAnswer_r6 wildcard_r6 negSoa_r6
      (by decide) (rcodeOfLastName_of_not (by decide) (by decide))⟩

theorem served_s7 : ServedOk responder s7 := by
  refine ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro rs rd rb h
  simp only [s7, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨⟨rfl, fun _ _ => rfl⟩,
    (fun h => by cases h), (fun _ _ => ⟨rfl, rfl⟩),
    fun err h => (by simp only [responder, s7, decT_q7] at h; cases h), ?_⟩
  intro q h
  simp only [responder, s7, decT_q7, Except.ok.injEq] at h
  subst h
  have hl : responderLimit responder s7.on q7 = tcpMessageLimit := by decide
  rw [hl]
  exact ⟨r7, some (b r7), r7, tr_q7, adResponseRule_of_ad_false _ rfl,
    responderFull_of rfl recursion_r7 aaOnly_r7 complete_r7 (axfrAnswerOk_of_not (by decide)) (additional_none (by decide) rfl)
      (fun h => by simp [responder] at h) zoneAnswer_r7 wildcard_r7 negSoa_r7
      (by decide) (rcodeOfLastName_of_not (by decide) (by decide))⟩

theorem served_s8 : ServedOk responder s8 := by
  refine ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro rs rd rb h
  simp only [s8, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨⟨rfl, fun _ h => by cases h⟩,
    (fun _ => by simp +decide [UdpReplyAddressing, responder]), (fun _ h => by cases h),
    fun err h => (by simp only [responder, s8, decT_q8] at h; cases h), ?_⟩
  intro q h
  simp only [responder, s8, decT_q8, Except.ok.injEq] at h
  subst h
  have hl : responderLimit responder s8.on q8 = 512 := by decide
  rw [hl]
  exact ⟨r8, some (b r8), r8, tr_q8, adResponseRule_of_ad_false _ rfl,
    responderFull_of rfl recursion_r8 aaOnly_r8 complete_r8 (axfrAnswerOk_of_not (by decide)) (additional_none (by decide) rfl)
      (fun _ _ => notImp_q8) zoneAnswer_r8 wildcard_r8 negSoa_r8
      (by decide) (rcodeOfLastName_of_not (by decide) (by decide))⟩

theorem served_s3 : ServedOk responder s3 := by
  refine ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro rs rd rb h
  simp only [s3, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨e, he⟩ := decT_q3
  refine ⟨⟨rfl, fun _ h => by cases h⟩,
    fun _ => (by simp +decide [UdpReplyAddressing, responder]), fun _ h => (by cases h),
    fun _ _ => ⟨r3, enc_r3, ⟨fun _ => formErr_q3, fun h => absurd h (by decide +kernel)⟩,
      by simp +decide [ResponseRRSetRules, SameRRSet, SameRR],
      adResponseRule_of_ad_false _ rfl,
      by show (b r3).length ≤ _; rw [show responder.opq = true from rfl, show s3.query = b q3 from rfl, recOpt_q3]; decide +kernel,
      fun _ => by show (b r3).length ≤ _; decide +kernel⟩, ?_⟩
  intro q h
  simp only [responder, s3] at h
  rw [he] at h
  cases h

theorem pipelined : PipelinedQueriesHandled stream [b q6, b q7] := by
  have h := deframe_frames [b q6, b q7] (by decide +kernel)
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
  unfold PipelinedQueriesHandled stream
  rw [h]

theorem responderRun_ok : ResponderRunOk responder responderRun := by
  refine ⟨?_, ?_, by decide, ?_⟩
  · intro s hs
    simp only [responderRun, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact served_s1
    · exact served_s2
    · exact served_s3
    · exact served_s4
    · exact served_s5
    · exact served_s6
    · exact served_s7
    · exact served_s8
  · intro c x h
    simp only [responderRun, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have : responderRun.onConnection 1 = [b q6, b q7] := by decide +kernel
    rw [this]
    exact pipelined
  · intro s hs c hc
    simp only [responderRun, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hc <;> decide

end Dns.Satisfiable

end
