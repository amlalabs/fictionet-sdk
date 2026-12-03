import FictionetEngineDns
import DnsEngineReply
import Dns.Facts.ProtoSpec

/-! # Which lookup a reply answers: `reply::Dns::reply_lookup` against `rfc/dns`

`Dns::reply_lookup` is the first step of the client's one reply path (the
reply step `Dns::take_reply` runs only on the lookup it picks). These theorems
read its translation directly against `DnsProtoSpec`.

* `response_spec`, `opcode_spec`, `id_spec`: the header bits the engine reads
  are the ones `Dns.decodeHeader` reads (RFC 1035 4.1.1).
* `reply_lookup_rfc`: RFC 1035 7.3, "Discard datagrams which are queries when
  responses are expected": a message with QR clear answers no lookup, and
  neither does one whose OPCODE is not QUERY. A reply `reply_lookup` matches
  to a lookup has QR set, OPCODE 0, and answers one of that lookup's live
  transmissions (ID, route, size) within its deadline, with its question.
* `reply_lookup_udp_rfc`: over UDP, a matched reply meets
  `Dns.ResolverResponseMatches` (RFC 5452 9.1) and `Dns.ResponseMatches`
  (RFC 1035 4.1.1, RFC 7766 7) with the query the matched transmission sent. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineReplyLookup

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

local macro "epOf(" e:term ")" : term =>
  `(Dns.Endpoint.mk
    ((($e).addr.val.take (if ($e).wide then 16 else 4)).map (fun b : Std.U8 => UInt8.ofBitVec b.bv))
    (Fin.mk ($e).port.bv.toNat ($e).port.bv.isLt))

local macro "wire(" l:term ")" : term => `(List.map (fun b : Std.U8 => UInt8.ofBitVec b.bv) $l)

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem bind_eq_ok {α β : Type _} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm] at h; simp only [bind_tc_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_tc_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_tc_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

private theorem usize_add_ok (a b : Std.Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ z : Std.Usize, a + b = ok z ∧ z.val = a.val + b.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

/-! ## The header fields (RFC 1035 4.1.1) -/

theorem octet2_spec (bytes : Slice Std.U8) (h2lt : 2 < bytes.val.length) :
    message.octet bytes 2#usize = ok (bytes.val[2]'h2lt) := by
  unfold message.octet
  have hlt : 2#usize < Slice.len bytes := by scalar_tac
  simp [hlt, Slice.index_usize, List.getElem?_eq_getElem (by simpa using h2lt)]

/-- QR, as `Dns.decodeHeader` reads it: bit 7 of octet 2. -/
theorem response_spec {B : Type} {R : Std.Usize} (octInst : message.Octets B)
    (msg : message.Message B R) (bytes : Slice Std.U8) (r : Dns.Message)
    (hoct : octInst.octets msg.octets = ok bytes) (hlen : 12 ≤ bytes.length)
    (hdec : r.header = Dns.decodeHeader (wire(bytes.val))) :
    message.Message.response octInst msg = ok r.header.qr := by
  have h2lt : 2 < bytes.val.length := by change 2 < bytes.length; omega
  set b2 := bytes.val[2]'h2lt with hb2
  have hqr : r.header.qr = ((b2.val / 128) % 2 == 1) := by
    rw [hdec]
    simp [Dns.decodeHeader, Dns.octet, List.getD,
      List.getElem?_map, List.getElem?_eq_getElem h2lt, b2]
  have hb : b2.val < 256 := by scalar_tac
  unfold message.Message.response
  simp only [hoct, bind_ok, bind_tc_ok, octet2_spec bytes h2lt, ← hb2]
  rw [hqr]
  rcases Nat.lt_or_ge b2.val 128 with h | h
  · have h1 : ¬ (b2 ≥ 128#u8) := by scalar_tac
    have h2 : b2.val / 128 % 2 = 0 := by omega
    simp [h1, h2]
  · have h1 : b2 ≥ 128#u8 := by scalar_tac
    have h2 : b2.val / 128 % 2 = 1 := by omega
    simp [h1, h2]

/-- OPCODE, as `Dns.decodeHeader` reads it: bits 3 to 6 of octet 2. -/
theorem opcode_spec {B : Type} {R : Std.Usize} (octInst : message.Octets B)
    (msg : message.Message B R) (bytes : Slice Std.U8) (r : Dns.Message)
    (hoct : octInst.octets msg.octets = ok bytes) (hlen : 12 ≤ bytes.length)
    (hdec : r.header = Dns.decodeHeader (wire(bytes.val))) :
    ∃ o, message.Message.opcode octInst msg = ok o ∧ o.val = r.header.opcode.val := by
  have h2lt : 2 < bytes.val.length := by change 2 < bytes.length; omega
  set b2 := bytes.val[2]'h2lt with hb2
  have hop : r.header.opcode.val = b2.val / 8 % 16 := by
    rw [hdec]
    simp [Dns.decodeHeader, Dns.bits, Dns.octet, List.getD,
      List.getElem?_map, List.getElem?_eq_getElem h2lt, b2]
  obtain ⟨sh, hshr, hshv0, -⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := b2) (y := 3#i32) (by decide) (by decide))
  have hshv : sh.val = b2.val / 8 := by
    simpa [Nat.shiftRight_eq_div_pow] using hshv0
  refine ⟨sh &&& 15#u8, ?_, ?_⟩
  · unfold message.Message.opcode
    simp only [hoct, bind_ok, bind_tc_ok, octet2_spec bytes h2lt, ← hb2, hshr]
  · rw [UScalar.val_and, show (15#u8).val = 15 from rfl, hshv, hop]
    have h := Nat.and_two_pow_sub_one_eq_mod (b2.val / 8) 4
    simpa using h

/-- ID, as `Dns.decodeHeader` reads it: octets 0 and 1. -/
theorem id_spec {B : Type} {R : Std.Usize} (octInst : message.Octets B)
    (msg : message.Message B R) (bytes : Slice Std.U8) (r : Dns.Message)
    (hoct : octInst.octets msg.octets = ok bytes) (hlen : 12 ≤ bytes.length)
    (hdec : r.header = Dns.decodeHeader (wire(bytes.val))) :
    ∃ v, message.Message.id octInst msg = ok v ∧ v.val = r.header.id.val := by
  have h0 : (0#usize : Std.Usize).val = 0 := rfl
  obtain ⟨v, hv, hvv⟩ := DnsEngineReply.message_be16_eq bytes 0#usize (by rw [h0]; omega)
  have h01 : (0#usize : Std.Usize) + 1#usize = ok 1#usize := by
    obtain ⟨z, hz, hzv⟩ := usize_add_ok 0#usize 1#usize (by scalar_tac)
    have : z = 1#usize := UScalar.eq_of_val_eq (by simpa using hzv)
    rw [this] at hz; exact hz
  have hid : message.Message.id octInst msg = message.be16 bytes 0#usize := by
    unfold message.Message.id message.be16
    simp only [hoct, bind_ok, bind_tc_ok, h01]
  have hlt : v.val < 2 ^ 16 := by scalar_tac
  refine ⟨v, hid ▸ hv, ?_⟩
  have hfn : DnsEngineReply.u8ToByte = (fun b : Std.U8 => UInt8.ofBitVec b.bv) := rfl
  rw [hfn, h0] at hvv
  rw [hdec]
  simp only [Dns.decodeHeader, Dns.bits]
  rw [← hvv]
  exact (Nat.mod_eq_of_lt hlt).symm

/-! ## Partial specs of the matching loops -/

/-- `table::any` returns true only on a row among the first `count` that its
test takes. -/
theorem any_loop_true {T K : Type} {N : Std.Usize} (inst : table.Test K T)
    (rows : Array T N) (count : Std.Usize) (test : K) :
    ∀ (n : Nat) (at_ : Std.Usize), count.val - at_.val ≤ n →
      table.any_loop inst rows count test at_ = ok true →
      ∃ (i : Nat) (hi : i < N.val), at_.val ≤ i ∧ i < count.val ∧
        inst.test test (rows.val[i]'(by rw [rows.property]; exact hi)) = ok true := by
  intro n
  induction n with
  | zero =>
    intro at_ hn h
    have hge : ¬ (at_ < count) := by scalar_tac
    unfold table.any_loop at h
    simp [hge] at h
  | succ n ih =>
    intro at_ hn h
    unfold table.any_loop at h
    by_cases hlt : at_ < count
    · obtain ⟨at1, hat1, hat1v⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
      by_cases hltN : at_ < N
      · have hltNv : at_.val < rows.val.length := by rw [rows.property]; scalar_tac
        have hrow : Array.index_usize rows at_ = ok (rows.val[at_.val]'hltNv) := by
          simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hltNv]
        simp only [hlt, hltN, ↓reduceIte, hrow, bind_ok, bind_tc_ok] at h
        obtain ⟨b, hb, h⟩ := bind_eq_ok h
        cases b with
        | true => exact ⟨at_.val, by scalar_tac, le_refl _, by scalar_tac, hb⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hat1, bind_ok, bind_tc_ok] at h
          obtain ⟨i, hi, h1, h2, h3⟩ := ih at1 (by simp at hat1v; omega) h
          exact ⟨i, hi, by simp at hat1v; omega, h2, h3⟩
      · simp only [hlt, hltN, ↓reduceIte, hat1, bind_ok, bind_tc_ok] at h
        obtain ⟨i, hi, h1, h2, h3⟩ := ih at1 (by simp at hat1v; omega) h
        exact ⟨i, hi, by simp at hat1v; omega, h2, h3⟩
    · simp [hlt] at h

/-- `reply::cased_attempt` returns true only on an attempt among the first
`attempt_count` that the test takes (whatever the 0x20 case check decides
after that). -/
theorem cased_attempt_loop_true {B : Type} {R S A : Std.Usize} (octInst : message.Octets B)
    (p : Pending S A) (msg : message.Message B R) (test : reply.Answers) (echoed : Bool) :
    ∀ (n : Nat) (at_ : Std.Usize), p.attempt_count.val - at_.val ≤ n →
      reply.cased_attempt_loop octInst p msg test echoed at_ = ok true →
      ∃ (i : Nat) (hi : i < A.val), at_.val ≤ i ∧ i < p.attempt_count.val ∧
        reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test test
          (p.attempts.val[i]'(by rw [p.attempts.property]; exact hi)) = ok true := by
  intro n
  induction n with
  | zero =>
    intro at_ hn h
    have hge : ¬ (at_ < p.attempt_count) := by scalar_tac
    unfold reply.cased_attempt_loop at h
    simp [hge] at h
  | succ n ih =>
    intro at_ hn h
    unfold reply.cased_attempt_loop at h
    by_cases hlt : at_ < p.attempt_count
    · obtain ⟨at1, hat1, hat1v⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
      by_cases hltN : at_ < A
      · have hltNv : at_.val < p.attempts.val.length := by rw [p.attempts.property]; scalar_tac
        have hrow : Array.index_usize p.attempts at_ = ok (p.attempts.val[at_.val]'hltNv) := by
          simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hltNv]
        simp only [hlt, hltN, ↓reduceIte, hrow, bind_ok, bind_tc_ok] at h
        obtain ⟨b, hb, h⟩ := bind_eq_ok h
        cases b with
        | true => exact ⟨at_.val, by scalar_tac, le_refl _, by scalar_tac, hb⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hat1, bind_ok, bind_tc_ok] at h
          obtain ⟨i, hi, h1, h2, h3⟩ := ih at1 (by simp at hat1v; omega) h
          exact ⟨i, hi, by simp at hat1v; omega, h2, h3⟩
      · simp only [hlt, hltN, ↓reduceIte, hat1, bind_ok, bind_tc_ok] at h
        obtain ⟨i, hi, h1, h2, h3⟩ := ih at1 (by simp at hat1v; omega) h
        exact ⟨i, hi, by simp at hat1v; omega, h2, h3⟩
    · simp [hlt] at h

/-- `reply::answered` holds only for a lookup within its deadline, with a
transmission the test takes, whose question the reply fits. -/
theorem answered_true {B : Type} {R S A : Std.Usize} (octInst : message.Octets B)
    (p : Pending S A) (now : Std.U64) (route : Route) (msg : message.Message B R)
    (test : reply.Answers)
    (h : reply.answered octInst p now route msg test = ok true) :
    now.val < p.request.deadline.val ∧
    (∃ (i : Nat) (hi : i < A.val), i < p.attempt_count.val ∧
      reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test test
        (p.attempts.val[i]'(by rw [p.attempts.property]; exact hi)) = ok true) ∧
    reply.question_fits octInst msg route p = ok true := by
  unfold reply.answered at h
  by_cases hdl : p.request.deadline <= now
  · simp [hdl] at h
  · simp only [hdl, ↓reduceIte] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b with
    | false => simp at h
    | true =>
      simp only [↓reduceIte] at h
      unfold reply.cased_attempt at hb
      obtain ⟨qc, -, hb⟩ := bind_eq_ok hb
      obtain ⟨i, hi, -, h2, h3⟩ := cased_attempt_loop_true octInst p msg test _
        p.attempt_count.val 0#usize (by simp) hb
      exact ⟨by scalar_tac, ⟨i, hi, h2, h3⟩, h⟩

/-- `reply::first_answered` returns a position below the count only where
`reply::answered` holds for the lookup in that position's slot. -/
theorem first_answered_loop_lt {B : Type} {R S A L : Std.Usize}
    (octInst : message.Octets B) (lookups : slots.Slots (Pending S A) L) (now : Std.U64)
    (route : Route) (msg : message.Message B R) (test : reply.Answers) :
    ∀ (n : Nat) (at_ res : Std.Usize), lookups.count.val - at_.val ≤ n →
      reply.first_answered_loop octInst lookups.rows lookups.order lookups.count now route msg
        test lookups.count at_ = ok res →
      res.val < lookups.count.val →
      ∃ (slot : Std.Usize) (hs : slot.val < L.val),
        slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) lookups res = ok slot ∧
        reply.answered octInst (lookups.rows.val[slot.val]'(by rw [lookups.rows.property]; exact hs))
          now route msg test = ok true := by
  intro n
  induction n with
  | zero =>
    intro at_ res hn h hres
    have hge : ¬ (at_ < lookups.count) := by scalar_tac
    unfold reply.first_answered_loop at h
    simp only [hge, ↓reduceIte, ok.injEq] at h
    subst h; omega
  | succ n ih =>
    intro at_ res hn h hres
    unfold reply.first_answered_loop at h
    by_cases hlt : at_ < lookups.count
    · obtain ⟨at1, hat1, hat1v⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
      simp only [hlt, ↓reduceIte] at h
      obtain ⟨slot, hslot, h⟩ := bind_eq_ok h
      have hslot' : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) lookups at_ = ok slot := hslot
      by_cases hsl : slot < L
      · have hslv : slot.val < L.val := by scalar_tac
        have hidx : Array.index_usize lookups.rows slot =
            ok (lookups.rows.val[slot.val]'(by rw [lookups.rows.property]; exact hslv)) := by
          simp [Array.index_usize, Slice.index_usize,
            List.getElem?_eq_getElem (by rw [lookups.rows.property]; exact hslv)]
        simp only [hsl, ↓reduceIte, hidx, bind_ok, bind_tc_ok] at h
        obtain ⟨b, hb, h⟩ := bind_eq_ok h
        cases b with
        | true =>
          simp only [↓reduceIte, ok.injEq] at h
          subst h
          exact ⟨slot, hslv, hslot', hb⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hat1, bind_ok, bind_tc_ok] at h
          exact ih at1 res (by simp at hat1v; omega) h hres
      · simp only [hsl, ↓reduceIte, hat1, bind_ok, bind_tc_ok] at h
        exact ih at1 res (by simp at hat1v; omega) h hres
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      subst h; omega

/-! ## Top theorems -/

/-- RFC 1035 7.3: "Discard datagrams which are queries when responses are
expected" (QR, RFC 1035 4.1.1: "whether this message is a query (0), or a
response (1)"). `reply::Dns::reply_lookup` takes no lookup (it returns the
lookup count) for a message whose QR is clear, nor for one whose OPCODE is not
a standard query. A reply it matches to the lookup at position `at_` has QR
set and OPCODE 0, and that lookup, in its slot, is within its deadline, has a
transmission with the reply's ID that the reply answers (`reply::Answers`:
route and size), and asks the reply's question (`reply::question_fits`). -/
theorem reply_lookup_rfc {B : Type} {L S A C Q P X R : Std.Usize}
    (octInst : message.Octets B) (self : Dns L S A C Q P X) (route : Route)
    (msg : message.Message B R) (bytes : Slice Std.U8) (r : Dns.Message)
    (hoct : octInst.octets msg.octets = ok bytes)
    (hlen : 12 ≤ bytes.length)
    (hdec : r.header = Dns.decodeHeader (wire(bytes.val))) :
    (r.header.qr = false →
      reply.Dns.reply_lookup octInst self route msg = ok self.lookups.count) ∧
    (r.header.opcode.val ≠ 0 →
      reply.Dns.reply_lookup octInst self route msg = ok self.lookups.count) ∧
    ∀ at_, reply.Dns.reply_lookup octInst self route msg = ok at_ →
      at_.val < self.lookups.count.val →
      r.header.qr = true ∧ r.header.opcode.val = 0 ∧
      ∃ slot p, slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) self.lookups at_ = ok slot ∧
        self.lookups.rows.val[slot.val]? = some p ∧
        self.now.val < p.request.deadline.val ∧
        reply.question_fits octInst msg route p = ok true ∧
        ∃ (i : Nat) (a : Attempt), i < p.attempt_count.val ∧ p.attempts.val[i]? = some a ∧
          a.id.val = r.header.id.val ∧
          reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test
            { route := route, id := a.id, size := Slice.len bytes } a = ok true := by
  have hresp := response_spec octInst msg bytes r hoct hlen hdec
  obtain ⟨o, hop, hov⟩ := opcode_spec octInst msg bytes r hoct hlen hdec
  obtain ⟨v, hid, hidv⟩ := id_spec octInst msg bytes r hoct hlen hdec
  have hsize : message.Message.size octInst msg = ok (Slice.len bytes) := by
    unfold message.Message.size
    simp only [hoct, bind_ok, bind_tc_ok]
  refine ⟨?_, ?_, ?_⟩
  · intro hqr
    unfold reply.Dns.reply_lookup
    rw [hqr] at hresp
    simp only [hresp, bind_ok, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
  · intro hne
    unfold reply.Dns.reply_lookup
    have hone : (o != 0#u8) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h0; apply hne; rw [← hov, h0]; rfl
    cases hq : r.header.qr with
    | false =>
      rw [hq] at hresp
      simp only [hresp, bind_ok, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
    | true =>
      rw [hq] at hresp
      simp only [hresp, bind_ok, bind_tc_ok, ↓reduceIte, hop, hone]
  · intro at_ h hat
    unfold reply.Dns.reply_lookup at h
    rw [hresp] at h
    cases hq : r.header.qr with
    | false =>
      rw [hq] at h
      simp only [bind_ok, bind_tc_ok, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
      subst h; omega
    | true =>
      rw [hq] at h
      simp only [bind_ok, bind_tc_ok, ↓reduceIte, hop] at h
      by_cases ho : o = 0#u8
      · have hone : (o != 0#u8) = false := by simp [ho]
        simp only [hone, Bool.false_eq_true, ↓reduceIte] at h
        refine ⟨rfl, by rw [← hov, ho]; rfl, ?_⟩
        obtain ⟨conn, hconn, h⟩ := bind_eq_ok h
        cases conn with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
          subst h; omega
        | true =>
          simp only [↓reduceIte, hid, hsize, bind_ok, bind_tc_ok] at h
          unfold reply.first_answered at h
          obtain ⟨slot, hs, hslot, hans⟩ := first_answered_loop_lt octInst self.lookups self.now
            route msg { route := route, id := v, size := Slice.len bytes }
            self.lookups.count.val 0#usize at_ (by simp) h hat
          obtain ⟨hdl, ⟨i, hi, hic, htest⟩, hfits⟩ :=
            answered_true octInst _ self.now route msg _ hans
          set p := self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hs)
            with hp
          set a := p.attempts.val[i]'(by rw [p.attempts.property]; exact hi) with ha
          have hidEq : a.id = v := by
            unfold reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test at htest
            by_contra hne
            have hb : (a.id != v) = true := by simp [bne_iff_ne, hne]
            simp [hb] at htest
          refine ⟨slot, p, hslot, List.getElem?_eq_getElem _, hdl, hfits, i, a, hic,
            List.getElem?_eq_getElem _, by rw [hidEq, hidv], ?_⟩
          rw [hidEq]; exact htest
      · have hone : (o != 0#u8) = true := by simp [bne_iff_ne, ho]
        simp only [hone, ↓reduceIte, ok.injEq] at h
        subst h; omega

/-- RFC 1035 7.3 and RFC 5452 9.1 over UDP. `reply::Dns::reply_lookup` takes
no lookup for a message with QR clear ("Discard datagrams which are queries
when responses are expected"). A one-question reply it matches to a lookup
answers one of that lookup's UDP transmissions, and with the query `q` that
transmission sent (QR clear, its ID, the lookup's question `qq`) it meets
`Dns.ResolverResponseMatches` (source against the query's destination,
destination against the query's source, ID, QR, question) and
`Dns.ResponseMatches`. -/
theorem reply_lookup_udp_rfc {B : Type} {L S A C Q P X R : Std.Usize}
    (octInst : message.Octets B) (self : Dns L S A C Q P X) (rLocal rRemote : Endpoint)
    (msg : message.Message B R) (bytes : Slice Std.U8) (r : Dns.Message) (rq : Dns.Question)
    (hoct : octInst.octets msg.octets = ok bytes)
    (hlen : 12 ≤ bytes.length)
    (hdec : r.header = Dns.decodeHeader (wire(bytes.val)))
    (hqd1 : Dns.be16 (wire(bytes.val)) 4 = 1)
    (hAtEnd : msg.question_at.val + (Dns.Name.flat rq.qname).length + 4 = msg.question_end.val)
    (hEndLen : msg.question_end.val ≤ bytes.length)
    (hValidR : Dns.Name.Valid rq.qname)
    (hRName : wire((bytes.val.drop msg.question_at.val).take (Dns.Name.flat rq.qname).length) =
      Dns.Name.flat rq.qname)
    (hRType : Dns.be16 (wire(bytes.val)) (msg.question_end.val - 4) = rq.qtype.val)
    (hRClass : Dns.be16 (wire(bytes.val)) (msg.question_end.val - 2) = rq.qclass.val)
    (hrQ : r.question = [rq]) :
    (r.header.qr = false →
      reply.Dns.reply_lookup octInst self (.Udp rLocal rRemote) msg = ok self.lookups.count) ∧
    ∀ at_, reply.Dns.reply_lookup octInst self (.Udp rLocal rRemote) msg = ok at_ →
      at_.val < self.lookups.count.val →
      ∃ slot p, slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) self.lookups at_ = ok slot ∧
        self.lookups.rows.val[slot.val]? = some p ∧
        ∃ (i : Nat) (a : Attempt) (qLocal qRemote : Endpoint),
          i < p.attempt_count.val ∧ p.attempts.val[i]? = some a ∧
          a.route = .Udp qLocal qRemote ∧
          ∀ (q : Dns.Message) (qq : Dns.Question),
            q.header.qr = false → q.header.id.val = a.id.val → q.question = [qq] →
            Dns.Name.Valid qq.qname → p.current.len.val ≤ 255 →
            wire(p.current.wire.val.take p.current.len.val) = Dns.Name.flat qq.qname →
            p.request.question.qtype.val = qq.qtype.val →
            p.request.question.qclass.val = qq.qclass.val →
            Dns.ResolverResponseMatches epOf(qLocal) epOf(qRemote) epOf(rRemote) epOf(rLocal) q r ∧
            Dns.ResponseMatches q r := by
  obtain ⟨hq0, -, hmatch⟩ := reply_lookup_rfc octInst self (.Udp rLocal rRemote) msg bytes r
    hoct hlen hdec
  refine ⟨hq0, ?_⟩
  intro at_ h hat
  obtain ⟨hqr, -, slot, p, hslot, hrow, -, hfits, i, a, hic, ha, hid, htest⟩ := hmatch at_ h hat
  refine ⟨slot, p, hslot, hrow, ?_⟩
  obtain ⟨route, aid, opt, sent, case⟩ := a
  cases route with
  | Tcp key =>
    exfalso
    unfold reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test at htest
    simp [Route.same, Route.is_tcp] at htest
  | Udp qLocal qRemote =>
    refine ⟨i, ⟨.Udp qLocal qRemote, aid, opt, sent, case⟩, qLocal, qRemote, hic, ha, rfl, ?_⟩
    intro q qq hqqr hqid hqQ hValidQ hNmLen hQName hQType hQClass
    obtain ⟨b1, hb1, hb1_iff⟩ := DnsEngineReply.answers_udp_rfc qLocal qRemote rLocal rRemote
      aid aid opt sent (Slice.len bytes) case
    rw [htest, ok.injEq] at hb1
    subst hb1
    obtain ⟨-, hl, hr, -⟩ := hb1_iff.mp rfl
    obtain ⟨b2, hb2, -, hb2_pw⟩ := DnsEngineReply.question_fits_one_rfc octInst msg
      (.Udp rLocal rRemote) p bytes qq rq hoct hlen hqd1 hAtEnd hEndLen hValidQ hValidR hNmLen
      hQName hRName hRType hRClass hQType hQClass
    rw [hfits, ok.injEq] at hb2
    subst hb2
    have hpw := hb2_pw.mp rfl
    have hIdEq : r.header.id = q.header.id := Fin.ext (by
      change r.header.id.val = q.header.id.val
      rw [hqid]; exact hid.symm)
    have hrAddr : (epOf(rRemote)).addr = (epOf(qRemote)).addr := congrArg Dns.Endpoint.addr hr.symm
    have hlAddr : (epOf(rLocal)).addr = (epOf(qLocal)).addr := congrArg Dns.Endpoint.addr hl.symm
    have hlPort : (epOf(rLocal)).port = (epOf(qLocal)).port := congrArg Dns.Endpoint.port hl.symm
    exact ⟨⟨hqqr, hqr, hrAddr, hlAddr, hlPort, hIdEq, by rw [hqQ, hrQ]; exact hpw⟩,
      ⟨hqr, hIdEq, fun _ => by rw [hqQ, hrQ]; exact hpw⟩⟩

end DnsEngineReplyLookup
