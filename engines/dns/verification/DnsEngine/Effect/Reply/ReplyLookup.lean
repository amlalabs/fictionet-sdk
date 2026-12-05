import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::reply_lookup`, the one place proofs read it

`reply_lookup` (`ReplyMatches`) is the list position of the first lookup a
reply on `route` answers (`first_answered`), or the number of lookups when it
answers none: a reply is a response (QR) to a standard query (OPCODE 0), and
a TCP reply comes on a live connection (`has_connection`). The test it
searches with has the route, the reply's ID and its size.
`reply_lookup_effect` states a run as `ReplyLookupRun`, one constructor per
outcome; it is the only proof that unfolds `reply.Dns.reply_lookup`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Reply

variable {B : Type} {L S A C Q P X R : Usize}

/-- A reply on `route` comes on a live channel: any UDP route, or a TCP
route whose connection is live. -/
inductive ReplyLookupLive (s : Dns L S A C Q P X) : Route → Prop
  | udp (l r : Endpoint) : ReplyLookupLive s (.Udp l r)
  | tcp {key : U64} (has : Dns.has_connection s key = ok true) : ReplyLookupLive s (.Tcp key)

/-- What a run of `reply_lookup` answered: the lookup count for a reply
that is not a response, not a standard query or on a dead connection;
otherwise what `first_answered` answered with the test of the reply's
route, ID and size. -/
inductive ReplyLookupRun (octInst : message.Octets B) (s : Dns L S A C Q P X) (route : Route)
    (msg : message.Message B R) : Usize → Prop
  | query (resp : message.Message.response octInst msg = ok false) :
      ReplyLookupRun octInst s route msg s.lookups.count
  | other_opcode {op : U8} (resp : message.Message.response octInst msg = ok true)
      (opcode : message.Message.opcode octInst msg = ok op) (nonzero : op ≠ 0#u8) :
      ReplyLookupRun octInst s route msg s.lookups.count
  | closed {key : U64} (resp : message.Message.response octInst msg = ok true)
      (opcode : message.Message.opcode octInst msg = ok 0#u8) (tcp : route = .Tcp key)
      (gone : Dns.has_connection s key = ok false) :
      ReplyLookupRun octInst s route msg s.lookups.count
  | searched {id : U16} {size r : Usize} {test : reply.Answers}
      (resp : message.Message.response octInst msg = ok true)
      (opcode : message.Message.opcode octInst msg = ok 0#u8)
      (live : ReplyLookupLive s route)
      (readId : message.Message.id octInst msg = ok id)
      (readSize : message.Message.size octInst msg = ok size)
      (testRoute : test.route = route) (testId : test.id = id) (testSize : test.size = size)
      (first : reply.first_answered octInst s.lookups s.now route msg test = ok r) :
      ReplyLookupRun octInst s route msg r

private theorem reply_lookup_of_run {octInst : message.Octets B} {s : Dns L S A C Q P X}
    {route : Route} {msg : message.Message B R} {r : Usize}
    (run : ReplyLookupRun octInst s route msg r) :
    reply.Dns.reply_lookup octInst s route msg = ok r := by
  cases run with
  | query resp =>
    unfold reply.Dns.reply_lookup
    simp only [resp, bind_ok, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
  | @other_opcode op resp opcode nonzero =>
    unfold reply.Dns.reply_lookup
    have hne : (op != 0#u8) = true := by simpa [bne_iff_ne] using nonzero
    simp only [resp, opcode, hne, bind_ok, bind_tc_ok, ↓reduceIte]
  | closed resp opcode tcp gone =>
    subst tcp
    unfold reply.Dns.reply_lookup
    simp only [resp, opcode, gone, bind_ok, bind_tc_ok, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte]
  | @searched id size r test resp opcode live readId readSize testRoute testId testSize first =>
    obtain ⟨troute, tid, tsize⟩ := test
    subst testRoute testId testSize
    unfold reply.Dns.reply_lookup
    simp only [resp, opcode, bind_ok, bind_tc_ok, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte]
    cases live with
    | udp l r0 => simp only [bind_ok, bind_tc_ok, ↓reduceIte, readId, readSize]; exact first
    | tcp has =>
      simp only [has, bind_ok, bind_tc_ok, ↓reduceIte, readId, readSize]; exact first

private theorem run_of_reply_lookup {octInst : message.Octets B} {s : Dns L S A C Q P X}
    {route : Route} {msg : message.Message B R} {r : Usize}
    (h : reply.Dns.reply_lookup octInst s route msg = ok r) :
    ReplyLookupRun octInst s route msg r := by
  unfold reply.Dns.reply_lookup at h
  obtain ⟨resp, hresp, h⟩ := bind_ok_inv h
  cases resp with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [← ok_inj h]
    exact .query hresp
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨op, hop, h⟩ := bind_ok_inv h
    by_cases zero : op = 0#u8
    · subst zero
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨c, hc, h⟩ := bind_ok_inv h
      cases c with
      | true =>
        have live : ReplyLookupLive s route := by
          cases route with
          | Udp l r0 => exact .udp l r0
          | Tcp key => exact .tcp hc
        simp only [↓reduceIte] at h
        obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
        obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
        exact .searched hresp hop live hi1 hi2 rfl rfl rfl h
      | false =>
        cases route with
        | Udp l r0 => cases ok_inj hc
        | Tcp key =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          rw [← ok_inj h]
          exact .closed hresp hop rfl hc
    · have hne : (op != 0#u8) = true := by simpa [bne_iff_ne] using zero
      simp only [hne, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .other_opcode hresp hop zero

/-- The effect lemma of `Dns::reply_lookup`. -/
theorem reply_lookup_effect (octInst : message.Octets B) (s : Dns L S A C Q P X) (route : Route)
    (msg : message.Message B R) (r : Usize) :
    reply.Dns.reply_lookup octInst s route msg = ok r ↔ ReplyLookupRun octInst s route msg r :=
  ⟨run_of_reply_lookup, reply_lookup_of_run⟩

end DnsEffect.Reply
