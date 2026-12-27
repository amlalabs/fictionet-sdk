import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Table.Any
import DnsEngine.Effect.Message.Size
import DnsEngine.Effect.Reply.FirstAnswered
import DnsEngine.Effect.Reply.ReplyLookup
import DnsEngine.Lemmas.Resolver.ReplyHeader
import DnsEngine.Lemmas.Resolver.Answered
import DnsEngine.Record.Clause.ReplyLookup
import DnsEngine.Record.Notation

/-! # Which lookup a reply answers: `reply::Dns::reply_lookup` against `rfc/dns`

`reply_lookup_rfc`: RFC 1035 7.3, "Discard datagrams which are queries when
responses are expected": a message with QR clear answers no lookup, and
neither does one whose OPCODE is not QUERY. A reply `reply_lookup` matches
to a lookup has QR set, OPCODE 0, and answers one of that lookup's live
transmissions (ID, route, size) within its deadline, with its question. The
proof builds the statement through `LookupMatched`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

namespace DnsEngineReplyLookup

variable {B : Type} {L S A C Q P X R : Std.Usize}

/-- RFC 1035 7.3: "Discard datagrams which are queries when responses are
expected" (QR, RFC 1035 4.1.1: "whether this message is a query (0), or a
response (1)"). `reply::Dns::reply_lookup` takes no lookup (it returns the
lookup count) for a message whose QR is clear, nor for one whose OPCODE is not
a standard query. A reply it matches to the lookup at position `at_` has QR
set and OPCODE 0, and that lookup, in its slot, is within its deadline, has a
transmission with the reply's ID that the reply answers (`reply::Answers`:
route and size), and asks the reply's question (`reply::question_fits`). -/
theorem reply_lookup_rfc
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
  have hresp := response_eq_qr octInst msg bytes r hoct hlen hdec
  obtain ⟨o, hop, hov⟩ := opcode_eq_header octInst msg bytes r hoct hlen hdec
  obtain ⟨v, hid, hidv⟩ := id_eq_header octInst msg bytes r hoct hlen hdec
  have hsize := (DnsEffect.Message.size_effect octInst msg _).mpr ⟨bytes, hoct, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hqr
    rw [hqr] at hresp
    exact (DnsEffect.Reply.reply_lookup_effect octInst self route msg _).mpr (.query hresp)
  · intro hne
    have hone : o ≠ 0#u8 := fun h0 => hne (by rw [← hov, h0]; rfl)
    cases hq : r.header.qr with
    | false =>
      rw [hq] at hresp
      exact (DnsEffect.Reply.reply_lookup_effect octInst self route msg _).mpr (.query hresp)
    | true =>
      rw [hq] at hresp
      exact (DnsEffect.Reply.reply_lookup_effect octInst self route msg _).mpr
        (.other_opcode hresp hop hone)
  · intro at_ h hat
    match (DnsEffect.Reply.reply_lookup_effect octInst self route msg at_).mp h with
    | .query .. => omega
    | .other_opcode .. => omega
    | .closed .. => omega
    | .searched (id := id) (size := size) (test := test) (resp := resp) (opcode := opcode)
        (readId := readId) (readSize := readSize) (testRoute := testRoute) (testId := testId)
        (testSize := testSize) (first := first) .. =>
      have hqr : r.header.qr = true := DnsEffect.Lib.ok_inj (hresp.symm.trans resp)
      have ho : o = 0#u8 := DnsEffect.Lib.ok_inj (hop.symm.trans opcode)
      have hv : v = id := DnsEffect.Lib.ok_inj (hid.symm.trans readId)
      have hsz : Slice.len bytes = size := DnsEffect.Lib.ok_inj (hsize.symm.trans readSize)
      match (DnsEffect.Reply.first_answered_effect octInst self.lookups self.now route msg test
          at_).mp first with
      | .none .. => omega
      | .found (sl := sl) (p := p) (slot := slot) (read := read) (yes := yes) .. =>
        have hans := answered_true octInst p self.now route msg test yes
        obtain ⟨i, hi, hic, htest⟩ := hans.sent
        have hsl : sl.val < L.val := by scalar_tac
        have hp : p = self.lookups.rows.val[sl.val]'(by rw [self.lookups.rows.property]; exact hsl) :=
          DnsEffect.Lib.ok_inj (read.symm.trans (DnsEffect.Table.index_live self.lookups.rows sl hsl))
        set a := p.attempts.val[i]'(by rw [p.attempts.property]; exact hi) with ha
        have hidEq : a.id = test.id := answers_id htest
        refine lookup_matched_iff.mpr
          { qr := hqr, opcode := by rw [← hov, ho]; rfl
            row := ⟨sl, p, row_answered_iff.mpr
              { slot_eq := slot, row := by rw [hp]; exact List.getElem?_eq_getElem _
                live := hans.live, fits := hans.fits
                attempt := ⟨i, a, attempt_answered_iff.mpr
                  { lt := hic, at_i := List.getElem?_eq_getElem _
                    id_eq := by rw [hidEq, testId, ← hv, hidv], answers := ?_ }⟩ }⟩ }
        obtain ⟨troute, tid, tsize⟩ := test
        simp only at testRoute testSize hidEq
        have e3 : tsize = Slice.len bytes := testSize.trans hsz.symm
        rw [testRoute, ← hidEq, e3] at htest
        exact htest

end DnsEngineReplyLookup
