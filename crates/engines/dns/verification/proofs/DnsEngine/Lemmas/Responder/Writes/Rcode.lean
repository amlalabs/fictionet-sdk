import DnsEngine.Lemmas.Responder.Finish.Question

/-! # The RCODE of the octets that are sent

A client that decodes the octets of a reply finds the RCODE that the server chose, and so does each message that the octets stand for
(`rcode_sent`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderFinish

set_option autoImplicit false

namespace DnsResponderWrites

theorem canon_opt (m : Dns.Message) : m.canon.opt? = m.opt? := by
  simp only [Dns.Message.opt?, Dns.Message.canon]
  induction m.additional with
  | nil => rfl
  | cons a _ ih => cases a <;> simp_all

theorem canon_rcode (m : Dns.Message) : m.canon.rcode = m.rcode := by
  rw [Dns.Message.rcode, Dns.Message.rcode, canon_opt]
  rfl

theorem rcode_chosen {payload : U16} {Q : responder.read.Query} {rp : responder.write.Reply} {qs : List Dns.Question} {an ns ar glue : List Dns.RR}
    {room : Nat} {sent : Dns.Message} (allowed : RcodeAllowed rp)
    (chosen : Chosen room (messageOf payload Q rp qs an ns ar) (messageOf payload Q rp qs an ns glue) (truncatedOf payload Q rp qs) sent) :
    sent.rcode = rp.rcode.val := by
  cases chosen with
  | whole | required => exact messageOf_rcode allowed
  | truncated =>
    rw [← messageOf_rcode (payload := payload) (Q := Q) (qs := qs) (an := []) (ns := []) (ar := []) allowed, Dns.Message.rcode, Dns.Message.rcode,
      truncatedOf, messageOf, DnsResponderTrunc.reply_opt, DnsResponderTrunc.reply_opt, replyHeader_tc _ _ true]
    rfl

/-- Octets stand for one message, but for the letters' case in its names. -/
theorem canon_sent {sent reply : Dns.Message} (fits : Dns.Wire.MessageFits sent) (encodes : Dns.Encodes reply (Dns.Encode.message sent)) :
    sent.canon = reply.canon := by
  obtain ⟨⟨_, decoded, same⟩, -⟩ := encodes
  cases (Dns.Wire.decode_message false fits).symm.trans decoded
  exact same

theorem rcode_sent {sent reply : Dns.Message} (fits : Dns.Wire.MessageFits sent) (encodes : Dns.Encodes reply (Dns.Encode.message sent)) :
    reply.rcode = sent.rcode := by
  rw [← canon_rcode reply, ← canon_sent fits encodes, canon_rcode]

end DnsResponderWrites
