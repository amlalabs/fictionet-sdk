import DhcpEngine.Effect.Server.Select.Items

/-! # `reply::controls`, the one place proofs read it

`controls draft answer own`: the message type (option 53, `type_octet`),
then, when it fits, the server identifier (option 54, `word_octets own`),
each through `Draft::push`. One lemma per outcome of the first push. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerDraft

/-- The message type octet of an answer (RFC 2132 section 9.6). -/
def typeOctet : server.reply.Answer → U8
  | .Offer => 2#u8
  | .Ack => 5#u8
  | .Inform => 5#u8
  | .Nak => 6#u8

theorem type_octet_spec (a : server.reply.Answer) :
    server.reply.type_octet a = ok (typeOctet a) := by
  cases a <;> rfl

/-- `controls` when the message type does not fit: nothing more. -/
theorem controls_full (d d1 : server.select.Draft) (answer : server.reply.Answer) (own : U32)
    (hp : server.select.Draft.push d 53#u8
      (Array.to_slice (Array.make 1#usize [typeOctet answer])) = ok (false, d1)) :
    server.reply.controls d answer own = ok (false, d1) := by
  unfold server.reply.controls
  simp only [type_octet_spec, bind_ok, lift]
  rw [hp, bind_ok₂]
  rfl

/-- `controls` when the message type fits: the server identifier's push. -/
theorem controls_room (d d1 : server.select.Draft) (answer : server.reply.Answer) (own : U32)
    (w : Array U8 4#usize)
    (hp : server.select.Draft.push d 53#u8
      (Array.to_slice (Array.make 1#usize [typeOctet answer])) = ok (true, d1))
    (hw : server.reply.word_octets own = ok w) :
    server.reply.controls d answer own = server.select.Draft.push d1 54#u8 (Array.to_slice w) := by
  unfold server.reply.controls
  simp only [type_octet_spec, bind_ok, lift]
  rw [hp, bind_ok₂]
  simp [hw]

end DhcpServerDraft
