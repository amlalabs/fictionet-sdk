import DhcpEngine.Effect.Server.Select.Items

/-! # `reply::closing`, the one place proofs read it

`closing draft request joined answer`: the client identifier, unaltered,
when the request carries one (option 61, `Octets::value`, RFC 6842 section
3), then the message (option 56): "NAK" in a DHCPNAK, "OK" otherwise (RFC
2131 Table 3), each through `Draft::push`. One lemma per outcome. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerDraft

/-- The 'message' option's value as `closing` builds it. -/
def msgSlice : server.reply.Answer → Slice U8
  | .Nak => Array.to_slice (Array.make 3#usize [78#u8, 65#u8, 75#u8])
  | _ => Array.to_slice (Array.make 2#usize [79#u8, 75#u8])

/-- `closing` when the request carries no client identifier: the message. -/
theorem closing_absent (d : server.select.Draft) (r : server.request.Request) (j : Slice U8)
    (answer : server.reply.Answer) (hpr : r.client_id.present = false) :
    server.reply.closing d r j answer = server.select.Draft.push d 56#u8 (msgSlice answer) := by
  unfold server.reply.closing
  cases answer <;> simp [hpr, lift, msgSlice]

/-- `closing` when the client identifier does not fit: nothing more. -/
theorem closing_full (d d1 : server.select.Draft) (r : server.request.Request) (j s : Slice U8)
    (answer : server.reply.Answer) (hpr : r.client_id.present = true)
    (hv : server.request.Octets.value r.client_id j = ok s)
    (hp : server.select.Draft.push d 61#u8 s = ok (false, d1)) :
    server.reply.closing d r j answer = ok (false, d1) := by
  unfold server.reply.closing
  simp [hpr, hv, hp]

/-- `closing` when the client identifier fits: the message's push. -/
theorem closing_present (d d1 : server.select.Draft) (r : server.request.Request) (j s : Slice U8)
    (answer : server.reply.Answer) (hpr : r.client_id.present = true)
    (hv : server.request.Octets.value r.client_id j = ok s)
    (hp : server.select.Draft.push d 61#u8 s = ok (true, d1)) :
    server.reply.closing d r j answer = server.select.Draft.push d1 56#u8 (msgSlice answer) := by
  unfold server.reply.closing
  cases answer <;> simp [hpr, hv, hp, lift, msgSlice]

end DhcpServerDraft
