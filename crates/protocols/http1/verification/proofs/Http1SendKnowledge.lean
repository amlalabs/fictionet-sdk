import Http1BridgeSend

/-! # Which fields the application decides on (RFC 9110 7.6.1)

The encoder uses the application's answer about a name just where the
rules leave that name to the caller. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 Http1Spec
open Http1Bridge (sb send_same_spec)

set_option autoImplicit false

namespace Http1Rfc.SendKnowledge

theorem for_all_recipients_spec (nm : Slice U8) :
    http1.send.for_all_recipients nm = ok (forAllRecipients (sb nm)) := by
  simp [http1.send.for_all_recipients, forAllRecipients, lift, send_same_spec]
  rfl

theorem for_next_recipient_spec (nm : Slice U8) :
    http1.send.for_next_recipient nm = ok (forNextRecipient (sb nm)) := by
  simp [http1.send.for_next_recipient, forNextRecipient, lift, send_same_spec]
  rfl

variable {K : Type} (api : http1.send.Knowledge K) {k : K} {nm : Slice U8} {b : Bool}

theorem end_to_end_spec (asked : api.end_to_end k nm = ok b) :
    http1.send.end_to_end api k nm = ok (endToEndKnown (fun _ => b) (sb nm)) := by
  cases b <;> simp [http1.send.end_to_end, endToEndKnown, for_all_recipients_spec,
    for_next_recipient_spec, asked, lift, send_same_spec]
  rfl

theorem connection_specific_spec (asked : api.connection_specific k nm = ok b) :
    http1.send.connection_specific api k nm = ok (connectionSpecificKnown (fun _ => b) (sb nm)) := by
  cases b <;> simp [http1.send.connection_specific, connectionSpecificKnown,
    for_all_recipients_spec, asked, lift, send_same_spec] <;> rfl

end Http1Rfc.SendKnowledge
