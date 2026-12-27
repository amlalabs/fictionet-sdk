import FictionetEngineDhcp

/-! # Which reply an answer makes (`reply::Answer`)

`isNak`, `isAck`: the answer is a DHCPNAK, a DHCPACK to a DHCPREQUEST.
Nothing here names a translated function. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEncode

/-- A DHCPNAK. -/
def isNak : server.reply.Answer → Bool
  | .Nak => true
  | _ => false

/-- A DHCPACK to a DHCPREQUEST. -/
def isAck : server.reply.Answer → Bool
  | .Ack => true
  | _ => false

end DhcpServerEncode
