import FictionetEngineDns
import DnsProtoSpec
import DnsMessage

/-! # How the responder reads a query

`responder::read::read` runs the codec's reader the way
`DnsMessage.read_message_rfc` states it. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderRead

end DnsResponderRead
