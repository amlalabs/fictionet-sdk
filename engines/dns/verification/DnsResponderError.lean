import FictionetEngineDns
import DnsProtoSpec
import DnsEncoder
import DnsResponderArena
import DnsResponderNames

/-! # The responder's error replies

`responder::write::Server::finish` on a reply that carries only a header (and
OPT when the query had one) writes the encoding of a message with that RCODE. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderError

end DnsResponderError
