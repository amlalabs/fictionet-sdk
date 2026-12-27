import RfcFormTcpHeldListen
import RfcFormTcpHeldActiveOpen
import RfcFormTcpHeldListenAgain
import RfcFormTcpHeldReadback
import RfcFormTcpHeldEveryReading

/-! # What two readings of the same record hold

`HostCalls.form` reads a host log with each record's events as connection
logs (`RecReads`), and the same log may have more than one reading. RFC 9293
§3.9.2.2 (MUST-54) sets an ICMP error aside only when no TCB holds the pair
it quotes, in every reading (`UnmatchedIcmpOk`). These files show that every
reading's last connection log holds the same (`stateOf`,
`recordAt_every_reading`), with the first reading's reopen and LISTEN logs clean
(`AllReopenClean`, `AllListenStartClean`), as the native invariant gives
them.
-/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

#print axioms tcbsOf_last_synced
#print axioms pair_chain
#print axioms no_openActive_in_later

end Uniq
end HostCalls
end TcpProtoSpec
