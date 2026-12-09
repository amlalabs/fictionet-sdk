import RfcFormTcpHeldListen
import RfcFormTcpHeldActiveOpen
import RfcFormTcpHeldReadback
import RfcFormTcpHeldEveryReading

/-! # The TCBs two readings of the same record hold

`HostCalls.form` reads a host log with each record's events as connection
logs (`RecReads`), and the same log may have more than one reading. RFC 9293
§3.9.2.2 (MUST-54) sets an ICMP error aside only when no TCB holds the pair
it quotes, in every reading (`UnmatchedIcmpOk`). This file compares what the
last connection log of two readings of the same record holds as a TCB
(`stateOf`), with the first reading's reopen and LISTEN logs clean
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

#print axioms held_tcbs_sub
#print axioms tcbsOf_last_sub
#print axioms tcbsOf_last_synced
#print axioms pair_chain
#print axioms no_openActive_in_later

end Uniq
end HostCalls
end TcpProtoSpec
