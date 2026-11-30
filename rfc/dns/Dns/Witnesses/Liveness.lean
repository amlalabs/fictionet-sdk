import Dns.Witnesses.Fixtures

section

namespace Dns.Liveness
open Dns.Run Dns.Resolver
#print axioms tcp_drains
#print axioms every_frame_delivered
#print axioms never_stuck
#print axioms terminates

end Dns.Liveness

end
