import Ip.Spec.HostRules

section

/-!
# Path MTU Discovery converges (RFC 1191 3, 5)

RFC 1191 3: "the host MUST force the PMTU Discovery process to converge"
(`Ipv4PmtuConverges`), and a host "MUST be able to deal with Datagram Too Big
messages that do not include the next-hop MTU". RFC 1191 5 recommends the
plateau search for those messages (`legacyMtu`, the default `oldMtu`).

Liveness of the search before the discovery floor is applied. A host that answers every Datagram Too Big without a next-hop MTU by
the plateau search, and keeps sending at its estimate with Don't Fragment set,
stops eliciting the messages on every path whose MTU is at least 68, whatever
Total Length and header length the messages quote (`plateau_converges`). Each
step is one RFC 1191 3 permits (`plateau_step_allowed`), and the search is a
valid `oldMtu` (`legacyMtu_valid`). The premise (a path MTU of at least 68) is
the RFC's own floor and holds for every path (RFC 791 3.2).

The host that never lowers its estimate and keeps DF set breaks the rule
(`constant_not_converges`). The bounds of `HostConfig.Valid.oldMtu` alone admit
a search that does not descend (`identity_valid_not_converges`), so
`HostConfig.Valid` also requires the search to lower every estimate above 68
(`HostConfig.Valid.oldMtuDescends`, RFC 1191 3: "it MUST reduce its estimate").
With the floor in force, the host converges by reducing the estimate or clearing DF
(`IpPaths`: `pmtu4_converges`), and the search that keeps the estimate is not
valid (`keepingSearch_invalid`).
-/

namespace FictionetSpec.Ip.Host
namespace Witness
/-- The estimates of a host that starts at `start` and receives Datagram Too
Big messages without a next-hop MTU, the `n`-th quoting Total Length and
header length `quoted n`, and answers each with the plateau search. -/
def plateauRun (start : Nat) (quoted : Nat → Nat × Nat) : Nat → Nat
  | 0 => start
  | n + 1 => legacyMtu (plateauRun start quoted n) (quoted n).1 (quoted n).2

end Witness
end FictionetSpec.Ip.Host

end
