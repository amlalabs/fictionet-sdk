import Http2EngineSpec

/-!
# HTTP/2's remembered PINGs before they used the shared bounded suffix

`Http2Spec.Recent` is now core's `Admission.keepRecent` at `PingLimit`
(`admission-spec`, `Admission/Keyed.lean`). The definition it had before is
kept here, unchanged, under `Http2Spec.Before`, with a proof that it equals
its replacement on every input. Nothing else imports this file.

What stays HTTP/2's own: the limit, and that a forgotten PING's late ACK
matches nothing (RFC 9113 sections 6.7 and 10.5). Forgetting the oldest is
this protocol's choice; a queue that must refuse rather than drop does not
use `keepRecent`.
-/

namespace Http2Spec.Before

/-- `Recent` as it was. -/
def Recent (pings : List Nat) : List Nat := pings.drop (pings.length - Http2Spec.PingLimit)

end Http2Spec.Before

namespace Http2Spec.RecentEquivalence

theorem recent_eq (pings : List Nat) : Before.Recent pings = Http2Spec.Recent pings := rfl

end Http2Spec.RecentEquivalence
