import StackProofs.Acceptance.Rules

/-! # The host `rfc/tcp` reads in the text is TCP's own

`tcpHost o s` of the whole-stack statement (Acceptance/Rules.lean) is `tcpNamedConfigOf` of the settings once the two
offsets are TCP's. In the text this is a step inside the proof of `tcpRules_eq`; here it has a name, for the
clauses that read `HostReads (tcpHost o s)`. An equation, so it serves in both directions.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

/-- The host `rfc/tcp` reads is TCP's own, once the two offsets are TCP's. -/
theorem tcpHost_eq (o : Offsets) (s : Settings) (isn : o.isn = tcpIsnOffset) (ts : o.timestamp = tcpTsOffset) :
    tcpHost o s = tcpNamedConfigOf s.tcp.receive_bytes s.mtu := by
  funext key; unfold tcpHost tcpNamedConfigOf tcpLocalConfigOf; rw [isn, ts]; rfl

end StackAccept
