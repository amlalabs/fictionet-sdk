import StackProofs.Top.Accept.RunSettings
import StackProofs.Top.Accept.TcpHostOfOffsets

/-! # TCP's rules in the text are the form TCP is proved against, for the offsets of this code

`tcpRules o s` and `tcpHost o s` of the whole-stack statement (Acceptance/Rules.lean) read the offsets `o`. With
`codeOffsets` they are `openResolutionFormWithSettle` (TCP's `tcpForm`) and `tcpNamedConfigOf` of the
settings, and the cookie tags are TCP's. These are equations, so they serve in both directions.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

theorem codeOffsets_cookie (s : Settings) : s.cookieKey.map codeOffsets.cookie = tcpCookieTags s.cookieKey := by
  cases s.cookieKey <;> rfl

theorem tcpHost_code (s : Settings) (l : List TcpLayerTopJoin.TcpSettleEv) :
    tcpHost codeOffsets (s.after l) = tcpNamedConfigOf (s.tcp.after l).receive_bytes s.mtu :=
  tcpHost_eq codeOffsets (s.after l) rfl rfl

theorem tcpRules_code (s : Settings) :
    tcpRules codeOffsets s = TcpLayerTopJoin.openResolutionFormWithSettle s.tcp s.mtu s.tcpKey s.cookieKey :=
  tcpRules_eq codeOffsets s rfl rfl (codeOffsets_cookie s)

#print axioms tcpHost_code
#print axioms tcpRules_code

end StackAccept
