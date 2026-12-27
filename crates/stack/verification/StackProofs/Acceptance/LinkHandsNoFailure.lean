import StackProofs.Acceptance.LinkFailure
import RfcFormIpReading

/-! # No layer tells IP of a dead IPv4 router

`rfc/ip` lets a host leave a router for an alternate one on a failure of the link (`.linkFailure`) and on advice of the
layer above (`.advice`). Link's rules hand IP no such failure (`link_hands_no_failure`), and no call of the layer above is
advice (`ip_gets_no_advice`). So `.linkUnreachable`, which Link does hand up, is where the rules have to let it go. -/

set_option autoImplicit false

namespace StackAccept

/-- No call of the layer above is advice about a gateway. -/
theorem ip_gets_no_advice (t w) (s : FictionetSpec.Ip.Host.Advice) (k : FictionetSpec.Ip.Host.PathKey) :
    RfcFormIpReading.ipReading.above t w ≠ .advice s k := by
  simp only [RfcFormIpReading.ipReading]
  repeat' split
  all_goals simp

end StackAccept
