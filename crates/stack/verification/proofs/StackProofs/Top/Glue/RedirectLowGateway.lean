import Ip.Spec.HostPaths

/-! # A Redirect naming a gateway in 0.0.0.0/8 or a multicast one

`RedirectAcceptable4` asks that the gateway's first octet be neither 0 nor in 224..239. For a
gateway read as a 32-bit number, the first octet is its top eight bits. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host

namespace StackGlue.Redirect

/-- The first octet of a 32-bit address is its top eight bits. -/
theorem natBytes4_head (x : Nat) (h : x < 2 ^ 32) : ((natBytes 4 x).headD 0).toNat = x / 2 ^ 24 := by
  simp [natBytes, List.range_succ]
  omega

end StackGlue.Redirect
