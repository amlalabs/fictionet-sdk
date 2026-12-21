import IpHostAuditR3Witnesses.Shared

/-! # Witnesses: which timed-out IPv4 reassemblies end in silence

A native run handed IP the first fragment of an ICMP message and let the
reassembly time out: about type 1 nothing is owed, about type 8 one Time
Exceeded is. `expireReasm4QuoteSilent` allows the first through
`zeroNoErrorAbout4` (DEVIATIONS "No Time Exceeded goes about an ICMP message
Linux counts as an error"), and the reply arm of `Step` on `.expireReasm4`
stays open for the second. -/

namespace FictionetSpec.Ip.Host.Whole.ExpireWitnesses

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open AuditR3Witnesses

/-- The header of a first fragment (More Fragments, offset 0) with 8 octets of
ICMP, from the peer to the host. -/
def icmpHdr : List UInt8 :=
  withChecksum ([0x45, 0, 0, 28, 0, 9, 0x20, 0, 64, 1, 0, 0] ++ peerIp4 ++ hostIp4) 10

/-- What the reassembly keeps of that fragment when its ICMP type is `type`. -/
def icmpZero (type : UInt8) : Zero :=
  { header := icmpHdr, nextHeaderField := 0, nextHeader := 0,
    invoking := icmpHdr ++ [type, 0, 0, 0, 0, 0, 0, 0], reportable := true, linkGroup := false }

/-- Type 1 ends in silence through the Linux arm, whatever the paths. -/
theorem type1_silent (paths : HostPaths) : expireReasm4QuoteSilent testCfg paths (icmpZero 1) :=
  Or.inr (Or.inr (Or.inl ⟨by decide +kernel, by decide +kernel⟩))

/-- Type 1 is no ICMP error message, so RFC 1122 3.2.2 alone does not call for
the silence. -/
theorem type1_not_rfc :
    icmp4IsErrorType (byteAt (icmpZero 1).invoking (v4HeaderLen (icmpZero 1).invoking)) = false := by
  decide +kernel

/-- About an Echo (type 8) the Time Exceeded is owed: the Linux arm does not hold. -/
theorem type8_owed : ¬ zeroNoErrorAbout4 (icmpZero 8) := by
  unfold zeroNoErrorAbout4
  decide +kernel

end FictionetSpec.Ip.Host.Whole.ExpireWitnesses
