import IpHostAuditR3Witnesses

/-!
# Witnesses: what IP may leave untaken (`controlOnly`)

An Echo Request to an address of the host may be left. A Redirect may not: "A host receiving a Redirect message MUST update
its routing information accordingly" (RFC 1122 3.2.2.2).
-/

namespace FictionetSpec.Ip.Host.Whole.LeftWitnesses

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole.AuditR3Witnesses

/-- An Echo Request from the peer to the host. -/
def echo : List UInt8 :=
  withChecksum ([0x45, 0, 0, 28, 0, 0, 0, 0, 64, 1, 0, 0] ++ peerIp4 ++ hostIp4) 10 ++ withChecksum [8, 0, 0, 0, 0, 7, 0, 2] 2

/-- It may be left. -/
theorem echo_may_be_left (link) : controlOnly testCfg [] (.input (.ipv4 echo link)) := by
  dsimp only [controlOnly, Whole4, ChecksumVerifies]
  decide +kernel

/-- **No Redirect may be left**, whatever else it holds. -/
theorem redirect_left_refuted {cfg : HostConfig} {log : List Ev} {p : List UInt8} (redirect : byteAt (payload4 p) 0 = 5)
    (link) : ¬ controlOnly cfg log (.input (.ipv4 p link)) :=
  fun ⟨_, _, _, _, echo, _⟩ => absurd (redirect.symm.trans echo) (by decide)

/-- The same packet with the ICMP type of a Redirect. -/
example {link} : ¬ controlOnly testCfg [] (.input (.ipv4 (echo.set 20 5) link)) := redirect_left_refuted (by decide +kernel) link

end FictionetSpec.Ip.Host.Whole.LeftWitnesses
