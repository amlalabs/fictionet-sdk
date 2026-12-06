import FictionetLayerIp

/-! # `any_ip` off

The host `Ip::build` makes has `any_ip = false` (`IpLayerHost.ConfigOk`), and
then `any_ip_ours4` and `any_ip_ours6` take no address: the send rule's
`any_ip` case (`Host::header_for`, `Host::route6_for`) never applies to it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerAnyIpOff
variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)

theorem any_ip_ours4_off (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (a : U32)
    (off : h.config.any_ip = false) : v4.Host.any_ip_ours4 mem h a = ok false := by
  unfold v4.Host.any_ip_ours4
  simp [off]

theorem any_ip_ours6_off (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (a : U128)
    (off : h.config.any_ip = false) : v6.Host.any_ip_ours6 mem h a = ok false := by
  unfold v6.Host.any_ip_ours6
  simp [off]

end IpLayerAnyIpOff
