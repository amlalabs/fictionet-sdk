import FictionetLayerIp.Groups.Host_path_mtu_clock

/-! Read the IP host clock advance used for path MTU aging. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerPmtu

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `Host.path_mtu_clock` ticks the host clock when either IPv4 or IPv6 has a
learned path MTU, and leaves the host untouched otherwise. -/
theorem path_mtu_clock_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) :
    Host.path_mtu_clock mem host now =
      if host.has_pmtu4 || host.has_pmtu6 then
        do let (_, h1) ← Host.tick mem host now; ok h1
      else ok host := by
  unfold Host.path_mtu_clock
  rfl

/-- When no path MTU is learned, `Host.path_mtu_clock` is a no-op. -/
theorem path_mtu_clock_idle (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (h4 : host.has_pmtu4 = false) (h6 : host.has_pmtu6 = false) :
    Host.path_mtu_clock mem host now = ok host := by
  rw [path_mtu_clock_eq, h4, h6]
  rfl

end IpLayerPmtu
