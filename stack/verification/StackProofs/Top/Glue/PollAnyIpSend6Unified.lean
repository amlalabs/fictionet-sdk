import StackProofs.Top.Glue.PollNativeUnifiedIpRel
import StackProofs.Top.Glue.PollAnyIpSend6Event

/-! The unified relation's state as the sending host reads it. -/

open Aeneas Aeneas.Std fictionet_layer_ip IpLayerHost
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The state with the IPv6 settings the host holds has the settings, addresses and routes of the
configured host. -/
theorem IpNativeUnifiedAt.shadowSendView {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    SendView c₀ c e4 e6 r4 r6 st.groups4 st.groups6
      { st with q := withShadowQSix st.q s.host.six e6 } where
  host := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
    rw [atSt.addrs4Eq]
    exact hostsOfConfig_now atSt.cfgBase atSt.inv.shadowRouted.six (atSt.inv.shadowRouted.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) atSt.inv.shadowRouted.loopback atSt.inv.shadowRouted.timeout4
  anyIp := by rw [atSt.cfgBase]
  addresses := atSt.addrs4Eq
  rows4 := atSt.routes4Eq
  rows6 := atSt.routes6Eq
  held := rfl

/-- The reached state has the settings, addresses and routes of the configured host. -/
theorem IpNativeUnifiedAt.sendView {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    SendView c₀ c e4 e6 r4 r6 st.groups4 st.groups6 st :=
  ⟨atSt.hostConfig_eq, by rw [atSt.cfgBase], atSt.addrs4Eq, atSt.routes4Eq, atSt.routes6Eq, atSt.inv.six.held⟩

#print axioms IpNativeUnifiedAt.shadowSendView
#print axioms IpNativeUnifiedAt.sendView

end StackGlue.Poll
