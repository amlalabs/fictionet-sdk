import StackProofs.Top.Glue.PollNativeUnifiedIpRel
import StackProofs.Top.Glue.PollAnyIpSend6Event

/-! The unified relation's state as the sending host reads it. -/

open Aeneas Aeneas.Std fictionet_layer_ip IpLayerHost
open _root_.Ip.Calls (IpMemory)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The reached state has the settings, addresses and routes of the configured host. -/
theorem IpNativeUnifiedAt.sendView {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    SendView c₀ c e4 e6 r4 r6 st.groups4 st.groups6 st :=
  ⟨atSt.hostConfig_eq, by rw [atSt.cfgBase], atSt.addrs4Eq, atSt.routes4Eq, atSt.routes6Eq, atSt.inv.six.held⟩

#print axioms IpNativeUnifiedAt.sendView

end StackGlue.Poll
