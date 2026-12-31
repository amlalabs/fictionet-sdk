import StackProofs.Acceptance.ControlOwed
import StackProofs.Acceptance.Takes
import StackProofs.Top.Control.Judged6

/-! # The size that IP names when it refuses a SEND as too large

It is what would have gone there: with the header, as long as the longest packet that the destination takes at that moment. When the
link refuses a SEND that IP handed it, the size is the link's (`LinkCarries`). -/

open Aeneas.Std
open fictionet_layer_ip
open FictionetSpec.Ip.Host
open IpLayerHost IpLayerTop StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

/-- What goes whole on an IPv4 path is what the host learned of it, else the MTU of the interface. -/
theorem pathTakes4 {c : Config} {st : IpEvolvedState} {path : PathKey} (four : path.ipv6 = false) :
    pathTakes c st path = st.q.pmtu4.limit (st.hostConfig c).mtu4 (addr4 path.destination) := by
  simp [pathTakes, four, HostPaths.sendLimit, discovers, show (st.q.cfg6 (st.hostConfig c)).discover4 = false from rfl]
  rfl

/-- If IP refuses the SEND of `e` itself, after the events `done`, then `most` is what would have gone there. -/
def NamesMost (c₀ : Config) (start : IpEvolvedState → Prop) (done : List IpNativeRoutedEv) (e : IpNativeRoutedEv)
    (most : U32) : Prop :=
  ∀ req, ipNativeRoutedAbove c₀ e = [.request req] → ipNativeRoutedBelow c₀ e = [] → (∀ x ∈ done, CoveredEvent c₀ x) →
    ∃ st, ControlRun c₀ start done st ∧ most.val + (if req.ipv6 then 40 else 20) =
      if insideOnly e then hostTakes c₀ st req.ipv6 else pathTakes c₀ st (sendKey (req.send []))

end StackGlue.Poll
