import StackProofs.Top.Glue.PollEntryIpConfiguredState
import IpLayer.Lemmas.V4.Base.SpecDestChoice

/-! The router a Redirect in force names has to be a unicast one. A Redirect can stand
with no default router. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

/-- The router a Redirect in force names is no broadcast address of the host. -/
def RedirUnicast (e4 : List Cidr4) (redir : Option (U32 × U32 × U8 × U32)) : Prop :=
  ∀ rs rd rt rg, redir = some (rs, rd, rt, rg) → bcastHop4 e4 rg = false

theorem redirUnicast_of_host {R MB : Usize} {e4 : List Cidr4} {s : StackDriven.IpState R MB}
    (router : s.host.redirect4_set = true → bcastHop4 e4 s.host.redirect4_gw = false) :
    RedirUnicast e4 (redirOf s.host) := by
  intro rs rd rt rg redirect
  unfold redirOf at redirect
  split_ifs at redirect with enabled
  have gateway : s.host.redirect4_gw = rg :=
    congrArg (fun entry => entry.2.2.2) (Option.some.inj redirect)
  rw [← gateway]
  exact router enabled

#print axioms redirUnicast_of_host

end StackGlue.Poll
