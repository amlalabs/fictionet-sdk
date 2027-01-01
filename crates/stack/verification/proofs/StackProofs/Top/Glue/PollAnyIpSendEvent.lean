import StackProofs.Top.Glue.PollAnyIpSender4Native
import IpLayer.Top.Runs.Counted4
import IpLayer.Top.Runs.TakenStep
import StackProofs.Top.Glue.PollNetTraceStepQuietIpCore

/-! The event of a send, or of its refusal, under a static route, with `any_ip` on or off: the one
there was when the host holds the source, and `.taken` with the address when it only takes it in. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip fictionet_interface_datagrams IpLayerWire IpLayerHost IpLayerTop IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

/-- The event of the model step `ev` with the static routers `sg4` and `sg6` selected at `clock`
and `address` taken in. -/
def sendEv (ev : Whole.Ev) (clock : U64) (address : TakenAddress) (sg4 : Option U32) (sg6 : Option U128) :
    IpEvolvedEv :=
  if address.v4 = none ∧ address.v6 = none then .routed ev clock.val sg4 sg6
  else .taken ev clock address sg4 sg6

variable {c₀ : Config} {ev : Whole.Ev} {clock : U64} {address : TakenAddress} {sg4 : Option U32}
  {sg6 : Option U128}

theorem sendEv_none : sendEv ev clock {} sg4 sg6 = .routed ev clock.val sg4 sg6 := rfl


end StackGlue.Poll
