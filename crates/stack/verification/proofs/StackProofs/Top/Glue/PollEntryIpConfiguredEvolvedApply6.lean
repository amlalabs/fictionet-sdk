import StackProofs.Top.Glue.PollEntryIpApply6
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRfc
import StackProofs.Top.Glue.PollEntryIpConfiguredReasmWire
import StackProofs.Effect.Tx.LinkIpChain
import IpLayer.Lemmas.Reconfig.Inv
import IpLayer.Top.Rfc.NoticeReconfig
import IpLayer.Top.Routed.Paths6

/-! `Ip.apply6` on a host with static routes. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open IpLayerSix IpLayerDropTo IpLayerReconfig
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section StaticApply6

variable {im : IpMemory}

/-- Native `Ip.apply6` with arbitrary live IPv6 static routes `r6` under `SixFitBounds`. -/
theorem apply6_static_spec
    (s : StackDriven.IpState im) (now : U64) (r6 : List routes.Route6)
    (hlaws : MemLaws (StackEffect.Tx.ipMem im))
    (hsmall : s.host.six.len.val ≤ 8) (hfit : SixFitBounds s)
    (hvalid : ∀ e ∈ s.host.six.addresses.val.take s.host.six.len.val,
      e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1)
    (hr6 : triedRoutes6 s = r6) (fs : List StackBoundary.Frame)
    (howed : Owes (StackEffect.Tx.ipMem im) s.host.icmp fs)
    (hcnt : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max) :
    ∃ s', Apply6StaticPost s now r6 fs s' := by
  refine apply6_static_of_assigned_le s now r6 hlaws hsmall ?_ hvalid hr6 fs howed hcnt
  have held := assignedFrom_length_le s.host.six hsmall
  have room := hfit.limit
  have arena := hfit.arena
  unfold stackV6Cap
  rw [assignedFrom, List.length_append]
  omega

end StaticApply6

#print axioms apply6_static_spec

end StackGlue.Poll
