import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollIpHeader
import StackProofs.Top.Glue.PollRelation
import IpLayer.Effect.Ip.Wake
import IpLayer.Top.Join.HostParts

/-! An IP wait arms a wakeup while leaving the request's header decision
in place. It does not give the enclosing chain an IPv6 next hop. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open StackDriven.Prepare (networkTakes ipTakes ipLayer ipLearns linkTold)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

private theorem header_ignores_want_wake (s : StackDriven.IpState im)
    (request : IpSend U32 Unit) (wantWake : U64) :
    fictionet_layer_ip.Host.header_for (ipMem im)
      { s.host with want_wake := wantWake } request =
    fictionet_layer_ip.Host.header_for (ipMem im) s.host request := by
  cases dest : request.destination <;> cases src : request.source <;>
    cases hop : request.hop_limit <;>
    simp only [Host.header_for, dest, src, hop, bind_ok, uncurry_apply_pair,
      Host.header4, Host.header_any_ip4, Host.hop6_for, Host.route6_for]
  all_goals rfl

/-- A native IP want changes only the time to ask again. -/
theorem ip_want_wake_fields {s next : StackDriven.IpState im}
    {tick : U64} {request : IpSend U32 Unit}
    (wanted : (ipLayer im).want s tick request = ok next) :
    ∃ wantWake, next = { s with host := { s.host with want_wake := wantWake } } :=
  IpEffect.want_only_updates_wake (ipMem im) wanted

/-- The second header read after IP's native wait is still Later. -/
theorem ip_want_later_header {s next : StackDriven.IpState im} {tick : U64}
    {request : IpSend U32 Unit}
    (later : (ipLayer im).header s request = ok (.Later, s))
    (wanted : (ipLayer im).want s tick request = ok next) :
    (ipLayer im).header next request = ok (.Later, next) := by
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
    (ipMem im) s request = _ at later
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header at later
  obtain ⟨answer, first, later⟩ := Library.bind_ok_inv later
  cases (Library.ok_pair_inj later).1
  obtain ⟨wantWake, rfl⟩ := ip_want_wake_fields wanted
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
    (ipMem im) _ request = _
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
  rw [header_ignores_want_wake s request wantWake, first, bind_ok]

/-- An IP-only retry returns no IPv6 next hop before the next
lower step consumes its shared prepare. -/
theorem network_ip_wait_has_no_resolution
    {s waiting : StackDriven.IpState im} {link : lm.State} {tick : U64}
    {request : IpSend U32 Unit} {pending : layer.Pending (Frame U32)}
    (later : (ipLayer im).header s request = ok (.Later, s))
    (wanted : (ipLayer im).want s tick request = ok waiting) :
    (networkTakes lm im).LayerInst.resolving_v6 ⟨link, waiting, pending⟩ request =
      ok (none, ⟨link, waiting, pending⟩) := by
  change layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6 (ipTakes im) (ipLayer im)
    lm.takes linkTold (ipLearns im) ⟨link, waiting, pending⟩ request = _
  unfold layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6
  rw [ip_want_later_header later wanted, bind_ok]
  change (do
    let (hop, written) ← (ok (none, waiting) : Result (Option U128 × StackDriven.IpState im))
    ok (hop, (⟨link, written, pending⟩ : Network lm im))) = _
  simp [Std.bind_tc_eq]

#print axioms ip_want_wake_fields
#print axioms ip_want_later_header
#print axioms network_ip_wait_has_no_resolution

end StackGlue.Poll
