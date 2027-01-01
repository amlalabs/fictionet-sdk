import StackProofs.Top.Glue.PollEgressIpClockLeaves
import StackProofs.Top.Glue.PollNativeOwedLinkPayload
import StackProofs.Top.Glue.PollNetTraceWriteProducer

/-! # How long the headers of Link and IP are together

Link's and IP's, one after the other (`network_header_length`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines.Calls
open StackDriven.Prepare (ipLayer ipTakes networkTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory} {im : IpMemory} {lower prepared after : Network lm im}
variable {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
variable {outer : layer.Header fictionet_interface_frames.Device}

/-- The header the two lower layers announce together is Link's and IP's, one after the other. The answer changes neither IP nor
the medium. -/
theorem network_header_length (run : (networkTakes lm im).LayerInst.header lower request = ok (.Now outer, prepared)) :
    ∃ head, (ipTakes im).LayerInst.header lower.upper request = ok (.Now head, lower.upper) ∧
      outer.len.val = linkRoom (isIpMediumBool lower.lower.medium) + head.len.val ∧
      prepared.upper = lower.upper ∧ prepared.lower.medium = lower.lower.medium := by
  change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes im) (ipLayer im) lm.takes StackDriven.Prepare.linkTold
    (StackDriven.Prepare.ipLearns im) lower request = _ at run
  unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through at run
  obtain ⟨⟨_, _, _⟩, through, same⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  obtain ⟨⟨answer, _⟩, ip, run⟩ := Library.bind_ok_inv through
  simp only [uncurry_apply_pair] at run
  obtain rfl := ip_header_keeps_ip ip
  cases answer with
  | Later | Never => cases (Prod.mk.inj (Library.ok_inj run)).1
  | Now head =>
    obtain ⟨⟨link, _⟩, linked, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases link with
    | Later => cases (Prod.mk.inj (Library.ok_inj run)).1
    | Never _ => obtain ⟨_, _, run⟩ := Library.bind_ok_inv run; cases (Prod.mk.inj (Library.ok_inj run)).1
    | Now first =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨sum, added, run⟩ := Library.bind_ok_inv run
      have whole := UScalar.add_equiv first.len head.len
      rw [added] at whole
      have offset := native_link_header_payload_offset linked
      have medium := (LinkLayerTop.StationLater.header linked).medium
      rw [medium] at offset
      obtain ⟨length, rfl, rfl⟩ : outer.len = sum ∧ _ = _ ∧ _ = _ := by
        split at run <;> (obtain ⟨is_, rest⟩ := Prod.mk.inj (Library.ok_inj run)
                          exact ⟨by rw [← layer.Sending.Now.inj is_], (Prod.mk.inj rest).1.symm, (Prod.mk.inj rest).2.symm⟩)
      refine ⟨head, ip, ?_, rfl, medium⟩
      rw [length, whole.2.1, offset, linkRoom]
      cases lower.lower.medium <;> simp [isIpMediumBool, fictionet_layer_link.HEADER]

#print axioms network_header_length

end StackGlue.Poll
