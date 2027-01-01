import IpLayer.Lemmas.Host.StaticRouteSelection
import StackProofs.Top.Glue.PollBareIpLoopbackAddress

/-! # The one address of the bare-IP loopback, as IP finds it -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open StackDifftest (StackHost)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {h : StackHost im}

private theorem loopback_addresses (count : h.v4_len = 1#usize) (address : h.v4.val[0]? = some bareIpLoopbackCidr) :
    h.v4.to_slice.val.take h.v4_len.val = [bareIpLoopbackCidr] := by
  rw [count, Array.val_to_slice]
  cases val : h.v4.val with
  | nil => simp [val] at address
  | cons first rest => simpa [val] using address

private theorem loopback_count (count : h.v4_len = 1#usize) : h.v4_len.val ≤ h.v4.to_slice.length := by
  rw [count, Slice.length, Array.val_to_slice, h.v4.property]
  decide

theorem loopback_holds4 (count : h.v4_len = 1#usize) (address : h.v4.val[0]? = some bareIpLoopbackCidr) :
    Host.holds4 (ipMem im) h bareIpLoopbackCidr.address = ok true := by
  obtain ⟨held, run, rule⟩ := Library.ok_of_spec
    (IpLayerHost.holds4_spec (ipMem im) h h.v4.to_slice rfl (loopback_count count) bareIpLoopbackCidr.address)
  rw [loopback_addresses count address] at rule
  rw [run, rule]
  simp

theorem loopback_is_direct4 (count : h.v4_len = 1#usize) (address : h.v4.val[0]? = some bareIpLoopbackCidr) :
    Host.is_direct4 (ipMem im) h bareIpLoopbackCidr.address bareIpLoopbackCidr.address = ok true :=
  have ⟨direct, run, is⟩ := Library.ok_of_spec (IpLayerHost.is_direct4_spec (ipMem im) h ⟨[], [], []⟩ [] [] h.v4.to_slice rfl
    (loopback_count count) bareIpLoopbackCidr.address bareIpLoopbackCidr.address
    (.of_held _ h _ _ rfl (loopback_count count) rfl _ (by rw [loopback_addresses count address]; simp)))
  run.trans (congrArg ok (is.trans (by rw [loopback_addresses count address]; rfl)))

#print axioms loopback_holds4
#print axioms loopback_is_direct4

end StackGlue.Poll
