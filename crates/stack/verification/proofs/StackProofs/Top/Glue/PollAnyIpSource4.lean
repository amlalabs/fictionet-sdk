import StackProofs.Effect.Tx.Memory
import StackProofs.Lemmas.StackMemory
import StackProofs.Effect.Stack.DrainNotice
import IpLayer.Lemmas.Host.StaticRouteSelection
import IpLayer.Lemmas.V4.Base.Taken

/-! Which IPv4 sources are the host's own, at either setting of `any_ip`: those it holds, and
those of `0/8`, which it never takes in. From them the next hop has no special case. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {host : StackDifftest.StackHost im} {e4 : List Cidr4}

/-- An address the host holds. -/
theorem own_source4_of_held
    (addr4 : ∃ addresses,
      (ipMem im).coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok addresses ∧
      host.v4_len.val ≤ addresses.length ∧ addresses.val.take host.v4_len.val = e4)
    {source : U32} (held : IsLocal4 e4 source) : OwnSource4 (ipMem im) host source := by
  obtain ⟨addresses, read, fits, same⟩ := addr4
  obtain ⟨cidr, inside, value⟩ := held
  refine .of_held _ _ addresses host.routes4.to_slice read fits rfl _ ?_
  rw [same, List.any_eq_true]
  exact ⟨cidr, inside, decide_eq_true (UScalar.eq_of_val_eq value)⟩

/-- An address of `0/8`. -/
theorem own_source4_of_zero {source : U32} (zero : source.val / 2 ^ 24 = 0) :
    OwnSource4 (ipMem im) host source := by
  refine ⟨false, ?_, fun no => Bool.noConfusion no⟩
  obtain ⟨unicast, run, meaning⟩ := ok_of_spec (IpLayerRoutes.is_unicast4_spec source)
  have no : unicast = false := Bool.eq_false_iff.mpr fun yes => (meaning.mp yes).1 zero
  unfold v4.Host.any_ip_ours4 v4.Host.any_ip_ours4_at
  rw [run, no]
  split <;> simp

#print axioms own_source4_of_held
#print axioms own_source4_of_zero

end StackGlue.Poll
