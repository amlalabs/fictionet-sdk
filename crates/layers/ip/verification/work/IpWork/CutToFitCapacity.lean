import IpWork.NestedAddressCalls
import FictionetLayerIpCounted.v4_cut_to_fit

/-! # The quote `v4.cut_to_fit` gives is no longer than the one it takes -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

counted_work fictionet_layer_ip.Counted.v4.cut_to_fit

namespace fictionet_layer_ip.Counted

theorem v4.cut_to_fit_capacity
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots : Type _}
  {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6 : Type _}
  (memoryMemoryInst : memory.Memory M Clause0_Addresses4
    Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
    Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (host : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
    Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
    Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  («to» : U32) (quote out : Slice U8) (c : Nat)
    (h : (v4.cut_to_fit memoryMemoryInst host «to» quote).run = ok (out, c)) :
    out.length ≤ quote.length := by
  unfold v4.cut_to_fit at h
  iterate 7 obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  dsimp only at h
  split at h
  · have hv := Counted.len_index_range_to (Counted.run_lift_ok h)
    omega
  · rw [(Counted.run_pure_value_ok h).1]

end fictionet_layer_ip.Counted
