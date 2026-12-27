import IpWork.NestedAddressCalls
import FictionetLayerIpCounted.v4_cut_to_fit

/-! # The quote `v4.cut_to_fit` gives is no longer than the one it takes -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

counted_work fictionet_layer_ip.Counted.v4.cut_to_fit

namespace fictionet_layer_ip.Counted

theorem v4.cut_to_fit_capacity (mtu : Usize) (quote out : Slice U8) (c : Nat)
    (h : (v4.cut_to_fit mtu quote).run = ok (out, c)) : out.length ≤ quote.length := by
  unfold v4.cut_to_fit at h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  dsimp only at h
  split at h
  · have hv := Counted.len_index_range_to (Counted.run_lift_ok h)
    omega
  · rw [(Counted.run_pure_value_ok h).1]

end fictionet_layer_ip.Counted
