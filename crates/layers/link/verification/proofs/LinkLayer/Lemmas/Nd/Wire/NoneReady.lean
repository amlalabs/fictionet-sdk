import LinkLayer.Lemmas.Nd.Wire.NextDue

/-! # No frame of Neighbor Discovery is written while none is ready -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerNdWire

variable {lm : _root_.Link.Calls.LinkMemory}

theorem write_nd_ready_none {s : lm.State} {now : U64} {len : Usize} (own : s.nd.own_len.val ≤ 4)
    (ready : discovery.Link.nd_ready_len lm.mem s now = ok len) (none_ : ¬ len > 0#usize) (out : Slice U8) :
    discovery.Link.write_nd_ready lm.mem s now out = ok (false, s, out) := by
  obtain ⟨_, dad, ns, _, rs, read⟩ := nd_ready_len_spec s now own
  obtain rfl := Library.ok_inj (ready.symm.trans read.len_run)
  obtain ⟨noTest, noSolicitation, rfl⟩ := read.len_zero_iff.mp (Nat.eq_zero_of_not_pos none_)
  have cache : nd.Nd.cache_len lm.mem s.nd = ok s.nd.cache.to_slice.len := LinkLayerNdCore.cache_len_eq _
  unfold discovery.Link.write_nd_ready
  rw [read.dad_run, Std.bind_ok, ite_eq_right (show ¬ dad < s.nd.own_len from noTest.not_lt), read.ns_run, Std.bind_ok,
    cache, Std.bind_ok, ite_eq_right (show ¬ ns < s.nd.cache.to_slice.len from ?_), read.rs_run, Std.bind_ok]
  · rfl
  · change ¬ ns.val < (Slice.len _).val
    simp [noSolicitation]

end LinkLayerNdWire
