import FictionetLayerUdpCounted.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_prepare
import UdpWork.Rows

/-! # The work of `prepare`

`prepare` finds the next socket with a queued datagram (one scan of the rows,
after clearing the deferral marks once their time has come: a second scan)
and checks whether its datagram may go (whether it bootstraps: a third
scan). `hcd`: clearing the marks keeps the row count. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

counted_work fictionet_layer_udp.Counted.Udp.retry_at {n : Usize}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
counted_work fictionet_layer_udp.Counted.Udp.sendable_unspecified {n : Usize}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
counted_work fictionet_layer_udp.Counted.Udp.prepare_unspecified {n : Usize}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)

namespace fictionet_layer_udp.Counted

/-- What `retry_at` hands back is the state it was given, or the state
`clear_deferred` makes of it. -/
theorem Udp.retry_at_rows {M : Type _} {Me Pa Ro Ad : Type _}
    (mem : memory.Memory M Me Pa Ro Ad) (self : Udp M Me Pa Ro Ad) (now : U64)
    {s2 : Udp M Me Pa Ro Ad} {c : Nat} (h : (Udp.retry_at mem self now).run = ok (s2, c)) :
    s2 = self ∨ ∃ c', (Udp.clear_deferred mem self).run = ok (s2, c') := by
  unfold Udp.retry_at at h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  split at h
  · split at h
    · exact .inr ⟨_, h⟩
    · exact .inl (Counted.run_pure_value_ok h).1
  · exact .inl (Counted.run_pure_value_ok h).1

theorem Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare.work
    {M : Type _} {Me Pa Ro Ad : Type _}
    (mem : memory.Memory M Me Pa Ro Ad) (self : Udp M Me Pa Ro Ad) (now : U64) {n : Usize}
    (hc : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
    (hcd : ∀ s1 c, (Udp.clear_deferred mem self).run = ok (s1, c) →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s1.rows = ok n) :
    Bounded (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem self now) (8 * n.val + 60) := by
  have hres : ∀ s2 c, (Udp.retry_at mem self now).run = ok (s2, c) →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s2.rows = ok n := by
    intro s2 c h
    rcases Udp.retry_at_rows mem self now h with rfl | ⟨c', h'⟩
    · exact hc
    · exact hcd _ _ h'
  unfold fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
  bound_done_split

end fictionet_layer_udp.Counted
