import FictionetLayerUdpCounted.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_prepare
import UdpWork.Rows

/-! # The work of `prepare`

`prepare` finds the next socket with a queued datagram (one scan of the rows,
after clearing the deferral marks once their time has come: a second scan)
and checks whether its datagram may go (whether it bootstraps: a third
scan). `hcd`: clearing the marks keeps the row count. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

counted_work fictionet_layer_udp.Counted.Udp.next_sender_maybe_deferred {n : Usize}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
  (hcd : ∀ s1 c, (fictionet_layer_udp.Counted.Udp.clear_deferred memoryMemoryInst self).run =
    ok (s1, c) → memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count s1.rows = ok n)
counted_work fictionet_layer_udp.Counted.Udp.sendable_unspecified {n : Usize}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
counted_work fictionet_layer_udp.Counted.Udp.prepare_unspecified {n : Usize}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)

namespace fictionet_layer_udp.Counted

/-- What `next_sender_maybe_deferred` hands back is the state it was given,
or the state `clear_deferred` makes of it. -/
theorem Udp.next_sender_maybe_deferred_rows {M : Type _} {Me Pa Ro Ad : Type _}
    (mem : memory.Memory M Me Pa Ro Ad) (self : Udp M Me Pa Ro Ad) (now : U64)
    {o : Option Usize} {s2 : Udp M Me Pa Ro Ad} {c : Nat}
    (h : (Udp.next_sender_maybe_deferred mem self now).run = ok ((o, s2), c)) :
    s2 = self ∨ ∃ c', (Udp.clear_deferred mem self).run = ok (s2, c') := by
  unfold Udp.next_sender_maybe_deferred at h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  split at h
  · obtain ⟨s1, c1, _, h1, h, -⟩ := Counted.run_bind_inv_explicit h
    obtain ⟨o', _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
    rw [Counted.run_pure_value, ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨-, rfl⟩, -⟩ := h
    exact Or.inr ⟨c1, h1⟩
  · obtain ⟨o', _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
    rw [Counted.run_pure_value, ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨-, rfl⟩, -⟩ := h
    exact Or.inl rfl

theorem Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare.work
    {M : Type _} {Me Pa Ro Ad : Type _}
    (mem : memory.Memory M Me Pa Ro Ad) (self : Udp M Me Pa Ro Ad) (now : U64) {n : Usize}
    (hc : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
    (hcd : ∀ s1 c, (Udp.clear_deferred mem self).run = ok (s1, c) →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s1.rows = ok n) :
    Bounded (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem self now) (8 * n.val + 60) := by
  have hres : ∀ o s2 c, (Udp.next_sender_maybe_deferred mem self now).run = ok ((o, s2), c) →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s2.rows = ok n := by
    intro o s2 c h
    rcases Udp.next_sender_maybe_deferred_rows mem self now h with rfl | ⟨c', h'⟩
    · exact hc
    · exact hcd _ _ h'
  unfold fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
  simp only [Counted.c_pure_bind_value]
  bound_done

end fictionet_layer_udp.Counted
