import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_deferred
import Library

/-! # Effect of UDP's `Layer::deferred`

One more datagram of the chosen socket waits, and the turn stays on the socket
while it holds one that does not wait. With no row chosen, or at the end of
time, only the choice is cleared. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD) {s : Udp X M P R AD}

/-- `new` is `old` with one more of its queued datagrams waiting, if one was
left that did not. -/
structure OneMoreWaits {M P : Type} (new old : Socket M P) : Prop where
  /-- Nothing else changes. -/
  others : new = { old with waiting := new.waiting }
  /-- How many wait. -/
  waiting : new.waiting.val = if old.waiting < old.tx.len then old.waiting.val + 1 else old.waiting.val

/-- What `deferred` writes back to the chosen row. -/
inductive DeferredSlot {M P : Type} : Option (Socket M P) → Option (Socket M P) → Prop
  /-- No socket is there. -/
  | empty : DeferredSlot none none
  /-- The socket there. -/
  | socket {old new : Socket M P} (more : OneMoreWaits new old) : DeferredSlot (some old) (some new)

/-- A row is chosen: one more datagram of its socket, if any, waits. -/
theorem deferred_active {now : U64} {n : Usize} {slot : Option (Socket M P)}
    {put : Option (Socket M P) → R}
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)
    (chosen : s.chosen < n) (early : now < core.num.U64.MAX)
    (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows s.chosen = ok (slot, put)) :
    ∃ slot', DeferredSlot slot slot' ∧ Udp.deferred_chosen mem s now =
      ok { s with rows := put slot', chosen := core.num.Usize.MAX, deferred_at := now } := by
  unfold Udp.deferred_chosen
  simp only [count, chosen, early, row, bind_ok, uncurry_apply_pair, decide_true, Bool.and_self, ↓reduceIte]
  cases slot with
  | none => exact ⟨none, .empty, rfl⟩
  | some old =>
    by_cases left_ : old.waiting < old.tx.len
    · obtain ⟨waiting, more, value⟩ :=
        Library.ok_of_spec (Usize.add_spec (x := old.waiting) (y := 1#usize) (by scalar_tac))
      exact ⟨some { old with waiting }, .socket ⟨rfl, by simpa [left_] using value⟩,
        by simp only [left_, more, bind_ok, ↓reduceIte]⟩
    · exact ⟨some old, .socket ⟨rfl, (ite_eq_right left_).symm⟩, by simp only [left_, ↓reduceIte]⟩

/-- No row is chosen, or `now` is the end of time. -/
theorem deferred_idle {now : U64} {n : Usize}
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)
    (idle : ¬ (s.chosen < n ∧ now < core.num.U64.MAX)) :
    Udp.deferred_chosen mem s now = ok { s with chosen := core.num.Usize.MAX } := by
  unfold Udp.deferred_chosen
  rw [count, bind_ok, ite_eq_right]
  simpa using idle

/-- The runs of `deferred_chosen`: one more datagram of the chosen socket
waits, or only the choice is cleared. -/
theorem deferred_chosen_run {s' : Udp X M P R AD} {now : U64} (run : Udp.deferred_chosen mem s now = ok s') :
    (∃ slot slot' put, now ≠ core.num.U64.MAX ∧
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows s.chosen = ok (slot, put) ∧ DeferredSlot slot slot' ∧
      s' = { s with rows := put slot', chosen := core.num.Usize.MAX, deferred_at := now }) ∨
    s' = { s with chosen := core.num.Usize.MAX } := by
  have ran := run
  unfold Udp.deferred_chosen at ran
  obtain ⟨n, count, ran⟩ := Library.bind_ok_inv ran
  by_cases active : s.chosen < n ∧ now < core.num.U64.MAX
  · simp only [active.1, active.2, decide_true, Bool.and_self, ↓reduceIte] at ran
    obtain ⟨⟨slot, put⟩, row, _⟩ := Library.bind_ok_inv ran
    obtain ⟨slot', one, is⟩ := deferred_active mem count active.1 active.2 row
    exact .inl ⟨slot, slot', put, ne_of_lt active.2, row, one, Library.ok_inj (run.symm.trans is)⟩
  · exact .inr (Library.ok_inj (run.symm.trans (deferred_idle mem count active)))

end UdpEffect
