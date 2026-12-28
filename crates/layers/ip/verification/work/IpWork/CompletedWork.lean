import IpLayer.Lemmas.V6.Arrive.V6CompletedTurns
import IpWork.V6ReassembledCapacity
import FictionetLayerIpCounted.v6_completed_loop

/-! # Work of finishing an IPv6 datagram

A packet made from fragments can be a fragment itself, and finish the next datagram. In a memory that keeps what
is written to it (`MemLaws`), each such turn leaves fewer slots in use, so there are at most as many as the table
has slots. A memory that does not keep it can end the loop later, or never. -/

open Aeneas Aeneas.Std Result Counted IpLayerWire IpLayerMoves

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- The work of one turn, with its step of the loop. -/
noncomputable def v6.turnBound (n count size len v4 r4 g4 v r slots : Nat) : Nat :=
  1 + v6.reassembledBound n count size len v4 r4 g4 v r slots

theorem v6.completed_loop.work (laws : MemLaws mem) (N : Nat)
    (hRef : ∀ a bytes, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref a = ok bytes → bytes.length ≤ N)
    (hMut : ∀ a bytes back, mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a = ok (bytes, back) →
      bytes.length ≤ N) (now : U64) (len : Nat) :
    ∀ (turns : Nat) (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) («at» : Usize), ip.host.now = now →
      «at».val < ip.reasm.count.val → SlotOf mem ip.reasm.slots «at».val .V6 → usedSlots mem ip.reasm ≤ turns →
      ip.host.icmp.len.val + turns * (ip.reasm.count.val + 1) ≤ len →
      ip.host.icmp.len.val ≤ ip.host.icmp.count.val →
      Bounded (v6.completed_loop mem ip now «at»)
        ((turns + 1) * v6.turnBound N ip.reasm.count.val ip.host.icmp.size.val len ip.host.v4_len.val
          ip.host.routes4_len.val ip.host.groups4_len.val ip.host.v6_len.val ip.host.routes6_len.val ip.host.icmp.count.val) := by
  intro turns
  induction turns with
  | zero =>
    intro ip «at» _ inside used none_ _ _
    exact absurd (usedSlots_pos inside used.used) (by omega)
  | succ turns ih =>
    intro ip «at» clock inside used few room fits
    have grow : (turns + 1) * (ip.reasm.count.val + 1) = turns * (ip.reasm.count.val + 1) + (ip.reasm.count.val + 1) :=
      Nat.succ_mul _ _
    have now_ : ip.host.icmp.len.val ≤ len := by omega
    have turn : v6.reassembledBound N ip.reasm.count.val ip.host.icmp.size.val ip.host.icmp.len.val ip.host.v4_len.val
          ip.host.routes4_len.val ip.host.groups4_len.val ip.host.v6_len.val ip.host.routes6_len.val ip.host.icmp.count.val + 1 ≤
        v6.turnBound N ip.reasm.count.val ip.host.icmp.size.val len ip.host.v4_len.val
          ip.host.routes4_len.val ip.host.groups4_len.val ip.host.v6_len.val ip.host.routes6_len.val ip.host.icmp.count.val := by
      have := v6.reassembledBound_len_mono (n := N) (c := ip.reasm.count.val) (size := ip.host.icmp.size.val)
        (v4 := ip.host.v4_len.val) (r4 := ip.host.routes4_len.val) (g4 := ip.host.groups4_len.val)
        (v := ip.host.v6_len.val) (r := ip.host.routes6_len.val) (slots := ip.host.icmp.count.val) now_
      unfold v6.turnBound; omega
    rw [Nat.succ_mul (turns + 1)]
    rw [v6.completed_loop]
    apply Bounded.bind_sub (v6.reassembled_capacity_work mem ip now «at» N hRef hMut fits)
    · rintro ⟨⟨arrival, next⟩, ip1⟩ c run
      cases next with
      | none => exact Bounded.pure_le _ _
      | some next =>
        have ran := (v6.reassembled.erase mem ip now «at» _).2 ⟨c, run⟩
        obtain ⟨⟨moves, live⟩, -⟩ := v6_reassembled_moves laws (by rw [clock]) used ran
        obtain ⟨fewer, inside1⟩ := v6_reassembled_fewer laws inside used.used ran
        have sizes := v6.reassembled_sizes mem ip now «at» arrival next ip1 c run
        have clock1 : ip1.host.now = now := UScalar.eq_of_val_eq (by
          have low := moves.host.clock
          have high := moves.host.late
          rw [clock] at low high
          dsimp only at low high; omega)
        obtain ⟨slots, queueLen⟩ := sizes.queue fits
        have fits1 : ip1.host.icmp.len.val ≤ ip1.host.icmp.count.val := by rw [slots]; exact queueLen
        have rest := ih ip1 next clock1 inside1 (live next rfl) (by omega) (by
          have := sizes.len; rw [sizes.count]; omega) fits1
        rw [sizes.count, sizes.size, sizes.v4, sizes.routes4, sizes.groups4, sizes.v6, sizes.routes6, slots] at rest
        apply Bounded.bind_tick_sub
        · exact rest.mono (by omega)
        · omega
    · omega

/-- The work of `v6.completed`: at most one turn for each slot, and one more. -/
noncomputable def v6.completedBound (n count size len v4 r4 g4 v r slots : Nat) : Nat :=
  1 + (count + 1) * v6.turnBound n count size (len + count * (count + 1)) v4 r4 g4 v r slots

theorem v6.completed.work (laws : MemLaws mem) (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (first : Usize) (N : Nat)
    (hRef : ∀ a bytes, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref a = ok bytes → bytes.length ≤ N)
    (hMut : ∀ a bytes back, mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a = ok (bytes, back) →
      bytes.length ≤ N)
    (clock : ip.host.now = now) (inside : first.val < ip.reasm.count.val) (used : SlotOf mem ip.reasm.slots first.val .V6)
    (fits : ip.host.icmp.len.val ≤ ip.host.icmp.count.val) :
    Bounded (v6.completed mem ip now first)
      (v6.completedBound N ip.reasm.count.val ip.host.icmp.size.val ip.host.icmp.len.val ip.host.v4_len.val
        ip.host.routes4_len.val ip.host.groups4_len.val ip.host.v6_len.val ip.host.routes6_len.val ip.host.icmp.count.val) := by
  unfold v6.completed v6.completedBound
  apply Bounded.bind_tick_sub
  · exact (v6.completed_loop.work laws N hRef hMut now _ _ ip first clock inside used (usedSlots_le ip.reasm)
      le_rfl fits).mono (by omega)
  · omega

end fictionet_layer_ip.Counted
