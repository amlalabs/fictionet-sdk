import IpLayer.Lemmas.Queue.Head

/-! # `icmp::Icmp::front`: the length and next hop of the packet that goes next -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerQueue

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem length_u32_ok (n : Usize) (h : n.val ≤ U32.max) :
    fictionet_interface_datagrams.length n = ok (UScalar.cast .U32 n) ∧
      (UScalar.cast .U32 n : U32).val = n.val := by
  have hcast : (UScalar.cast .U32 n : U32).val = n.val := by
    rw [UScalar.cast_val_eq]
    have hlt : n.val < 2 ^ UScalarTy.U32.numBits := by
      have : U32.max < 2 ^ UScalarTy.U32.numBits := by simp [U32.max, U32.numBits]
      omega
    exact Nat.mod_eq_of_lt hlt
  have hstep : fictionet_interface_datagrams.length n ⦃ r => r = UScalar.cast .U32 n ⦄ := by
    unfold fictionet_interface_datagrams.length
    simp only [lift, bind_ok]
    split_ifs with hgt
    · exfalso
      have hmax : (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val = U32.max := by
        rw [UScalar.cast_val_eq]
        have h1 : core.num.U32.MAX.val = U32.max := by simp [U32.max, U32.numBits]; rfl
        rw [h1]
        exact Nat.mod_eq_of_lt (by scalar_tac)
      have hgt' : (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val < n.val := by scalar_tac
      omega
    · rw [WP.spec_ok]
  obtain ⟨r, hr, rfl⟩ := ok_of_spec hstep
  exact ⟨hr, hcast⟩

/-- `Icmp.front` answers `none` only when nothing is owed. -/
theorem front_none_len {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (run : icmp.Icmp.front mem q = ok none) : q.len.val = 0 := by
  unfold icmp.Icmp.front at run
  by_cases empty : q.len = 0#usize
  · rw [empty]; rfl
  · rw [ite_eq_right empty] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run

/-- `Icmp.front` answers `none` when nothing is owed, else `some hd` matching
the head frame's length, next hop, `bytes`, TOS 0, and `least = 0`. -/
theorem front_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (fs : List StackBoundary.Frame)
    (h : Owes mem q fs) :
    ∃ o, icmp.Icmp.front mem q = ok o ∧
      (fs = [] → o = none) ∧
      ∀ f rest, fs = f :: rest →
        ∃ hd, o = some hd ∧ hd.len.val = f.bytes.length ∧
          addrOf hd.requested.next_hop = f.nextHop ∧
          hd.requested.bytes.val = f.bytes.length ∧
          hd.requested.tos.val = f.tos ∧ hd.least.val = 0 := by
  obtain ⟨held, holds, rfl⟩ := h
  cases held with
  | nil =>
    have empty : q.len = 0#usize := UScalar.eq_of_val_eq holds.held_len.symm
    exact ⟨none, by simp [icmp.Icmp.front, empty], fun _ => rfl, by simp⟩
  | cons m held =>
    obtain ⟨ms, bs, r, slices, place⟩ := holds.head
    have sound := holds.sound m (by simp)
    have size := holds.size_le
    obtain ⟨n, run, value⟩ := next_len_spec (place.message ▸ sound) (place.message ▸ place.long)
    rw [← place.message] at value
    obtain ⟨length, same⟩ := length_u32_ok n (by
      have := sound.first_length
      have := place.long
      have := place.size
      scalar_tac)
    refine ⟨some ⟨n, ⟨r.hop, UScalar.cast .U32 n, 0#u8⟩, 0#usize⟩, ?_, by simp [m.frames_cons], ?_⟩
    · simp only [icmp.Icmp.front, place.some_, ↓reduceIte, icmp.Icmp.first, slices.queue_ref, bind_ok, place.read, run,
        length]
    · intro f rest first
      rw [List.flatMap_cons, m.frames_cons, List.cons_append, List.cons.injEq] at first
      obtain ⟨rfl, -⟩ := first
      have hop : m.first.nextHop = addrOf r.hop ∧ m.first.tos = 0 := by
        rw [place.message, OwedMessage.first]
        split <;> exact ⟨rfl, rfl⟩
      exact ⟨_, rfl, value, hop.1.symm, same.trans value, hop.2.symm, rfl⟩

end IpLayerQueue
