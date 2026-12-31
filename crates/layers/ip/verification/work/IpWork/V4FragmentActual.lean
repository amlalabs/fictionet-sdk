import IpWork.V4ReassembledCapacity
import IpWork.ExpireKeyActual
import IpWork.ArenaPlacementFrame
import IpWork.SlotCapacityFrame
import IpWork.UnplacedWork
import IpWork.ReassemblyAllocate
import IpWork.VersionReadWork
import IpWork.ReassemblyWork
import IpWork.V4FragmentCapacity
import FictionetLayerIp.Groups.v4_fragment
import FictionetLayerIp.Groups.v4_reassembled
import FictionetLayerIpCounted.reasm_Reassembly_complete
import FictionetLayerIpCounted.v4_fragment
import FictionetLayerIpCounted.v4_reassembled

/-! # Work of composed arena operations from actual capacity bounds -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

private theorem reassembledBound_len_mono {n c size l l' v r g : Nat}
    (h : l ≤ l') : v4.reassembledBound n c size l v r g ≤
      v4.reassembledBound n c size l' v r g := by
  have room := roomForAnswerBound_mono h
  unfold v4.reassembledBound
  cost_norm
  omega

private theorem reassembled_at_dimensions
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (ip : Ip M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (now : Std.U64) («at» : Std.Usize) (N : Nat)
    (hRead : ∀ a bytes, memoryMemoryInst.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref a =
      ok bytes → bytes.length ≤ N)
    (hMut : ∀ a bytes back, memoryMemoryInst.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a =
      ok (bytes, back) → bytes.length ≤ N)
    (count size len v r g : Nat)
    (hc : ip.reasm.count.val = count) (hs : ip.host.icmp.size.val = size)
    (hl : ip.host.icmp.len.val ≤ len) (hv : ip.host.v4_len.val = v)
    (hr : ip.host.routes4_len.val = r) (hg : ip.host.groups4_len.val = g) :
    Bounded (v4.reassembled memoryMemoryInst ip now «at»)
      (v4.reassembledBound N count size len v r g) := by
  have hw := v4.reassembled_capacity_work memoryMemoryInst ip now «at» N hRead hMut
  rw [hc, hs, hv, hr, hg] at hw
  exact hw.mono (reassembledBound_len_mono hl)

theorem v4.fragment_actual_work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (ip : Ip M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (now : Std.U64)
  (link : fictionet_interface_packets.LinkCast) (p : Slice U8) (N : Nat)
    (hRead : ∀ a bytes, memoryMemoryInst.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref a =
      ok bytes → bytes.length ≤ N)
    (hMut : ∀ a bytes back, memoryMemoryInst.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a =
      ok (bytes, back) → bytes.length ≤ N)
    (fits : ip.host.icmp.len.val ≤ ip.host.icmp.count.val) :
    Bounded (v4.fragment memoryMemoryInst ip now link p)
      (20000 + 1000 * N + 1000 * p.length + 100 * ip.reasm.count.val +
        expiryBound N ip.reasm.count.val ip.host.icmp.size.val ip.host.v4_len.val
          ip.host.routes4_len.val ip.host.groups4_len.val ip.host.v6_len.val
          ip.host.routes6_len.val ip.host.icmp.count.val +
        v4.reassembledBound N ip.reasm.count.val ip.host.icmp.size.val
          (ip.host.icmp.len.val + (ip.reasm.count.val + 1)) ip.host.v4_len.val ip.host.routes4_len.val
          ip.host.groups4_len.val) := by
  let E := expiryBound N ip.reasm.count.val ip.host.icmp.size.val ip.host.v4_len.val
    ip.host.routes4_len.val ip.host.groups4_len.val ip.host.v6_len.val ip.host.routes6_len.val ip.host.icmp.count.val
  let R := v4.reassembledBound N ip.reasm.count.val ip.host.icmp.size.val
    (ip.host.icmp.len.val + (ip.reasm.count.val + 1)) ip.host.v4_len.val ip.host.routes4_len.val ip.host.groups4_len.val
  change Bounded _ (20000 + 1000 * N + 1000 * p.length + 100 * ip.reasm.count.val + E + R)
  unfold v4.fragment
  apply Bounded.bind_tick_sub
  · apply Bounded.bind_sub (v4.taken_ingress.work p)
    · intro parsed _ _
      cases parsed with
      | none => exact Bounded.pure_le _ _
      | some h =>
        dsimp only
        apply Bounded.bind_lift
        intro _ _
        apply Bounded.bind_lift
        intro start _
        apply Bounded.bind_lift
        intro data hd
        have hdlen := Counted.len_le_index_range hd
        apply Bounded.bind_lift
        intro _ _
        apply Bounded.ite_same
        · intro _; exact Bounded.pure_le _ _
        · intro _; apply Bounded.ite_same
          · intro _; exact Bounded.pure_le _ _
          · intro _; apply Bounded.bind_lift
            intro _ _
            apply Bounded.ite_same
            · intro _; exact Bounded.pure_le _ _
            · intro _; apply Bounded.bind_sub (K₁ := 0)
              · bound_done_split
              · intro eff _ _
                apply Bounded.bind_lift
                intro stop _
                apply Bounded.bind_lift
                intro _ _
                apply Bounded.bind_lift
                intro _ _
                apply Bounded.bind_lift
                intro _ _
                apply Bounded.bind_sub (K₁ := 70 + N + 4 * ip.reasm.count.val + E)
                · exact Ip.expire_key_actual_work memoryMemoryInst ip _ _ N hRead hMut fits
                · intro ip1 _ hExpired
                  obtain ⟨hc, hs, hl, hv4, hr4, hg4, hv6, hr6, hg6⟩ :=
                    Ip.expire_key_capacity_sizes memoryMemoryInst ip _ _ hExpired
                  apply Bounded.bind_lift
                  intro _ _
                  apply Bounded.ite_same
                  · intro _
                    apply Bounded.bind_sub (reasm.Reassembly.find.work memoryMemoryInst ip1.reasm _) _ (by rw [hc]; bound_le)
                    intro found _ _
                    apply Bounded.ite_same
                    · intro _
                      have hFree := reasm.Reassembly.free.work memoryMemoryInst ip1.reasm found (hMut ip1.reasm.memory)
                      rw [hc] at hFree
                      bound_done_split
                    · intro _; exact Bounded.pure_le _ _
                  · intro _
                    apply Bounded.bind_sub (Ip.unplaced.work memoryMemoryInst ip1 _) _ (by rw [hc]; bound_le)
                    intro _ _ _
                    rw [hc]
                    apply Bounded.ite_same
                    · intro _; exact Bounded.pure_le _ _
                    intro _
                    apply Bounded.bind_sub (K₁ := 200 + 2 * N + 40 * ip.reasm.count.val)
                    · apply Bounded.mono (v4.slot_for.work memoryMemoryInst ip1.reasm _ _ _ N hMut)
                      rw [hc]
                      scalar_tac
                    · intro slot _ hSlot
                      rcases slot with ⟨at', r⟩
                      dsimp only
                      have hr := v4.slot_for_count memoryMemoryInst ip1.reasm _ _ _ _ _ hSlot
                      change r.count = ip1.reasm.count at hr
                      rw [hc] at hr
                      apply Bounded.ite_same
                      · intro _; exact Bounded.pure_le _ _
                      · intro _; apply Bounded.bind_sub (reasm.Reassembly.ends.work memoryMemoryInst r at' stop _)
                        · intro pair _ hEnds
                          rcases pair with ⟨okEnds, r1⟩
                          dsimp only
                          have hr1 := reasm.Reassembly.ends_count memoryMemoryInst r at' stop _ _ _ hEnds
                          change r1.count = r.count at hr1
                          rw [hr] at hr1
                          apply Bounded.ite_same
                          · intro _; apply Bounded.bind_lift
                            intro code _
                            apply Bounded.bind_sub (reasm.Reassembly.mark_ecn.work memoryMemoryInst r1 at' code)
                            · intro pair _ hMark
                              rcases pair with ⟨okMark, r2⟩
                              dsimp only
                              have hr2 := reasm.Reassembly.mark_ecn_count memoryMemoryInst r1 at' code _ _ hMark
                              change r2.count = r1.count at hr2
                              rw [hr1] at hr2
                              apply Bounded.ite_same
                              · intro _; apply Bounded.bind_sub (reasm.Reassembly.place_ipv4.work memoryMemoryInst r2 at' start stop data N hRead hMut)
                                · intro pair _ hPlace
                                  rcases pair with ⟨placed, r3⟩
                                  dsimp only
                                  have hr3 := reasm.Reassembly.place_ipv4_count memoryMemoryInst r2 at' start stop data _ _ hPlace
                                  change r3.count = r2.count at hr3
                                  rw [hr2] at hr3
                                  have hReassembled : ∀ (q : reasm.Reassembly M Clause0_Addresses4
                                      Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
                                      Clause0_Reassembly Clause0_Messages Clause0_MessageBytes
                                      Clause0_PathMtu4 Clause0_PathMtu6) t i,
                                      q.count = ip.reasm.count →
                                      Bounded (v4.reassembled memoryMemoryInst
                                        { ip1 with host := { ip1.host with now := eff }, reasm := q } t i) R :=
                                    fun q t i hq => reassembled_at_dimensions memoryMemoryInst
                                      { ip1 with host := { ip1.host with now := eff }, reasm := q }
                                      t i N hRead hMut _ _ _ _ _ _
                                      (congrArg (fun x : Usize => x.val) hq) (congrArg (fun x : Usize => x.val) hs) hl
                                      (congrArg (fun x : Usize => x.val) hv4) (congrArg (fun x : Usize => x.val) hr4)
                                      (congrArg (fun x : Usize => x.val) hg4)
                                  have hComplete := fun r i => reasm.Reassembly.complete.work memoryMemoryInst r i N hRead
                                  have hKeep := fun r i h => reasm.Reassembly.keep_headers.work memoryMemoryInst r i h N hMut
                                  have hFree : ∀ (q : reasm.Reassembly M Clause0_Addresses4
                                      Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
                                      Clause0_Reassembly Clause0_Messages Clause0_MessageBytes
                                      Clause0_PathMtu4 Clause0_PathMtu6) i,
                                      q.count = ip.reasm.count →
                                      Bounded (reasm.Reassembly.free memoryMemoryInst q i)
                                        (30 + N + ip.reasm.count.val) := by
                                    intro q i hq
                                    have hw := reasm.Reassembly.free.work memoryMemoryInst q i (hMut q.memory)
                                    rw [hq] at hw
                                    exact hw
                                  bound_walk_split
                                  bound_sat
                                  all_goals
                                    try
                                      have hf := reasm.Reassembly.keep_headers_count memoryMemoryInst _ _ _ _ _ (by assumption)
                                      rw [hf]
                                    try rw [hr3]
                                    all_goals omega
                                · omega
                              · intro _; have hFree := reasm.Reassembly.free.work memoryMemoryInst r2 at' (hMut r2.memory)
                                rw [hr2] at hFree
                                bound_done_split
                            · omega
                          · intro _; have hFree := reasm.Reassembly.free.work memoryMemoryInst r1 at' (hMut r1.memory)
                            rw [hr1] at hFree
                            bound_done_split
                        · omega
                    · omega
                · omega
              · omega
    · omega
  · omega

end fictionet_layer_ip.Counted
