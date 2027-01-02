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

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)

/-- A host of the same tables, with `n` more messages at most. -/
private theorem v4.reassembled_after {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (waits : icmp.Icmp.Waits mem host.icmp)
    (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (at_ : Usize) (N : Nat)
    (hRead : ∀ a bytes, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref a = ok bytes → bytes.length ≤ N)
    (hMut : ∀ a bytes back, mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a = ok (bytes, back) → bytes.length ≤ N)
    {n : Nat} {count : Usize} (kept : HostKept mem n host ip.host) (same : ip.reasm.count = count) :
    Bounded (v4.reassembled mem ip now at_)
      (v4.reassembledBound N count.val (host.icmp.len.val + n) host.v4_len.val host.routes4_len.val host.groups4_len.val) := by
  have work := v4.reassembled_capacity_work mem ip now at_ N hRead hMut (kept.waits waits)
  rw [same, kept.v4, kept.routes4, kept.groups4] at work
  exact work.mono (v4.reassembledBound_mono kept.owed)

theorem v4.fragment_actual_work
  (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : Std.U64)
  (link : fictionet_interface_packets.LinkCast) (p : Slice U8) (N : Nat)
    (hRead : ∀ a bytes, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref a =
      ok bytes → bytes.length ≤ N)
    (hMut : ∀ a bytes back, mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a =
      ok (bytes, back) → bytes.length ≤ N)
    (waits : icmp.Icmp.Waits mem ip.host.icmp) :
    Bounded (v4.fragment mem ip now link p)
      (20000 + 1000 * N + 1000 * p.length + 100 * ip.reasm.count.val +
        expiryBound N ip.reasm.count.val ip.host.v4_len.val
          ip.host.routes4_len.val ip.host.groups4_len.val ip.host.v6_len.val
          ip.host.routes6_len.val ip.host.icmp.count.val +
        v4.reassembledBound N ip.reasm.count.val
          (ip.host.icmp.len.val + (ip.reasm.count.val + 1)) ip.host.v4_len.val ip.host.routes4_len.val
          ip.host.groups4_len.val) := by
  let E := expiryBound N ip.reasm.count.val ip.host.v4_len.val
    ip.host.routes4_len.val ip.host.groups4_len.val ip.host.v6_len.val ip.host.routes6_len.val ip.host.icmp.count.val
  let R := v4.reassembledBound N ip.reasm.count.val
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
                · exact Ip.expire_key_actual_work mem ip _ _ N hRead hMut waits
                · intro ip1 _ hExpired
                  obtain ⟨hc, kept⟩ := Ip.expire_key_kept hExpired
                  apply Bounded.bind_lift
                  intro _ _
                  apply Bounded.ite_same
                  · intro _
                    apply Bounded.bind_sub (reasm.Reassembly.find.work mem ip1.reasm _) _ (by rw [hc]; bound_le)
                    intro found _ _
                    apply Bounded.ite_same
                    · intro _
                      have hFree := reasm.Reassembly.free.work mem ip1.reasm found (hMut ip1.reasm.memory)
                      rw [hc] at hFree
                      bound_done_split
                    · intro _; exact Bounded.pure_le _ _
                  · intro _
                    apply Bounded.bind_sub (Ip.unplaced.work mem ip1 _) _ (by rw [hc]; bound_le)
                    intro _ _ _
                    rw [hc]
                    apply Bounded.ite_same
                    · intro _; exact Bounded.pure_le _ _
                    intro _
                    apply Bounded.bind_sub (K₁ := 200 + 2 * N + 40 * ip.reasm.count.val)
                    · apply Bounded.mono (v4.slot_for.work mem ip1.reasm _ _ _ N hMut)
                      rw [hc]
                      scalar_tac
                    · intro slot _ hSlot
                      rcases slot with ⟨at', r⟩
                      dsimp only
                      have hr := v4.slot_for_count mem ip1.reasm _ _ _ _ _ hSlot
                      change r.count = ip1.reasm.count at hr
                      rw [hc] at hr
                      apply Bounded.ite_same
                      · intro _; exact Bounded.pure_le _ _
                      · intro _; apply Bounded.bind_sub (reasm.Reassembly.ends.work mem r at' stop _)
                        · intro pair _ hEnds
                          rcases pair with ⟨okEnds, r1⟩
                          dsimp only
                          have hr1 := reasm.Reassembly.ends_count mem r at' stop _ _ _ hEnds
                          change r1.count = r.count at hr1
                          rw [hr] at hr1
                          apply Bounded.ite_same
                          · intro _; apply Bounded.bind_lift
                            intro code _
                            apply Bounded.bind_sub (reasm.Reassembly.mark_ecn.work mem r1 at' code)
                            · intro pair _ hMark
                              rcases pair with ⟨okMark, r2⟩
                              dsimp only
                              have hr2 := reasm.Reassembly.mark_ecn_count mem r1 at' code _ _ hMark
                              change r2.count = r1.count at hr2
                              rw [hr1] at hr2
                              apply Bounded.ite_same
                              · intro _; apply Bounded.bind_sub (reasm.Reassembly.place_ipv4.work mem r2 at' start stop data N hRead hMut)
                                · intro pair _ hPlace
                                  rcases pair with ⟨placed, r3⟩
                                  dsimp only
                                  have hr3 := reasm.Reassembly.place_ipv4_count mem r2 at' start stop data _ _ hPlace
                                  change r3.count = r2.count at hr3
                                  rw [hr2] at hr3
                                  have hReassembled := fun (q : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) t i
                                      (same : q.count = ip.reasm.count) => v4.reassembled_after mem waits
                                    { ip1 with host := { ip1.host with now := eff }, reasm := q } t i N hRead hMut
                                    (by same_sizes kept) same
                                  have hComplete := fun r i => reasm.Reassembly.complete.work mem r i N hRead
                                  have hKeep := fun r i h => reasm.Reassembly.keep_headers.work mem r i h N hMut
                                  have hFree : ∀ (q : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) i,
                                      q.count = ip.reasm.count →
                                      Bounded (reasm.Reassembly.free mem q i)
                                        (30 + N + ip.reasm.count.val) := by
                                    intro q i hq
                                    have hw := reasm.Reassembly.free.work mem q i (hMut q.memory)
                                    rw [hq] at hw
                                    exact hw
                                  bound_walk_split
                                  bound_sat
                                  all_goals
                                    try
                                      have hf := reasm.Reassembly.keep_headers_count mem _ _ _ _ _ (by assumption)
                                      rw [hf]
                                    try rw [hr3]
                                    all_goals omega
                                · omega
                              · intro _; have hFree := reasm.Reassembly.free.work mem r2 at' (hMut r2.memory)
                                rw [hr2] at hFree
                                bound_done_split
                            · omega
                          · intro _; have hFree := reasm.Reassembly.free.work mem r1 at' (hMut r1.memory)
                            rw [hr1] at hFree
                            bound_done_split
                        · omega
                    · omega
                · omega
              · omega
    · omega
  · omega

end fictionet_layer_ip.Counted
