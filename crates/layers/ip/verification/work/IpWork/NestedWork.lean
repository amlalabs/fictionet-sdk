import IpWork.ExpireKeyActual
import IpWork.JoinWork
import IpWork.ReassemblyAllocate
import IpWork.SlotCapacityFrame
import IpWork.UnitCapacity
import IpWork.UnplacedWork
import FictionetLayerIpCounted.v6_nested

/-! # Work of keeping a packet made from fragments that is a fragment itself -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_layer_ip.Counted.v6.fragment_of

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
  (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)

/-- A fragment is taken only from a packet that is there to its end. -/
theorem v6.fragment_of_end (p : Slice U8) (hd : fictionet_proto_ip.ipv6.Packet) (at_f room : Usize) (f) (c : Nat)
    (h : (v6.fragment_of p hd at_f room).run = ok (some f, c)) : hd.end.val ≤ p.length := by
  unfold v6.fragment_of at h
  run_walk h
  all_goals first
    | exact (Counted.len_index_range (by assumption)).2
    | cases (Counted.run_pure_value_ok h).1

theorem v6.nested_kept {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {at_ at_f : Usize}
    {cast : fictionet_interface_packets.LinkCast} {hd : fictionet_proto_ip.ipv6.Packet} {next} {out} {cost : Nat}
    (run : (v6.nested mem ip now at_ cast hd at_f).run = ok ((next, out), cost)) : IpKept mem (ip.reasm.count.val + 1) ip out := by
  unfold v6.nested at run
  run_walk run
  all_goals
    cases (Counted.run_pure_value_ok run).1
    have freed := reasm.Reassembly.free_count mem _ _ (by assumption)
  · exact ⟨freed, .mono .refl (Nat.zero_le _)⟩
  all_goals
    obtain ⟨count, host⟩ := Ip.expire_key_kept (by assumption)
    dsimp only at freed count host
    rw [freed] at count host
    refine ⟨?_, host⟩
  · exact count
  all_goals have slot := v4.slot_for_count mem _ _ _ _ _ _ (by assumption)
  · exact slot.trans count
  all_goals
    have joined := v6.join_count mem _ _ _ _ _ _ _ _ _ (by assumption)
    have brought := reasm.Reassembly.bring_count mem _ _ _ _ _ _ _ (by assumption)
    exact joined.trans (brought.trans (slot.trans count))

/-- The work of `v6.nested`. -/
noncomputable def v6.nestedBound (n count v4 r4 g4 v6 r6 slots : Nat) : Nat :=
  20000 + 200 * n + 50 * count + expiryBound n count v4 r4 g4 v6 r6 slots

theorem v6.nested.work (now : U64) («at» : Usize) (cast : fictionet_interface_packets.LinkCast)
    (hd : fictionet_proto_ip.ipv6.Packet) (at_f : Usize) (N : Nat)
    (hRef : ∀ a bytes, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref a = ok bytes → bytes.length ≤ N)
    (hMut : ∀ a bytes back, mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a = ok (bytes, back) →
      bytes.length ≤ N)
    (waits : icmp.Icmp.Waits mem ip.host.icmp) :
    Bounded (v6.nested mem ip now «at» cast hd at_f)
      (v6.nestedBound N ip.reasm.count.val ip.host.v4_len.val ip.host.routes4_len.val
        ip.host.groups4_len.val ip.host.v6_len.val ip.host.routes6_len.val ip.host.icmp.count.val) := by
  unfold v6.nested v6.nestedBound
  apply Bounded.bind_tick_sub _ (by omega)
  apply Bounded.bind_sub (reasm.Reassembly.unit.work mem ip.reasm «at») _ (by bound_le)
  intro unit _ hUnit
  have unitLen := reasm.Reassembly.unit_capacity mem ip.reasm «at» N (hRef ip.reasm.memory) _ _ hUnit
  apply Bounded.bind_sub (v6.fragment_of.work unit hd at_f ip.reasm.data_max) _ (by bound_le)
  intro read _ hRead
  cases read with
  | none =>
    apply Bounded.bind_sub (reasm.Reassembly.free.work mem ip.reasm «at» (hMut ip.reasm.memory)) _ (by bound_le)
    exact fun _ _ _ => Bounded.pure_le _ _
  | some pair =>
  obtain ⟨f, key⟩ := pair
  have ends := v6.fragment_of_end _ _ _ _ _ _ hRead
  dsimp only
  apply Bounded.bind_lift
  intro data_at _
  apply Bounded.bind_lift
  rintro ⟨s, back⟩ _
  dsimp only
  apply Bounded.bind_lift
  intro s1 hs1
  have headLen := Counted.len_index_range_to hs1
  dsimp only at headLen
  apply Bounded.bind_sub (Bounded.copy_from_slice _ _ _) _ (by bound_le)
  intro s2 _ _
  apply Bounded.bind_sub (reasm.Reassembly.position.work mem ip.reasm «at» data_at) _ (by bound_le)
  intro from_ _ _
  apply Bounded.bind_sub (reasm.Reassembly.free.work mem ip.reasm «at» (hMut ip.reasm.memory)) _ (by bound_le)
  intro r _ hFreed
  have freed := reasm.Reassembly.free_count mem _ _ hFreed
  have expire := Ip.expire_key_actual_work mem { ip with reasm := r } key now N hRef hMut waits
  dsimp only at expire
  rw [freed] at expire
  apply Bounded.bind_sub expire _ (by bound_le)
  intro ip1 _ hExpired
  have count := (Ip.expire_key_kept hExpired).slots
  dsimp only at count
  rw [freed] at count
  apply Bounded.bind_sub (Ip.unplaced.work mem ip1 key) _ (by rw [count]; bound_le)
  intro _ _ _
  rw [count]
  apply Bounded.ite_same
  · exact fun _ => Bounded.pure_le _ _
  intro _
  apply Bounded.bind_sub (v4.slot_for.work mem ip1.reasm key now v6.REASSEMBLY_MS N hMut) _ (by rw [count]; bound_le)
  rintro ⟨to_, r1⟩ _ hSlot
  have slot := v4.slot_for_count mem _ _ _ _ _ _ hSlot
  dsimp only at slot
  rw [count] at slot ⊢
  dsimp only
  apply Bounded.ite_same
  · exact fun _ => Bounded.pure_le _ _
  intro _
  apply Bounded.bind_lift
  intro _ _
  apply Bounded.bind_lift
  intro start _
  apply Bounded.bind_lift
  intro len hLen
  have lenLe : len.val ≤ N := by have := Counted.uscalar_sub_ok hLen; omega
  apply Bounded.bind_sub (reasm.Reassembly.bring.work mem r1 to_ start from_ len N hRef hMut) _ (by bound_le)
  rintro ⟨placed, r2⟩ _ hBring
  have brought := reasm.Reassembly.bring_count mem _ _ _ _ _ _ _ hBring
  dsimp only at brought ⊢
  apply Bounded.bind_lift
  intro head _
  have join := v6.join.work mem r2 to_ placed f hd cast head N hRef hMut
  rw [brought, slot] at join
  apply Bounded.bind_sub join _ (by bound_le)
  rintro ⟨done, r3⟩ _ _
  cases done <;> exact Bounded.pure_le _ _

end fictionet_layer_ip.Counted
