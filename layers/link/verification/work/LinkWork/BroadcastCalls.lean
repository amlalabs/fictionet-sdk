import LinkWork.Loops.BroadcastVisit
import LinkWork.Capacity
import LinkLayer.Effect.SetIpv4Broadcasts

/-! # Work of replacing the configured broadcast table

The copy's result count is bounded by its capacity. The existing loop
relation keeps the neighbour prefix count, and the storage law bounds the
final count query. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem Link.set_ipv4_broadcasts.work
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (self : Link M Clause0_Addresses Clause0_Neighbours Clause0_Own
  Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed
  Clause0_OwedUp) (broadcasts : Slice Std.U32) {B N : Nat}
    (hB : (Slice.len broadcasts).val ≤ B) (hN : self.neighbours_used.val ≤ N)
    (hCount : ∀ s' count, fictionet_layer_link.Link.neighbours_len memoryMemoryInst s' =
      ok count → count.val ≤ N) :
    Bounded (Link.set_ipv4_broadcasts memoryMemoryInst self broadcasts)
      (1 + (1 + (B + (N * (12 + spaced.cost + emptied.cost + 2 * B) + ((2 + N) +
        (1 + (Link.neighbours_len.cost + N * (2 + pending.cost + Link.ready_at.cost)))))))) := by
  unfold Link.set_ipv4_broadcasts
  apply Bounded.bind_tick
  apply Bounded.bind_storage
  intro pair hread
  rcases pair with ⟨places, back⟩
  have copyBound : Bounded (Link.set_ipv4_broadcasts_loop0 self.broadcasts_capacity broadcasts
      places 0#usize) B := (Link.set_ipv4_broadcasts_loop0_input_rounds_le
        self.broadcasts_capacity broadcasts places 0#usize).mono (by scalar_tac)
  apply Bounded.bind_dep copyBound
  intro copied c hcopy
  rcases copied with ⟨places1, used⟩
  have nativeCopy := (Link.set_ipv4_broadcasts_loop0.erase self.broadcasts_capacity broadcasts
    places 0#usize (places1, used)).mpr ⟨c, hcopy⟩
  obtain ⟨out, finalAt, run, _, hlen, _⟩ :=
    LinkEffect.set_ipv4_broadcasts_loop0_spec self.broadcasts_capacity broadcasts places 0#usize
  rw [nativeCopy] at run
  simp only [ok.injEq, Prod.mk.injEq] at run
  have hused : used.val ≤ B := by
    rw [run.2, hlen]
    have hmin := Nat.min_le_left broadcasts.val.length
      (min self.broadcasts_capacity.val places.val.length)
    have hsrc := Slice.len_val broadcasts
    scalar_tac
  let cur := { self with ipv4_broadcasts := back places1, broadcasts_len := used }
  have loopBound : Bounded (Link.set_ipv4_broadcasts_loop1 memoryMemoryInst cur.medium
      cur.receive_limit cur.device_mtu cur.address cur.addresses cur.addresses_len
      cur.ipv4_broadcasts cur.broadcasts_capacity cur.broadcasts_len cur.neighbours
      cur.neighbours_used cur.neighbour_hint cur.keep_ms cur.unreachable_ms cur.resolution_serial cur.nd
      cur.owed cur.owed_start cur.owed_len cur.owed_up cur.owed_up_start cur.owed_up_len
      cur.upward_notices cur.now cur.due cur.arp_due cur.deferred cur.last_deferral
      cur.prior_deferral 0#usize) (N * (12 + spaced.cost + emptied.cost + 2 * B)) := by
    refine (Link.set_ipv4_broadcasts_loop1_rounds_le memoryMemoryInst cur.medium
      cur.receive_limit cur.device_mtu cur.address cur.addresses cur.addresses_len
      cur.ipv4_broadcasts cur.broadcasts_capacity cur.broadcasts_len cur.neighbours
      cur.neighbours_used cur.neighbour_hint cur.keep_ms cur.unreachable_ms cur.resolution_serial cur.nd
      cur.owed cur.owed_start cur.owed_len cur.owed_up cur.owed_up_start cur.owed_up_len
      cur.upward_notices cur.now cur.due cur.arp_due cur.deferred cur.last_deferral
      cur.prior_deferral 0#usize).mono ?_
    apply Nat.mul_le_mul
    · exact Nat.le_trans (Nat.sub_le _ _) hN
    · exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 hused) _
  apply Bounded.bind_dep loopBound
  intro result c' hloop
  rcases result with ⟨m, i, i1, a, t1, i2, t2, i3, i4, t3, i5, nh, i6, i7, serial, n, t4,
    i8, i9, t5, i10, i11, i12, i13, i14, i15, w, w1, w2⟩
  let final := { self with
    medium := m, receive_limit := i, device_mtu := i1, address := a,
    addresses := t1, addresses_len := i2, ipv4_broadcasts := t2, broadcasts_capacity := i3,
    broadcasts_len := i4, neighbours := t3, neighbours_used := i5, neighbour_hint := nh,
    keep_ms := i6, unreachable_ms := i7, resolution_serial := serial, nd := n, owed := t4, owed_start := i8, owed_len := i9,
    owed_up := t5, owed_up_start := i10, owed_up_len := i11, upward_notices := i12,
    now := i13, due := i14, arp_due := i15, deferred := w, last_deferral := w1, prior_deferral := w2 }
  have nativeLoop := (Link.set_ipv4_broadcasts_loop1.erase memoryMemoryInst cur.medium
    cur.receive_limit cur.device_mtu cur.address cur.addresses cur.addresses_len
    cur.ipv4_broadcasts cur.broadcasts_capacity cur.broadcasts_len cur.neighbours
    cur.neighbours_used cur.neighbour_hint cur.keep_ms cur.unreachable_ms cur.resolution_serial cur.nd
    cur.owed cur.owed_start cur.owed_len cur.owed_up cur.owed_up_start cur.owed_up_len
    cur.upward_notices cur.now cur.due cur.arp_due cur.deferred cur.last_deferral
    cur.prior_deferral 0#usize (final.medium, final.receive_limit, final.device_mtu, final.address, final.addresses,
      final.addresses_len, final.ipv4_broadcasts, final.broadcasts_capacity, final.broadcasts_len,
      final.neighbours, final.neighbours_used, final.neighbour_hint, final.keep_ms,
      final.unreachable_ms, final.resolution_serial, final.nd, final.owed, final.owed_start, final.owed_len,
      final.owed_up, final.owed_up_start, final.owed_up_len, final.upward_notices,
      final.now, final.due, final.arp_due, final.deferred, final.last_deferral, final.prior_deferral)).mpr ⟨c', hloop⟩
  have frame := LinkEffect.set_ipv4_broadcasts_loop1_neighbours_used_eq memoryMemoryInst cur final 0#usize nativeLoop
  have hfinal : final.neighbours_used.val ≤ N := by
    rw [frame]
    exact hN
  have trimBound : Bounded (Link.trim_neighbours memoryMemoryInst final) (2 + N) := by
    refine (Link.trim_neighbours.work memoryMemoryInst final).mono ?_
    bound_le
  apply Bounded.bind_dep trimBound
  intro trimmed _ _
  bound_done

end fictionet_layer_link.Counted
