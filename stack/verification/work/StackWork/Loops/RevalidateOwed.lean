import IpWork.NextHopCalls
import IpWork.ScanCalls
import IpWork.ReadV6Helpers
import IpWork.QueueDropCalls
import FictionetLayerIpCounted.routes_lookup6_loop

/-! # Work of IP revalidating its owed IPv6 messages

`Host::revalidate_owed6` walks IP's ICMP queue once: for each owed message
it reads the message's IPv6 header, checks its source and finds the next
hop again, and keeps the message (moving it down over dropped ones) or drops
it. Each round costs a next-hop lookup, bounded by IP's IPv6 address count
and route count, and at most one message move, bounded by the largest
message `N` the memory holds (as `Ip::unreachable`'s bound takes it). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

counted_work fictionet_layer_ip.Counted.Host.revalidated_owed_hop

namespace fictionet_layer_ip.Counted

/-- One next-hop revalidation, with `n` IPv6 addresses and `r` IPv6 routes. -/
noncomputable def revalidateHopCost (n r : Nat) : Nat :=
  icmp.Icmp.message_bytes.cost + fictionet_proto_ip.Counted.ipv6.be16.cost +
    fictionet_core.Counted.addresses.Address.v6.cost + 50 + 4 * n + 2 * r

/-- One round of the revalidation walk: the slot read, the hop and a move. -/
noncomputable def revalidateRoundCost (n r N : Nat) : Nat :=
  10 + 2 * icmp.Icmp.place.cost + revalidateHopCost n r + (3 + 3 * N)

theorem Host.revalidated_owed_hop_uniform
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (self : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) («at» : Usize)
  (old : fictionet_core.addresses.Address) (now : U64) :
    Bounded (Host.revalidated_owed_hop memoryMemoryInst self «at» old now)
      (revalidateHopCost self.v6_len.val self.routes6_len.val) := by
  apply (Host.revalidated_owed_hop.work memoryMemoryInst self «at» old now).mono
  unfold revalidateHopCost
  simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero]
  omega

section
variable {M : Type _} {A4 : Type _} {A6 : Type _} {R4 : Type _} {R6 : Type _}
  {Sl : Type _} {Re : Type _} {Ms : Type _} {Mb : Type _} {P4 : Type _} {P6 : Type _}

/-- The revalidation walk: each remaining queued message costs one round. -/
theorem Host.revalidate_owed6_loop_rounds_le
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Config) (t : A4) (i : Usize)
    (t1 : A6) (i1 : Usize) (p : (U32 × (Option U32))) (t2 : (U128 × U128 × (Option U128)))
    (l l1 : icmp.Limit) (i2 : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (p1 : (U32 × U32))
    (i3 i4 : Usize) (i5 i6 i7 : U64) (t3 : R4) (t4 : R6) (i8 : U64) (i9 i10 : U32) (i11 : U8)
    (b : Bool) (i12 : U32) (i13 i14 : Usize) (a : Array U32 8#usize) (a1 : Array U128 8#usize)
    (t5 : P6) (p2 : (Usize × Usize)) (b1 b2 : Bool) (i15 : id4.Identifications) (i16 : U64)
    (i17 : U32) (c1 : Configured6) (a2 : Acquiring) (t6 : P4) (p3 p4 : (Usize × Usize))
    (now : U64) (kept index : Usize) (N : Nat)
    (hCap : ∀ q bytes, mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q =
      ok bytes → ∀ j m, bytes.index_usize j = ok m → m.len.val ≤ N) :
    Bounded (Host.revalidate_owed6_loop mem c t i t1 i1 p t2 l l1 i2 p1 i3 i4 i5 i6 i7 t3 t4 i8 i9
        i10 i11 b i12 i13 i14 a a1 t5 p2 b1 b2 i15 i16 i17 c1 a2 t6 p3 p4 now kept index)
      ((i2.len.val - index.val) * revalidateRoundCost i1.val i4.val N) := by
  have hMove : ∀ q src dst, Bounded (icmp.Icmp.move_message mem q src dst) (3 + 3 * N) :=
    fun q src dst => icmp.Icmp.move_message_capacity_work mem q src dst N hCap
  generalize hk : i2.len.val - index.val = k
  induction k using Nat.strong_induction_on generalizing i2 kept index with
  | _ k ih =>
    subst hk
    rw [Host.revalidate_owed6_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next index i2.len (by scalar_tac)
      have hstep := Counted.mul_step (revalidateRoundCost i1.val i4.val N)
        hnxtv (by scalar_tac : index.val < i2.len.val)
      have frame : ∀ q src dst c',
          (icmp.Icmp.move_message mem i2 src dst).run = ok (q, c') → q.len = i2.len :=
        fun q src dst c' h => icmp.Icmp.move_message_len mem i2 q src dst c' h
      have IH : ∀ (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) kept, q.len = i2.len → Bounded
          (Host.revalidate_owed6_loop mem c t i t1 i1 p t2 l l1 q p1 i3 i4 i5 i6 i7 t3 t4 i8 i9
            i10 i11 b i12 i13 i14 a a1 t5 p2 b1 b2 i15 i16 i17 c1 a2 t6 p3 p4 now kept nxt)
          ((i2.len.val - nxt.val) * revalidateRoundCost i1.val i4.val N) := by
        intro q kept eqLen
        simpa only [eqLen] using ih (q.len.val - nxt.val) (by rw [eqLen]; scalar_tac) q kept nxt rfl
      clear ih
      have hR : revalidateRoundCost i1.val i4.val N =
          10 + 2 * icmp.Icmp.place.cost + (icmp.Icmp.message_bytes.cost +
            fictionet_proto_ip.Counted.ipv6.be16.cost +
            fictionet_core.Counted.addresses.Address.v6.cost + 50 + 4 * i1.val + 2 * i4.val) +
          (3 + 3 * N) := rfl
      bound_walk_split
      bound_prep
      all_goals
        try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at *
        omega
    · bound_done

/-- **The revalidation of IP's owed IPv6 messages**: one round per queued
message. -/
theorem Host.revalidate_owed6_work
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (N : Nat)
    (hCap : ∀ q bytes, mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q =
      ok bytes → ∀ j m, bytes.index_usize j = ok m → m.len.val ≤ N) :
    Bounded (Host.revalidate_owed6 mem self now)
      (3 + self.icmp.len.val * revalidateRoundCost self.v6_len.val self.routes6_len.val N) := by
  unfold Host.revalidate_owed6
  have loop := fun now1 => Host.revalidate_owed6_loop_rounds_le mem self.config self.v4 self.v4_len
    self.v6 self.v6_len self.last4 self.last6 self.limit self.limit4 self.icmp self.payload_max
    self.routes4_len self.routes6_len self.now self.last4_until self.last6_until self.routes4
    self.routes6 self.want_wake self.redirect4_src self.redirect4_dst self.redirect4_tos
    self.redirect4_set self.redirect4_gw self.groups4_len self.groups6_len self.groups4
    self.groups6 self.pmtu6 self.path_mtu_entries self.has_pmtu4 self.has_pmtu6 self.ident4
    self.ident4_wake self.link_mtu6 self.six self.acquiring4 self.pmtu4 self.address_limits
    self.route_limits now1 0#usize 0#usize N hCap
  bound_walk_split
  all_goals
    try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at *
    omega

end

end fictionet_layer_ip.Counted
