import StackWork.Loops.RevalidateHop
import IpWork.QueueDropCalls
import FictionetLayerIp.Groups.Host_revalidate_owed_loop
import FictionetLayerIp.Groups.Host_revalidated_owed_hop
import FictionetLayerIpCounted.Host_revalidate_owed_loop
import FictionetLayerIpCounted.Host_revalidated_owed_hop

/-! # Work of IP revalidating its owed messages

`Host::revalidate_owed` walks IP's ICMP queue once: for each owed message
it finds the next hop again when the message is of the family named
(`RevalidateHop.lean`), and keeps the message (moving it down over dropped
ones) or drops it. Each round costs that lookup, bounded by IP's address and
route counts of the family, and at most one message move, bounded by the
`N` octets the memory holds messages in (as `Ip::unreachable`'s bound takes them). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

/-- One round of the revalidation walk: the slot read, the hop (`H`) and a move. -/
noncomputable def revalidateRoundCost (H N : Nat) : Nat :=
  10 + 2 * icmp.Icmp.place.cost + H + (3 + 3 * N)

section
variable {M : Type _} {A4 : Type _} {A6 : Type _} {R4 : Type _} {R6 : Type _}
  {Sl : Type _} {Re : Type _} {Ms : Type _} {Mb : Type _} {P4 : Type _} {P6 : Type _}

/-- The revalidation walk: each remaining queued message costs one round. -/
theorem Host.revalidate_owed_loop_rounds_le
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Config) (t : A4) (i : Usize)
    (t1 : A6) (i1 : Usize) (p : (U32 × (Option U32))) (t2 : (U128 × U128 × (Option U128)))
    (l l1 : icmp.Limit) (i2 : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (p1 : (U32 × U32))
    (i3 i4 default4 default6 : Usize) (i5 i6 i7 : U64) (t3 : R4) (t4 : R6) (i8 : U64) (i9 i10 : U32) (i11 : U8)
    (b : Bool) (i12 router : U32) (i13 i14 : Usize) (a : Array U32 8#usize) (a1 : Array U128 8#usize)
    (gr : reports.GroupReports) (t5 : P6) (p2 : (Usize × Usize)) (b1 b2 : Bool) (i15 : id4.Identifications) (i16 : id6.Identifications)
    (i17 : U32) (c1 : Configured6) (a2 : Acquiring) (t6 : P4) (p3 p4 : (Usize × Usize))
    (family : reasm.Version) (now : U64) (kept index : Usize) (H N : Nat)
    (hHop : ∀ h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6, h.v4_len = i → h.v6_len = i1 →
      h.routes4_len = i3 → h.routes6_len = i4 → ∀ at_ message,
      Bounded (Host.revalidated_owed_hop mem h family at_ message now) H)
    (hCap : ∀ a bytes, mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref a =
      ok bytes → bytes.length ≤ N) :
    Bounded (Host.revalidate_owed_loop mem c t i t1 i1 p t2 l l1 i2 p1 i3 i4 default4 default6 i5 i6 i7 t3 t4 i8 i9
        i10 i11 b i12 router i13 i14 a a1 gr t5 p2 b1 b2 i15 i16 i17 c1 a2 t6 p3 p4 family now kept index)
      ((i2.len.val - index.val) * revalidateRoundCost H N) := by
  have hMove : ∀ q src dst, Bounded (icmp.Icmp.move_message mem q src dst) (3 + 3 * N) :=
    fun q src dst => icmp.Icmp.move_message_capacity_work mem q src dst N hCap
  generalize hk : i2.len.val - index.val = k
  induction k using Nat.strong_induction_on generalizing i2 kept index with
  | _ k ih =>
    subst hk
    rw [Host.revalidate_owed_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next index i2.len (by scalar_tac)
      have hstep := Counted.mul_step (revalidateRoundCost H N)
        hnxtv (by scalar_tac : index.val < i2.len.val)
      have frame : ∀ q src dst c',
          (icmp.Icmp.move_message mem i2 src dst).run = ok (q, c') → q.len = i2.len :=
        fun q src dst c' h => (icmp.Icmp.move_message_sizes mem i2 q src dst c' h).1
      have IH : ∀ (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) kept, q.len = i2.len → Bounded
          (Host.revalidate_owed_loop mem c t i t1 i1 p t2 l l1 q p1 i3 i4 default4 default6 i5 i6 i7 t3 t4 i8 i9
            i10 i11 b i12 router i13 i14 a a1 gr t5 p2 b1 b2 i15 i16 i17 c1 a2 t6 p3 p4 family now kept nxt)
          ((i2.len.val - nxt.val) * revalidateRoundCost H N) := by
        intro q kept eqLen
        simpa only [eqLen] using ih (q.len.val - nxt.val) (by rw [eqLen]; scalar_tac) q kept nxt rfl
      clear ih
      have hR : revalidateRoundCost H N = 10 + 2 * icmp.Icmp.place.cost + H + (3 + 3 * N) := rfl
      bound_walk_split
      bound_prep
      all_goals omega
    · bound_done

/-- **The revalidation of IP's owed messages of a family**: one round per queued
message. -/
theorem Host.revalidate_owed_work
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (family : reasm.Version) (N : Nat)
    (hCap : ∀ a bytes, mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref a =
      ok bytes → bytes.length ≤ N) :
    Bounded (Host.revalidate_owed mem self now family)
      (3 + self.icmp.len.val * revalidateRoundCost (revalidateHopCost family self N) N) := by
  unfold Host.revalidate_owed
  have loop := fun now1 => Host.revalidate_owed_loop_rounds_le mem self.config self.v4 self.v4_len
    self.v6 self.v6_len self.last4 self.last6 self.limit self.limit4 self.icmp self.payload_max
    self.routes4_len self.routes6_len self.default4 self.default6 self.now self.last4_until self.last6_until self.routes4
    self.routes6 self.want_wake self.redirect4_src self.redirect4_dst self.redirect4_tos
    self.redirect4_set self.redirect4_gw self.redirect4_router self.groups4_len self.groups6_len self.groups4
    self.groups6 self.reports self.pmtu6 self.path_mtu_entries self.has_pmtu4 self.has_pmtu6 self.ident4 self.ident6 self.link_mtu6 self.six self.acquiring4 self.pmtu4 self.address_limits
    self.route_limits family now1 0#usize 0#usize (revalidateHopCost family self N) N
    (fun h e4 e6 r4 r6 at_ message => by
      have := Host.revalidated_owed_hop_work mem h family at_ message now1 N hCap
      unfold revalidateHopCost at this ⊢
      rwa [e4, e6, r4, r6] at this) hCap
  refine Bounded.mono (K := 1 + (self.icmp.len.val *
    revalidateRoundCost (revalidateHopCost family self N) N + 0)) ?_ (by omega)
  apply Bounded.bind_tick
  apply Bounded.bind_lift
  intro now1 _
  exact Bounded.bind (loop now1) (fun _ => Bounded.pure _)

end

end fictionet_layer_ip.Counted
