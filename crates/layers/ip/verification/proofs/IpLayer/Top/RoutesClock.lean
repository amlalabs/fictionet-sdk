import IpLayer.Lemmas.FrontFitting
import IpLayer.Top.RecordHop6
import IpLayer.Top.SetNow

/-! # The clock IP reads its routes at

A route has an end, so where IP sends a path depends on its clock. `RoutesAt mem ip t`: IP has no route, or its clock
is `t`. Then a next hop at IP's own clock is the one at `t`. `prepare` brings IP there, and a transport's packet written
at `t` leaves it there. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerMoves

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip next : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now t : U64}

def RoutesAt (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (t : U64) :
    Prop := ∀ view, IpReads mem ip view → (view.routes4 = [] ∧ view.routes6 = []) ∨ view.stored = t

/-- The next hop at IP's clock is the one at `t`. -/
theorem RoutesAt.next_hop4 (at_ : RoutesAt mem ip t) {view : IpHostView} (reads : IpReads mem ip view)
    (source destination : U32) (tos : U8) :
    view.nextHop4 ip.host.now source destination tos = view.nextHop4 t source destination tos := by
  rcases at_ view reads with none_ | clock
  · simp [IpAdmissionView.nextHop4, IpAdmissionView.tried4, triedOrder_nil, none_.1, selectRoute4]
  · rw [← clock, reads.stored]

theorem RoutesAt.next_hop6 (at_ : RoutesAt mem ip t) {view : IpHostView} (reads : IpReads mem ip view) (destination : U128) :
    view.nextHop6 ip.host.now destination = view.nextHop6 t destination := by
  rcases at_ view reads with none_ | clock
  · simp [IpAdmissionView.nextHop6, IpAdmissionView.tried6, triedOrder_nil, none_.2, selectRoute6]
  · rw [← clock, reads.stored]

private theorem path_mtu_clock_moves {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (ran : Host.path_mtu_clock mem host now = ok after) : HostMoves now host after := by
  rw [IpLayerPmtu.path_mtu_clock_eq] at ran
  split at ran
  · obtain ⟨⟨_, _⟩, tick, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact (host_tick_moves tick).1
  · cases Library.ok_inj ran
    exact .refl _

/-- Asked for a packet it owes at `now`, IP reads its routes at `now`. -/
theorem RoutesAt.prepare (laws : MemLaws mem) (behind : ip.host.now ≤ now) (small : now.val < U64.max)
    {owed : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem ip now = ok (owed, next)) :
    RoutesAt mem next now := by
  intro view reads
  refine or_iff_not_imp_left.mpr fun some_ => ?_
  have routed : ¬ (ip.host.routes4_len = 0#usize ∧ ip.host.routes6_len = 0#usize) := by
    have kept := prepare_keeps_routing run
    rw [← kept.routes4_len, ← kept.routes6_len]
    rintro ⟨none4, none6⟩
    obtain ⟨_, _, is4⟩ := reads.routes4
    obtain ⟨_, _, is6⟩ := reads.routes6
    exact some_ (by simp [is4, is6, none4, none6])
  suffices HostMoves now { ip.host with now := now } next.host from by
    rw [reads.stored]
    exact UScalar.eq_of_val_eq (Nat.le_antisymm (this.late.trans (by simp)) this.clock)
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare at run
  rw [Machines.call_time_eq, Machines.callNow_of_lt small, Std.bind_ok] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, either, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj either
  obtain ⟨moved, move, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, clock, run⟩ := Library.bind_ok_inv run
  obtain ⟨settled, settle, run⟩ := Library.bind_ok_inv run
  obtain ⟨ended, expire, run⟩ := Library.bind_ok_inv run
  have moves : HostMoves now { ip.host with now := now } moved := by
    split at move
    · have set := host_set_now_moves move
      have clock : moved.now.val = now.val :=
        (set_now_now_val _ _ _ _ move).trans (by rw [Machines.callNow_of_lt small]; exact max_eq_right behind)
      exact { set with clock := clock.ge, late := clock.le.trans (le_max_left _ _) }
    · rename_i none_
      exact absurd ((by simpa using none_ : _ ∧ ip.host.routes6_len.val = 0).imp UScalar.eq_of_val_eq UScalar.eq_of_val_eq) routed
  have settles : HostMoves now { ip.host with now := now } settled := by
    refine (moves.trans (path_mtu_clock_moves clock)).trans ?_
    split at settle
    · exact host_settle_owed_moves settle
    · cases Library.ok_inj settle; exact .refl _
  have ends : HostMoves now { ip.host with now := now } ended.host := by
    refine settles.trans ?_
    split at expire
    · obtain ⟨_, later, expire⟩ := Library.bind_ok_inv expire
      obtain ⟨_, _, expire⟩ := Library.bind_ok_inv expire
      split at expire
      · have moves := (ip_expire_moves laws expire).host
        exact { moves with late := moves.late.trans (by rw [later_clock_val later]; exact (max_le_iff.mpr ⟨le_max_left _ _, le_rfl⟩)) }
      · cases Library.ok_inj expire; exact .refl _
    · cases Library.ok_inj expire; exact .refl _
  refine ends.trans ((?_ : ∀ r, _ = ok r → HostMoves now ended.host r.2.host) _ run)
  answer_steps
  all_goals first
    | exact .refl _
    | (rename_i cleared
       rw [IpEffect.ip_unblocked_effect] at cleared
       cases Library.ok_inj cleared
       exact .refl _)

/-- A call that keeps the routing and the clock. -/
private theorem RoutesAt.kept (laws : MemLaws mem) (at_ : RoutesAt mem ip t) (same : routing next.host = routing ip.host)
    (clock : next.host.now = ip.host.now) : RoutesAt mem next t := by
  intro view reads
  obtain ⟨before, read⟩ := IpReads.exists laws ip
  obtain ⟨_, after, routed⟩ := keeps_routed laws same before read
  cases after.unique reads
  rw [reads.stored, clock, ← read.stored,
    congrArg IpAdmissionView.routes4 (show view.toIpAdmissionView = _ from routed),
    congrArg IpAdmissionView.routes6 (show view.toIpAdmissionView = _ from routed)]
  exact at_ before read

/-- A transport's packet written at the clock of the routes leaves it there. -/
theorem RoutesAt.wrap (laws : MemLaws mem) (at_ : RoutesAt mem ip now) (small : now.val < U64.max)
    {send : fictionet_interface_datagrams.IpSend U32 Unit} {out out' : Slice U8}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap mem ip now send out = ok (next, out')) :
    RoutesAt mem next now := by
  intro view reads
  obtain ⟨before, read⟩ := IpReads.exists laws ip
  obtain ⟨_, after, routed⟩ := wrap_routed laws run before read
  obtain ⟨_, after', wrapped⟩ := wrap_reads laws run before read
  cases after.unique reads
  cases after'.unique reads
  rw [congrArg IpAdmissionView.routes4 (show view.toIpAdmissionView = _ from routed),
    congrArg IpAdmissionView.routes6 (show view.toIpAdmissionView = _ from routed)]
  refine (at_ before read).imp_right fun clock => UScalar.eq_of_val_eq ?_
  rw [wrapped.clock, clock, Machines.callNow_of_lt small, Nat.max_self]

/-- Giving up a packet IP owes leaves it there. -/
theorem RoutesAt.unsent (laws : MemLaws mem) (at_ : RoutesAt mem ip t) {why : fictionet_interface_datagrams.SendRefusal}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent mem ip now why = ok next) :
    RoutesAt mem next t := by
  refine at_.kept laws (unsent_keeps_routing run).routing ?_
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  rfl

/-- So does the start of a wait for the link. -/
theorem RoutesAt.deferred_for (laws : MemLaws mem) (at_ : RoutesAt mem ip t) {retry : fictionet_core.layer.Retry}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for mem ip now retry = ok next) :
    RoutesAt mem next t :=
  at_.kept laws (congrArg routing (deferred_for_host run)) (congrArg (·.now) (deferred_for_host run))

#print axioms RoutesAt.next_hop4
#print axioms RoutesAt.next_hop6
#print axioms RoutesAt.prepare
#print axioms RoutesAt.wrap
#print axioms RoutesAt.unsent
#print axioms RoutesAt.deferred_for

end IpLayerTop
