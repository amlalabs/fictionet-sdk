import IpLayer.Lemmas.Arrive.ClockMoves
import IpLayer.Lemmas.PrepareMoves
import IpLayer.Step.PrepareRan
import IpLayer.Top.RoutesRest
import IpLayer.Top.SetNow
import IpLayer.Top.WakeAfterCalls

/-! # The clock IP reads its routes at

A route has an end, so where IP sends a path depends on its clock. `RoutesAt mem ip t`: no route ends between IP's clock and
`t`. Then a next hop at IP's own clock is the one at `t`. `prepare` brings IP there, and a transport's packet written
at `t` leaves it there. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerMoves

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip next : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now t : U64}

/-- The routes that are over at IP's clock are those that are over at `t`. -/
def RoutesAt (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (t : U64) :
    Prop := ∀ view, IpReads mem ip view →
  (∀ route ∈ view.routes4, view.stored.val < route.expires_at.val ↔ t.val < route.expires_at.val) ∧
    ∀ route ∈ view.routes6, view.stored.val < route.expires_at.val ↔ t.val < route.expires_at.val

theorem RoutesAt.of_clock
    (clock : ∀ view, IpReads mem ip view → (view.routes4 = [] ∧ view.routes6 = []) ∨ view.stored = t) : RoutesAt mem ip t := by
  intro view reads
  rcases clock view reads with ⟨none4, none6⟩ | same
  · rw [none4, none6]; exact ⟨nofun, nofun⟩
  · rw [same]; exact ⟨fun _ _ => .rfl, fun _ _ => .rfl⟩

/-- So it is at any time until a route ends. -/
theorem RoutesRest.at_ {u : U64} (rest : RoutesRest mem ip u) (clock : ip.host.now.val ≤ t.val) (later : t.val ≤ u.val) :
    RoutesAt mem ip t := by
  intro view reads
  have ⟨rest4, rest6⟩ := rest view reads
  rw [reads.stored] at rest4 rest6 ⊢
  exact ⟨fun route listed => ⟨fun on => later.trans_lt (rest4 route listed on), clock.trans_lt⟩,
    fun route listed => ⟨fun on => later.trans_lt (rest6 route listed on), clock.trans_lt⟩⟩

theorem RoutesAt.select_route4 (at_ : RoutesAt mem ip t) {view : IpHostView} (reads : IpReads mem ip view) (destination : U32) :
    selectRoute4 view.tried4 destination view.stored = selectRoute4 view.tried4 destination t :=
  selectRoute4_same (fun route listed => (at_ view reads).1 route (mem_triedOrder.1 listed)) destination

theorem RoutesAt.select_route6 (at_ : RoutesAt mem ip t) {view : IpHostView} (reads : IpReads mem ip view) (destination : U128) :
    selectRoute6 view.tried6 destination view.stored = selectRoute6 view.tried6 destination t :=
  selectRoute6_same (fun route listed => (at_ view reads).2 route (mem_triedOrder.1 listed)) destination

/-- The next hop at IP's clock is the one at `t`. -/
theorem RoutesAt.next_hop4 (at_ : RoutesAt mem ip t) {view : IpHostView} (reads : IpReads mem ip view)
    (source destination : U32) (tos : U8) :
    view.nextHop4 ip.host.now source destination tos = view.nextHop4 t source destination tos := by
  unfold IpAdmissionView.nextHop4
  rw [← reads.stored, at_.select_route4 reads]

theorem RoutesAt.next_hop6 (at_ : RoutesAt mem ip t) {view : IpHostView} (reads : IpReads mem ip view) (destination : U128) :
    view.nextHop6 ip.host.now destination = view.nextHop6 t destination := by
  unfold IpAdmissionView.nextHop6
  rw [← reads.stored, at_.select_route6 reads]

theorem path_mtu_clock_moves {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (ran : Host.path_mtu_clock mem host now = ok after) : HostMoves now host after := by
  rw [IpLayerPmtu.path_mtu_clock_eq] at ran
  split at ran
  · obtain ⟨⟨_, _⟩, tick, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact (host_tick_moves tick).1
  · cases Library.ok_inj ran
    exact .refl _

/-- What `prepare` does to the host before it ends reassemblies. -/
theorem PrepareRan.settles {want : U64} {timed aged settled : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {ended : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (ran : PrepareRan mem ip now want timed aged settled ended next) :
    HostMoves (Machines.callNow now) timed settled :=
  (path_mtu_clock_moves ran.aged).trans (ran.settled.elim host_settle_owed_moves (· ▸ .refl _))

/-- The clocks of `prepare`, none ahead of the call. -/
theorem PrepareRan.clocks {want : U64} {timed aged settled : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {ended : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (laws : MemLaws mem)
    (ran : PrepareRan mem ip now want timed aged settled ended next) (behind : ip.host.now ≤ now) (small : now.val < U64.max) :
    timed.now.val ≤ next.host.now.val ∧ next.host.now.val ≤ now.val := by
  have settles := ran.settles
  rw [Machines.callNow_of_lt small] at settles
  have start : timed.now.val ≤ now.val := by
    obtain ⟨_, time⟩ | ⟨_, rfl⟩ := ran.timed
    · have value := set_now_now_val _ _ _ _ time
      rw [Machines.callNow_of_lt small, Machines.callNow_of_lt small] at value
      have : ip.host.now.val ≤ now.val := behind
      dsimp only at value; omega
    · exact behind
  have := settles.clock; have := settles.late
  rw [ran.host]
  obtain ⟨eff, eq, _, expire⟩ | ⟨rfl, _⟩ := ran.ended
  · have ends := (ip_expire_moves laws expire).host
    have := ends.clock; have := ends.late
    rw [Machines.callNow_of_lt small] at eq
    dsimp only at *
    constructor <;> omega
  · dsimp only; constructor <;> omega

theorem prepare_clock_le (laws : MemLaws mem) (behind : ip.host.now ≤ now) (small : now.val < U64.max)
    {owed : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare mem ip now = ok (owed, next)) : next.host.now
        ≤ now := by
  obtain ⟨_, _, _, _, _, ran⟩ := prepare_ran run
  exact (ran.clocks laws behind small).2

/-- Asked for a packet it owes at `now`, IP reads its routes at `now`. -/
theorem RoutesAt.prepare (laws : MemLaws mem) (behind : ip.host.now ≤ now) (small : now.val < U64.max)
    {owed : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare mem ip now = ok (owed, next)) :
    RoutesAt mem next now := by
  refine .of_clock fun view reads => ?_
  refine or_iff_not_imp_left.mpr fun some_ => ?_
  have routed : ¬ IpEffect.NoRoutes ip.host := by
    have kept := prepare_keeps_routing run
    unfold IpEffect.NoRoutes
    rw [← kept.routes4_len, ← kept.routes6_len]
    rintro ⟨none4, none6⟩
    obtain ⟨_, _, is4⟩ := reads.routes4
    obtain ⟨_, _, is6⟩ := reads.routes6
    exact some_ (by simp [is4, is6, none4, none6])
  obtain ⟨_, timed, _, settled, _, ran⟩ := prepare_ran run
  obtain ⟨_, time⟩ := ran.timed.resolve_right (routed ·.1)
  have value := set_now_now_val _ _ _ _ time
  have ⟨from_, upTo⟩ := ran.clocks laws behind small
  rw [Machines.callNow_of_lt small, Machines.callNow_of_lt small] at value
  rw [reads.stored]
  exact UScalar.eq_of_val_eq (by dsimp only at value; omega)

/-- A call at `now` that leaves the routes. -/
theorem RoutesAt.host (laws : MemLaws mem) (at_ : RoutesAt mem ip now) (moves : ClockMoves now ip.host next.host) :
    RoutesAt mem next now := by
  intro view reads
  obtain ⟨before, read⟩ := IpReads.exists laws ip
  have routes := moves.routes
  simp only [hostRoutes, Prod.mk.injEq] at routes
  obtain ⟨_, table4, is4⟩ := reads.routes4
  obtain ⟨_, table6, is6⟩ := reads.routes6
  obtain ⟨_, table4', is4'⟩ := read.routes4
  obtain ⟨_, table6', is6'⟩ := read.routes6
  rw [routes.1, table4', ok.injEq] at table4
  rw [routes.2.2.1, table6', ok.injEq] at table6
  rw [is4, is6, ← table4, ← table6, routes.2.1, routes.2.2.2, ← is4', ← is6']
  have ⟨at4, at6⟩ := at_ before read
  rw [read.stored] at at4 at6
  rw [reads.stored]
  have := moves.clock; have := moves.late
  exact ⟨fun route listed => by have := at4 route listed; omega, fun route listed => by have := at6 route listed; omega⟩

end IpLayerTop
