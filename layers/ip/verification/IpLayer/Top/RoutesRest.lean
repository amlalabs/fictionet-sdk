import IpLayer.Top.RecordHop6
import IpLayer.Top.RouteEnds
import IpLayer.Top.Wake

/-! # Until when IP's static routes stay

`RoutesRest mem ip u`: no static route ends after IP's clock and by `u`. Then the next hop of a path at `u` is the
one it has from IP's clock on. IP's wake is before the first end, and `route_ends` says whether a packet takes the clock
past it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip next : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now t u : U64}

def RoutesRest (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (u : U64) :
    Prop := ∀ view, IpReads mem ip view →
  (∀ route ∈ view.routes4, view.stored.val < route.expires_at.val → u.val < route.expires_at.val) ∧
    ∀ route ∈ view.routes6, view.stored.val < route.expires_at.val → u.val < route.expires_at.val

/-- Before IP's wake. -/
theorem RoutesRest.of_wake {wake : U64}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem ip = ok wake)
    (early : u.val < wake.val) : RoutesRest mem ip u := by
  intro view reads
  obtain ⟨_, read4, is4⟩ := reads.routes4
  obtain ⟨_, read6, is6⟩ := reads.routes6
  rw [is4, is6, reads.stored]
  exact ⟨fun _ route after => early.trans_le (wake_before_route_end mem read4 read6 run (.inl ⟨_, route, rfl⟩) after),
    fun _ route after => early.trans_le (wake_before_route_end mem read4 read6 run (.inr ⟨_, route, rfl⟩) after)⟩

/-- What keeps the routes and the clock. -/
theorem RoutesRest.kept (kept : Keeps IpHostView.Routed mem ip next) (clock : next.host.now = ip.host.now)
    (rest : RoutesRest mem next u) : RoutesRest mem ip u := by
  intro view reads
  obtain ⟨after, read, routed⟩ := kept view reads
  have rests := rest after read
  rwa [congrArg IpAdmissionView.routes4 (show after.toIpAdmissionView = _ from routed),
    congrArg IpAdmissionView.routes6 (show after.toIpAdmissionView = _ from routed), read.stored, clock, ← reads.stored] at rests

/-- A packet that takes the clock past no end. -/
theorem RoutesRest.back (goes : Ip.route_ends mem ip now = ok false)
    (kept : Keeps IpHostView.Routed mem ip next) (late : next.host.now.val ≤ max ip.host.now.val now.val)
    (small : u.val < U64.max) (rest : RoutesRest mem next u) : RoutesRest mem ip u := by
  intro view reads
  obtain ⟨after, read, routed⟩ := kept view reads
  have ⟨rest4, rest6⟩ := rest after read
  rw [congrArg IpAdmissionView.routes4 (show after.toIpAdmissionView = _ from routed), read.stored] at rest4
  rw [congrArg IpAdmissionView.routes6 (show after.toIpAdmissionView = _ from routed), read.stored] at rest6
  obtain ⟨table4, read4, is4⟩ := reads.routes4
  obtain ⟨table6, read6, is6⟩ := reads.routes6
  have stays {ends : U64} (listed : ends.val ∈ IpEffect.routeEnds ip.host table4 table6) (after : view.stored.val < ends.val)
      (rest : next.host.now.val < ends.val → u.val < ends.val) : u.val < ends.val := by
    have later := route_ends_no read4 read6 goes listed (reads.stored ▸ after)
    rw [Machines.callNow_val] at later
    rw [reads.stored] at after
    have : ends.val ≤ U64.max := by scalar_tac
    by_cases last : now.val < U64.max
    · exact rest (by omega)
    · omega
  exact ⟨fun route listed after => stays (List.mem_append_left _ (List.mem_map_of_mem (is4 ▸ listed))) after (rest4 route listed),
    fun route listed after => stays (List.mem_append_right _ (List.mem_map_of_mem (is6 ▸ listed))) after (rest6 route listed)⟩

/-- A path keeps its next hop from a time not before IP's clock until `u`. -/
theorem RoutesRest.next_hop4 (rest : RoutesRest mem ip u) {view : IpHostView} (reads : IpReads mem ip view)
    (clock : ip.host.now.val ≤ t.val) (later : t.val ≤ u.val) (source destination : U32) (tos : U8) :
    view.nextHop4 u source destination tos = view.nextHop4 t source destination tos := by
  have ⟨rest4, _⟩ := rest view reads
  rw [reads.stored] at rest4
  have same : selectRoute4 view.routes4 destination u = selectRoute4 view.routes4 destination t := by
    refine congrArg (Option.map Prod.snd) (List.foldl_ext _ _ _ fun _ route listed => ?_)
    have : route4MatchesAt u destination route = route4MatchesAt t destination route := by
      unfold route4MatchesAt
      rw [decide_eq_decide.mpr ⟨later.trans_lt, fun on => rest4 route listed (clock.trans_lt on)⟩]
    unfold selectRoute4Step
    rw [this]
  unfold IpAdmissionView.nextHop4
  rw [same]

theorem RoutesRest.next_hop6 (rest : RoutesRest mem ip u) {view : IpHostView} (reads : IpReads mem ip view)
    (clock : ip.host.now.val ≤ t.val) (later : t.val ≤ u.val) (destination : U128) :
    view.nextHop6 u destination = view.nextHop6 t destination := by
  have ⟨_, rest6⟩ := rest view reads
  rw [reads.stored] at rest6
  have same : selectRoute6 view.routes6 destination u = selectRoute6 view.routes6 destination t := by
    refine congrArg (Option.map Prod.snd) (List.foldl_ext _ _ _ fun _ route listed => ?_)
    have : route6MatchesAt u destination route = route6MatchesAt t destination route := by
      unfold route6MatchesAt
      rw [decide_eq_decide.mpr ⟨later.trans_lt, fun on => rest6 route listed (clock.trans_lt on)⟩]
    unfold selectRoute6Step
    rw [this]
  unfold IpAdmissionView.nextHop6
  rw [same]

#print axioms RoutesRest.of_wake
#print axioms RoutesRest.kept
#print axioms RoutesRest.back
#print axioms RoutesRest.next_hop4
#print axioms RoutesRest.next_hop6

end IpLayerTop
