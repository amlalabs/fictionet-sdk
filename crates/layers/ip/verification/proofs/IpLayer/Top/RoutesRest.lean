import IpLayer.Top.RecordHop6
import IpLayer.Top.Wake

/-! # Until when IP's static routes stay

`RoutesRest mem ip u`: no static route ends after IP's clock and by `u`. Then the next hop of a path at `u` is the
one it has from IP's clock on. IP's wake is before the first end. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {t u : U64}

def RoutesRest (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (u : U64) :
    Prop := ∀ view, IpReads mem ip view →
  (∀ route ∈ view.routes4, view.stored.val < route.expires_at.val → u.val < route.expires_at.val) ∧
    ∀ route ∈ view.routes6, view.stored.val < route.expires_at.val → u.val < route.expires_at.val

/-- Before IP's wake. -/
theorem RoutesRest.of_wake {wake : U64}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wake mem ip = ok wake)
    (early : u.val < wake.val) : RoutesRest mem ip u := by
  intro view reads
  obtain ⟨_, read4, is4⟩ := reads.routes4
  obtain ⟨_, read6, is6⟩ := reads.routes6
  rw [is4, is6, reads.stored]
  exact ⟨fun _ route after => early.trans_le (wake_before_route_end mem read4 read6 run (.inl ⟨_, route, rfl⟩) after),
    fun _ route after => early.trans_le (wake_before_route_end mem read4 read6 run (.inr ⟨_, route, rfl⟩) after)⟩

/-- The same IPv4 route is chosen at two times when the same ones are over. -/
theorem selectRoute4_same {table : List routes.Route4}
    (same : ∀ route ∈ table, t.val < route.expires_at.val ↔ u.val < route.expires_at.val) (destination : U32) :
    selectRoute4 table destination t = selectRoute4 table destination u := by
  refine congrArg (Option.map Prod.snd) (List.foldl_ext _ _ _ fun _ route listed => ?_)
  unfold selectRoute4Step route4MatchesAt
  rw [decide_eq_decide.mpr (same route listed)]

theorem selectRoute6_same {table : List routes.Route6}
    (same : ∀ route ∈ table, t.val < route.expires_at.val ↔ u.val < route.expires_at.val) (destination : U128) :
    selectRoute6 table destination t = selectRoute6 table destination u := by
  refine congrArg (Option.map Prod.snd) (List.foldl_ext _ _ _ fun _ route listed => ?_)
  unfold selectRoute6Step route6MatchesAt
  rw [decide_eq_decide.mpr (same route listed)]

theorem RoutesRest.select_route4 (rest : RoutesRest mem ip u) {view : IpHostView} (reads : IpReads mem ip view)
    (clock : ip.host.now.val ≤ t.val) (later : t.val ≤ u.val) (destination : U32) :
    selectRoute4 view.tried4 destination u = selectRoute4 view.tried4 destination t := by
  have ⟨rest4, _⟩ := rest view reads
  rw [reads.stored] at rest4
  exact selectRoute4_same
    (fun route listed => ⟨later.trans_lt, fun on => rest4 route (mem_triedOrder.1 listed) (clock.trans_lt on)⟩) destination

/-- A path keeps its next hop from a time not before IP's clock until `u`. -/
theorem RoutesRest.next_hop4 (rest : RoutesRest mem ip u) {view : IpHostView} (reads : IpReads mem ip view)
    (clock : ip.host.now.val ≤ t.val) (later : t.val ≤ u.val) (source destination : U32) (tos : U8) :
    view.nextHop4 u source destination tos = view.nextHop4 t source destination tos := by
  unfold IpAdmissionView.nextHop4
  rw [rest.select_route4 reads clock later destination]

/-- Until IP's wake, the routes admit the same IPv4 source through any-IP and pick the same hop. -/
theorem RoutesRest.taking4 (rest : RoutesRest mem ip u) {view : IpHostView} (reads : IpReads mem ip view)
    (clock : ip.host.now.val ≤ t.val) (later : t.val ≤ u.val) (source destination : U32) (tos : U8) :
    let before := { view.toIpAdmissionView with stored := t }
    let after := { view.toIpAdmissionView with stored := u }
    after.takes4 source = before.takes4 source ∧
      after.nextHop4 u source destination tos = before.nextHop4 t source destination tos := by
  dsimp only
  have takes : ({ view.toIpAdmissionView with stored := u } : IpAdmissionView).takes4 source =
      ({ view.toIpAdmissionView with stored := t } : IpAdmissionView).takes4 source := by
    unfold IpAdmissionView.takes4
    rw [rest.select_route4 reads clock later source]
    rfl
  refine ⟨takes, ?_⟩
  unfold IpAdmissionView.nextHop4
  rw [takes, rest.select_route4 reads clock later destination]

theorem RoutesRest.select_route6 (rest : RoutesRest mem ip u) {view : IpHostView} (reads : IpReads mem ip view)
    (clock : ip.host.now.val ≤ t.val) (later : t.val ≤ u.val) (destination : U128) :
    selectRoute6 view.tried6 destination u = selectRoute6 view.tried6 destination t := by
  have ⟨_, rest6⟩ := rest view reads
  rw [reads.stored] at rest6
  exact selectRoute6_same
    (fun route listed => ⟨later.trans_lt, fun on => rest6 route (mem_triedOrder.1 listed) (clock.trans_lt on)⟩) destination

theorem RoutesRest.next_hop6 (rest : RoutesRest mem ip u) {view : IpHostView} (reads : IpReads mem ip view)
    (clock : ip.host.now.val ≤ t.val) (later : t.val ≤ u.val) (destination : U128) :
    view.nextHop6 u destination = view.nextHop6 t destination := by
  unfold IpAdmissionView.nextHop6
  rw [rest.select_route6 reads clock later]

#print axioms RoutesRest.of_wake
#print axioms RoutesRest.next_hop4
#print axioms RoutesRest.next_hop6

end IpLayerTop
