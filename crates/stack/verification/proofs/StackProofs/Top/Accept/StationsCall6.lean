import StackProofs.Top.Accept.RowWrote
import StackProofs.Top.Accept.StationsOwn6
import StackProofs.Top.Accept.StationsRouters6
import StackProofs.Top.Accept.StationsTransport6
import StackProofs.Top.Accept.TurnsCalm

/-! # The stations of the IPv6 frames of a call

Of the frames of IPv6 with UDP or TCP that a call writes, none is of a lower step (`PublicReached.lower_neither6`), and a step of
a transport sends its frame to the right station (`TransportFrame.station6`): `CallRan.stationsRight6`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next at_ : PublicModel p} {seen part : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

/-- No time on IP's record after a first part of the call is later than the call. -/
private theorem CallRan.ip_latest_in (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (within : part <+: seen) (follows : m.Follows part at_) : (ipRules s).latest at_.ipLog ≤ msOf step.now := by
  obtain ⟨_, rfl⟩ := within
  have times := c.ipTimesAfter
  rw [c.stood.with_.records.ipLog, PublicObservation.ipSteps, List.filterMap_append, ← List.append_assoc] at times
  rw [follows.ipLog]
  exact (latest_append .. ▸ le_max_left ..).trans times.latest

/-- **`CallShows.stations6`** -/
theorem CallRan.stationsRight6 (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    StationsRight6 s g r (recordsSeen seen items) step := by
  intro ethernet sent _ _ wrote ipv6 upper _ dst _ v6 _ to_ _
  obtain ⟨_, a, row, b, _, _, _, listed, steps, rfl, by_wrote, rfl, -⟩ := c.row_wrote wrote
  have inside : row ∈ a ++ row :: b := by simp
  obtain ⟨stands, part, _, within, follows, -⟩ := rows_stand steps row inside
  have first := (List.prefix_append ..).trans within
  have medium : row.before.base.medium = .Ethernet := by
    rw [follows.base, ← c.stood.with_.holds.medium]; exact ethernet
  rcases by_wrote.lower_or_turn with ⟨turn, _, kind, made⟩ | ⟨turn, kind⟩
  · have states : row.step.kind.states = some turn := by rw [kind]; rfl
    have starts := listed.turn_starts (List.mem_map_of_mem inside) states
    obtain ⟨_, at_⟩ := stands.starts turn states
    have neither := at_.lower_neither6 (at_.lower.medium.trans medium)
      ((congrArg (·.2.1) starts.apart).trans starts.settled) (by simp [ipCallsWriting, IpOp.writes_of_frames by_wrote.1]) made ipv6
    exact (upper.elim neither.1 neither.2).elim
  have states := IpStepKind.states_of_turn kind
  obtain ⟨_, _, _, _, -, ⟨-, number⟩, frame⟩ := stands.frame kind by_wrote
  obtain ⟨_, at_⟩ := stands.starts turn states
  obtain ⟨-, clock, link, -⟩ := stands.transport turn kind
  have starts := listed.turn_starts (List.mem_map_of_mem inside) states
  obtain ⟨is, soon⟩ := c.now_at starts at_
  rw [row.before.base.linkRel, medium] at link
  have ticks : turn.iface.stack.last_now.val = msOf step.now := by rw [msOf, Nat.min_eq_left soon.le, is]
  have early : turn.iface.stack.last_now.val < U64.max := by omega
  have latest := c.ip_latest_in first follows
  rw [ipRules_code, c.stood.with_.holds.ip, ← follows.base] at latest
  have calm := listed.calm c.stood.with_.reached _ (List.mem_map_of_mem inside) turn states (by rw [← follows.base]; exact medium)
  rw [← follows.base] at calm
  exact frame.station6 at_ ((congrArg (·.2.1) starts.apart).trans starts.settled) (at_.lower.medium.trans medium) link
    (follows.base ▸ c.stood.routers.bound) (ticks ▸ latest) early is
    (fun some_ => (clock.1 some_).trans (callTime_eq_val_of_lt_max early))
    (by rw [c.ran.shown.addressing_eq, show turn.iface.cx = after.ifaceState.cx from congrArg (·.1) starts.apart])
    (c.routes_kept (c.is_poll (by simp [wrote])) starts).symm c.stood.with_.settings.given.routers
    (fun _ there => c.stood.stations.named.came_inside c.ordered c.ran c.stood.with_.settings.limit first follows there) (number.imp_left And.left)
    (fun _ silent => c.failed6 ethernet first follows silent _)
    (fun six _ last => by
      simp only [configuredLinkLogRelForMedium, six, ↓reduceIte] at link
      exact c.listed6 first follows link.1 (calm six).any_limit early ticks last) ipv6 v6 to_

#print axioms CallRan.stationsRight6

end StackAccept
