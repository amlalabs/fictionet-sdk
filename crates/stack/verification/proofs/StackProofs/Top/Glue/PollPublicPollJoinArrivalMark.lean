import StackProofs.Top.Glue.PollPublicPollJoinState

/-! # The arrival bit of the sockets is read by no layer

A native step may set or clear it; what holds between two native calls of a poll
holds again with it changed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {T : PollClock} {told : Prop}

/-- What the sockets heard of arrivals is read by no layer. -/
theorem PublicPollAt.arrivalMark {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m) (mark : Bool) :
    PublicPollAt p (state.withSockets { state.sockets with arrived_changed := mark }) m :=
  at_.of_same_link rfl rfl rfl at_.lower at_.tcp ⟨⟨at_.udp.carrier.rows, at_.udp.carrier.table, at_.udp.carrier.eligible,
    at_.udp.carrier.aligned⟩, at_.udp.aligned, at_.udp.ledger, at_.udp.rooms, at_.udp.queues, at_.udp.order⟩ at_.crossed at_.synced

/-- A step that ends with the arrival bit changed ran as the same step, told by something else than the marks. -/
theorem PublicPollRan.arrivalMark {before after : p.State} {m : PublicModel p}
    {device : List (PublicDeviceEvent p.D) → Prop} {extra : PublicModel p → Prop}
    (ran : PublicPollRan (T := T) (told := told) p before after m device extra) (mark : Bool) :
    PublicPollRan (T := T) (told := told) p before
      (after.withSockets { after.sockets with arrived_changed := mark }) m device extra
      := by
  obtain ⟨next, seen, follows, events, frames, bypass, read, over, limit, quiet, timed, at_, kept⟩ := ran
  exact ⟨next, seen, follows, events, frames, bypass, read, over, limit,
    ⟨{ quiet.toPublicPollQuiet with }, quiet.tcpReports, quiet.udpErrors, quiet.placed, quiet.stood⟩, { timed with },
    at_.arrivalMark mark, kept⟩

#print axioms PublicPollAt.arrivalMark
#print axioms PublicPollRan.arrivalMark

end StackGlue.Poll
