import StackProofs.Top.Accept.Frames
import StackProofs.Top.Accept.ProgramOf
import StackProofs.Top.Accept.DeviceClock

/-! # The whole-stack statement: the device part of `StepOf` and `CallShows.frames`, for the step of a poll

For each of the three polls, from a reached state: the run the trace theorem recorded for the call
has frames `read`, refused lengths `refused` and frames `wrote` that are the device part of
`StepOf` at the clock the interface shows after the call, and the frames that passed among the
Link events the call showed are the frames read within the receive limit the program knows, then
the frames written (`CallShows.frames`, for `more.linkEvents` the Link events the call showed). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

theorem poll_step_frames {p : PublicProfile} {before next : p.State} {m : PublicModel p}
    {timestamp : time.Instant} {answer : iface.PollResult}
    {ran : iface.InterfaceOf.poll p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, next.toTuple)}
    {start after : PublicModel p} {seen : List (PublicObservation p)}
    (reached : PublicReached p before m)
    (valid : (PublicCall.poll (p := p) (before := before) timestamp answer next ran).Valid p start after seen)
    {o : Offsets} {s : Settings} {g : Program} {r : Records} (program : ProgramOf o s before g r) :
    ∃ (read : List (List U8)) (refused : List Nat) (wrote : List (List U8)),
      (∃ clock, iface.InterfaceOf.impl.now next.ifaceState = ok clock ∧
        OnTheDevice (PublicCall.poll (p := p) (before := before) timestamp answer next ran) clock
          read refused wrote) ∧
      framesPassed (PublicObservation.links seen) =
        (read.filter (·.length ≤ g.limit.val)).map .came ++ wrote.map .went := by
  obtain ⟨rx, tx, refused, order, device⟩ := poll_device_shown reached valid.device
  exact ⟨_, _, _, device, frames_at_limit (rx := rx) valid program.limit order⟩

theorem poll_egress_step_frames {p : PublicProfile} {before next : p.State} {m : PublicModel p}
    {timestamp : time.Instant} {answer : iface.PollResult}
    {ran : iface.egress.InterfaceOf.poll_egress p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, next.toTuple)}
    {start after : PublicModel p} {seen : List (PublicObservation p)}
    (reached : PublicReached p before m)
    (valid : (PublicCall.pollEgress (p := p) (before := before) timestamp answer next ran).Valid p start after seen)
    {o : Offsets} {s : Settings} {g : Program} {r : Records} (program : ProgramOf o s before g r) :
    ∃ (read : List (List U8)) (refused : List Nat) (wrote : List (List U8)),
      (∃ clock, iface.InterfaceOf.impl.now next.ifaceState = ok clock ∧
        OnTheDevice (PublicCall.pollEgress (p := p) (before := before) timestamp answer next ran) clock
          read refused wrote) ∧
      framesPassed (PublicObservation.links seen) =
        (read.filter (·.length ≤ g.limit.val)).map .came ++ wrote.map .went := by
  obtain ⟨tx, refused, order, device⟩ := poll_egress_device_shown reached valid.device
  exact ⟨_, _, _, device, frames_at_limit (rx := []) valid program.limit (by rw [order]; rfl)⟩

theorem poll_one_step_frames {p : PublicProfile} {before next : p.State} {m : PublicModel p}
    {timestamp : time.Instant} {answer : iface.PollIngressSingleResult}
    {ran : iface.ingress.InterfaceOf.poll_ingress_single p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, next.toTuple)}
    {start after : PublicModel p} {seen : List (PublicObservation p)}
    (reached : PublicReached p before m)
    (valid : (PublicCall.pollIngressSingle (p := p) (before := before) timestamp answer next ran).Valid p start after seen)
    {o : Offsets} {s : Settings} {g : Program} {r : Records} (program : ProgramOf o s before g r) :
    ∃ (read : List (List U8)) (refused : List Nat) (wrote : List (List U8)),
      (∃ clock, iface.InterfaceOf.impl.now next.ifaceState = ok clock ∧
        OnTheDevice (PublicCall.pollIngressSingle (p := p) (before := before) timestamp answer next ran) clock
          read refused wrote) ∧
      framesPassed (PublicObservation.links seen) =
        (read.filter (·.length ≤ g.limit.val)).map .came ++ wrote.map .went := by
  obtain ⟨frame, order, device⟩ := poll_one_device_shown reached valid.device
  exact ⟨_, _, _, device, frames_at_limit (rx := frame.toList) valid program.limit (tx := []) (by rw [order]; simp only [List.map_nil, List.append_nil])⟩

#print axioms poll_step_frames
#print axioms poll_egress_step_frames
#print axioms poll_one_step_frames

end StackAccept
