import StackProofs.Top.Accept.ClockedOfStands
import StackProofs.Top.Accept.DialsBefore
import StackProofs.Top.Accept.FinalClock
import StackProofs.Top.Accept.QuietSends
import TcpLayer.Top.Calls.WaitDated

/-! # Every call keeps what a dial sent no older than the dial

TCP's events of a poll have its time (`CallRan.tcpOnClock`), which is no earlier than any dial before it. Another call sends
only the reset of an ABORT (`PublicCall.Saw.onlyAborts`), and then the dial is off the ledger
(`DialsNotLeft`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g told : Program} {r : Records} {step : Step}

theorem CallRan.dialsTimed (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (timed : DialsTimed g r)
    (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (notLeft : DialsNotLeft told (r.and (recordsSeen seen items))) (tcpNow : Nat) :
    DialsTimed (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  intro d (dialled : d ∈ told.dials)
  have clock := (StackAcceptJoin.clocked_of_stands c.stood.with_.standsAt call c.ran.shown).after
  have by_ : d.now ≤ step.now := (tells.dials.2.2.2 d dialled).elim (fun old => (timed d old).1.trans clock) (·.2.2.1.le)
  refine ⟨by_, fun x inside e is starts => ?_⟩
  have entry := inside
  rw [recordOf_and] at inside
  rcases List.mem_append.mp inside with past | now
  · have old := (dial_was_or_new c.stood.with_.reached c.there c.ordered.valid.follows c.stood.with_.records tells
      dialled).resolve_right fun ⟨_, _, none_⟩ => by rw [none_] at past; cases past
    exact (timed d old).2 x past e is starts
  cases polled : call.isPoll with
  | false =>
    obtain ⟨y, t, there, aborted⟩ := (c.saw.onlyAborts polled).aborted (Uniq.mem_subLog now)
      (by rw [is]; cases e <;> first | rfl | exact starts.elim)
    refine (notLeft d dialled y ?_ (aborted ▸ .inr (.inr (.inl rfl)))).elim
    rw [recordOf_and]
    exact List.mem_append_right _ (TcpTop.mem_subLog_of_entry there)
  | true =>
    obtain ⟨ev, there, t, time, le⟩ := TcpTop.wait_dated c.there.tcp.1 c.ordered.valid.follows.tcpLog now is starts
    have at_ := c.tcpOnClock.at _ there t time
    rw [c.ran.shown.said, StackAcceptJoin.polls_shownBy, polled, ite_eq_left rfl] at at_
    have := msOf_mono by_
    omega

#print axioms CallRan.dialsTimed

end StackAccept
