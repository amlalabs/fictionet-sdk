import StackProofs.Top.Accept.ClockedOfStands
import StackProofs.Top.Accept.FinalClock
import TcpLayer.Top.Calls.SentPair
import StackProofs.Top.Accept.LastNow
import StackProofs.Top.Accept.SentInFrame
import StackProofs.Top.Accept.TcpAtRest

/-! # A recorded SYN and the clock of the poll that wrote its frame -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project TcpSettleEv)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

/-- A segment that went has the poll's time, rounded as TCP reads it. -/
theorem CallRan.went_at (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    {nm : Nat} {pair : Lookup.Pair Address} {x : Tagged fictionet_interface_datagrams.IcmpMessage} {tx : Tx} {more : SendMore}
    (entry : .conn nm x ∈ toHostLog (project (PublicObservation.tcpSteps seen)))
    (sent : x.ev = .entry (.sent tx more)) (ends : x.pair = some pair) :
    (∃ request octets, UnitOf pair request octets tx.bytes ∧
        UnitWent s.medium step.wrote (PublicObservation.ipSteps seen) request octets ∧ tx.t = msOf step.now) ∨
      Withheld nm pair tx (PublicObservation.tcpSteps seen) := by
  rcases went_of_sent_event c.stood.with_.reached c.there c.saw c.ordered c.ran entry sent ends with
    ⟨event, up, _, _, unit, went⟩ | back
  · have before := c.stood.tcp_clock
    have grows := last_now_grows c.stood.with_.reached call
    have maxTime : after.ifaceState.stack.last_now.val = msOf step.now :=
      (last_now_eq_msOf c.there.lower.maxTime c.there.lower.timeRead).trans
        (congrArg msOf c.ran.shown.clock_after.symm)
    have stamp := c.tcpOnClock.at
    rw [c.ran.shown.said, setsTcpClock_shownBy, up, ite_eq_left rfl, c.tcpRules_eq,
      c.stood.with_.records.tcpLog, TcpTop.latest_eq_host_clock c.stood.with_.reached.tcp.1,
      Nat.max_eq_left (maxTime ▸ before.trans grows)] at stamp
    have exactTime : tx.t = msOf step.now := stamp _ event _ (by
      change CallsEv.time (.host (.conn nm x)) = some tx.t
      simp [CallsEv.time, HostEv.time, sent, Ev.time, Entry.time])
    exact .inl ⟨_, _, unit, c.stood.with_.holds.medium ▸ went, exactTime⟩
  · exact .inr back

/-- Adding a call records its frames in order and dates its transmitted segments. -/
theorem CallRan.frameClocksAfter (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    {told : Program} (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step) :
    DialFrameClocks s.medium
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) (CallRan.tcpNow g step))
      (r.and (recordsSeen seen items)) := by
  let kept := c.stood.frameClocks
  have time := (clocked_of_stands c.stood.with_.standsAt call c.ran.shown).after
  have frames : (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items)
      (CallRan.tcpNow g step)).sent = g.sent ++ step.wrote.map (step.now, ·) :=
    congrArg (· ++ _) tells.dials.2.1
  constructor
  · rw [frames, List.pairwise_append, List.pairwise_map]
    have same (frames : List (List U8)) : frames.Pairwise (fun _ _ => step.now ≤ step.now) := by
      induction frames with
      | nil => exact .nil
      | cons _ _ ih => exact .cons (fun _ _ => le_rfl) ih
    refine ⟨kept.ordered, same _, fun a old b new => ?_⟩
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp new
      exact (kept.before a old).trans time
  · intro frame there
    rw [frames] at there
    rcases List.mem_append.mp there with old | new
    · exact (kept.before frame old).trans time
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp new
      exact le_rfl
  · intro d dialled x inside tx more sent
    have valid := c.ordered.valid.follows
    have was := dial_was_or_new c.stood.with_.reached c.there valid c.stood.with_.records tells dialled
    have early : d.sent ≤ g.sent.length := was.elim (fun here => (c.stood.with_.dials.each d here).sent) (·.2.1.le)
    rw [frames, List.drop_append_of_le_length early]
    have entry := Uniq.mem_subLog inside
    rw [recordOf_and] at inside
    rcases List.mem_append.mp inside with old | now
    · have prior := was.resolve_right fun ⟨_, _, none_⟩ => by rw [none_] at old; cases old
      rcases kept.sent d prior x old tx more sent with
        ⟨frame, wrote, request, octets, unit, carries, at_⟩ | ⟨clock, request, octets, packet, went, rest⟩ | back
      · exact .inl ⟨frame, List.mem_append_left _ wrote, request, octets, unit, carries, at_⟩
      · exact .inr (.inl ⟨clock, request, octets, packet, went.mono (List.subset_append_left ..), rest⟩)
      · exact .inr (.inr (back.mono (List.subset_append_left ..)))
    · have syns := c.stood.with_.syns.step c.stood.with_.dials c.stood.with_.records c.stood.with_.holds.medium
        c.saw c.ordered c.ran tells (CallRan.tcpNow g step)
      obtain ⟨_, later, split, quiet, -⟩ := syns d dialled
      obtain ⟨_, _, _, _, opened⟩ := quiet.opened
      have rel := c.there.tcp.1
      rw [valid.tcpLog, ← c.stood.with_.records.tcpLog] at rel
      have onRecord := List.mem_append_left (toHostLog (project later)) opened
      rw [← toHostLog_append, ← TcpLayerTopJoin.project_append, ← split] at onRecord
      rcases c.went_at (Uniq.mem_subLog now) sent (TcpTop.sent_pair rel onRecord entry sent) with
        ⟨request, octets, unit, ⟨wrote, carries⟩ | ⟨went, carries⟩, at_⟩ | back
      · exact .inl ⟨(step.now, _), List.mem_append_right _ (List.mem_map_of_mem wrote),
          request, octets, unit, carries, at_⟩
      · have by_ := c.stood.with_.dated.after tells time d dialled
        obtain ⟨_, _, _, among, -⟩ := id went
        exact .inr (.inl ⟨_, request, octets, _, went.mono (List.subset_append_right ..), unit, carries,
          at_.trans (c.ipTimes _ among _ rfl).symm, at_ ▸ msOf_mono by_⟩)
      · exact .inr (.inr (back.mono (List.subset_append_right ..)))

#print axioms CallRan.went_at

end StackAccept
