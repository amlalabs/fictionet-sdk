import StackProofs.Top.Accept.FinalDone
import StackProofs.Top.Accept.RecordHops4
import StackProofs.Top.Accept.ResetSource
import StackProofs.Top.Accept.SegmentInFrame
import StackProofs.Top.Accept.SegmentsCount
import StackProofs.Top.Accept.SynPassesReset
import StackProofs.Top.Accept.SynsApart
import StackProofs.Top.Accept.TcpAtRest
import StackProofs.Top.Accept.TurnTime
import StackProofs.Top.Accept.WroteStep
import StackProofs.Top.Glue.PathsWaitKept
import StackProofs.Top.Glue.TcpStepsAt

/-! # Every call keeps that a SYN passes no reset of its pair that goes by the same next hop

A step of TCP that wrote a segment started where the layers below had put off all that the segment passed. No segment between
the ends of one that was put off can stay inside the host, so this one left in a frame. And they put off a reset only for want of
the link address of its hop. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin
open StackGlue.Poll StackAcceptJoin

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {s : Settings} {r : Records}

/-- Only a segment that IP took passes one. -/
private theorem PassesApart.of_wrote {o : Offsets} {m : PublicModel p} {done : List TcpSettleEv} {e : CallsEv Msg}
    (apart : Wrote m (.base e) → PassesApart o s r done e) : PassesApart o s r done e := by
  unfold PassesApart SynPasses at *
  split
  · exact fun syn pair owed its state reply inside same d handed =>
      apart ⟨List.ne_nil_of_mem handed, rfl⟩ syn pair owed its state reply inside same d handed
  · exact fun owed before after state split others earlier inside d handed =>
      apart ⟨List.ne_nil_of_mem handed, rfl⟩ owed before after state split others earlier inside d handed
  · trivial

/-- **A segment of a step of TCP** passed only what the layers below had put off where the step started. -/
private theorem step_apart {n : Nat} {state : p.State} {m : PublicModel p} {row : PublicStepRow p} {turn : p.TransportTurn}
    {during rest : List (PublicObservation p)} {inside after : List TcpSettleEv} {e : CallsEv Msg}
    (stands : row.Stands) (kind : row.step.kind = .tcp turn) (gave : ipCallsUnits row.step.calls ≠ [])
    (saw : row.before.Follows during row.after) (then_ : row.after.Follows rest m)
    (at_ : PublicObservation.tcpSteps during = inside ++ .base e :: after) (wrote : Wrote row.before (.base e))
    (held : PathsWait p turn.iface.stack turn.sockets) (routes : IpRoutesNow turn.iface.stack)
    (clock : turn.sockets.tcp.host.clock.val ≤ turn.iface.stack.last_now.val)
    (reached : PublicReached p state m) (holds : HoldsSettings s m) (records : RecordsOf n m r) (lower : LowerKept s r)
    (opens : OpensLocal r) (commits : CommitsNonZero6 m) :
    PassesApart codeOffsets s r (row.before.tcpLog ++ inside) e := by
  obtain ⟨_, started⟩ := stands.starts turn (by rw [kind]; rfl)
  obtain ⟨-, -, link, _, ended⟩ := stands.transport turn (by rw [kind]; rfl)
  obtain ⟨some_, among⟩ := List.exists_mem_of_ne_nil _ gave
  obtain ⟨es, grown, syns⟩ := (stands.gave turn kind some_ among).syns
  obtain rfl := List.append_cancel_left (saw.tcpLog.symm.trans grown)
  have now {u : U64} (since : callTime turn.iface.stack.last_now ≤ u.val) (past : u.val ≤ turn.iface.stack.last_now.val) :
      u = turn.iface.stack.last_now := by
    have : turn.iface.stack.last_now.val < U64.max / 2 := PublicPollAt.clock_early started
    exact UScalar.eq_of_val_eq (by unfold callTime at since; omega)
  have cut : m.tcpLog = (row.before.tcpLog ++ inside) ++ .base e :: (after ++ PublicObservation.tcpSteps rest) := by
    rw [then_.tcpLog, grown, at_]; simp
  refine (syns _ _ _ at_).imp fun owed owes reply member put d handed_ same => ?_
  -- What the segment passed was put off at the clock of the stack.
  obtain ⟨_, first, ⟨u, rfl, past, since, waits⟩, local_, remote, service⟩ :=
    put (Q := fun t who network tos => ∃ u : U64, u.val = t ∧ u.val ≤ turn.iface.stack.last_now.val ∧
      WaitsNow turn.iface.stack u who network tos) fun t => by
        rcases le_or_gt t turn.iface.stack.last_now.val with past | late
        · obtain ⟨u, rfl⟩ : ∃ u : U64, u.val = t := ⟨U64.ofNat t (by scalar_tac), by simp⟩
          exact TcpTop.PutOffOnly.at_mtu.mpr ((held u past).weaker fun _ _ _ waits => ⟨u, rfl, past, waits⟩)
        · exact (TcpTop.PutOffOnly.at_mtu.mpr (held _ le_rfl)).past_clock p.storage.tcpLayer started.tcp.1 (clock.trans_lt late)
  obtain rfl := now since past
  obtain ⟨-, waits⟩ := waits rfl
  obtain ⟨request, asks, lacks⟩ := waits.lacks ⟨link, started.ipRel.1, started.ipRel.2⟩ routes
  obtain ⟨from_, to_, protocol, bare, tos⟩ := asks.fields
  -- It is a unit that TCP gave IP in the step.
  obtain ⟨unit, given, reads⟩ : ∃ unit ∈ ipCallsUnits row.step.calls, tcpReadingWithSettle.down (.unit unit.1 unit.2) d := by
    obtain ⟨rq, octets, there, reads⟩ := wrote.unit started ended saw (at_ ▸ List.mem_append_right _ List.mem_cons_self) handed_
    have units := stands.tcp turn (by rw [kind]; rfl)
    simp only [saw.tcpEvents, writtenUnitsDown_append, kind, List.append_cancel_left_eq] at units
    exact ⟨(rq, octets), units ▸ mem_writtenUnits.mpr there, reads⟩
  obtain ⟨its, there, six⟩ : tcpToAddr unit.1.source = (between d).1 ∧ tcpToAddr unit.1.destination = (between d).2 ∧
      unit.1.protocol = 6#u8 := by
    rcases d with ⟨_, _, _ | _⟩ | _ <;> first | exact reads.elim | exact ⟨reads.1, reads.2.1, reads.2.2.1⟩
  rw [same] at its there
  have source := tcpToAddr_inj (from_.trans (local_.symm.trans its.symm))
  have destination := tcpToAddr_inj (to_.trans (remote.symm.trans there.symm))
  obtain ⟨home, _, headed⟩ | ⟨alone, es, ipGrown, sends⟩ := (stands.gave turn kind unit given).sent
  · have apart := (waits.out started.ipRel.1 routes).apart asks.ends
    rw [source, destination] at apart
    exact (apart.no_header (outside := ok .Later) (six.trans tcp_protocol_number.symm) (.stays headed home)).elim
  -- One that left in a frame is all that the step handed down.
  have none_ : inside.flatMap row.before.tcpRules.down = [] := by
    have one := (started.crossed.tcp.step (saw.base ▸ grown ▸ alone ▸ ended.crossed.tcp)).2.2.2.length_eq
    have some_ := List.length_pos_of_mem handed_
    rw [at_, List.flatMap_append, List.flatMap_cons, List.length_append, List.length_append] at one
    change 1 = (inside.flatMap row.before.tcpRules.down).length + (e.down.length + _) at one
    exact List.eq_nil_of_length_eq_zero (by omega)
  replace holds : HoldsSettings s row.before := holds.of_base (then_.base.trans saw.base).symm
  obtain ⟨sent, age, frame, rfl, frames, above, quiet, -, run, parts⟩ :=
    hops_apart sends lacks holds started.covered (fun _ => started.leaves_no_route)
      (fun _ logged => no_failure_told lower (by rw [records.ipLog, then_.ipLog, ipGrown]; simp [logged]))
      source destination (protocol.trans six.symm) bare fun a is => source_specified (by
        rw [← is, its, show wireOf reply.way.1 = (endsOf reply).1 by cases reply <;> rfl]
        exact owed_source reached opens commits records.tcpLog cut owes (List.mem_append_left _ member))
  refine ⟨row.before.ipLog, sent, age :: PublicObservation.ipSteps rest, frame, ?_, ?_, ?_, frames, run, fun st go => ?_⟩
  · rw [records.ipLog, then_.ipLog, ipGrown]; simp
  · rw [segments_counted started.crossed holds.ip, List.flatMap_append,
      show inside.flatMap (tcpRules codeOffsets s).down = [] from none_, List.append_nil]
    rfl
  · simp [segmentsIn, above, six, RfcFormIpReading.ipSendOf]
  · have serves : serviceOf reply = request.tos.val := by rw [tos, service]; cases reply <;> rfl
    exact serves ▸ parts st go

/-- **Every call keeps it.** -/
theorem CallRan.synsApart {n : Nat} {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)}
    {items : List UdpItem} {g : Program} {step : Step} (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (opens : OpensLocal (r.and (recordsSeen seen items))) (commits : CommitsNonZero6 next) :
    SynsApart codeOffsets s (r.and (recordsSeen seen items)) := by
  intro done e later split
  have stood := c.stood
  have reached := stood.with_.reached
  rcases split_cons split with ⟨_, old⟩ | ⟨done, rfl, new⟩
  · exact (stood.synsApart _ _ _ old).imp fun _ _ _ _ apart d handed same => (apart d handed same).grows
  refine .of_wrote (m := m) fun wrote => ?_
  obtain ⟨rows, listed, made⟩ := c.ordered.valid.ipSteps
  obtain ⟨row, inside, first, during, rest, found, last⟩ :=
    wrote_in_step made.models reached c.there (.refl m) rfl new wrote
  obtain ⟨turn, kind, gave⟩ := found.gave
  obtain ⟨past, after_, cut, at_⟩ := found.at_
  obtain ⟨_, started⟩ := found.stands.starts turn (by rw [kind]; rfl)
  have member := List.mem_map_of_mem (f := (·.step)) inside
  obtain ⟨_, _, stands⟩ := ((PathsWait.kept p).polls m.base.medium).tcp_steps listed reached rfl
    ((PathsWait.kept p).entered stood.paths reached.lower.ready (PathsWait.later reached stood.tcp_clock stood.paths))
    _ member turn kind
  have clock : turn.sockets.tcp.host.clock.val ≤ turn.iface.stack.last_now.val := by
    have ended := c.there.tcp.1
    rw [last.base.trans found.follows.base, last.tcpLog, found.follows.tcpLog, List.append_assoc] at ended
    refine ((TcpTop.clock_grows started.tcp.1 ended).trans c.tcp_clock).trans ?_
    rw [← c.turn_time (listed.turn_starts member (by rw [kind]; rfl)) started]
    exact Nat.min_le_left ..
  rw [show r.tcpLog ++ done = row.before.tcpLog ++ past by
    rw [stood.with_.records.tcpLog, found.before.tcpLog, cut, List.append_assoc]]
  exact step_apart found.stands kind gave found.follows last at_ (wrote.of_base found.before.base)
    stands.held.waits (stands.rests nofun).2.routesNow clock c.there
    c.holds c.records (.of_left_out c.there c.holds c.starts c.records) opens commits

end StackAccept
