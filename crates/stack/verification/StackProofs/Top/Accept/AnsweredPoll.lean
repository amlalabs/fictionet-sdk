import StackProofs.Top.Accept.DialInPoll
import StackProofs.Top.Accept.LastNow
import TcpLayer.Top.Calls.AnswerHeld
import TcpLayer.Top.Calls.AnsweredRun
import TcpLayer.Top.Calls.DialHeard

/-! # The poll that takes the answer to the SYN of a dial

`StandsWith.answer_heard`: after it the record of the dial has nothing of the peer but the answer, or a segment on it is
three minutes old. The connection may end before the frame, by the frame or after it; each time it had waited so long. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls (arrivals)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project)
open TcpTop (TcpRel AnsweredOnly DialOn NameAnswered NameClosed)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {o : Offsets} {s : Settings}
  {n : Nat} {m next : PublicModel p} {seen : List (PublicObservation p)} {g : Program} {r : Records} {step : Step}
  {d : Dial} {irs edge offered seq window : Nat}

local notation "Memory" => p.tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "record" log:max => subLog (tcpNameId d.nm) (toHostLog (project log))

/-- What TCP's log says after steps from the model `m`. -/
private theorem rel_after {state : p.State} (there : PublicReached p state next) (follows : m.Follows seen next) :
    TcpRel Memory p.storage.tcpLayer m.base.tcpCfg m.base.tcpKey m.base.cookieKey m.base.mtu
      (tcpAtMtu state.sockets.tcp.host m.base.mtu) (m.tcpLog ++ PublicObservation.tcpSteps seen)
      (m.tcpEvents ++ PublicObservation.tcps seen) := by
  have rel := there.tcp.1
  rwa [follows.base, follows.tcpLog, follows.tcpEvents] at rel

private theorem uncalled {events : List TcpLayerTopJoin.LayerEvSettle} (quiet : ∀ e ∈ events, ¬ TcpUserEvent e) :
    ∀ call, .above (.call (.inl call)) ∉ events := fun _ there => quiet _ there trivial

/-- Steps without a frame or a call bring the dial nothing. -/
private theorem still_through {state state' : p.State} {m₁ : PublicModel p} (alone : AnsweredOnly (record m₁.tcpLog))
    (reached : PublicReached p state m₁) (there : PublicReached p state' next) (follows : m₁.Follows seen next)
    (named : tcpNameId d.nm ∈ names (toHostLog (project m₁.tcpLog)))
    (few : (arrivals (PublicObservation.links seen)).length ≤ 0) (quiet : ∀ e ∈ PublicObservation.tcps seen, ¬ TcpUserEvent e) :
    AnsweredOnly (record next.tcpLog) := by
  have rel := rel_after there follows
  rw [follows.tcpLog]
  refine alone.still rel named ?_ ?_
  · rw [TcpTop.OnlySends, TcpTop.no_given_entry reached.tcp.1 rel (uncalled quiet)]; nofun
  · simpa using List.countP_eq_zero.mp (Nat.le_zero.mp ((heard_le_frames reached there follows _).trans few))

theorem StandsWith.answer_heard (stands : StandsWith o s n before m g r) (finished : FinishesPoll (shownBy call))
    (ran : RunStepOf call step) (dialled : d ∈ g.dials) (came : AnswerCame s g step d)
    (clock : before.sockets.tcp.host.clock.val ≤ before.ifaceState.stack.last_now.val)
    (alone : AnsweredOnly (record m.tcpLog)) (there : PublicReached p after next) (follows : m.Follows seen next)
    (quiet : ∀ call, .above (.call (.inl call)) ∉ PublicObservation.tcps seen)
    (clock' : after.sockets.tcp.host.clock.val ≤ after.ifaceState.stack.last_now.val)
    (on' : DialOn Memory after.sockets.tcp.host next.tcpLog d.nm d.toFlow.pair 1 seq window)
    (answered : NameAnswered Memory after.sockets.tcp.host d.nm irs edge offered) :
    (∃ x ∈ record m.tcpLog, ∃ e, x.ev = .entry e ∧ TcpTop.StartsWait e ∧
      e.time + 180001 ≤ after.ifaceState.stack.last_now.val) ∨ AnsweredOnly (record next.tcpLog) := by
  have ⟨_, _, _, _, _, _, none_, _, _, _, _, _, _, read, _⟩ := came
  obtain ⟨frames, _, _, is, run⟩ := frames_read stands.reached ran finished (by simp [read])
  obtain ⟨frame, rfl, rfl⟩ := List.map_eq_singleton_iff.mp (is.symm.trans read)
  have rel := stands.reached.tcp.1
  have stays : ∀ x ∈ record m.tcpLog, ¬ TcpTop.UserLeft x.ev := stands.records.tcpLog ▸ stands.notLeft d dialled
  cases run with | frame here synced delivered rest =>
  obtain ⟨_, _, _, _, went, takes, _, _, up, cut, answers, -⟩ := stands.known_came came read here
  have on := stands.dial_on dialled went (by simp [none_] : _ ≤ 0)
  have last := rest.now
  have now := last.trans (deliver_frame_keeps_fields _ delivered).1
  by_cases was : NameClosed Memory before.sockets.tcp.host d.nm
  · obtain ⟨x, inside, e, is, starts, late⟩ := alone.waited rel on.named stays was
    have early : before.ifaceState.stack.last_now.val ≤ after.ifaceState.stack.last_now.val := last_now_grows stands.reached call
    exact .inl ⟨x, inside, e, is, starts, late.trans (clock.trans early)⟩
  obtain ⟨x, _, _, first, sent, syn, -⟩ := on.syn.resolve_left was
  have waited {host es xs} (rel' : TcpRel Memory p.storage.tcpLayer m.base.tcpCfg m.base.tcpKey m.base.cookieKey
      m.base.mtu host (m.tcpLog ++ es) (m.tcpEvents ++ xs)) (quiet : ∀ call, .above (.call (.inl call)) ∉ xs)
      (still : AnsweredOnly (record (m.tcpLog ++ es))) (early : host.clock.val ≤ after.ifaceState.stack.last_now.val)
      (closed : NameClosed Memory host d.nm) : ∃ x ∈ record m.tcpLog, ∃ e, x.ev = .entry e ∧ TcpTop.StartsWait e ∧
        e.time + 180001 ≤ after.ifaceState.stack.last_now.val := by
    obtain ⟨x, inside, e, is, starts, late⟩ := still.since rel rel' quiet stays (TcpTop.mem_subLog_of_entry first) sent syn closed
    exact ⟨x, inside, e, is, starts, late.trans early⟩
  -- Before the frame's segment.
  obtain ⟨_, follows₁, few, quiet₁⟩ := here.follows
  obtain ⟨told, x, found, brought, -, flags, acks⟩ :=
    stands.answer_brought finished ran dialled went takes up cut answers here synced delivered
  have rel₁ := found.rel
  rw [follows₁.base, follows₁.tcpLog, follows₁.tcpEvents] at rel₁
  have clock₁ : told.tcp.host.clock.val ≤ _ :=
    (((TcpTop.latest_eq_host_clock found.rel).symm.trans
      (TcpTop.latest_eq_host_clock (tcp_synced here.reached synced)) :) ▸ here.clock clock :)
  by_cases closed : NameClosed Memory told.tcp.host d.nm
  · exact .inl (waited rel₁ (uncalled quiet₁) (follows₁.tcpLog ▸ still_through alone stands.reached here.reached follows₁
      on.named few quiet₁) (now ▸ clock₁) closed)
  -- By the segment.
  obtain ⟨es, more, rel₂, none₂, heard₂⟩ := TcpTop.dial_heard found.rel
    (found.dial_on (here.dial_on stands.reached on)) closed brought flags acks
  rw [follows₁.base, follows₁.tcpLog, follows₁.tcpEvents, List.append_assoc, List.append_assoc] at rel₂
  rw [follows₁.tcpLog, List.append_assoc] at heard₂
  have quiet₂ : ∀ call, .above (.call (.inl call)) ∉ _ ++ more := fun call inside =>
    (List.mem_append.mp inside).elim (uncalled quiet₁ call) (none₂ _)
  have taken := stands.answer_taken finished ran dialled none_ went takes up cut answers here synced delivered
  cases rest with | over here' synced' ends =>
  refine (Classical.em (NameClosed Memory _ d.nm)).elim (fun closed =>
    .inl (waited rel₂ quiet₂ (alone.quiet rel rel₂ quiet₂ heard₂) (by rw [last]; exact here'.clock clock) closed)) fun closed => ?_
  -- After it.
  obtain ⟨_, follows₃, -, quiet₃⟩ := here'.follows
  have on₃ := here'.dial_on stands.reached on
  have heard₃ := taken.heard (tcp_synced here'.reached synced') on₃ closed
  obtain ⟨_, _, follows₄, none₄, quiet₄, there₄, -⟩ := ends _ here'.reached synced'
  have alone₄ := still_through (follows₃.tcpLog ▸ alone.quiet rel (rel_after here'.reached follows₃) (uncalled quiet₃)
    (follows₃.tcpLog ▸ heard₃)) here'.reached there₄ follows₄ on₃.named (by simp [none₄]) quiet₄
  have whole := follows₃.trans follows₄
  by_cases closed : NameClosed Memory after.sockets.tcp.host d.nm
  · refine .inl (waited (rel_after there₄ whole) (fun call inside => ?_) (whole.tcpLog ▸ alone₄) clock' closed)
    rw [PublicObservation.tcps_append] at inside
    exact (List.mem_append.mp inside).elim (uncalled quiet₃ call) (uncalled quiet₄ call)
  · rw [follows.tcpLog] at on' ⊢
    have onMtu : DialOn Memory (tcpAtMtu after.sockets.tcp.host m.base.mtu) _ d.nm _ 1 seq window := { on' with }
    have rel' := rel_after there follows
    exact .inr (alone.quiet rel rel' quiet (TcpTop.NameAnswered.heard (s := tcpAtMtu after.sockets.tcp.host m.base.mtu) answered rel' onMtu closed))

end StackAccept
