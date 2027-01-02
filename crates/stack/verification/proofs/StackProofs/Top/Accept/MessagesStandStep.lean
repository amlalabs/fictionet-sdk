import StackProofs.Top.Accept.MessagesTold
import StackProofs.Top.Accept.NothingWaits
import StackProofs.Top.Accept.OwedBetween
import StackProofs.Top.Accept.ResetsRest
import StackProofs.Top.Accept.SocketsLeaveStack

/-! # Every public call keeps what the answers of the polls need

A poll that read, wrote and was refused nothing leaves nothing owed (`idle_owes_none`), another one owes what
`MessagesStand.answers` says, and a call that `Program.since` outlasts leaves the stack as it was. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackAcceptJoin

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {g told : Program} {r r' more : Records} {tcpNow : Nat} {polls : List Step}

theorem TellsOne.of_sends {step : Step} (tells : TellsOne o s r more g told step) (sent : sends step.call = true) : told = g := by
  obtain ⟨-, -, interface⟩ := tells
  generalize step.call = call at interface sent
  cases call <;> first | exact interface rfl | cases sent

/-- A place that was given out stays on record. -/
theorem TellsOne.rows_before {step : Step} (tells : TellsOne o s r more g told step) :
    (told.tcpRows = [] → g.tcpRows = []) ∧ (told.udpRows = [] → g.udpRows = []) := by
  obtain ⟨tcp, udp, interface⟩ := tells
  generalize step.call = call at tcp udp interface
  cases call <;> try (obtain rfl := interface rfl; exact ⟨id, id⟩)
  all_goals (try rename_i answer; rcases answer with answer | answer)
  all_goals simp only [TellsTcp, TellsUdp] at tcp udp
  all_goals grind [Program.opened, Program.ending, Program.withoutTcp, Program.withoutUdp]

theorem TellsOne.leaves {step : Step} (tells : TellsOne o s r more g told step) : LeavesIp told step ↔ LeavesIp g step := by
  unfold LeavesIp
  rw [show told.anyIp = g.anyIp from congrArg (·.2.1) tells.settings]

private theorem since_polled {step : Step} (sent : sends step.call = true)
    (since : (g.after o s step r more tcpNow).since = some polls) :
    polls = [] ∧ step.refused = [] ∧ ¬ InsideFull more ∨ ∃ old, g.since = some old ∧ old ++ [step] = polls := by
  simp only [Program.after] at since
  cases said : step.call <;> rw [said] at sent since <;> try cases sent
  all_goals
    dsimp only at since
    split at since
    next idle => cases since; exact .inl ⟨rfl, idle.2.2⟩
    next => exact .inr (Option.map_eq_some_iff.mp since)

private theorem since_other {step : Step} (sent : sends step.call = false)
    (since : (g.after o s step r more tcpNow).since = some polls) :
    LeavesIp g step ∧ g.since = some polls := by
  simp only [Program.after] at since
  cases said : step.call <;> rw [said] at sent since <;>
    first | exact Option.ite_none_right_eq_some.mp since | cases sent

/-- What the plain packets hang on stays the same in a call after which the program still counts the polls. -/
theorem TellsOne.plain_before {step : Step} (tells : TellsOne o s r more g told step) (addrs : AddressesShown g step)
    (kind : sends step.call = true ∨ LeavesIp g step) {came : List (List U8)}
    (sub : came.Sublist ((told.after o s step r' more tcpNow).got.map (·.2)))
    (plain : PlainPolls s (told.after o s step r' more tcpNow)
      ((told.after o s step r' more tcpNow).addrs false) ((told.after o s step r' more tcpNow).got.map (·.2)) polls) :
    (told.after o s step r' more tcpNow).routes = g.routes ∧
      (told.after o s step r' more tcpNow).addrs = g.addrs ∧ PlainPolls s g (g.addrs false) came polls := by
  have got : g.got.Sublist (told.after o s step r' more tcpNow).got := by rw [← tells.got]; exact List.sublist_append_left ..
  have same : (told.after o s step r' more tcpNow).addrs = g.addrs := funext fun v6 => (addrs v6).trans (by
    unfold LeavesIp at kind
    cases said : step.call <;> simp_all [sends])
  have ⟨limit, groups, routes⟩ : (told.after o s step r' more tcpNow).limit = g.limit ∧
      (told.after o s step r' more tcpNow).groups = g.groups ∧ (told.after o s step r' more tcpNow).routes = g.routes := by
    rw [← tells.limit, ← tells.groups, ← tells.routes]
    unfold LeavesIp at kind
    cases said : step.call <;> simp_all [sends, Program.after, groupsAfter]
  refine ⟨routes, same, ?_⟩
  rw [same] at plain
  exact PlainPolls.before (more := []) (by rwa [List.append_nil]) limit groups same got sub fun _ mine _ at_ =>
    kind.elim (fun sent => by rw [← tells.of_sends sent] at mine at_; exact ⟨mine, at_⟩) (tells.ports_stay · mine at_)

/-- **After a poll that read, wrote and was refused nothing** neither IP nor TCP owes a message. -/
private theorem idle_owes_none {step : Step} (with_ : StandsWith o s n after next (g.after o s step r more tcpNow) r)
    (link : LinkStand after next)
    (paths : PathsWait p after.ifaceState.stack after.sockets) (frames : FramesHeld after (g.after o s step r more tcpNow))
    (sent : sends step.call = true) (took : step.refused = []) (room : ¬ InsideFull more)
    (shown : step.addressing = after.ifaceState.cx.asked)
    (plain : PlainPolls s (g.after o s step r more tcpNow) ((g.after o s step r more tcpNow).addrs false)
      ((g.after o s step r more tcpNow).got.map (·.2)) polls) :
    OwesOnly [] after.ifaceState.stack ∧ after.sockets.tcp.host.owed_len = 0#usize := by
  have reached := with_.reached
  have rest := atRest_of_settled with_.program reached sent took room
  obtain ⟨t, is, small⟩ := time_of_ms step.now
  rw [← is] at rest
  have bare : after.ifaceState.stack.link.medium = .Ip := reached.lower.medium.trans (with_.holds.medium.symm.trans plain.bare)
  obtain ⟨silent, quiet, owes⟩ := nothing_waits reached bare with_.table.ready
    (fun wake selected => (rest.past wake selected).elim (fun never => by have := rest.clock; omega) rest.clock.trans_lt)
    (frames bare (List.forall_mem_map.mpr plain.whole)).2
  exact ⟨⟨silent, quiet, owes⟩, rest.owes_no_reset small reached with_.table.ready link with_.tcpDue.clock paths bare
    (shown ▸ plain.six)⟩

theorem MessagesStand.step {step : Step} (stand : MessagesStand s before m g) (with_ : StandsWith o s n before m g r)
    (named : NamedHeld m g) (settings : SettingsStand s before g) (one : call.onListener = false)
    (ordered : call.Ordered m next seen entries calls)
    (ran : RunStepOf call step) (tells : TellsOne o s r more g told step)
    (after_ : StandsWith o s n after next (told.after o s step r' more tcpNow) r') (link : LinkStand after next)
    (paths : PathsWait p after.ifaceState.stack after.sockets) :
    MessagesStand s after next (told.after o s step r' more tcpNow) := by
  have there := after_.reached
  have frames := stand.frames.step with_.reached ordered there ran tells (r' := r') (tcpNow := tcpNow)
  have shown := settings.addrs.shown ran.shown
  have clock := clocked_of_stands with_.standsAt call ran.shown
  refine ⟨by rw [ordered.valid.follows.base]; exact stand.ring, stand.changed.step ran.shown tells, frames, fun none_ => ?_,
    fun polls since plain => ?_⟩
  · have ⟨tcps, leaving⟩ := stand.places.step tells none_
    exact ⟨tcps, by simp [Program.after, leaving]⟩
  cases sent : sends step.call with
  | true =>
    obtain rfl := tells.of_sends sent
    obtain ⟨rfl, took, room⟩ | ⟨old, was, rfl⟩ := since_polled sent since
    · have ⟨owes, none_⟩ := idle_owes_none after_ link paths frames sent took room ran.shown.addressing_eq plain
      exact ⟨[], [], [], .start, owes, fun _ _ => none_⟩
    · obtain ⟨routes, addrs, plain⟩ := tells.plain_before (came := told.got.map (·.2) ++ step.read) shown (.inl sent)
        (by simp [Program.after, Function.comp_def]) plain
      obtain ⟨asked, gone, left, since, owes, -, ends⟩ := stand.answers with_ named settings ordered there ran sent was plain
      exact ⟨asked, gone, left, addrs ▸ since.mono (List.sublist_append_left ..) routes le_rfl, owes, fun tcps udps => (ends tcps udps).2⟩
  | false =>
    obtain ⟨leaves, since⟩ := since_other sent since
    rw [tells.leaves] at leaves
    obtain ⟨routes, addrs, old⟩ := tells.plain_before shown (.inr leaves) (came := g.got.map (·.2))
      (tells.got ▸ (List.sublist_append_left ..).map _) plain
    obtain ⟨asked, gone, left, since, owes, places⟩ := stand.since _ (tells.since ▸ since) old
    rw [stack_of_leaves call ran.shown leaves]
    refine ⟨asked, gone, left, addrs ▸ since.mono (tells.got ▸ List.sublist_append_left ..) routes clock.le, owes, fun tcps udps => ?_⟩
    have none_ : step.call.newTcp = none := Option.eq_none_iff_forall_ne_some.mpr fun h made => by
      have rows := tells.1.new_row made
      rw [show told.tcpRows = [] from tcps] at rows
      cases rows
    replace tcps := tells.rows_before.1 tcps
    replace udps := tells.rows_before.2 udps
    exact (with_.owed_kept stand.places tcps call one ran.shown.said leaves none_).trans (places tcps udps)

#print axioms MessagesStand.step

end StackAccept
