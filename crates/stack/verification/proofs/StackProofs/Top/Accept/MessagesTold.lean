import StackProofs.Top.Accept.ClockedOfStands
import StackProofs.Top.Accept.MessagesAnswered
import StackProofs.Top.Accept.MessagesStand
import StackProofs.Top.Accept.NamedHeld
import StackProofs.Top.Accept.SettingsStand
import StackProofs.Top.Accept.SixOwed
import StackProofs.Top.Accept.SourceHeldNow
import StackProofs.Top.Accept.UdpPortsFree

/-! # The answers of the polls since IP owed nothing

`MessagesStand.answers`: a poll more, from a state that stands. `messages_answered` is what the whole-stack statement asks of it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackAcceptJoin

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {g : Program} {r : Records} {step : Step} {polls : List Step}

theorem Clocked.le (clock : Clocked g step) : g.now ≤ step.now := by
  unfold Clocked at clock
  split at clock <;> rw [clock] <;> exact le_max_left ..

/-- **A poll more**: which answers went in it and before it, and which IP owes after it: none if the device refused no frame, and none
before the first that it refused when the program never had a socket. -/
theorem MessagesStand.answers (stand : MessagesStand s before m g) (with_ : StandsWith o s n before m g r) (named : NamedHeld m g)
    (settings : SettingsStand s before g) (ordered : call.Ordered m next seen entries calls) (there : PublicReached p after next)
    (ran : RunStepOf call step) (sent : sends step.call = true) (since : g.since = some polls)
    (plain : PlainPolls s g (g.addrs false) (g.got.map (·.2) ++ step.read) (polls ++ [step])) :
    ∃ asked gone left, AnsweredSince g (g.addrs false) step.now (polls ++ [step]) asked gone left after.ifaceState.stack.own_last ∧
      OwesOnly left after.ifaceState.stack ∧ (left = [] ∨ step.refused ≠ []) ∧
      (g.tcpRows = [] → g.udpRows = [] → (left = [] ∨ ∃ f, left.head? = some f ∧ f.bytes.length ∈ step.refused) ∧
        after.sockets.tcp.host.owed_len = 0#usize) := by
  obtain ⟨asked, gone, owed, told, owes, places⟩ := stand.since _ since
    (plain.before rfl rfl rfl (.refl _) (List.sublist_append_left ..) fun _ mine _ at_ => ⟨mine, at_⟩)
  have bare : m.base.medium = .Ip := with_.holds.medium.symm.trans plain.bare
  have reads := told.read
  have packets {f} (here : f ∈ polls.flatMap (·.read) ∨ f ∈ step.read) :=
    plain.plain f (by rw [List.flatMap_append, List.flatMap_singleton]; exact List.mem_append.mpr here)
  have asks_ {f} (here : f ∈ owed) : ∃ packet, AsksAnswer g (g.addrs false) (min g.limit.val s.mtu.val) packet ∧ OwedFor packet f := by
    obtain ⟨packet, member, owed⟩ := IpLayerTop.forall₂_left_mem told.answers.flip (List.mem_append_right gone here)
    exact ⟨packet, (packets (.inl (reads.subset member))).imp_right And.left, owed⟩
  have rest : StillOwes g (min g.limit.val s.mtu.val) owed before m :=
    { reached := with_.reached
      bare
      ring := stand.ring
      applied := stand.changed.applied (since ▸ nofun)
      given := with_.settings.given
      came := named.came
      frames := stand.frames (with_.reached.lower.medium.trans bare)
      whole := plain.whole
      limit := by rw [← with_.program.limit]; exact Nat.min_le_left ..
      ports := fun _ => with_.names.port_free
      silent := owes.silent
      owes := owes.owes
      short := fun f here => by
        obtain ⟨_, asks, owed⟩ := asks_ here
        exact short_answer asks.echo owed.1
      quiet := owes.quiet
      unused := fun tcps udps => with_.unused stand.places tcps udps (places tcps udps) }
  have few := plain.few
  rw [List.flatMap_append, List.flatMap_singleton, List.length_append] at few
  have length := told.answers.length_eq
  rw [List.length_append] at length
  have six : heldBy after.ifaceState.cx.asked true = [] := by
    rw [sends_context call (ran.shown.said ▸ sent), ← settings.addrs.known]; exact plain.six
  obtain ⟨asks, more, went, left, answers, all, wrote, kept, none_, turns, ends⟩ :=
    rest.answered ordered ran sent (fun f here => by
      rw [← settings.addrs.known]
      exact (asks_ here).imp fun _ => .imp_left AsksAnswer.packet)
      (by have := reads.length_le; omega) fun f here => by rw [← settings.addrs.known]; exact packets (.inr here)
  rw [← settings.addrs.known] at answers
  exact ⟨_, _, left, told.poll (clocked_of_stands with_.standsAt call ran.shown).le answers all wrote turns,
    ⟨kept.silent, kept.ip.quiet, kept.ip.owes.alone there (no_six there six)⟩, none_, ends⟩

/-- **The messages that a poll sends of IP's own**, as the whole-stack statement asks. -/
theorem MessagesStand.answered (stand : MessagesStand s before m g) (with_ : StandsWith o s n before m g r) (named : NamedHeld m g)
    (settings : SettingsStand s before g) (ordered : call.Ordered m next seen entries calls) (there : PublicReached p after next)
    (ran : RunStepOf call step) (sent : sends step.call = true) : MessagesAnswered s g step := by
  classical
  unfold MessagesAnswered
  intro held most polls since all bare groups six whole few plain
  have same : held = g.addrs false := by
    rw [settings.addrs.known, ← sends_context call (ran.shown.said ▸ sent), ← ran.shown.addressing_eq]
  rw [same] at plain ⊢
  obtain ⟨asked, gone, left, told, -, none_, ends⟩ := stand.answers with_ named settings ordered there ran sent since
    ⟨bare, groups, six, whole, few, fun f here => (plain f here).imp_right fun ⟨kind, few⟩ =>
      ⟨kind, by convert few; exact decide_eq_decide.mpr Iff.rfl⟩⟩
  refine ⟨asked, told.each, told.shown ?_⟩
  by_cases rows : g.tcpRows ≠ [] ∨ g.udpRows ≠ []
  · exact none_.imp_right fun refused => .inl ⟨refused, rows⟩
  · rw [not_or, not_not, not_not] at rows
    exact (ends rows.1 rows.2).1.imp_right .inr

#print axioms MessagesStand.answers
#print axioms MessagesStand.answered

end StackAccept
