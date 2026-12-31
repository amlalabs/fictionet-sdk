import StackProofs.OnePair.RunStreams
import StackProofs.Top.Accept.UserCalls
import TcpLayer.Top.Calls.ShownOctets

/-! # What a call shows, and the theorem for one pair

A call that shows octets takes none: they are those that a RECEIVE would give next. TCP's rules read that RECEIVE in a record that goes on
with it (`Receivable`). `OnRecord.shown_log` has the log of the connection in that record, and `TcpLayerReceiveGives.received_next` puts
it beside the log of the other host. With the calls that take octets (`reads_of_took`) that is `reads_what_was_written`. -/

open Aeneas.Std fictionet_core fictionet_stack
open Machines.Calls
open Machines.Streams (Side)
open TcpLayerReceiveGives (Unbegun gists received_next)
open TcpLayerTopJoin (project project_append)
open TcpProtoSpec (Entry sendStream receivedStream)
open TcpProtoSpec.TwoEnds (EndOk)
open TcpProtoSpec.HostCalls (tcpNameId toHostLog toHostLog_append tcpOcts)

set_option autoImplicit false

namespace StackAccept.OnePair

variable {o : Offsets} {shows : ∀ p, Shows p} {run : Run} {i : Nat} {step : Step} {h : sockets.TcpHandle} {most : Nat} {octets : List U8}

/-- **The log of a connection behind which TCP shows octets.** Up to the call it has the gists of the connection's log. -/
theorem OnRecord.shown_log {e : Side} {ran : Ran shows (callsOf run e)} {host : Host} {c : Conn} (on : OnRecord o run e ran host)
    (has : host.Has run.length c) (turn : run[i]? = some (e, step)) (shown : step.call = .tcpShown h most (.Ok octets))
    (holds : host.Holds c h i) (some_ : octets ≠ []) :
    ∃ (alt : Nat → List (Entry fictionet_interface_datagrams.IcmpMessage)) (new : List (Entry fictionet_interface_datagrams.IcmpMessage))
      (net : TcpProtoSpec.Network) (cfg : TcpProtoSpec.LocalConfig) (a : TcpProtoSpec.Agreed),
      alt 0 = [] ∧ (∀ j < i, alt j <+: alt (j + 1)) ∧ EndOk net cfg a (alt i ++ new) ∧
        Unbegun new ∧ (∀ j ≤ i, gists (alt j) = gists (host.log c j)) ∧
          receivedStream (alt i ++ new) = receivedStream (host.log c i) ++ tcpOcts octets := by
  obtain ⟨more, told, now, tells, callsOnly, -⟩ := on.next i step turn
  have within : i < run.length := (List.getElem?_eq_some_iff.mp turn).1
  have told := tells.1.1
  rw [shown] at told callsOnly
  obtain ⟨none_, -, nm, named, -, gives, -⟩ := told
  obtain rfl : nm = c.nm := Option.some.inj (named.symm.trans holds.1)
  rw [ite_eq_right some_] at gives
  obtain ⟨count, long, steps, data, out, is, after⟩ := gives
  simp only [Records.and, List.append_assoc] at after
  have before := kept_of_replay (on.replay i (Nat.le_of_lt within))
  obtain ⟨-, above, up, -⟩ := before.step after
  obtain ⟨_, reads, -⟩ := after.allowed.1.1.1
  rw [project_append, toHostLog_append] at reads
  -- The calls that crossed are that RECEIVE alone.
  have crossed : ∀ x ∈ more.tcpEvents ++ [.above (.call (.inl (.ReceiveRead c.nm count, data))), .up (.answer (.inl (.Received count, out)))],
      (∃ call, x = .above (.call call)) ∨ ∃ answer, x = .up (.answer answer) := by
    intro x here
    rcases List.mem_append.mp here with here | here
    · exact callsOnly rfl x here
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at here
      rcases here with rfl | rfl
      · exact .inl ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩
  have calls : userCalls (more.tcpEvents ++ [.above (.call (.inl (.ReceiveRead c.nm count, data))),
      .up (.answer (.inl (.Received count, out)))]) = [octets].map (.received c.nm) := by
    rw [userCalls_append_of_start (by simp), none_, ← is, ← long]; rfl
  obtain ⟨answered, -, taken⟩ := calls_octets c.nm crossed fun q here => by rw [calls] at here; simp at here
  rw [calls, takenIn_received, ite_eq_left rfl, List.flatten_singleton] at taken
  obtain ⟨later, whole⟩ := on.tcp_begins (Nat.le_of_lt within) (Nat.le_refl _)
  have all := on.reads
  have opens := on.opens (tcpNameId c.nm)
  have there := has.1
  rw [← whole] at all opens there
  obtain ⟨alt, new, net, a, start, grows, ends, quiet, same, received⟩ := TcpTop.octets_shown (sackRuns := host.settings.tcp.runs) all there has.2 opens (holds_iff.mp holds).2 reads
    answered (nothing_below before after crossed) above up
    (opens_none fun x here => .inr (by rw [calls] at here; exact ⟨_, _, List.mem_singleton.mp here⟩))
    (taken ▸ fun none_ => some_ (List.map_eq_nil_iff.mp none_))
  have events {j j' : Nat} (le : j ≤ j') (upTo : j' ≤ i) : host.events c j ≤ host.events c j' := by
    obtain ⟨more, grown⟩ := on.tcp_begins le (upTo.trans (Nat.le_of_lt within))
    rw [Host.events, Host.events, ← grown, TcpProtoSpec.HostCalls.Uniq.subLog_append, List.length_append]
    exact Nat.le_add_right _ _
  exact ⟨fun j => alt (host.events c j), new, net, _, a, (congrArg alt (on.events_start c)).trans start,
    fun j less => grows (events (Nat.le_succ j) less), ends, quiet, fun j le => same _ (events le (Nat.le_refl i)), taken ▸ received⟩

section
variable {ran : ∀ e, Ran shows (callsOf run e)} {host : Side → Host} {conn : Side → Conn}
  (on : ∀ e, OnRecord o run e (ran e) (host e)) (has : ∀ e, (host e).Has run.length (conn e))
  (joined : Joined run.length (fun e => (conn e).inc.agreed) fun e => (host e).log (conn e)) {e : Side}
include on has joined

/-- **What a call shows is, behind what was taken before, the start of what the other program wrote.** -/
theorem reads_of_shown (turn : run[i]? = some (e, step)) (shown : step.call = .tcpShown h most (.Ok octets))
    (holds : (host e).Holds (conn e) h i) :
    StartOf (taken run e (host e) (conn e) i ++ octets.map some) (written run e.other (host e.other) (conn e.other) i) := by
  have within : i ≤ run.length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp turn).1
  have begins : receivedStream ((host e).log (conn e) i) ++ tcpOcts octets <+: sendStream ((host e.other).log (conn e.other) i) := by
    by_cases none_ : octets = []
    · subst none_
      rw [show tcpOcts [] = [] from rfl, List.append_nil]
      exact streams_of_joined on has joined within e
    · obtain ⟨alt, new, _, _, _, start, grows, ends, quiet, same, received⟩ := (on e).shown_log (has e) turn shown holds none_
      choose net _ rules using fun e => TcpTop.end_of_log (on e).reads (has e).1 (List.mem_of_getElem? (has e).2)
      rw [← received]
      exact received_next (fun d => (on d).log_start (has d)) (fun d j less => Host.log_mono _ ((on d).tcp_grows (less.trans_le within)))
        (fun d => let ⟨_, is⟩ := (host d).log_begins (conn d) i; EndOk.prefix (is ▸ rules d))
        (fun d j less => joined d j (less.trans_le within)) start grows ends quiet same
  obtain ⟨-, all, seen, received⟩ := (on e).streams (has e) within
  rw [received, ((on e.other).streams (has e.other) within).1, tcpOcts, tcpOcts, ← List.map_append] at begins
  exact startOf_of_saw (seen.append (saw_some octets)) (TcpTop.tcpOcts_injective begins)

/-- **What the program at one end reads is the start of what the program at the other end wrote.** -/
theorem reads_what_was_written : ReadsWhatWasWritten run host conn := by
  intro e i step h octets turn did holds
  unfold read at did
  split at did
  · next shown =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj did)
    exact reads_of_shown on has joined turn shown holds
  · exact reads_of_took on has joined turn did holds

end

end StackAccept.OnePair
