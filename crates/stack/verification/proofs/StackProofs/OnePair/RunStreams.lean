import StackProofs.OnePair.CallLog
import TcpLayer.Top.Calls.ReceiveAnswers

/-! # What the program wrote and took is on the log

`OnRecord.streams`: before each call of a run, the log of a connection has as written what the program had written on it, and as received
what it had taken from it. So what a call takes, behind what was taken before, is the start of what the other program wrote
(`reads_of_took`). -/

open Aeneas.Std fictionet_core fictionet_stack
open Machines.Streams (Side)
open TcpProtoSpec (sendStream receivedStream)
open TcpProtoSpec.HostCalls (tcpOcts)

set_option autoImplicit false

namespace StackAccept.OnePair

variable {o : Offsets} {shows : ∀ p, Shows p} {run : Run} {i : Nat} {step : Step}

section
variable {e : Side} {ran : Ran shows (callsOf run e)} {host : Host} {c : Conn}

open Classical in
theorem stream_own {α : Type} (did : Program → ProgramCall → Option (sockets.TcpHandle × List α)) (turn : run[i]? = some (e, step)) :
    stream run e host c did (i + 1) = stream run e host c did i ++ host.part c i (did (host.before i).1 step.call) := by
  simp only [stream, List.range_succ, List.flatMap_append, List.flatMap_singleton, turn, true_and]
  cases did (host.before i).1 step.call <;> rfl

theorem stream_other {α : Type} (did : Program → ProgramCall → Option (sockets.TcpHandle × List α)) (turn : run[i]? = some (e.other, step)) :
    stream run e host c did (i + 1) = stream run e host c did i := by
  have other : e.other ≠ e := by cases e <;> nofun
  simp only [stream, List.range_succ, List.flatMap_append, List.flatMap_singleton, turn, other, false_and, ite_false]
  split <;> exact List.append_nil _

theorem Saw.append {a a' : List (Option U8)} {b b' : List U8} (first : Saw a b) (then_ : Saw a' b') : Saw (a ++ a') (b ++ b') :=
  List.rel_append first then_

/-- **The log of a connection has what the program wrote on it as written, and what it took from it as received.** -/
theorem OnRecord.streams (on : OnRecord o run e ran host) (has : host.Has run.length c) (within : i ≤ run.length) :
    sendStream (host.log c i) = tcpOcts (written run e host c i) ∧
      ∃ octets, Saw (taken run e host c i) octets ∧ receivedStream (host.log c i) = tcpOcts octets := by
  induction i with
  | zero => rw [on.log_start has]; exact ⟨rfl, [], .nil, rfl⟩
  | succ i ih =>
    obtain ⟨sent, before, seen, received⟩ := ih (Nat.le_of_succ_le within)
    rcases turn : run[i] with ⟨d, step⟩
    have turn := (List.getElem?_eq_getElem within).trans (congrArg some turn)
    by_cases mine : d = e
    · subst mine
      obtain ⟨sentNow, octets, seenNow, receivedNow⟩ := on.call_streams has turn
      refine ⟨?_, before ++ octets, ?_, ?_⟩
      · rw [sentNow, sent, written, stream_own _ turn, tcpOcts, tcpOcts, tcpOcts, List.map_append]
      · rw [taken, stream_own _ turn]; exact seen.append seenNow
      · rw [receivedNow, received, tcpOcts, tcpOcts, tcpOcts, List.map_append]
    · obtain rfl : d = e.other := by cases d <;> cases e <;> first | rfl | exact absurd rfl mine
      rw [written, taken, stream_other _ turn, stream_other _ turn,
        show host.log c (i + 1) = host.log c i by rw [Host.log, Host.log, Host.events, Host.events, Host.tcp, Host.tcp, on.other i step turn]]
      exact ⟨sent, before, seen, received⟩

end

theorem startOf_of_saw {seen : List (Option U8)} {octets written : List U8} (saw : Saw seen octets) (begins : octets <+: written) :
    StartOf seen written := by
  refine ⟨saw.length_eq ▸ begins.length_le, fun i octet at_ => ?_⟩
  obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp at_
  have there : i < octets.length := saw.length_eq ▸ inside
  rw [saw.get inside there octet is, List.get_eq_getElem, begins.getElem there]
  exact List.getElem?_eq_getElem _

/-- **What a call takes is, behind what was taken before, the start of what the other program wrote.** -/
theorem reads_of_took {ran : ∀ e, Ran shows (callsOf run e)} {host : Side → Host} {conn : Side → Conn}
    (on : ∀ e, OnRecord o run e (ran e) (host e)) (has : ∀ e, (host e).Has run.length (conn e))
    (joined : Joined run.length (fun e => (conn e).inc.agreed) fun e => (host e).log (conn e)) {e : Side}
    (turn : run[i]? = some (e, step)) {h : sockets.TcpHandle} {octets : List (Option U8)} (did : took step.call = some (h, octets))
    (holds : (host e).Holds (conn e) h i) :
    StartOf (taken run e (host e) (conn e) i ++ octets) (written run e.other (host e.other) (conn e.other) i) := by
  have within : i < run.length := (List.getElem?_eq_some_iff.mp turn).1
  obtain ⟨-, all, seen, received⟩ := (on e).streams (has e) within
  have other : run[i]? = some (e.other.other, step) := by rw [turn]; cases e <;> rfl
  have begins := streams_of_joined on has joined within e
  rw [received, ((on e.other).streams (has e.other) within).1, written, stream_other _ other] at begins
  rw [taken, stream_own _ turn, did] at seen
  simp only [Host.part, holds, ite_true] at seen
  exact startOf_of_saw seen (TcpTop.tcpOcts_injective begins)

end StackAccept.OnePair
