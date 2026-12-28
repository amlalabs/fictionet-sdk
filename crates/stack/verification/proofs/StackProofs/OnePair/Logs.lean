import StackProofs.Acceptance.OnePair
import StackProofs.Acceptance.WrongRuns
import TcpLayer.Top.Calls.EndRules
import TcpLayer.Top.Join.RecordOpened
import TcpTwoEnds.ByCalls

/-! # The two logs of the pair, call by call

`pair_of_joined`: the logs of the two connections before each call are one pair of the rules for two ends, so what one has as read is
the start of what the other has as written (`streams_of_joined`, `octets_of_joined`). The log of a connection is empty before the
first call (`OnRecord.log_start`), it grows only at its end (`OnRecord.tcp_grows`, `Host.log_mono`), and it begins the log that the
reading of the whole record has (`Host.log_begins`), which meets the rules of one end. -/

open Machines.Streams (Side)
open TcpProtoSpec (entries receivedStream sendStream peerOctets proj)
open TcpProtoSpec.TwoEnds (Pair EndOk part pair_by_calls)
open TcpProtoSpec.HostForm (subLog)
open TcpProtoSpec.HostCalls (tcpNameId toHostLog toHostLog_append)
open TcpLayerTopJoin (entries_append project_append)

set_option autoImplicit false

namespace StackAccept.OnePair

variable {o : Offsets} {shows : ∀ p, Shows p} {run : Run}

section
variable {e : Side} {ran : Ran shows (callsOf run e)} {host : Host} {c : Conn}

/-- TCP's record only grows. -/
theorem OnRecord.tcp_grows (on : OnRecord o run e ran host) {i : Nat} (within : i < run.length) : host.tcp i <+: host.tcp (i + 1) := by
  have at_ : run[i]? = some run[i] := List.getElem?_eq_getElem within
  rcases turn : run[i] with ⟨d, step⟩
  rw [turn] at at_
  by_cases mine : d = e
  · obtain ⟨more, told, now, -, -, is⟩ := on.next i step (mine ▸ at_)
    exact ⟨toHostLog (TcpLayerTopJoin.project more.tcpLog), by simp only [Host.tcp, is, Records.and, project_append, toHostLog_append]⟩
  · have other : d = e.other := by cases d <;> cases e <;> first | rfl | exact absurd rfl mine
    rw [Host.tcp, Host.tcp, on.other i step (other ▸ at_)]

/-- The log of a connection grows with TCP's record. -/
theorem Host.log_mono (c : Conn) {i j : Nat} (le : host.tcp i <+: host.tcp j) : host.log c i <+: host.log c j := by
  obtain ⟨more, is⟩ := le
  have events : host.events c j = host.events c i + (subLog (tcpNameId c.nm) more).length := by
    rw [Host.events, ← is, TcpProtoSpec.HostCalls.Uniq.subLog_append, List.length_append]
    rfl
  unfold Host.log
  dsimp only
  split
  · obtain ⟨rest, longer⟩ := List.take_prefix_take_left (l := c.inc.own)
      (show host.events c i - startOf (host.conns (tcpNameId c.nm)) c.place ≤
        host.events c j - startOf (host.conns (tcpNameId c.nm)) c.place by omega)
    rw [ite_eq_left (by omega), ← longer, ← List.append_assoc, entries_append _ rest]
    exact List.prefix_append _ _
  · exact List.nil_prefix

/-- It begins the log that the reading has of the connection. -/
theorem Host.log_begins (host : Host) (c : Conn) (i : Nat) : host.log c i <+: entries c.inc.log := by
  unfold Host.log
  dsimp only
  split
  · have whole := entries_append (c.inc.carried ++ c.inc.own.take (host.events c i - startOf (host.conns (tcpNameId c.nm)) c.place))
      (c.inc.own.drop (host.events c i - startOf (host.conns (tcpNameId c.nm)) c.place))
    rw [List.append_assoc, List.take_append_drop] at whole
    exact ⟨_, whole.symm⟩
  · exact List.nil_prefix

/-- Before the first call it is empty: nothing is on record, the first connection of a name takes nothing over, and a later one
begins after events of the first. -/
theorem OnRecord.log_start (on : OnRecord o run e ran host) (has : host.Has run.length c) : host.log c 0 = [] := by
  have none_ : host.events c 0 = 0 := by
    rw [Host.events, Host.tcp, (replay_nil (show Replay o host.settings [] (host.before 0).1 (host.before 0).2 by
      simpa [callsOf] using on.replay 0 (Nat.zero_le _))).2]
    rfl
  obtain ⟨⟨first, rest, is, -, bare⟩, linked, -⟩ := on.reads.1 _ has.1
  have at_ := has.2
  unfold Host.log
  dsimp only
  rw [none_, is]
  rw [is] at at_ linked
  split
  · rename_i begun
    rcases place : c.place with _ | k
    · rw [place] at at_
      obtain rfl : first = c.inc := by simpa using at_
      simp [bare, entries]
    · rw [place] at at_ begun
      cases rest with
      | nil => simp at at_
      | cons next rest =>
        have ended := linked.1.1
        have empty : first.own = [] := by simp [startOf] at begun; exact begun.1
        simp [TcpProtoSpec.Conn.proto, TcpProtoSpec.Conn.log, bare, empty, entries, TcpProtoSpec.proj,
          TcpProtoSpec.HostForm.ended_nil] at ended
  · rfl

end

section
variable {ran : ∀ e, Ran shows (callsOf run e)} {host : Side → Host} {conn : Side → Conn}
  (on : ∀ e, OnRecord o run e (ran e) (host e)) (has : ∀ e, (host e).Has run.length (conn e))
  (joined : Joined run.length (fun e => (conn e).inc.agreed) fun e => (host e).log (conn e)) {i : Nat} (within : i ≤ run.length)
include on has joined within

/-- **The two logs before each call, with their entries in the order of the calls, are one pair.** -/
theorem pair_of_joined : ∃ net iss joint,
    Pair net (fun e => tcpHost o (host e).settings (host e).settings.tcpKey) (fun e => (conn e).inc.agreed) iss (fun _ => True) False
      joint ∧ ∀ e, part e joint = (host e).log (conn e) i := by
  choose net _ ends using fun e => TcpTop.end_of_log (on e).reads (has e).1 (List.mem_of_getElem? (has e).2)
  exact ⟨net, pair_by_calls (fun e => (on e).log_start (has e)) (fun e _ within => Host.log_mono _ ((on e).tcp_grows within))
    (fun e => let ⟨_, is⟩ := (host e).log_begins (conn e) run.length; EndOk.prefix (is ▸ ends e)) joined within⟩

/-- Before each call, what one connection has as read is the start of what the other has as written. -/
theorem streams_of_joined (e : Side) : receivedStream ((host e).log (conn e) i) <+: sendStream ((host e.other).log (conn e.other) i) := by
  obtain ⟨_, _, _, pair, parts⟩ := pair_of_joined on has joined within
  exact parts e ▸ parts e.other ▸ pair.received e

/-- Before each call, the octets that came in order at one connection are the start of what the other has as written. -/
theorem octets_of_joined (e : Side) :
    peerOctets (conn e).inc.agreed (proj ((host e).log (conn e) i)) <+: (sendStream ((host e.other).log (conn e.other) i)).map some := by
  obtain ⟨_, _, _, pair, parts⟩ := pair_of_joined on has joined within
  exact parts e ▸ parts e.other ▸ pair.octets e

end

end StackAccept.OnePair
