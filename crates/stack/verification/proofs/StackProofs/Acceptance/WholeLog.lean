import RfcFormTcpUniqStartPrefix
import StackProofs.Acceptance.Program

/-! # A connection that did not end has one log

The rules may cut what the record has of a connection into several logs, each after the end of the one before. If the whole did
not end, there is no cut: every reading has the whole as the log of the connection. -/

set_option autoImplicit false

namespace StackAccept

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls Machines.Calls
open fictionet_interface_streams.tcp (TcpName)
open fictionet_interface_datagrams (IcmpMessage)

variable {o : Offsets} {s : Settings} {r : Records} {nm : TcpName}

/-- What the record has of the connection `nm`. -/
def eventsOf (r : Records) (nm : TcpName) : List (TcpProtoSpec.Ev IcmpMessage) :=
  (subLog (tcpNameId nm) (toHostLog (TcpLayerTopJoin.project r.tcpLog))).map Tagged.ev

/-- A log that ended has ended whatever comes after. -/
theorem ended_more {l : List Event} (over : ended l = true) (more : List Event) : ended (l ++ more) = true := by
  induction more using List.reverseRecOn with
  | nil => simpa using over
  | append_singleton more e before => rw [← List.append_assoc, ResetProgress.ended_append, before, Bool.true_or]

/-- A reading of a connection that did not end has one log, and that is the whole record. -/
theorem one_log {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm n : Nat} {cfg : EndpointConfig}
    {cookies : Option Cookie.Tag} {l : List (HostEv IcmpMessage)} {cs : Nat → List (Inc IcmpMessage)}
    (reads : HostReads cfgOf secret tolPpm cfg l cs cookies) (named : n ∈ names l)
    (going : ended (proj (entries ((subLog n l).map Tagged.ev))) = false) :
    ∃ c, cs n = [c] ∧ c.carried = [] ∧ c.own = (subLog n l).map Tagged.ev := by
  obtain ⟨⟨first, others, is, -, fresh⟩, linked, -, -, -, whole, -⟩ := reads.1 _ named
  rw [is] at linked whole
  cases others with
  | cons next others =>
    have own : first.proto = proj (entries first.own) := by simp [Conn.proto, Conn.log, fresh]
    have over := ended_more (own ▸ linked.1.1) (proj (entries ((next :: others).map (·.own)).flatten))
    rw [← Uniq.proj_append, ← Uniq.entries_append] at over
    rw [whole] at going
    exact Bool.noConfusion (going.symm.trans over)
  | nil => exact ⟨first, is, fresh, by simpa using whole.symm⟩

/-- **Every reading of a connection that did not end gives it the whole record** as its one log. -/
theorem ConnectionNow.whole {P} (now : ConnectionNow o s r nm P) (going : ended (proj (entries (eventsOf r nm))) = false) :
    ∃ cs c, HostReads (tcpHost o (s.after r.tcpLog)) s.tcpKey 0 tcpEndpointConfig (toHostLog (TcpLayerTopJoin.project r.tcpLog))
        cs (s.cookieKey.map o.cookie) ∧ c ∈ cs (tcpNameId nm) ∧ c.proto = proj (entries (eventsOf r nm)) ∧
      Took o c.agreed (proj (entries (eventsOf r nm))) ∧ P c (eventsOf r nm) := by
  obtain ⟨cs, c, log, named, reads, now, took, holds⟩ := now
  obtain ⟨first, is, fresh, whole⟩ := one_log reads named going
  have length : (subLog (tcpNameId nm) (toHostLog (TcpLayerTopJoin.project r.tcpLog))).length = first.own.length := by
    simp [whole]
  rw [is, length] at now
  simp only [current, fresh, List.nil_append, List.take_length, Option.some.injEq, Prod.mk.injEq] at now
  obtain ⟨rfl, rfl⟩ := now
  rw [show eventsOf r nm = first.own from whole.symm]
  exact ⟨cs, first, reads, is ▸ List.mem_singleton_self _, by simp [Conn.proto, Conn.log, fresh], took, holds⟩

end StackAccept
