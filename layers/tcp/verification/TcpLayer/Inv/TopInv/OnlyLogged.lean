import RfcFormTcpCalls.Bridge

/-! # The entries this host never logs

The RFC's record log has entries for things this host does not do. `OnlyLogged` says that none of
them is in the log:

* a CLOSE as an event of the wire: the host logs the application's call (`Entry.user t .close`);
* a cleared RTT estimate: RFC 6298 section 5 leaves the clear a MAY, and the estimator never
  forgets its estimate;
* a resource manager's request to end a connection (RFC 6429 section 1): the host has no call
  that makes one.

A step proves it of the events it adds, with the lemmas here. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Message : Type}

/-- The entries that this host never logs. -/
def neverLogged : Entry Message → Bool
  | .wire (.closeRequested _) | .rttCleared _ | .reclaimed _ => true
  | _ => false

/-- No connection event of the log is an entry this host never logs. -/
def OnlyLogged (log : List (HostEv Message)) : Prop :=
  ∀ nm x e, HostEv.conn nm x ∈ log → x.ev = .entry e → neverLogged e = false

namespace OnlyLogged

theorem nil : OnlyLogged ([] : List (HostEv Message)) := fun _ _ _ member => nomatch member

theorem append {l r : List (HostEv Message)} (left : OnlyLogged l) (right : OnlyLogged r) :
    OnlyLogged (l ++ r) := fun nm x e member =>
  (List.mem_append.mp member).elim (left nm x e) (right nm x e)

theorem conn {nm : Nat} {tag : Tagged Message} (own : ∀ e, tag.ev = .entry e → neverLogged e = false) :
    OnlyLogged [.conn nm tag] := fun _ _ e member shape => by
  obtain ⟨rfl, rfl⟩ := HostEv.conn.inj (List.mem_singleton.mp member)
  exact own e shape

/-- One entry of a record. -/
theorem entry {nm : Nat} {pair opens} {e : Entry Message} (own : neverLogged e = false) :
    OnlyLogged [.conn nm ⟨pair, opens, .entry e⟩] :=
  conn fun _ same => Ev.entry.inj same ▸ own

theorem nonConn {event : HostEv Message} (other : ∀ nm tag, event ≠ .conn nm tag) : OnlyLogged [event] :=
  fun nm x _ member => (other nm x (List.mem_singleton.mp member).symm).elim

theorem taggedList {nm : Nat} {tags : List (Tagged Message)}
    (own : ∀ tag ∈ tags, ∀ e, tag.ev = .entry e → neverLogged e = false) :
    OnlyLogged (tags.map (HostEv.conn nm)) := fun _ _ e member shape => by
  obtain ⟨tag, inside, same⟩ := List.mem_map.mp member
  obtain ⟨rfl, rfl⟩ := HostEv.conn.inj same
  exact own tag inside e shape

/-- The frame: a step says only that its own events are ones this host logs. -/
theorem appendCalls {l es : List (CallsEv Message)} (before : OnlyLogged (toHostLog l))
    (added : OnlyLogged (toHostLog es)) : OnlyLogged (toHostLog (l ++ es)) := by
  rw [toHostLog_append]; exact before.append added

/-- Every event of the call layer but a record's own is one this host logs. -/
theorem call {event : CallsEv Message}
    (own : ∀ nm tag e, event = .host (.conn nm tag) → tag.ev = .entry e → neverLogged e = false) :
    OnlyLogged (toHostLog [event]) := by
  cases event with
  | host native =>
    intro nm tag e member shape
    exact own nm tag e (congrArg CallsEv.host (List.mem_singleton.mp member).symm) shape
  | _ =>
    simp only [toHostLog, OnlyLogged]
    intro nm tag e member shape
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, HostEv.conn.injEq, reduceCtorEq] at member
    all_goals aesop (add norm neverLogged)

variable {log : List (HostEv Message)}

theorem no_wire_close (logged : OnlyLogged log) (nm : Nat) (tag : Tagged Message) (t : Nat)
    (member : .conn nm tag ∈ log) : tag.ev ≠ .entry (.wire (.closeRequested t)) :=
  fun shape => nomatch logged nm tag _ member shape

theorem no_rtt_cleared (logged : OnlyLogged log) (nm : Nat) (tag : Tagged Message) (t : Nat)
    (member : .conn nm tag ∈ log) : tag.ev ≠ .entry (.rttCleared t) :=
  fun shape => nomatch logged nm tag _ member shape

theorem nothing_reclaimed (logged : OnlyLogged log) (nm : Nat) (tag : Tagged Message) (t : Nat)
    (member : .conn nm tag ∈ log) : tag.ev ≠ .entry (.reclaimed t) :=
  fun shape => nomatch logged nm tag _ member shape

end OnlyLogged

/-- The clause says exactly these three things. -/
theorem onlyLogged_iff {log : List (HostEv Message)} : OnlyLogged log ↔
    (∀ nm (tag : Tagged Message) t, .conn nm tag ∈ log → tag.ev ≠ .entry (.wire (.closeRequested t))) ∧
    (∀ nm (tag : Tagged Message) t, .conn nm tag ∈ log → tag.ev ≠ .entry (.rttCleared t)) ∧
    ∀ nm (tag : Tagged Message) t, .conn nm tag ∈ log → tag.ev ≠ .entry (.reclaimed t) := by
  refine ⟨fun logged => ⟨logged.no_wire_close, logged.no_rtt_cleared, logged.nothing_reclaimed⟩,
    fun ⟨closed, cleared, reclaimed⟩ nm tag e member shape => ?_⟩
  cases never : neverLogged e with
  | false => rfl
  | true =>
    unfold neverLogged at never
    split at never
    · exact (closed nm tag _ member shape).elim
    · exact (cleared nm tag _ member shape).elim
    · exact (reclaimed nm tag _ member shape).elim
    · cases never

end TcpLayerTopInv
