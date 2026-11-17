module

public import ByteStream.Service

@[expose] public section

/-!
# Scheduled service

A scheduled source drain repeatedly pulls until the source is empty. The
service laws guarantee that such a drain terminates and leaves no enabled
event. This includes delivery, grants, end notices and closure, rather than
allowing one class of notices to stand in for another. Intervening commands
or transport arrivals start another drain; transport sends require separate
transport opportunities, as stated in `Obligations.progress`.
-/

namespace ByteStream.Service

/-- A bound on the number of events a drain can still transfer. Undelivered
bytes count individually because the service allows arbitrary nonempty cuts.
Flags count once even when their notice is not currently enabled. -/
def State.pending (s : State) : Nat :=
  s.send.released.length + (if s.send.demand.isSome then 1 else 0) + s.recv.hist.held +
    (if s.recv.reported then 0 else 1) + (if s.failureReported then 0 else 1) +
    (if s.send.reported then 0 else 1) + (if s.closed then 0 else 1)

theorem pull_decreases {cfg : Config} {s s' : State} (inv : Inv cfg s) {e : Event}
    (he : s.pull cfg e = some s') : s'.pending < s.pending := by
  cases e with
  | writeGrant l cap =>
    simp only [State.pull] at he
    split at he
    · simp at he
    · rename_i m hm
      split at he
      · cases he
        simp [State.pending, hm]
      · simp at he
  | writeReleased l =>
    simp only [State.pull] at he
    split at he
    · rename_i hc
      cases he
      have hlen := List.length_erase_of_mem hc.2
      have hpos := List.length_pos_of_mem hc.2
      simp only [State.pending]
      omega
    · simp at he
  | data b l =>
    simp only [State.pull] at he
    split at he
    · rename_i hc
      cases he
      have hl := (inv.recv.extend hc.2.2.2.1 hc.2.2.2.2.1).2
      have hp := inv.recv.1.length_le
      simp only [List.length_append] at hl
      have hb : 0 < b.length := by simpa using List.length_pos_iff.mpr hc.2.2.2.1
      simp only [State.pending, DirectionHistory.held, hc.2.2.1, Bool.false_eq_true,
        ↓reduceIte, List.length_append]
      omega
    · simp at he
  | ended e =>
    simp only [State.pull] at he
    split at he
    · rename_i hc
      cases e <;> cases he <;>
        simp [State.pending, DirectionHistory.held, hc.2.1, hc.2.2.1, hc.2.2.2] <;> omega
    · simp at he
  | failed f =>
    simp only [State.pull] at he
    split at he
    · rename_i hc
      cases he
      simp [State.pending, hc.2]
    · simp at he
  | writeFinished =>
    simp only [State.pull] at he
    split at he
    · rename_i hc
      cases he
      simp [State.pending, hc.2]
    · simp at he
  | closed =>
    simp only [State.pull] at he
    split at he
    · rename_i hc
      cases he
      have := s.recv.hist.held_abandon_le
      simp only [State.pending, hc.1, Bool.false_eq_true, ↓reduceIte, ↓reduceIte]
      omega
    · simp at he

/-- A finite sequence of source pulls, with no intervening producer call. -/
inductive Implementation.Pulls (i : Implementation) : i.Machine → List Event → i.Machine → Prop
  | nil {s} : Pulls i s [] s
  | cons {s s' q e es} : i.next s = some (some e, s') → Pulls i s' es q → Pulls i s (e :: es) q

/-- Every reachable state admits a finite scheduled drain, bounded by the
spec's pending work, after which no event remains enabled. No fairness or
delivery assumption is hidden in the implementation or its configuration. -/
theorem Obligations.drain {i : Implementation} (h : Obligations i) {cfg : Config} {s : i.Machine}
    {tr : List Action} {g : State} (hr : i.Run cfg s tr) (hg : replay cfg tr = some g) :
    ∃ es q g', i.Pulls s es q ∧ es.length ≤ g.pending ∧
      i.Run cfg q (tr ++ es.map Action.pull) ∧
      replay cfg (tr ++ es.map Action.pull) = some g' ∧ ∀ e, g'.pull cfg e = none := by
  obtain ⟨⟨ev, q⟩, hn⟩ := (h.total cfg s tr hr).2.1
  cases ev with
  | none =>
    refine ⟨[], s, g, .nil, Nat.zero_le _, by simpa using hr, by simpa using hg, ?_⟩
    intro e
    cases he : g.pull cfg e with
    | none => rfl
    | some g' =>
      obtain ⟨e', q', hq⟩ := (h.progress cfg s tr g hr hg).1 ⟨e, by simp [he]⟩
      rw [hn] at hq
      cases hq
  | some e =>
    have hr' : i.Run cfg q (tr ++ [.pull e]) := .pull hr hn
    obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.mp (h.safety cfg q _ hr')
    have step : g.pull cfg e = some g' := by
      rw [replay_append, hg] at hg'
      exact hg'
    have decrease := pull_decreases (Inv.replay hg) step
    obtain ⟨es, q', g'', hp, hb, hrun, hrep, hempty⟩ := h.drain hr' hg'
    refine ⟨e :: es, q', g'', .cons hn hp, ?_, ?_, ?_, hempty⟩
    · simp only [List.length_cons]; omega
    · simpa [List.map_cons, List.append_assoc] using hrun
    · simpa [List.map_cons, List.append_assoc] using hrep
termination_by g.pending

/-- Remaining bytes plus the ordered send barrier. -/
def State.sendPending (s : State) : Nat :=
  s.send.hist.held + (if s.send.hist.cleanEnd then 0 else 1)

theorem transmit_decreases {cfg : Config} {s s' : State} (inv : Inv cfg s) {room : Nat} {w : Wire}
    (hw : s.transmit room w = some s') : s'.sendPending < s.sendPending := by
  cases w with
  | bytes b =>
    simp only [State.transmit] at hw
    split at hw
    · rename_i hc
      cases hw
      have hl := (inv.send.extend hc.2.1 hc.2.2.2).2
      have hp := inv.send.1.length_le
      have hb := List.length_pos_iff.mpr hc.2.1
      simp only [List.length_append] at hl
      simp only [State.sendPending, DirectionHistory.held, hc.1, Bool.false_eq_true,
        ↓reduceIte, List.length_append]
      omega
    · simp at hw
  | fin =>
    simp only [State.transmit] at hw
    split at hw
    · rename_i hc
      cases hw
      simp [State.sendPending, DirectionHistory.held, hc.2.1]
    · simp at hw

/-- Consecutive transport opportunities with the stated byte capacity. -/
inductive Implementation.Transmits (i : Implementation) (room : Nat) :
    i.Machine → List Wire → i.Machine → Prop
  | nil {s} : Transmits i room s [] s
  | cons {s s' q w ws} : i.transmit s room = some (some w, s') →
      Transmits i room s' ws q → Transmits i room s (w :: ws) q

/-- Repeated transport opportunities exhaust enabled sends in finitely many
calls. With no byte capacity the result may still be blocked on data;
otherwise each data transfer advances the delivered prefix. -/
theorem Obligations.flush {i : Implementation} (h : Obligations i) {cfg : Config} {s : i.Machine}
    {tr : List Action} {g : State} (room : Nat) (hr : i.Run cfg s tr) (hg : replay cfg tr = some g) :
    ∃ ws q g', i.Transmits room s ws q ∧ ws.length ≤ g.sendPending ∧
      i.Run cfg q (tr ++ ws.map (Action.transmit room)) ∧
      replay cfg (tr ++ ws.map (Action.transmit room)) = some g' ∧ ∀ w, g'.transmit room w = none := by
  obtain ⟨⟨out, q⟩, hn⟩ := (h.total cfg s tr hr).2.2.1 room
  cases out with
  | none =>
    refine ⟨[], s, g, .nil, Nat.zero_le _, by simpa using hr, by simpa using hg, ?_⟩
    intro w
    cases hw : g.transmit room w with
    | none => rfl
    | some g' =>
      obtain ⟨w', q', hq⟩ := (h.progress cfg s tr g hr hg).2.1 room ⟨w, by simp [hw]⟩
      rw [hn] at hq
      cases hq
  | some w =>
    have hr' : i.Run cfg q (tr ++ [.transmit room w]) := .transmit hr hn
    obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.mp (h.safety cfg q _ hr')
    have step : g.transmit room w = some g' := by
      rw [replay_append, hg] at hg'
      exact hg'
    have decrease := transmit_decreases (Inv.replay hg) step
    obtain ⟨ws, q', g'', hp, hb, hrun, hrep, hempty⟩ := h.flush room hr' hg'
    refine ⟨w :: ws, q', g'', .cons hn hp, ?_, ?_, ?_, hempty⟩
    · simp only [List.length_cons]; omega
    · simpa [List.map_cons, List.append_assoc] using hrun
    · simpa [List.map_cons, List.append_assoc] using hrep
termination_by g.sendPending

#print axioms pull_decreases
#print axioms Obligations.drain
#print axioms transmit_decreases
#print axioms Obligations.flush

end ByteStream.Service
