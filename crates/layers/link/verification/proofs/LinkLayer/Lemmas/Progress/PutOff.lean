import LinkLayer.Lemmas.Progress.NsDue

/-! # Every solicitation that waits for an address test, put off to the clock

While an own address is under test and none is assigned, no solicitation can go. `Ev.nsUnsendable` for each one
owed puts its timer to the clock: what was not overdue is then not late either. -/

open _root_.Link.Nd _root_.Link.Nd.Host
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerProgress

variable {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {n : _root_.Link.Calls.NdState} {t u : Nat}

/-- `n` with the timers of the solicitations in `owed` put to `t`. -/
def putOff (n : _root_.Link.Calls.NdState) (t : Nat) (owed : List (Ip6 × Action)) : _root_.Link.Calls.NdState :=
  { n with since := fun a => if a ∈ owed.map Prod.fst then t else n.since a }

/-- What is overdue with later timers, no more than the slack after them, was overdue before. -/
theorem overdue_of_putOff {owed : List (Ip6 × Action)} (over : (putOff n t owed).Overdue c u)
    (soon : u ≤ t + c.timerSlack := by omega) : n.Overdue c u := by
  obtain ⟨on, dad | ⟨a, en, held, wait⟩ | ⟨a, act, waits, ⟨sends, late, moved⟩ | ⟨late, moved⟩⟩ | rest⟩ := over
  · exact ⟨on, .inl dad⟩
  · refine ⟨on, .inr (.inl ⟨a, en, held, ?_⟩)⟩
    dsimp only [putOff] at wait
    split at wait
    · rcases wait with ⟨_, late⟩ | ⟨_, _, _, late⟩ <;> omega
    · exact wait
  · refine ⟨on, .inr (.inr (.inl ⟨a, act, waits, .inl ⟨sends, ?_⟩⟩))⟩
    dsimp only [putOff] at late moved
    split at late
    · omega
    · rename_i kept
      rw [ite_eq_right kept] at moved
      exact ⟨late, moved⟩
  · exact ⟨on, .inr (.inr (.inl ⟨a, act, waits, .inr ⟨late, moved⟩⟩))⟩
  · exact ⟨on, .inr (.inr (.inr rest))⟩

/-- The solicitations that wait for an address test. -/
noncomputable def waiting (n : _root_.Link.Calls.NdState) : List (Ip6 × Action) :=
  open Classical in if n.AwaitsTest then n.owedNs else []

/-- With the timers of all that waits put off, nothing is late that was not overdue. -/
theorem overdue_of_late_putOff (late : Late c (putOff n t (waiting n)) u) (soon : u ≤ t + c.timerSlack := by omega) :
    n.Overdue c u := by
  by_cases waits : n.AwaitsTest
  · obtain ⟨on, dad | held | ⟨a, act, owed, ⟨late, -⟩ | ⟨late, moved⟩⟩ | rest⟩ := late
    · exact ⟨on, .inl dad⟩
    · exact overdue_of_putOff ⟨on, .inr (.inl held)⟩
    · dsimp only [putOff] at late
      have there : a ∈ n.owedNs.map Prod.fst := List.mem_map.mpr ⟨_, owed, rfl⟩
      rw [waiting, ite_eq_left waits, ite_eq_left there] at late
      omega
    · exact ⟨on, .inr (.inr (.inl ⟨a, act, owed, .inr ⟨late, moved⟩⟩))⟩
    · exact ⟨on, .inr (.inr (.inr rest))⟩
  · exact overdue_of_putOff (late.overdue waits)

/-- The events that put timers off. -/
def putOffs (t : Nat) (owed : List (Ip6 × Action)) : List _root_.Link.Calls.Ev :=
  owed.map fun p => .nsUnsendable t p.1 p.2

theorem runs_putOff {start : _root_.Link.Calls.State → Prop} {events : List _root_.Link.Calls.Ev}
    (runs : Machines.Rfc.Runs start (_root_.Link.Calls.Step c) events q) (clock : q.arp.clock = t) (on : q.nd.ipv6Disabled = false)
    (seen : q.nd.Overdue c t → q.nd.missedDeadline = true) {owed : List (Ip6 × Action)}
    (held : ∀ p ∈ owed, p ∈ q.nd.owedNs ∧ q.nd.AwaitsTest) :
    Machines.Rfc.Runs start (_root_.Link.Calls.Step c) (events ++ putOffs t owed)
      { q with nd := putOff q.nd t owed } := by
  induction owed using List.reverseRecOn with
  | nil => simpa [putOffs, putOff] using runs
  | append_singleton before last ih =>
    obtain ⟨there, waits⟩ := held last (by simp)
    rw [putOffs, List.map_append, ← List.append_assoc]
    refine .snoc (ih fun p there => held p (List.mem_append_left _ there))
      (LinkStep.nsUnsendable_iff.mpr ⟨q.nd.missedDeadline,
        { clock_le := clock.le
          ipv6_on := on
          owed := there
          awaits := waits
          missed := ⟨.inl, fun h => h.elim id fun over => seen (overdue_of_putOff over)⟩
          next := ?_ }⟩)
    subst clock
    simp only [putOff, _root_.Link.Calls.State.at, List.map_append, List.mem_append, List.map_cons, List.map_nil,
      List.mem_singleton]
    congr 2
    funext a
    split_ifs <;> simp_all

/-- What a call starts with: its clock, and the timers of all that waits put off to it. -/
noncomputable def startEvents (n : _root_.Link.Calls.NdState) (t : Nat) : List _root_.Link.Calls.Ev :=
  .tick t :: putOffs t (waiting n)

theorem mem_startEvents {e : _root_.Link.Calls.Ev} (member : e ∈ startEvents n t) :
    e = .tick t ∨ ∃ a act, e = .nsUnsendable t a act := by
  simp only [startEvents, putOffs, List.mem_cons, List.mem_map] at member
  exact member.imp_right fun ⟨p, _, same⟩ => ⟨p.1, p.2, same.symm⟩

/-- The state a call starts from. -/
noncomputable def started (q : _root_.Link.Calls.State) (t : Nat) (missed : Bool) : _root_.Link.Calls.State :=
  { q.at t with nd := { putOff q.nd t (waiting q.nd) with missedDeadline := missed } }

theorem runs_started {missed : Bool} (behind : q.arp.clock ≤ t) (on : q.nd.ipv6Disabled = false)
    (seen : _root_.Link.Calls.missedAt c q.nd t missed) :
    Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) (startEvents q.nd t) (started q t missed) := by
  have ticked : _root_.Link.Calls.Step c q (.tick t) { q.at t with nd := { q.nd with missedDeadline := missed } } :=
    ⟨behind, missed, seen, rfl⟩
  have idle : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [] q := .nil rfl
  refine runs_putOff (owed := waiting q.nd) (idle.snoc ticked) rfl on (fun over => seen.mpr (.inr over)) fun p there => ?_
  unfold waiting at there
  split at there
  · exact ⟨there, ‹_›⟩
  · cases there

/-- Nothing is late at the start of a call that is on time. -/
theorem not_late_started {missed : Bool} (settled : ¬ q.nd.Overdue c u) (soon : u ≤ t + c.timerSlack := by omega) :
    ¬ Late c (started q t missed).nd u :=
  fun late => settled (overdue_of_late_putOff late soon)

theorem putsOff_startEvents : PutsOff t n (startEvents n t) := fun waits p owed =>
  .tail _ (List.mem_map_of_mem (f := fun p : Ip6 × Action => _root_.Link.Calls.Ev.nsUnsendable t p.1 p.2)
    (by rw [waiting, ite_eq_left waits]; exact owed))

end LinkLayerProgress
