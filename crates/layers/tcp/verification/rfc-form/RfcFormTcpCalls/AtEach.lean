import RfcFormTcpCalls

/-! # What holds of each event of a log

`PathLimitOk`, `ReleaseClosesOk` and `TimerRunsWhileKept` ask something of each event of a log and of what the log
told the host before it. `AtEach` is that shape. It holds on when the log grows by events for which it holds, and
across an event that tells the host nothing. -/

namespace TcpProtoSpec
namespace HostCalls

open HostForm

variable {Message : Type}

theorem toHostLog_append (l₁ l₂ : List (CallsEv Message)) :
    toHostLog (l₁ ++ l₂) = toHostLog l₁ ++ toHostLog l₂ := by
  induction l₁ with
  | nil => rfl
  | cons e rest ih =>
    cases e <;> simp [toHostLog, ih, List.append_assoc]

/-- What a log says to the host past an event with no host event. -/
theorem toHostLog_take_insert {l m : List (CallsEv Message)} {e : CallsEv Message}
    (hostless : toHostLog [e] = []) (k : Nat) :
    toHostLog ((l ++ [e] ++ m).take (l.length + (k + 1))) = toHostLog ((l ++ m).take (l.length + k)) := by
  have cut : ∀ (r : List (CallsEv Message)) j, (l ++ r).take (l.length + j) = l ++ r.take j :=
    fun r j => by rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
  rw [List.append_assoc, cut, cut, show ([e] ++ m).take (k + 1) = [e] ++ m.take k from rfl,
    toHostLog_append, toHostLog_append, toHostLog_append, hostless, List.nil_append]

/-- `P` holds of each event of the log and of what the log told the host before it. -/
def AtEach (P : List (HostEv Message) → CallsEv Message → Prop) (log : List (CallsEv Message)) : Prop :=
  ∀ i x, log[i]? = some x → P (toHostLog (log.take i)) x

variable {P : List (HostEv Message) → CallsEv Message → Prop} {l d m : List (CallsEv Message)} {e : CallsEv Message}

theorem AtEach.nil : AtEach P [] :=
  fun _ _ at_ => by simp at at_

/-- The events of a joined log are judged by what the first part told the host, too. -/
theorem atEach_append : AtEach P (l ++ d) ↔ AtEach P l ∧ AtEach (fun pre => P (toHostLog l ++ pre)) d := by
  refine ⟨fun whole => ⟨fun i x at_ => ?_, fun i x at_ => ?_⟩, fun ⟨first, second⟩ i x at_ => ?_⟩
  · have lt := (List.getElem?_eq_some_iff.mp at_).1
    have found := whole i x (by rwa [List.getElem?_append_left lt])
    rwa [List.take_append_of_le_length lt.le] at found
  · have found := whole (l.length + i) x (by
      rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left])
    rwa [List.take_length_add_append, toHostLog_append] at found
  · by_cases lt : i < l.length
    · rw [List.getElem?_append_left lt] at at_
      rw [List.take_append_of_le_length lt.le]
      exact first i x at_
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt lt)
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at at_
      rw [List.take_length_add_append, toHostLog_append]
      exact second k x at_

theorem atEach_singleton : AtEach P [e] ↔ P [] e := by
  refine ⟨fun whole => whole 0 e rfl, fun holds i x at_ => ?_⟩
  cases i with
  | zero => exact Option.some.inj at_ ▸ holds
  | succ i => cases at_

/-- The log grows by one event for which `P` holds after it. -/
theorem AtEach.snoc (before : AtEach P l) (last : P (toHostLog l) e) : AtEach P (l ++ [e]) :=
  atEach_append.mpr ⟨before, atEach_singleton.mpr (by rwa [List.append_nil])⟩

/-- The log grows by events for which `P` holds after every log. -/
theorem AtEach.append (before : AtEach P l) (new : ∀ x ∈ d, ∀ pre, P pre x) : AtEach P (l ++ d) :=
  atEach_append.mpr ⟨before, fun _ x at_ => new x (List.mem_of_getElem? at_) _⟩

theorem AtEach.of_prefix (whole : AtEach P (l ++ d)) : AtEach P l :=
  (atEach_append.mp whole).1

/-- An event for which `P` holds, and which `P` does not see before a later event, goes in and out. -/
theorem atEach_insert (new : P (toHostLog l) e)
    (same : ∀ k x, P (toHostLog l ++ toHostLog [e] ++ toHostLog (m.take k)) x ↔
      P (toHostLog l ++ toHostLog (m.take k)) x) :
    AtEach P (l ++ [e] ++ m) ↔ AtEach P (l ++ m) := by
  simp only [atEach_append, atEach_singleton, toHostLog_append, List.append_nil]
  exact ⟨fun ⟨⟨first, _⟩, rest⟩ => ⟨first, fun k x at_ => (same k x).mp (rest k x at_)⟩,
    fun ⟨first, rest⟩ => ⟨⟨first, new⟩, fun k x at_ => (same k x).mpr (rest k x at_)⟩⟩

/-- An event that tells the host nothing is taken out. -/
theorem AtEach.drop_hostless (hostless : toHostLog [e] = []) (whole : AtEach P (l ++ [e] ++ m)) : AtEach P (l ++ m) := by
  simp only [atEach_append, toHostLog_append, hostless, List.append_nil] at whole ⊢
  exact ⟨whole.1.1, whole.2⟩

/-- An event that tells the host nothing, and for which `P` holds, is put in. -/
theorem AtEach.insert_hostless (hostless : toHostLog [e] = []) (new : ∀ pre, P pre e) (whole : AtEach P (l ++ m)) :
    AtEach P (l ++ [e] ++ m) :=
  (atEach_insert (new _) fun _ _ => by rw [hostless, List.append_nil]).mpr whole

/-! ## The timer that runs while a segment is kept -/

namespace TimerRunsWhileKept

variable {cs : Nat → List (Inc Message)}

/-- What `TimerRunsWhileKept` asks of one event. -/
theorem iff_atEach : TimerRunsWhileKept cs l ↔ AtEach (fun pre x => ∀ nm pair tx more reason,
    x = .unsentSeg nm pair tx more reason false →
      nm ∈ names pre ∧ (tx.seg.segLen = 0 ∨ timerRuns cs pre nm = true)) l :=
  ⟨fun runs i _ at_ nm pair tx more reason same => runs i nm pair tx more reason (same ▸ at_),
    fun each i nm pair tx more reason at_ => each i _ at_ nm pair tx more reason rfl⟩

theorem nil : TimerRunsWhileKept cs ([] : List (CallsEv Message)) :=
  iff_atEach.mpr .nil

/-- The log grows by events that keep no segment. -/
theorem append (runs : TimerRunsWhileKept cs l)
    (none_ : ∀ nm pair tx more reason, .unsentSeg nm pair tx more reason false ∉ d := by simp +zetaDelta) :
    TimerRunsWhileKept cs (l ++ d) :=
  iff_atEach.mpr ((iff_atEach.mp runs).append fun _ inside _ _ _ _ _ _ same => (none_ _ _ _ _ _ (same ▸ inside)).elim)

theorem of_prefix (runs : TimerRunsWhileKept cs (l ++ d)) : TimerRunsWhileKept cs l :=
  iff_atEach.mpr (iff_atEach.mp runs).of_prefix

/-- The log grows by one segment the host keeps, and the timer runs. -/
theorem put_off (runs : TimerRunsWhileKept cs l) {nm : Nat} {pair : Lookup.Pair Address} {tx : Tx} {more : SendMore}
    {reason : IpRefusal} (named : nm ∈ names (toHostLog l))
    (timer : tx.seg.segLen = 0 ∨ timerRuns cs (toHostLog l) nm = true) :
    TimerRunsWhileKept cs (l ++ [.unsentSeg nm pair tx more reason false]) :=
  iff_atEach.mpr ((iff_atEach.mp runs).snoc fun _ _ _ _ _ same => by cases same; exact ⟨named, timer⟩)

/-- An event that tells the host nothing and keeps no segment is no matter. -/
theorem insert_hostless (hostless : toHostLog [e] = [])
    (none_ : ∀ nm pair tx more reason, e ≠ .unsentSeg nm pair tx more reason false := by nofun) :
    TimerRunsWhileKept cs (l ++ [e] ++ m) ↔ TimerRunsWhileKept cs (l ++ m) := by
  rw [iff_atEach, iff_atEach]
  exact ⟨.drop_hostless hostless, .insert_hostless hostless fun _ _ _ _ _ _ same => (none_ _ _ _ _ _ same).elim⟩

/-- A log that names no connection keeps no segment, so the reading is no matter. -/
theorem of_no_names {cs' : Nat → List (Inc Message)} (runs : TimerRunsWhileKept cs l)
    (none_ : ∀ i, names (toHostLog (l.take i)) = []) : TimerRunsWhileKept cs' l := fun i nm pair tx more reason at_ =>
  absurd (runs i nm pair tx more reason at_).1 (by simp [none_ i])

end TimerRunsWhileKept

/-- The reading by which a log is allowed reads on past events that tell the host nothing and keep no segment. -/
theorem allowedReading_append {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {cookies : Option Cookie.Tag}
    (before : ∃ cs, HostReads cfgOf secret tolPpm cfg (toHostLog l) cs cookies ∧ TimerRunsWhileKept cs l)
    (hostless : toHostLog d = [])
    (none_ : ∀ nm pair tx more reason, .unsentSeg nm pair tx more reason false ∉ d := by simp +zetaDelta) :
    ∃ cs, HostReads cfgOf secret tolPpm cfg (toHostLog (l ++ d)) cs cookies ∧ TimerRunsWhileKept cs (l ++ d) := by
  obtain ⟨cs, reads, runs⟩ := before
  exact ⟨cs, by rwa [toHostLog_append, hostless, List.append_nil], runs.append none_⟩

end HostCalls
end TcpProtoSpec
