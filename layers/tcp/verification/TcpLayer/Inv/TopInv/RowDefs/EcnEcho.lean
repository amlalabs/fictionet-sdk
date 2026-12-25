import TcpProtoSpec.Progress
import TcpProtoSpec.SendStream
import RfcFormTcpReading

/-! # The ECN-Echo that starts a hold

At a congestion window of one segment an ECN-Echo holds new data for one retransmission timeout
(RFC 3168 section 6.1.2), once for a window of data. The log says which echo is the first of its
window: every earlier one is counted as a reduction, and `lastReductionOffset` only grows. -/

open TcpProtoSpec TcpProtoSpec.HostForm
set_option autoImplicit false

namespace TcpLayerEcnEcho
variable {Message : Type} {a : Agreed} {tr es : List (Entry Message)}

/-- An ECN-Echo at a congestion window of one segment, with no reduction yet for its window of data. -/
def EchoAtOne (a : Agreed) (before : List (Entry Message)) (x : Rx) : Prop :=
  x.d.action = .process ∧ x.seg.header.flags.ece = true ∧ ecnMayMark (proj before) = true ∧
    reducedThisWindow a before = false ∧ ∃ w, congestionNow before = some w ∧ w.cwnd ≤ w.smss

/-- Without a congestion window there is no echo at one segment. -/
theorem not_echo_of_no_window (none_ : congestionNow tr = none) {x : Rx} : ¬ EchoAtOne a tr x := by
  rintro ⟨-, -, -, -, w, now, -⟩
  exact nomatch none_.symm.trans now

/-- The echo is the first of its window: since every earlier one new data went, and all that had gone
by then is acknowledged. -/
def EchoAtOneSegment (a : Agreed) (before : List (Entry Message)) (x : Rx) : Prop :=
  EchoAtOne a before x ∧ ∀ j y m, before[j]? = some (.received y m) → EchoAtOne a (before.take j) y →
    sentNew a (before.take j) < sentNew a before ∧
      sentNew a (before.take j) ≤ ackedStreamOffset a (proj before)

/-- The last reduction covers the first `sent` octets of new data. -/
def CountedAt (a : Agreed) (tr : List (Entry Message)) (sent : Nat) : Prop :=
  ∃ off, lastReductionOffset a tr = some off ∧ sent ≤ off

/-- Every echo at one segment on the log is counted as a reduction of its window of data. -/
def EchoesCounted (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ j y m, tr[j]? = some (.received y m) → EchoAtOne a (tr.take j) y →
    CountedAt a tr (sentNew a (tr.take j))

/-- With every earlier echo counted, one that is not answered yet is the first of its window. -/
theorem EchoesCounted.first {x : Rx} (counted : EchoesCounted a tr) (echo : EchoAtOne a tr x) :
    EchoAtOneSegment a tr x := by
  refine ⟨echo, fun j y m at_ earlier => ?_⟩
  obtain ⟨off, last, most⟩ := counted j y m at_ earlier
  have fresh := echo.2.2.2.1
  unfold reducedThisWindow at fresh
  rw [last] at fresh
  have open_ := of_decide_eq_false fresh
  omega

theorem sentNew_snoc_le (a : Agreed) (tr : List (Entry Message)) (e : Entry Message) :
    sentNew a tr ≤ sentNew a (tr ++ [e]) := by
  conv_rhs => unfold sentNew
  rw [prefixes_append_singleton, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

theorem sentNew_append_le (a : Agreed) (tr es : List (Entry Message)) :
    sentNew a tr ≤ sentNew a (tr ++ es) := by
  induction es using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton pre e ih =>
    rw [← List.append_assoc]
    exact ih.trans (sentNew_snoc_le a _ e)

/-- The data sent stays the same over entries that send nothing new. -/
theorem sentNew_quiet (quiet : ∀ j s n, tr.length ≤ j → (tr ++ es)[j]? = some (.sent s n) →
    newOctets a (proj ((tr ++ es).take j)) s.seg = 0) : sentNew a (tr ++ es) = sentNew a tr := by
  induction es using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton pre e ih =>
    rw [← List.append_assoc] at quiet ⊢
    have before := ih fun j s n late sent => by
      obtain ⟨inside, -⟩ := List.getElem?_eq_some_iff.mp sent
      have := quiet j s n late (by rw [List.getElem?_append_left inside]; exact sent)
      rwa [List.take_append_of_le_length inside.le] at this
    rw [TcpProtoSpec.SendStream.sentNew_snoc, before]
    cases e with
    | sent s n =>
      have := quiet (tr ++ pre).length s n (by simp) List.getElem?_concat_length
      rw [List.take_left] at this
      dsimp only
      rw [this, Nat.add_zero]
    | _ => rfl

/-- One entry leaves the last reduction, or it is one, of all the data sent before it. -/
theorem lastReductionOffset_snoc (a : Agreed) (tr : List (Entry Message)) (e : Entry Message) :
    lastReductionOffset a (tr ++ [e]) = lastReductionOffset a tr ∨
      lastReductionOffset a (tr ++ [e]) = some (sentNew a tr) := by
  unfold lastReductionOffset
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  repeat' split
  all_goals first | exact Or.inl rfl | exact Or.inr rfl

theorem lastReductionOffset_le {off : Nat} (last : lastReductionOffset a tr = some off) :
    off ≤ sentNew a tr := by
  induction tr using List.reverseRecOn with
  | nil => cases last
  | append_singleton pre e ih =>
    refine Nat.le_trans ?_ (sentNew_snoc_le a pre e)
    rcases lastReductionOffset_snoc a pre e with same | now
    · exact ih (same.symm.trans last)
    · rw [now] at last
      exact (Option.some.inj last).ge

/-- What is counted stays counted. -/
theorem CountedAt.append {sent : Nat} (counted : CountedAt a tr sent) (es : List (Entry Message)) :
    CountedAt a (tr ++ es) sent := by
  induction es using List.reverseRecOn with
  | nil => rwa [List.append_nil]
  | append_singleton pre e ih =>
    obtain ⟨off, last, most⟩ := ih
    rw [← List.append_assoc]
    rcases lastReductionOffset_snoc a (tr ++ pre) e with same | now
    · exact ⟨off, same.trans last, most⟩
    · exact ⟨_, now, most.trans (lastReductionOffset_le last)⟩

/-- A step of the host counts the echoes it adds. -/
theorem EchoesCounted.append (counted : EchoesCounted a tr)
    (new : ∀ j y m, es[j]? = some (.received y m) → EchoAtOne a (tr ++ es.take j) y →
      CountedAt a (tr ++ es) (sentNew a (tr ++ es.take j))) : EchoesCounted a (tr ++ es) := by
  intro j y m at_ echo
  by_cases old : j < tr.length
  · rw [List.getElem?_append_left old] at at_
    rw [List.take_append_of_le_length old.le] at echo ⊢
    exact (counted j y m at_ echo).append es
  · have late := Nat.le_of_not_lt old
    rw [List.getElem?_append_right late] at at_
    rw [List.take_append, List.take_of_length_le late] at echo ⊢
    exact new _ y m at_ echo

/-- A step without an arrival adds no echo. -/
theorem EchoesCounted.quiet (counted : EchoesCounted a tr) (none_ : ∀ y m, .received y m ∉ es) :
    EchoesCounted a (tr ++ es) :=
  counted.append fun _ y m at_ _ => absurd (List.mem_of_getElem? at_) (none_ y m)

/-- An arrival that is an echo at one segment is counted once the last reduction covers all the data
sent, as the row's `reduced_until` says after the cut. -/
theorem EchoesCounted.arrival {x : Rx} {m : RecvMore} (counted : EchoesCounted a tr)
    (none_ : ∀ y m, .received y m ∉ es)
    (cut : EchoAtOne a tr x → CountedAt a (tr ++ .received x m :: es) (sentNew a tr)) :
    EchoesCounted a (tr ++ .received x m :: es) := by
  refine counted.append fun j y m' at_ echo => ?_
  cases j with
  | zero =>
    cases at_
    rw [List.take_zero, List.append_nil] at echo ⊢
    exact cut echo
  | succ j =>
    rw [List.getElem?_cons_succ] at at_
    exact absurd (List.mem_of_getElem? at_) (none_ y m')

end TcpLayerEcnEcho
