import RfcFormTcpCalls.Bridge
import RfcFormTcpCalls.OldestTo

/-! # What is left of the replies that were owed when a connection opened

A connection opens by its active OPEN, by the SYN that a listener takes, or by the SYN rebuilt from the ACK of a cookie (`opens`).
`OwedAtOpening log nm pair old`: the first replies in the queue, `old`, are what is left of those that were owed when the
connection `nm` opened. The others came to be owed later. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Message : Type} {st st' owed : OwedState} {log es since : List (CallsEv Message)} {nm : Nat}
  {pair : Lookup.Pair Address} {old later earlier rest : List QueuedReply} {reply : QueuedReply}

/-- The event opens the connection `nm`. -/
def opens (nm : Nat) : CallsEv Message → Bool
  | .host (.conn id ⟨_, _, .entry (.user _ (.openActive ..))⟩) => id == nm
  | .host (.conn id ⟨_, _, .entry (.received x _)⟩) =>
      id == nm && x.seg.isInitialSyn && !x.d.activeOpen && x.d.action == .process
  | .host (.conn id ⟨_, _, .rebuilt (.received ..)⟩) => id == nm
  | _ => false

/-- The replies that the events queue, from the state `st` on, in order. -/
def queuedBy (st : OwedState) : List (CallsEv Message) → List QueuedReply
  | [] => []
  | e :: rest => match owedStep st e with
    | some next => next.replies.drop st.replies.length ++ queuedBy next rest
    | none => []

theorem queuedBy_append (runs : owedFrom st log = some st') :
    queuedBy st (log ++ es) = queuedBy st log ++ queuedBy st' es := by
  induction log generalizing st with
  | nil => cases runs; rfl
  | cons e log ih =>
    simp only [owedFrom] at runs
    simp only [List.cons_append, queuedBy]
    split at runs
    · next step => simp only [step, ih runs, List.append_assoc]
    · cases runs

/-- An event puts replies behind the others, or takes one. -/
private theorem replies_step {e : CallsEv Message} (step : owedStep st e = some st') :
    (∃ new, st'.replies = st.replies ++ new) ∨
      ∃ earlier taken rest, st.replies = earlier ++ taken :: rest ∧ st'.replies = earlier ++ rest := by
  have took {way taken rest} (took : takeOldestTo way st.replies = some (taken, rest)) :
      ∃ earlier taken' rest', st.replies = earlier ++ taken' :: rest' ∧ rest = earlier ++ rest' := by
    obtain ⟨earlier, rest', whole, left, -⟩ := takeOldestTo_eq_some.mp took
    exact ⟨earlier, taken, rest', whole, left⟩
  cases e <;> simp only [HostCalls.owedStep] at step <;> repeat' split at step
  all_goals first
    | cases step; exact .inl ⟨_, rfl⟩
    | cases step; exact .inl ⟨[], (List.append_nil _).symm⟩
    | cases step; exact .inr (took ‹_›)
    | (cases step; next queue => exact .inr ⟨[], _, _, queue, rfl⟩)
    | cases step

/-- One reply leaves a queue in two parts: it was in the first, or that part stays. -/
private theorem split_taken (whole : old ++ later = earlier ++ reply :: rest) :
    ∃ old' later', earlier ++ rest = old' ++ later' ∧ later'.Sublist later ∧ old'.length ≤ old.length ∧
      (earlier.length < old.length → old'.length < old.length) := by
  obtain ⟨more, rfl, rfl⟩ | ⟨more, rfl, tail⟩ := List.append_eq_append_iff.mp whole
  · exact ⟨old, more ++ rest, by simp, by simp, le_rfl, fun inside => by simp at inside⟩
  · cases more with
    | nil =>
      obtain rfl : later = reply :: rest := tail.symm
      exact ⟨earlier, rest, rfl, List.sublist_cons_self .., by simp, by simp⟩
    | cons _ more =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj tail
      exact ⟨earlier ++ more, later, by simp, .refl _, by simp, by simp⟩

/-- `old` is what the queue still has of the replies that were owed when the connection `nm` of `pair` opened: what came later
stands behind them. No reset of the pair waited outside the queue then. -/
def OwedAtOpening (log : List (CallsEv Message)) (nm : Nat) (pair : Lookup.Pair Address) (old : List QueuedReply) : Prop :=
  ∃ before opening since owed now later, log = before ++ opening :: since ∧ opens nm opening = true ∧ (∀ e ∈ since, opens nm e = false) ∧
    owedState before = some owed ∧ (∀ reset ∈ owed.aborts, reset.2.pair ≠ pair) ∧ owedState log = some now ∧
    now.replies = old ++ later ∧ later.Sublist (queuedBy owed since)

theorem OwedAtOpening.queued (opened : OwedAtOpening log nm pair old) :
    ∃ now later, owedState log = some now ∧ now.replies = old ++ later :=
  have ⟨_, _, _, _, now, later, _, _, _, _, _, state, queue, _⟩ := opened
  ⟨now, later, state, queue⟩

/-- What opens a connection queues no reply. -/
private theorem owedFrom_opening {before : List (CallsEv Message)} {opening : CallsEv Message} (opened : opens nm opening = true)
    (start : owedState before = some owed) (now : owedState (before ++ opening :: since) = some st) :
    owedFrom owed since = some st := by
  have still : owedStep owed opening = some owed := by
    unfold opens at opened
    split at opened <;> first | rfl | cases opened
  rw [owedState_append, start] at now
  simpa only [Option.bind_some, owedFrom, still] using now

/-- **The log goes on, and the connection opens no second time.** -/
theorem OwedAtOpening.grows (opened : OwedAtOpening log nm pair old) (runs : owedState (log ++ es) = some st)
    (once : ∀ e ∈ es, opens nm e = false) : ∃ old', OwedAtOpening (log ++ es) nm pair old' ∧ old'.length ≤ old.length := by
  induction es generalizing log old with
  | nil => exact ⟨old, by rwa [List.append_nil], le_rfl⟩
  | cons e es ih =>
    obtain ⟨before, opening, since, owed, now, later, rfl, is, others, start, none_, state, queue, new⟩ := opened
    rw [List.forall_mem_cons] at once
    rw [List.append_cons] at runs ⊢
    obtain ⟨next, step⟩ : ∃ next, owedStep now e = some next := by
      rw [owedState_append, owedState_append, state] at runs
      cases step : owedStep now e with
      | some next => exact ⟨next, rfl⟩
      | none => simp [owedFrom, step] at runs
    have after : owedState (before ++ opening :: since ++ [e]) = some next := by
      rw [owedState_append, state]; simp [owedFrom, step]
    have queued : queuedBy owed (since ++ [e]) = queuedBy owed since ++ next.replies.drop now.replies.length := by
      rw [queuedBy_append (owedFrom_opening is start state)]; simp [queuedBy, step]
    have goes {old' later'} (parts : next.replies = old' ++ later') (new : later'.Sublist (queuedBy owed (since ++ [e]))) :
        OwedAtOpening (before ++ opening :: since ++ [e]) nm pair old' :=
      ⟨before, opening, since ++ [e], owed, next, later', by simp, is, by simpa [or_imp, forall_and] using ⟨others, once.1⟩, start, none_,
        after, parts, new⟩
    obtain ⟨mid, opened, fewer⟩ : ∃ old', OwedAtOpening (before ++ opening :: since ++ [e]) nm pair old' ∧ old'.length ≤ old.length := by
      obtain ⟨more, grown⟩ | ⟨earlier, taken, rest, whole, left⟩ := replies_step step
      · refine ⟨old, goes (later' := later ++ more) (by rw [grown, queue, List.append_assoc]) ?_, le_rfl⟩
        rw [queued, grown, List.drop_left]
        exact new.append_right _
      · obtain ⟨old', later', parts, fewer, short, -⟩ := split_taken (queue.symm.trans whole)
        exact ⟨old', goes (left.trans parts) (queued ▸ (fewer.trans new).trans (List.sublist_append_left ..)), short⟩
    exact (ih opened runs once.2).imp fun _ => .imp_right (·.trans fewer)

/-- The reply at the place `n` of the queue leaves. -/
theorem OwedAtOpening.taken (opened : OwedAtOpening log nm pair old) (state : owedState log = some st)
    (runs : owedState (log ++ es) = some st') (once : ∀ e ∈ es, opens nm e = false) {n : Nat} (inside : n < st.replies.length)
    (left : st'.replies = st.replies.eraseIdx n) :
    ∃ old', OwedAtOpening (log ++ es) nm pair old' ∧ old'.length ≤ old.length ∧ (n < old.length → old'.length < old.length) := by
  obtain ⟨before, opening, since, owed, now, later, rfl, is, others, start, none_, state', queue, new⟩ := opened
  cases Option.some.inj (state.symm.trans state')
  have first : (st.replies.take n).length = n := List.length_take_of_le inside.le
  obtain ⟨old', later', parts, fewer, short⟩ := split_taken (earlier := st.replies.take n) (reply := st.replies[n])
    (rest := st.replies.drop (n + 1)) (queue.symm.trans (by rw [List.getElem_cons_drop, List.take_append_drop]))
  rw [first] at short
  refine ⟨old', ⟨before, opening, since ++ es, owed, st', later', by simp, is, ?_, start, none_, runs,
    (left.trans (List.eraseIdx_eq_take_drop_succ ..)).trans parts, ?_⟩, short⟩
  · exact fun e inside => (List.mem_append.mp inside).elim (others e) (once e)
  · rw [queuedBy_append (owedFrom_opening is start state)]
    exact (fewer.trans new).trans (List.sublist_append_left ..)

end TcpLayerTopInv
