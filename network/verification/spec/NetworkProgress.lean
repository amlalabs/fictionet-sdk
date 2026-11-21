module

public import NetworkRuns

@[expose] public section

/-! # Fair runs dispose of every held packet

Spec-only: this file imports no translation.

`eventually_disposed` is the liveness fact behind `RequiredRefinement.progress`.
Along any sequence of model states that starts at the initial state and
follows a sequence of actions, if the sequence is `Fair` then every held
packet is eventually gone for good: pulled or dropped, with its occurrence
number never held again.

Fairness requires reaching held packets' deadlines, polling every configured
port repeatedly, and reaching a time after which waiting conditions release.
Once idle, the clock may remain fixed, including at the last deadline.

The proof uses the exact finite counter. `remaining` is the counter's limit
minus packets already delivered or dropped. No action increases it, and every
successful pull decreases it. After a packet's deadline is reached, polling its
port either removes it or spends one unit of this finite budget. This also
covers new arrivals and releases at that exact timestamp.

A row that is gone stays gone: new rows are numbered at or above `taken`, and
the row's number is below it (`gone_evaluate`).
-/

namespace NetworkSpec

/-- The old unbounded-clock scheduling condition implies deadline fairness.
The converse need not hold: a network that finishes can leave its clock fixed. -/
theorem fair_of_unbounded_clock (states : Nat → State) (actions : Nat → Action)
    (clock : ∀ bound start, ∃ i, start ≤ i ∧ bound ≤ (states i).now)
    (pulls : ∀ port start, port < (states 0).config.links.length →
      ∃ i, start ≤ i ∧ actions i = .next port)
    (releases : ∀ i h, h ∈ (states i).held → h.due = none →
      ∃ bound, ∀ now, bound ≤ now → condition (states 0).config now h.packet.source h.target ≠ .hold) :
    Fair states actions := by
  refine ⟨?_, pulls, ?_⟩
  · intro i h _ due _
    exact clock due i
  · intro i h held waiting
    obtain ⟨bound, released⟩ := releases i h held waiting
    obtain ⟨j, ij, reached⟩ := clock bound i
    exact ⟨bound, j, ij, reached, released⟩

/-- `model` is the model's states along `actions`, from the initial state. -/
def Follows (c : Config) (model : Nat → State) (actions : Nat → Action) : Prop :=
  model 0 = initial c ∧ ∀ n, (evaluate (model n) (actions n)).1 = model (n + 1)

/-- No held row carries the occurrence number `o`. -/
def Gone (o : Nat) (s : State) : Prop := ∀ x ∈ s.held, x.packet.ordinal ≠ o

/-! ## One action -/

/-- A number below `taken` that no row carries is never carried again. -/
theorem gone_evaluate {s : State} {o : Nat} (below : o < s.taken) (gone : Gone o s) (a : Action) :
    Gone o (evaluate s a).1 := by
  cases a with
  | step now source packets =>
    rw [evaluate_step]
    obtain ⟨new, hl, rows⟩ := step_held s now source packets
    intro x m
    rw [hl] at m
    rcases List.mem_append.1 m with m | m
    · obtain ⟨y, my, e⟩ := List.mem_filterMap.1 m
      rw [(keepOf_some e).1]
      exact gone y my
    · have := (rows x m).1
      omega
  | next port =>
    rw [evaluate_next]
    rcases next_cases s port with ⟨_, q⟩ | ⟨h, _, _, q⟩
    · rw [q]
      exact gone
    · rw [q]
      intro x m
      exact gone x (List.mem_filter.1 m).1

/-- A held row after one action: a row with its packet and target is still
held, the very same row if it had a due time, or its number is gone. -/
theorem follow_evaluate {c : Config} {s : State} (g : Good c s) {x : Held} (m : x ∈ s.held)
    (a : Action) :
    (∃ y ∈ (evaluate s a).1.held, y.packet = x.packet ∧ y.target = x.target ∧
      (x.due ≠ none → y = x)) ∨ Gone x.packet.ordinal (evaluate s a).1 := by
  cases a with
  | step now source packets =>
    rw [evaluate_step]
    obtain ⟨new, hl, rows⟩ := step_held s now source packets
    rcases released s.config (max s.now now) x with ⟨k, e1, _, kp, kt, same, _⟩ | ⟨e1, _⟩
    · refine .inl ⟨k, ?_, kp, kt, ?_⟩
      · rw [hl]
        exact List.mem_append_left _ (List.mem_filterMap.2 ⟨x, m, e1⟩)
      · intro due
        rcases same with same | ⟨waiting, _⟩
        · exact same
        · exact absurd waiting due
    · refine .inr ?_
      intro y my
      rw [hl] at my
      rcases List.mem_append.1 my with my | my
      · obtain ⟨z, mz, e⟩ := List.mem_filterMap.1 my
        intro same
        rw [(keepOf_some e).1] at same
        have zx : z = x := sorted_inj g.sorted mz m same
        rw [zx, e1] at e
        cases e
      · have := (rows y my).1
        have := g.below x m
        omega
  | next port =>
    rw [evaluate_next]
    rcases next_cases s port with ⟨_, q⟩ | ⟨h, _, _, q⟩
    · rw [q]
      exact .inl ⟨x, m, rfl, rfl, fun _ => rfl⟩
    · rw [q]
      by_cases same : x.packet.ordinal = h.packet.ordinal
      · refine .inr ?_
        intro y my
        have := (List.mem_filter.1 my).2
        simp only [bne_iff_ne, ne_eq] at this
        rw [same]
        exact this
      · exact .inl ⟨x, List.mem_filter.2 ⟨m, by simpa using same⟩, rfl, rfl, fun _ => rfl⟩

/-! ## Along a sequence -/

theorem follows_good {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions) : ∀ n, Good c (model n) := by
  intro n
  induction n with
  | zero =>
    rw [f.1]
    exact initial_good c
  | succ n ih =>
    rw [← f.2 n]
    exact evaluate_good ih _

theorem follows_now {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions) (n : Nat) : ∀ k, (model n).now ≤ (model (n + k)).now := by
  intro k
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    show _ ≤ (model (n + k + 1)).now
    rw [← f.2 (n + k)]
    exact Nat.le_trans ih (evaluate_now_le _ _)

theorem follows_taken {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions) (n : Nat) : ∀ k, (model n).taken ≤ (model (n + k)).taken := by
  intro k
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    show _ ≤ (model (n + k + 1)).taken
    rw [← f.2 (n + k)]
    exact Nat.le_trans ih (evaluate_taken_le _ _)

theorem follows_gone {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions) {o j : Nat} (below : o < (model j).taken)
    (gone : Gone o (model j)) : ∀ k, Gone o (model (j + k)) := by
  intro k
  induction k with
  | zero => exact gone
  | succ k ih =>
    show Gone o (model (j + k + 1))
    rw [← f.2 (j + k)]
    exact gone_evaluate (Nat.lt_of_lt_of_le below (follows_taken f j k)) ih _

/-- A held row, any number of actions later: a row with its packet and target
is still held, the very same row if it had a due time, or its number is gone. -/
theorem follows_row {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions) {i : Nat} {x : Held} (m : x ∈ (model i).held) :
    ∀ k, (∃ y ∈ (model (i + k)).held, y.packet = x.packet ∧ y.target = x.target ∧
      (x.due ≠ none → y = x)) ∨ Gone x.packet.ordinal (model (i + k)) := by
  intro k
  induction k with
  | zero => exact .inl ⟨x, m, rfl, rfl, fun _ => rfl⟩
  | succ k ih =>
    show (∃ y ∈ (model (i + k + 1)).held, y.packet = x.packet ∧ y.target = x.target ∧
      (x.due ≠ none → y = x)) ∨ Gone x.packet.ordinal (model (i + k + 1))
    rcases ih with ⟨y, my, yp, yt, same⟩ | gone
    · have next := follow_evaluate (follows_good f (i + k)) my (actions (i + k))
      rw [f.2 (i + k)] at next
      rcases next with ⟨z, mz, zp, zt, same'⟩ | gone
      · refine .inl ⟨z, mz, zp.trans yp, zt.trans yt, ?_⟩
        intro due
        have yx := same due
        have ydue : y.due ≠ none := by
          rw [yx]
          exact due
        exact (same' ydue).trans yx
      · rw [yp] at gone
        exact .inr gone
    · have below : x.packet.ordinal < (model (i + k)).taken :=
        Nat.lt_of_lt_of_le ((follows_good f i).below x m) (follows_taken f i k)
      have next := gone_evaluate below gone (actions (i + k))
      rw [f.2 (i + k)] at next
      exact .inr next

/-- A number that is gone, and was held before, is gone from then on. -/
theorem gone_forever {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions) {i j : Nat} {h : Held} (m : h ∈ (model i).held) (ij : i ≤ j)
    (gone : Gone h.packet.ordinal (model j)) :
    ∃ j', i ≤ j' ∧ ∀ k, j' ≤ k → Gone h.packet.ordinal (model k) := by
  refine ⟨j, ij, ?_⟩
  intro k jk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le jk
  obtain ⟨n0, rfl⟩ := Nat.exists_eq_add_of_le ij
  exact follows_gone f
    (Nat.lt_of_lt_of_le ((follows_good f i).below h m) (follows_taken f i n0)) gone n

/-- Delivered and dropped packets cannot be pending or accepted again. -/
def disposed (s : State) : Nat := s.delivered + s.drops.total

/-- A finite budget for future delivery: pending packets and the remaining
counter space. Each successful pull strictly decreases it. -/
def remaining (s : State) : Nat := Limit - disposed s

theorem take_below (s : State) (source : Port) (packets : List Bytes) (notes : List DropNote)
    (below : s.taken < Limit) : (take s source packets notes).1.taken < Limit := by
  induction packets generalizing s notes with
  | nil => exact below
  | cons b bs ih =>
    by_cases room : s.taken + 1 < Limit
    · rw [take_cons source b bs notes room]
      apply ih
      rw [(arrive_spec s source b).2.2.2.1]
      exact room
    · rw [take_full source (b :: bs) notes room]
      exact below

theorem evaluate_below (s : State) (a : Action) (below : s.taken < Limit) :
    (evaluate s a).1.taken < Limit := by
  cases a with
  | step now source packets =>
    change (step s now source packets).1.taken < Limit
    have advanced : (advance s now).1.taken < Limit := by
      rw [(advance_spec s now).2.2.1]
      exact below
    by_cases attached : source < s.config.links.length
    · rw [step_valid attached]
      exact take_below _ _ _ _ advanced
    · rw [step_invalid attached]
      exact advanced
  | next port =>
    change (next s port).1.taken < Limit
    rcases next_cases s port with ⟨_, q⟩ | ⟨_, _, _, q⟩ <;> rw [q] <;> exact below

theorem disposed_arrive (s : State) (source : Port) (bytes : Bytes) :
    disposed s ≤ disposed (arrive s source bytes).1 := by
  rcases arrive_cases s source bytes with ⟨reason, e⟩ | ⟨h, _, e⟩
  · rw [e]
    simp only [disposed, total_add]
    omega
  · rw [e]
    exact Nat.le_refl _

theorem disposed_take (s : State) (source : Port) (packets : List Bytes) (notes : List DropNote) :
    disposed s ≤ disposed (take s source packets notes).1 := by
  induction packets generalizing s notes with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    by_cases room : s.taken + 1 < Limit
    · rw [take_cons source b bs notes room]
      exact Nat.le_trans (disposed_arrive s source b) (ih _ _)
    · rw [take_full source (b :: bs) notes room]
      exact Nat.le_refl _

theorem disposed_evaluate (s : State) (a : Action) :
    disposed s ≤ disposed (evaluate s a).1 := by
  cases a with
  | step now source packets =>
    change disposed s ≤ disposed (step s now source packets).1
    have advanced : disposed s ≤ disposed (advance s now).1 := by
      rw [advance_eq]
      simp only [disposed, Counts.total]
      omega
    by_cases attached : source < s.config.links.length
    · rw [step_valid attached]
      exact Nat.le_trans advanced (disposed_take _ _ _ _)
    · rw [step_invalid attached]
      exact advanced
  | next port =>
    change disposed s ≤ disposed (next s port).1
    rcases next_cases s port with ⟨_, q⟩ | ⟨_, _, _, q⟩
    · rw [q]; exact Nat.le_refl _
    · rw [q]; simp only [disposed]; omega

theorem remaining_evaluate (s : State) (a : Action) :
    remaining (evaluate s a).1 ≤ remaining s := by
  have h := disposed_evaluate s a
  unfold remaining
  omega

theorem follows_below {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions) : ∀ n, (model n).taken < Limit := by
  intro n
  induction n with
  | zero => rw [f.1]; simp [initial, Limit]
  | succ n ih => rw [← f.2 n]; exact evaluate_below _ _ ih

theorem follows_remaining {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions) (k : Nat) :
    ∀ n, remaining (model (k + n)) ≤ remaining (model k) := by
  intro n
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    show remaining (model (k + n + 1)) ≤ _
    rw [← f.2 (k + n)]
    exact Nat.le_trans (remaining_evaluate _ _) ih

/-- A pull at a pending packet's deadline succeeds. It removes that packet,
or decreases the finite delivery budget while leaving the packet pending. -/
theorem pull_remaining {c : Config} {s : State} (g : Good c s) (below : s.taken < Limit)
    {h : Held} {d : Time} (m : h ∈ s.held) (due : h.due = some d) (ripe : d ≤ s.now) :
    Gone h.packet.ordinal (next s h.target).1 ∨
      (h ∈ (next s h.target).1.held ∧ remaining (next s h.target).1 < remaining s) := by
  have ready_h : ready s h.target h = true := ready_iff.2 ⟨rfl, d, due, ripe⟩
  rcases next_cases s h.target with ⟨bad, _⟩ | ⟨h', _, chosen, q⟩
  · rcases bad with bad | bad
    · exact absurd (g.bounded.1 h m) bad
    · have impossible := chosen_none.1 bad h m
      rw [ready_h] at impossible
      cases impossible
  · rw [q]
    by_cases same : h'.packet.ordinal = h.packet.ordinal
    · left
      intro y my
      have ne := (List.mem_filter.1 my).2
      simp only [bne_iff_ne, ne_eq] at ne
      rw [← same]
      exact ne
    · right
      refine ⟨List.mem_filter.2 ⟨m, by simpa using Ne.symm same⟩, ?_⟩
      have counted := g.counted
      have nonempty := List.length_pos_of_mem m
      unfold Accounted at counted
      simp only [remaining, disposed]
      omega

/-- Once the packet is due, a fair pull either removes it or spends one
unit of the delivery budget. No later clock tick is required. -/
theorem pull_round {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions)
    (pulls : ∀ port start, port < c.links.length → ∃ i, start ≤ i ∧ actions i = .next port)
    {h : Held} {d : Time} (due : h.due = some d) {k : Nat} (m : h ∈ (model k).held)
    (ripe : d ≤ (model k).now) :
    ∃ j, k ≤ j ∧ (Gone h.packet.ordinal (model j) ∨
      (h ∈ (model j).held ∧ d ≤ (model j).now ∧
        remaining (model j) < remaining (model k))) := by
  have g := follows_good f k
  have linked : h.target < c.links.length := by
    have bound := g.bounded.1 h m
    rw [g.config] at bound
    exact bound
  obtain ⟨j0, le, act⟩ := pulls h.target k linked
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
  rcases follows_row f m n with ⟨y, my, _, _, same⟩ | gone
  · have yh : y = h := same (by rw [due]; simp)
    rw [yh] at my
    have ripe' := Nat.le_trans ripe (follows_now f k n)
    have step : (next (model (k + n)) h.target).1 = model (k + n + 1) := by
      have hs := f.2 (k + n)
      rw [act] at hs
      exact hs
    have pulled := pull_remaining (follows_good f (k + n)) (follows_below f (k + n)) my due ripe'
    rw [step] at pulled
    rcases pulled with gone | ⟨still, fewer⟩
    · exact ⟨k + n + 1, by omega, .inl gone⟩
    · exact ⟨k + n + 1, by omega, .inr ⟨still,
        Nat.le_trans ripe' (follows_now f (k + n) 1),
        Nat.lt_of_lt_of_le fewer (follows_remaining f k n)⟩⟩
  · exact ⟨k + n, by omega, .inl gone⟩

theorem pulled_within {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions)
    (pulls : ∀ port start, port < c.links.length → ∃ i, start ≤ i ∧ actions i = .next port)
    {h : Held} {d : Time} (due : h.due = some d) :
    ∀ (budget k : Nat), h ∈ (model k).held → d ≤ (model k).now →
      remaining (model k) ≤ budget → ∃ j, k ≤ j ∧ Gone h.packet.ordinal (model j) := by
  intro budget
  induction budget with
  | zero =>
    intro k m ripe le
    obtain ⟨j, kj, gone | ⟨_, _, fewer⟩⟩ := pull_round f pulls due m ripe
    · exact ⟨j, kj, gone⟩
    · omega
  | succ b ih =>
    intro k m ripe le
    obtain ⟨j, kj, gone | ⟨still, ripe', fewer⟩⟩ := pull_round f pulls due m ripe
    · exact ⟨j, kj, gone⟩
    · obtain ⟨j', jj, gone⟩ := ih j still ripe' (by omega)
      exact ⟨j', by omega, gone⟩

/-- A held row with a due time is eventually gone for good, when the clock
reaches held rows' due times and every configured port keeps being pulled. -/
theorem disposed_due {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions)
    (clock : ∀ i h, h ∈ (model i).held → ∀ due, h.due = some due →
      ∃ j, i ≤ j ∧ due ≤ (model j).now)
    (pulls : ∀ port start, port < c.links.length → ∃ i, start ≤ i ∧ actions i = .next port)
    {i : Nat} {h : Held} {d : Time} (m : h ∈ (model i).held) (due : h.due = some d) :
    ∃ j, i ≤ j ∧ ∀ k, j ≤ k → Gone h.packet.ordinal (model k) := by
  obtain ⟨i1, le, past⟩ := clock i h m d due
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
  rcases follows_row f m n with ⟨y, my, _, _, same⟩ | gone
  · have yh : y = h := same (by rw [due]; simp)
    rw [yh] at my
    obtain ⟨j, ij, gone⟩ := pulled_within f pulls due _ (i + n) my past (Nat.le_refl _)
    exact gone_forever f m (by omega) gone
  · exact gone_forever f m (by omega) gone

/-! ## Every held packet -/

/-- Along a fair sequence of model states from the initial state, every held
packet is eventually pulled or dropped, and its occurrence number is never
held again. This holds for every configuration, valid or not. -/
theorem eventually_disposed (c : Config) (model : Nat → State) (actions : Nat → Action)
    (start : model 0 = initial c)
    (steps : ∀ n, (evaluate (model n) (actions n)).1 = model (n + 1)) :
    Fair model actions → EventuallyDisposed model := by
  intro fair i h m
  obtain ⟨clock, pulls, releases⟩ := fair
  have f : Follows c model actions := ⟨start, steps⟩
  have config : (model 0).config = c := by
    rw [start]
    rfl
  rw [config] at pulls releases
  cases hd : h.due with
  | some d => exact disposed_due f clock pulls m hd
  | none =>
    obtain ⟨bound, i1, le, past, open_after⟩ := releases i h m hd
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
    rcases follows_row f m n with ⟨y, my, yp, yt, _⟩ | gone
    · cases hy : y.due with
      | none =>
        have held := (follows_good f (i + n)).waiting y my hy
        rw [yp, yt] at held
        exact absurd held (open_after _ past)
      | some d =>
        obtain ⟨j, ij, forever⟩ := disposed_due f clock pulls my hy
        rw [yp] at forever
        exact ⟨j, by omega, forever⟩
    · exact gone_forever f m (by omega) gone

#print axioms eventually_disposed
#print axioms fair_of_unbounded_clock

end NetworkSpec
