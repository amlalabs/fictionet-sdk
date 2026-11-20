module

public import NetworkProgress

@[expose] public section

/-! # A packet that is not lost is delivered

Spec-only, over `NetworkSpec`, with no change to its definitions.
`eventually_disposed` says a held packet is gone in the end: pulled or
dropped. A liveness proof for a protocol needs more: the packet was pulled,
at its own port, by a pull the receiver made, or the network counted a drop.

One port:

* `pull_round_at`, `pulled_within_at`, `gone_due_at`: `pull_round`,
  `pulled_within` and `disposed_due` of `NetworkProgress.lean` for one port.
  Their proofs only ever pulled the row's own port, so only that port need
  be pulled.
* `disposed_at`: a held row is gone for good when the clock reaches due
  times, conditions release waiting rows (the first and third clauses of
  `Fair`), and the row's own port keeps being pulled.

Scheduled rows:

* `leaves_by_pull`: a held row with a due time leaves only by a pull at its
  port that gives its packet. No step drops it.
* `delivered_due`: a held row with a due time is pulled at its port, when the
  clock reaches the due time and that one port keeps being pulled.

Rows a `hold` window keeps back:

* `waiting_evaluate`, `waiting_released`: a waiting row stays, is scheduled,
  or the step counts a drop. Once its condition stops holding it, it is
  scheduled or dropped.
* `held_delivered`: every held row is pulled at its port, or the network
  counts a drop at a later moment. The release clause of `Fair` is used as
  it stands.

Batches:

* `step_kept`: a step from a configured port with room for its whole batch
  counts a drop, or holds every packet of the batch as a row.
* `step_counts`: a step takes its whole batch, or leaves `taken` at
  `Limit - 1`.
* `batch_delivered`: every packet of a batch is pulled at the port its route
  gives, or the network counts a drop then or later.
* `batch_offer_delivered`, `offer_delivered`: with no `hold` window, a packet
  offered in a step that drops nothing is pulled at the port its route gives.
  This is the network's half of finite loss: after the last drop, every offer
  arrives.

`DropsAt model j` says the step from moment `j` to `j + 1` counted a drop.
Every liveness statement here ends "or the counter is full", as a room
premise: the network refuses input once `taken` is `Limit - 1`.
-/

namespace NetworkSpec

/-- No window holds packets back. A window may still drop or delay. -/
def NoHold (c : Config) : Prop := ∀ w ∈ c.windows, w.effect ≠ .hold

/-- The step from moment `j` to moment `j + 1` counted a drop. -/
def DropsAt (model : Nat → State) (j : Nat) : Prop :=
  (model j).drops.total < (model (j + 1)).drops.total

theorem condition_noHold {c : Config} (quiet : NoHold c) (now : Time) (a b : Port) :
    condition c now a b ≠ .hold := by
  unfold condition
  cases h : c.windows.find? (fun w => w.applies now a b) with
  | none =>
    intro e
    cases e
  | some w =>
    intro e
    exact quiet w (List.mem_of_find?_eq_some h) (by simpa using e)

/-- With no hold, every held row has a due time. -/
theorem Good.due {c : Config} {s : State} (g : Good c s) (quiet : NoHold c) {h : Held}
    (m : h ∈ s.held) : ∃ d, h.due = some d := by
  cases hd : h.due with
  | some d => exact ⟨d, rfl⟩
  | none => exact absurd (g.waiting h m hd) (condition_noHold quiet _ _ _)

/-! ## Drop counts only grow -/

/-- Advancing the clock drops rows or leaves the count alone. -/
theorem advance_drops (s : State) (now : Time) :
    s.drops.total ≤ (advance s now).1.drops.total := by
  rw [advance_eq]
  simp only [Counts.total]
  omega

/-- Advancing the clock counts one condition drop for each row it drops. -/
theorem advance_total (s : State) (now : Time) :
    (advance s now).1.drops.total =
      s.drops.total + (s.held.filterMap (noteOf s.config (max s.now now))).length := by
  rw [advance_eq]
  simp only [Counts.total]
  omega

theorem take_drops (s : State) (source : Port) (packets : List Bytes) (notes : List DropNote) :
    s.drops.total ≤ (take s source packets notes).1.drops.total := by
  have d := disposed_take s source packets notes
  have same := (take_spec s source packets notes).delivered
  unfold disposed at d
  omega

/-- A step counts at least the drops its clock advance counts. -/
theorem step_drops (s : State) (now : Time) (source : Port) (packets : List Bytes) :
    (advance s now).1.drops.total ≤ (step s now source packets).1.drops.total := by
  by_cases valid : source < s.config.links.length
  · rw [step_valid valid]
    exact take_drops _ _ _ _
  · rw [step_invalid valid]
    exact Nat.le_refl _

theorem evaluate_drops (s : State) (a : Action) :
    s.drops.total ≤ (evaluate s a).1.drops.total := by
  cases a with
  | step now source packets =>
    rw [evaluate_step]
    exact Nat.le_trans (advance_drops s now) (step_drops s now source packets)
  | next port =>
    rw [evaluate_next]
    rcases next_cases s port with ⟨_, q⟩ | ⟨_, _, _, q⟩ <;> rw [q] <;> exact Nat.le_refl _

theorem follows_drops {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions) (n : Nat) :
    (model n).drops.total ≤ (model (n + 1)).drops.total := by
  rw [← f.2 n]
  exact evaluate_drops _ _

/-! ## One port -/

/-- A held row with a due time leaves only by a pull at its port, and that
pull gives its packet. -/
theorem leaves_by_pull {c : Config} {s : State} (g : Good c s) {x : Held} (m : x ∈ s.held)
    (due : x.due ≠ none) {a : Action} (gone : Gone x.packet.ordinal (evaluate s a).1) :
    a = .next x.target ∧ (next s x.target).2 = some ⟨x.target, x.packet⟩ := by
  cases a with
  | step now source packets =>
    rw [evaluate_step] at gone
    obtain ⟨new, hl, _⟩ := step_held s now source packets
    have kept : x ∈ (step s now source packets).1.held := by
      rw [hl]
      exact List.mem_append_left _ (List.mem_filterMap.2 ⟨x, m, keepOf_due due⟩)
    exact absurd rfl (gone x kept)
  | next port =>
    rw [evaluate_next] at gone
    rcases next_cases s port with ⟨_, q⟩ | ⟨h, _, hc, q⟩
    · rw [q] at gone
      exact absurd rfl (gone x m)
    · obtain ⟨mh, r, _⟩ := chosen_min hc
      by_cases same : x.packet.ordinal = h.packet.ordinal
      · have xh : x = h := sorted_inj g.sorted m mh same
        subst xh
        have at_port : x.target = port := (ready_iff.1 r).1
        subst at_port
        exact ⟨rfl, by rw [q]⟩
      · rw [q] at gone
        have kept : x ∈ s.held.filter (fun y => y.packet.ordinal != h.packet.ordinal) :=
          List.mem_filter.2 ⟨m, by simpa using same⟩
        exact absurd rfl (gone x kept)

/-- A row that is held at one moment and gone at a later one left at a
moment in between. -/
theorem left_between {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions) {i : Nat} {x : Held} (m : x ∈ (model i).held)
    (due : x.due ≠ none) :
    ∀ n, Gone x.packet.ordinal (model (i + n)) →
      ∃ k, k < n ∧ x ∈ (model (i + k)).held ∧ Gone x.packet.ordinal (model (i + k + 1)) := by
  intro n
  induction n with
  | zero =>
    intro gone
    exact absurd rfl (gone x m)
  | succ n ih =>
    intro gone
    rcases follows_row f m n with ⟨y, my, _, _, same⟩ | before
    · rw [same due] at my
      exact ⟨n, Nat.lt_succ_self n, my, gone⟩
    · obtain ⟨k, kn, held, left⟩ := ih before
      exact ⟨k, Nat.lt_succ_of_lt kn, held, left⟩

/-- `pull_round` for one port: only the row's own port must be pulled. -/
theorem pull_round_at {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions) {h : Held} {d : Time} (due : h.due = some d)
    (pulls : ∀ start, ∃ i, start ≤ i ∧ actions i = .next h.target)
    {k : Nat} (m : h ∈ (model k).held) (ripe : d ≤ (model k).now) :
    ∃ j, k ≤ j ∧ (Gone h.packet.ordinal (model j) ∨
      (h ∈ (model j).held ∧ d ≤ (model j).now ∧
        remaining (model j) < remaining (model k))) := by
  obtain ⟨j0, le, act⟩ := pulls k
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

/-- `pulled_within` for one port. -/
theorem pulled_within_at {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions) {h : Held} {d : Time} (due : h.due = some d)
    (pulls : ∀ start, ∃ i, start ≤ i ∧ actions i = .next h.target) :
    ∀ (budget k : Nat), h ∈ (model k).held → d ≤ (model k).now →
      remaining (model k) ≤ budget → ∃ j, k ≤ j ∧ Gone h.packet.ordinal (model j) := by
  intro budget
  induction budget with
  | zero =>
    intro k m ripe le
    obtain ⟨j, kj, gone | ⟨_, _, fewer⟩⟩ := pull_round_at f due pulls m ripe
    · exact ⟨j, kj, gone⟩
    · omega
  | succ b ih =>
    intro k m ripe le
    obtain ⟨j, kj, gone | ⟨still, ripe', fewer⟩⟩ := pull_round_at f due pulls m ripe
    · exact ⟨j, kj, gone⟩
    · obtain ⟨j', jj, gone⟩ := ih j still ripe' (by omega)
      exact ⟨j', by omega, gone⟩

/-- `disposed_due` for one port and one row: the clock reaches this row's
due time and this row's port keeps being pulled. -/
theorem gone_due_at {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions) {i : Nat} {h : Held} {d : Time} (m : h ∈ (model i).held)
    (due : h.due = some d) (clock : ∃ j, i ≤ j ∧ d ≤ (model j).now)
    (pulls : ∀ start, ∃ j, start ≤ j ∧ actions j = .next h.target) :
    ∃ j, i ≤ j ∧ Gone h.packet.ordinal (model j) := by
  obtain ⟨i1, le, past⟩ := clock
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
  rcases follows_row f m n with ⟨y, my, _, _, same⟩ | gone
  · have yh : y = h := same (by rw [due]; simp)
    rw [yh] at my
    obtain ⟨j, ij, gone⟩ := pulled_within_at f due pulls _ (i + n) my past (Nat.le_refl _)
    exact ⟨j, by omega, gone⟩
  · exact ⟨i + n, by omega, gone⟩

/-- A held row with a due time is pulled at its port, by a pull that gives
its packet, when the clock reaches the due time and its port keeps being
pulled. -/
theorem delivered_due {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions) {i : Nat} {h : Held} {d : Time} (m : h ∈ (model i).held)
    (due : h.due = some d) (clock : ∃ j, i ≤ j ∧ d ≤ (model j).now)
    (pulls : ∀ start, ∃ j, start ≤ j ∧ actions j = .next h.target) :
    ∃ j, i ≤ j ∧ actions j = .next h.target ∧
      (next (model j) h.target).2 = some ⟨h.target, h.packet⟩ := by
  have set : h.due ≠ none := by rw [due]; simp
  obtain ⟨j, ij, gone⟩ := gone_due_at f m due clock pulls
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ij
  obtain ⟨k, _, held, left⟩ := left_between f m set n gone
  rw [← f.2 (i + k)] at left
  obtain ⟨act, out⟩ := leaves_by_pull (follows_good f (i + k)) held set left
  exact ⟨i + k, Nat.le_add_right i k, act, out⟩

/-! ## Rows a hold window keeps back -/

/-- A waiting row after one action: it is still held, a row with its packet
and target is now scheduled, or the action counted a drop. A pull never takes
a waiting row, since only scheduled rows are ready. -/
theorem waiting_evaluate {c : Config} {s : State} (g : Good c s) {y : Held} (m : y ∈ s.held)
    (wait : y.due = none) (a : Action) :
    y ∈ (evaluate s a).1.held ∨
      (∃ z ∈ (evaluate s a).1.held, z.packet = y.packet ∧ z.target = y.target ∧ z.due ≠ none) ∨
      s.drops.total < (evaluate s a).1.drops.total := by
  cases a with
  | step now source packets =>
    rw [evaluate_step]
    obtain ⟨new, hl, _⟩ := step_held s now source packets
    rcases released s.config (max s.now now) y with
      ⟨k, e1, _, kp, kt, same | ⟨_, d, kd, _⟩, _⟩ | ⟨_, e2⟩
    · left
      rw [hl]
      rw [same] at e1
      exact List.mem_append_left _ (List.mem_filterMap.2 ⟨y, m, e1⟩)
    · refine .inr (.inl ⟨k, ?_, kp, kt, by rw [kd]; simp⟩)
      rw [hl]
      exact List.mem_append_left _ (List.mem_filterMap.2 ⟨y, m, e1⟩)
    · right
      right
      have counted := advance_total s now
      have one := List.length_pos_of_mem (List.mem_filterMap.2 ⟨y, m, e2⟩)
      have later := step_drops s now source packets
      omega
  | next port =>
    rw [evaluate_next]
    left
    rcases next_cases s port with ⟨_, q⟩ | ⟨h, _, hc, q⟩
    · rw [q]
      exact m
    · rw [q]
      obtain ⟨mh, r, _⟩ := chosen_min hc
      by_cases same : y.packet.ordinal = h.packet.ordinal
      · have yh : y = h := sorted_inj g.sorted m mh same
        obtain ⟨_, d, hd, _⟩ := ready_iff.1 r
        rw [← yh, wait] at hd
        cases hd
      · exact List.mem_filter.2 ⟨m, by simpa using same⟩

/-- A waiting row, any number of actions later: still held, or at an earlier
moment a row with its packet and target became scheduled or a drop was
counted. -/
theorem waiting_leaves {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions) {i : Nat} {y : Held} (m : y ∈ (model i).held)
    (wait : y.due = none) :
    ∀ n, y ∈ (model (i + n)).held ∨ ∃ k, k < n ∧
      ((∃ z ∈ (model (i + k + 1)).held, z.packet = y.packet ∧ z.target = y.target ∧
        z.due ≠ none) ∨ DropsAt model (i + k)) := by
  intro n
  induction n with
  | zero => exact .inl m
  | succ n ih =>
    rcases ih with held | ⟨k, kn, out⟩
    · have step := waiting_evaluate (follows_good f (i + n)) held wait (actions (i + n))
      rw [f.2 (i + n)] at step
      rcases step with still | sched | drop
      · exact .inl still
      · exact .inr ⟨n, Nat.lt_succ_self n, .inl sched⟩
      · exact .inr ⟨n, Nat.lt_succ_self n, .inr drop⟩
    · exact .inr ⟨k, Nat.lt_succ_of_lt kn, out⟩

/-- Once a waiting row's condition stops holding it, and the clock gets
there, a row with its packet and target is scheduled, or a drop is counted. -/
theorem waiting_released {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions) {i : Nat} {y : Held} (m : y ∈ (model i).held)
    (wait : y.due = none)
    (release : ∃ bound j, i ≤ j ∧ bound ≤ (model j).now ∧
      ∀ now, bound ≤ now → condition c now y.packet.source y.target ≠ .hold) :
    ∃ k, i ≤ k ∧
      ((∃ z ∈ (model (k + 1)).held, z.packet = y.packet ∧ z.target = y.target ∧
        z.due ≠ none) ∨ DropsAt model k) := by
  obtain ⟨bound, j, ij, reached, opened⟩ := release
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ij
  rcases waiting_leaves f m wait n with held | ⟨k, _, out⟩
  · exact absurd ((follows_good f (i + n)).waiting y held wait) (opened _ reached)
  · exact ⟨i + k, Nat.le_add_right i k, out⟩

/-- Every held row is pulled at its port, by a pull that gives its packet,
or the network counts a drop at a later moment. The clock reaches due times
and conditions release waiting rows: the first and third clauses of `Fair`.
Only this row's port must keep being pulled. -/
theorem held_delivered {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions)
    (clock : ∀ i h, h ∈ (model i).held → ∀ d, h.due = some d →
      ∃ j, i ≤ j ∧ d ≤ (model j).now)
    (releases : ∀ i h, h ∈ (model i).held → h.due = none →
      ∃ bound j, i ≤ j ∧ bound ≤ (model j).now ∧
        ∀ now, bound ≤ now → condition c now h.packet.source h.target ≠ .hold)
    {i : Nat} {h : Held} (m : h ∈ (model i).held)
    (pulls : ∀ start, ∃ j, start ≤ j ∧ actions j = .next h.target) :
    ∃ j, i ≤ j ∧ (DropsAt model j ∨
      (actions j = .next h.target ∧ (next (model j) h.target).2 = some ⟨h.target, h.packet⟩)) := by
  cases hd : h.due with
  | some d =>
    obtain ⟨j, ij, act, out⟩ := delivered_due f m hd (clock i h m d hd) pulls
    exact ⟨j, ij, .inr ⟨act, out⟩⟩
  | none =>
    obtain ⟨k, ik, ⟨z, mz, zp, zt, zd⟩ | drop⟩ := waiting_released f m hd (releases i h m hd)
    · obtain ⟨d, zd'⟩ := Option.ne_none_iff_exists'.1 zd
      rw [← zt] at pulls
      obtain ⟨j, kj, act, out⟩ := delivered_due f mz zd' (clock (k + 1) z mz d zd') pulls
      rw [zp, zt] at out
      rw [zt] at act
      exact ⟨j, by omega, .inr ⟨act, out⟩⟩
    · exact ⟨k, ik, .inl drop⟩

/-- A held row is gone for good, when the clock reaches due times, conditions
release waiting rows, and the row's own port keeps being pulled. This is
`EventuallyDisposed` for one row with the pull clause of `Fair` for its port
alone. -/
theorem disposed_at {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions)
    (clock : ∀ i h, h ∈ (model i).held → ∀ d, h.due = some d →
      ∃ j, i ≤ j ∧ d ≤ (model j).now)
    (releases : ∀ i h, h ∈ (model i).held → h.due = none →
      ∃ bound j, i ≤ j ∧ bound ≤ (model j).now ∧
        ∀ now, bound ≤ now → condition c now h.packet.source h.target ≠ .hold)
    {i : Nat} {h : Held} (m : h ∈ (model i).held)
    (pulls : ∀ start, ∃ j, start ≤ j ∧ actions j = .next h.target) :
    ∃ j, i ≤ j ∧ ∀ k, j ≤ k → Gone h.packet.ordinal (model k) := by
  cases hd : h.due with
  | some d =>
    obtain ⟨j, ij, gone⟩ := gone_due_at f m hd (clock i h m d hd) pulls
    exact gone_forever f m ij gone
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
        rw [← yt] at pulls
        obtain ⟨j, ij, gone⟩ := gone_due_at f my hy (clock (i + n) y my d hy) pulls
        obtain ⟨j', _, forever⟩ := gone_forever f my ij gone
        rw [yp] at forever
        exact ⟨j', by omega, forever⟩
    · exact gone_forever f m (by omega) gone

/-! ## Batches -/

/-- `take` with room for the whole batch counts a drop, or holds each packet
of the batch as a row numbered by its place in the batch. -/
theorem take_kept (s : State) (source : Port) (packets : List Bytes) (notes : List DropNote)
    (room : s.taken + packets.length < Limit) :
    s.drops.total < (take s source packets notes).1.drops.total ∨
      ∀ k bytes, packets[k]? = some bytes → ∃ h ∈ (take s source packets notes).1.held,
        h.packet = ⟨s.taken + k, source, s.now, bytes⟩ := by
  induction packets generalizing s notes with
  | nil =>
    right
    intro k bytes at_k
    simp at at_k
  | cons b bs ih =>
    have room' : s.taken + 1 < Limit := by
      simp only [List.length_cons] at room
      omega
    rw [take_cons source b bs notes room']
    have up := take_drops (arrive s source b).1 source bs (notes ++ (arrive s source b).2.toList)
    rcases arrive_cases s source b with ⟨reason, e⟩ | ⟨h, hf, e⟩
    · left
      have more : (arrive s source b).1.drops.total = s.drops.total + 1 := by
        rw [e]
        exact total_add _ _
      omega
    · have tk : (arrive s source b).1.taken = s.taken + 1 := by rw [e]
      have tn : (arrive s source b).1.now = s.now := by rw [e]
      have td : (arrive s source b).1.drops = s.drops := by rw [e]
      have th : (arrive s source b).1.held = s.held ++ [h] := by rw [e]
      have room'' : (arrive s source b).1.taken + bs.length < Limit := by
        rw [tk]
        simp only [List.length_cons] at room
        omega
      rcases ih (arrive s source b).1 (notes ++ (arrive s source b).2.toList) room'' with
        more | all
      · left
        rw [td] at more
        exact more
      · right
        intro k bytes at_k
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at at_k
          subst at_k
          obtain ⟨new, hl, _⟩ := (take_spec (arrive s source b).1 source bs
            (notes ++ (arrive s source b).2.toList)).held
          refine ⟨h, ?_, (fate_keep hf).1⟩
          rw [hl, th]
          simp
        | succ k =>
          simp only [List.getElem?_cons_succ] at at_k
          obtain ⟨y, my, yp⟩ := all k bytes at_k
          refine ⟨y, my, ?_⟩
          rw [yp, tk, tn]
          congr 1
          omega

/-- A step from a configured port, with room for its whole batch, counts a
drop or holds each packet of the batch as a row, numbered by its place in
the batch and accepted at the new clock. -/
theorem step_kept (s : State) (now : Time) (source : Port) (packets : List Bytes)
    (valid : source < s.config.links.length) (room : s.taken + packets.length < Limit) :
    s.drops.total < (step s now source packets).1.drops.total ∨
      ∀ k bytes, packets[k]? = some bytes → ∃ h ∈ (step s now source packets).1.held,
        h.packet = ⟨s.taken + k, source, max s.now now, bytes⟩ := by
  have e1 : (step s now source packets).1 =
      (take (advance s now).1 source packets (advance s now).2).1 := by
    rw [step_valid valid]
  obtain ⟨_, an, at', _, _, _⟩ := advance_spec s now
  have room' : (advance s now).1.taken + packets.length < Limit := by
    rw [at']
    exact room
  rw [e1]
  have before := advance_drops s now
  rcases take_kept (advance s now).1 source packets (advance s now).2 room' with more | all
  · left
    omega
  · right
    rw [at', an] at all
    exact all

/-- `take` takes the whole batch, or leaves `taken` at `Limit - 1`. -/
theorem take_counts (s : State) (source : Port) (packets : List Bytes) (notes : List DropNote) :
    (take s source packets notes).1.taken = s.taken + packets.length ∨
      ¬ (take s source packets notes).1.taken + 1 < Limit := by
  induction packets generalizing s notes with
  | nil =>
    left
    rw [take_nil]
    rfl
  | cons b bs ih =>
    by_cases room : s.taken + 1 < Limit
    · rw [take_cons source b bs notes room]
      have tk := (arrive_spec s source b).2.2.2.1
      rcases ih (arrive s source b).1 (notes ++ (arrive s source b).2.toList) with all | full
      · left
        rw [all, tk]
        simp only [List.length_cons]
        omega
      · exact .inr full
    · rw [take_full source (b :: bs) notes room]
      exact .inr room

/-- A step from a configured port takes its whole batch, or leaves `taken`
at `Limit - 1`. -/
theorem step_counts (s : State) (now : Time) (source : Port) (packets : List Bytes)
    (valid : source < s.config.links.length) :
    (step s now source packets).1.taken = s.taken + packets.length ∨
      ¬ (step s now source packets).1.taken + 1 < Limit := by
  have e1 : (step s now source packets).1 =
      (take (advance s now).1 source packets (advance s now).2).1 := by
    rw [step_valid valid]
  rw [e1, ← (advance_spec s now).2.2.1]
  exact take_counts _ _ _ _

/-- A step from a configured port, with room for its whole batch, counts a
drop or holds each packet of the batch as a row bound for the port its route
gives. -/
theorem batch_held {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions) {j : Nat} {now : Time} {source : Port} {packets : List Bytes}
    (act : actions j = .step now source packets) (valid : source < c.links.length)
    (room : (model j).taken + packets.length < Limit) :
    DropsAt model j ∨ ∀ k bytes, packets[k]? = some bytes → ∃ h ∈ (model (j + 1)).held,
      h.packet.bytes = bytes ∧ h.packet.source = source ∧
        h.packet.ordinal = (model j).taken + k ∧ Routed c h.packet h.target := by
  have g := follows_good f j
  have step_eq : (step (model j) now source packets).1 = model (j + 1) := by
    have hs := f.2 j
    rw [act] at hs
    exact hs
  have valid' : source < (model j).config.links.length := by
    rw [g.config]
    exact valid
  rcases step_kept (model j) now source packets valid' room with more | all
  · left
    unfold DropsAt
    rw [← step_eq]
    exact more
  · right
    intro k bytes at_k
    obtain ⟨h, m, hp⟩ := all k bytes at_k
    rw [step_eq] at m
    refine ⟨h, m, by rw [hp], by rw [hp], by rw [hp], (follows_good f (j + 1)).routed h m⟩

/-- Every packet of a batch offered with room is pulled at the port its route
gives, by a pull that gives it, or the network counts a drop at the step or
later. The clock and release clauses of `Fair` are used as they stand; only
the packet's own port must keep being pulled. -/
theorem batch_delivered {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions)
    (clock : ∀ i h, h ∈ (model i).held → ∀ d, h.due = some d →
      ∃ j, i ≤ j ∧ d ≤ (model j).now)
    (releases : ∀ i h, h ∈ (model i).held → h.due = none →
      ∃ bound j, i ≤ j ∧ bound ≤ (model j).now ∧
        ∀ now, bound ≤ now → condition c now h.packet.source h.target ≠ .hold)
    {j : Nat} {now : Time} {source : Port} {packets : List Bytes}
    (act : actions j = .step now source packets) (valid : source < c.links.length)
    (room : (model j).taken + packets.length < Limit) {k : Nat} {bytes : Bytes}
    (at_k : packets[k]? = some bytes)
    (pulls : ∀ target, (∃ a, destination bytes = some a ∧ route c.routes a = some target) →
      ∀ start, ∃ i, start ≤ i ∧ actions i = .next target) :
    DropsAt model j ∨ ∃ target p l, j < l ∧ p.bytes = bytes ∧ p.source = source ∧
      p.ordinal = (model j).taken + k ∧ Routed c p target ∧
      (DropsAt model l ∨ (actions l = .next target ∧ (next (model l) target).2 = some ⟨target, p⟩)) := by
  rcases batch_held f act valid room with drop | all
  · exact .inl drop
  · right
    obtain ⟨h, m, hb, hs, ho, routed⟩ := all k bytes at_k
    have routed' : ∃ a, destination bytes = some a ∧ route c.routes a = some h.target := by
      rw [← hb]
      exact routed
    obtain ⟨l, jl, out⟩ := held_delivered f clock releases m (pulls h.target routed')
    exact ⟨h.target, h.packet, l, by omega, hb, hs, ho, routed, out⟩

/-- With no hold window, every packet of a batch offered in a step that drops
nothing, with room for the batch, is pulled at the port its route gives. The
clock must reach held rows' due times, and that port must keep being
pulled. -/
theorem batch_offer_delivered {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions) (quiet : NoHold c) {j : Nat} {now : Time} {source : Port}
    {packets : List Bytes} (act : actions j = .step now source packets)
    (valid : source < c.links.length) (room : (model j).taken + packets.length < Limit)
    (kept : (model (j + 1)).drops.total = (model j).drops.total)
    (clock : ∀ i h, h ∈ (model i).held → ∀ d, h.due = some d →
      ∃ k, i ≤ k ∧ d ≤ (model k).now)
    {k : Nat} {bytes : Bytes} (at_k : packets[k]? = some bytes)
    (pulls : ∀ target, (∃ a, destination bytes = some a ∧ route c.routes a = some target) →
      ∀ start, ∃ i, start ≤ i ∧ actions i = .next target) :
    ∃ target p l, j < l ∧ p.bytes = bytes ∧ p.source = source ∧ Routed c p target ∧
      actions l = .next target ∧ (next (model l) target).2 = some ⟨target, p⟩ := by
  rcases batch_held f act valid room with drop | all
  · unfold DropsAt at drop
    omega
  · obtain ⟨h, m, hb, hs, _, routed⟩ := all k bytes at_k
    obtain ⟨d, due⟩ := (follows_good f (j + 1)).due quiet m
    have routed' : ∃ a, destination bytes = some a ∧ route c.routes a = some h.target := by
      rw [← hb]
      exact routed
    obtain ⟨l, jl, actl, out⟩ :=
      delivered_due f m due (clock (j + 1) h m d due) (pulls h.target routed')
    exact ⟨h.target, h.packet, l, jl, hb, hs, routed, actl, out⟩

/-- A packet offered in a step that drops nothing, with room in the counter
and no hold in the configuration, is pulled at the port its route gives.
The clock must reach held rows' due times, and that port must keep being
pulled. -/
theorem offer_delivered {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions) (quiet : NoHold c) {j : Nat} {now : Time} {source : Port}
    {bytes : Bytes} (act : actions j = .step now source [bytes]) (valid : source < c.links.length)
    (room : (model j).taken + 1 < Limit)
    (kept : (model (j + 1)).drops.total = (model j).drops.total)
    (clock : ∀ i h, h ∈ (model i).held → ∀ d, h.due = some d →
      ∃ k, i ≤ k ∧ d ≤ (model k).now)
    (pulls : ∀ target, (∃ a, destination bytes = some a ∧ route c.routes a = some target) →
      ∀ start, ∃ i, start ≤ i ∧ actions i = .next target) :
    ∃ target p k, j < k ∧ p.bytes = bytes ∧ p.source = source ∧ Routed c p target ∧
      actions k = .next target ∧ (next (model k) target).2 = some ⟨target, p⟩ :=
  batch_offer_delivered f quiet act valid room kept clock (k := 0) rfl pulls

#print axioms leaves_by_pull
#print axioms delivered_due
#print axioms held_delivered
#print axioms disposed_at
#print axioms batch_delivered
#print axioms batch_offer_delivered
#print axioms offer_delivered
#print axioms step_counts

end NetworkSpec
