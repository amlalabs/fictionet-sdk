import QuicEndpointMemory

/-!
# Connection IDs are issued once per endpoint lifetime (RFC 9000 5.1, 10.3.2)

Review findings S4 and S6, Fable's round 5 decision. The endpoint keeps no
history of issued IDs. Its source `Crypto.connectionId` is one-to-one below
`Crypto.idSpace`, and so is the reset token of each ID (`idsDistinct`,
`tokensDistinct`). Every nonzero ID the endpoint issues is the source's output
at an index it draws: the counter `State.next` for a fresh draw, or the index a
Retry reserved (`RetryState.index`), which the admitting Initial consumes once.
The counter never moves back (`draw_advances`), so the indices drawn over a run
are distinct, and with them the IDs and their tokens (`fresh_never_repeats`).

A restart that keeps the source key must pass `initialState` a `next` no lower
than the last one used (`restart_fresh`).
-/

namespace QuicEndpointSpec

variable {crypto : Crypto} {port : ConnectionPort}

/-- The nonzero connection ID a notice announces as newly issued, read in the
state right after the step that queued it. `.opened` and `.request` name the
new connection, whose binding holds the ID as `initialId`; a version
negotiation restart carries the client's new ID; NEW_CONNECTION_ID and the
preferred address carry theirs. A Retry restart keeps the client's ID and
issues none. -/
def NoticeIssues (after : State) (id : Bytes) : Notice → Prop
  | .newConnectionId _ _ _ cid _ => cid = id
  | .preferredAddress _ cid _ => cid = id
  | .opened conn => ∃ b ∈ after.connections, b.conn = conn ∧ b.initialId = id
  | .request conn => ∃ b ∈ after.connections, b.conn = conn ∧ b.initialId = id
  | .restart _ .versionNegotiation _ localId _ _ => localId = id
  | _ => False

/-- A step from `s` to `after` issues the nonzero ID `id`: a notice it queued
announces it. -/
def StepIssues (s after : State) (id : Bytes) : Prop :=
  id ≠ [] ∧ ∃ n ∈ after.notices.drop s.notices.length, NoticeIssues after id n

/-- A finite run from `s` to `t` that issued the nonzero IDs `ids`, in order.
A step that issues nothing adds nothing. -/
inductive IssueRun (crypto : Crypto) (port : ConnectionPort) :
    State → List Bytes → State → Prop where
  | nil (s : State) : IssueRun crypto port s [] s
  | quiet {s mid t : State} {action : Action} {output : Output} {ids : List Bytes} :
      Step crypto port s action output mid → (∀ id, ¬ StepIssues s mid id) →
      IssueRun crypto port mid ids t → IssueRun crypto port s ids t
  | issue {s mid t : State} {action : Action} {output : Output} {id : Bytes} {ids : List Bytes} :
      Step crypto port s action output mid → StepIssues s mid id →
      IssueRun crypto port mid ids t → IssueRun crypto port s (id :: ids) t

/-- Every reserved Retry ID was drawn below the counter, each at its own index. -/
def RetriesIndexed (s : State) : Prop :=
  (∀ r ∈ s.retries, r.index < s.next) ∧ (s.retries.map RetryState.index).Nodup

theorem no_issue_of_notices {s after : State} {id : Bytes} (same : after.notices = s.notices) :
    ¬ StepIssues s after id := by
  rintro ⟨_, n, hn, _⟩
  simp [same] at hn

/-- Setting a Retry entry to one with the same index keeps the index list. -/
theorem map_index_set {l : List RetryState} {i : Nat} {r : RetryState} (held : l[i]? = some r)
    (r' : RetryState) (same : r'.index = r.index) :
    (l.set i r').map RetryState.index = l.map RetryState.index := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_map, List.getElem?_set]
  split
  · rename_i h
    subst h
    obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.1 held
    simp [hl, same, e]
  · rfl

/-! ## One operation -/

/-- RFC 9000 5.1: each operation that draws an ID uses index `s.next` and
advances it; no operation moves the counter back. -/
theorem draw_advances {s after : State} {action : Action} {output : Output}
    (op : Operation crypto port s action output after) : s.next ≤ after.next := by
  cases op <;> (try subst_vars) <;>
    simp [queue, replace, closing, closingWith, resetAll]

/-- Reserved Retry indices after an operation were reserved before it, or the
operation is a Retry that drew `s.next` and queued no notice. -/
theorem operation_retries {s after : State} {action : Action} {output : Output}
    (op : Operation crypto port s action output after) :
    ∀ r' ∈ after.retries, (∃ r ∈ s.retries, r.index = r'.index) ∨
      (r'.index = s.next ∧ s.next < after.next ∧ after.notices = s.notices) := by
  intro r' hr'
  cases op with
  | retry =>
    rcases List.mem_append.1 hr' with h | h
    · exact Or.inl ⟨r', h, rfl⟩
    · rw [List.mem_singleton] at h
      subst h
      exact Or.inr ⟨rfl, Nat.lt_succ_self _, rfl⟩
  | retryPull index r response held =>
    simp only [queue] at hr'
    rcases List.mem_or_eq_of_mem_set hr' with h | h
    · exact Or.inl ⟨r', h, rfl⟩
    · subst h
      exact Or.inl ⟨r, List.mem_of_getElem? held, rfl⟩
  | networkControl =>
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    exact Or.inl ⟨r, hr, by split <;> rfl⟩
  | socketClosed => simp at hr'
  | _ =>
    (try subst_vars)
    (try simp only [queue, replace, closing, closingWith, resetAll] at hr')
    first
    | exact Or.inl ⟨r', hr', rfl⟩
    | exact Or.inl ⟨r', (List.mem_filter.1 hr').1, rfl⟩

theorem operation_indexed {s after : State} {action : Action} {output : Output}
    (op : Operation crypto port s action output after) (indexed : RetriesIndexed s) :
    RetriesIndexed after := by
  refine ⟨fun r' hr' => ?_, ?_⟩
  · rcases operation_retries op r' hr' with ⟨r, hr, e⟩ | ⟨e, lt, _⟩
    · rw [← e]
      exact Nat.lt_of_lt_of_le (indexed.1 r hr) (draw_advances op)
    · omega
  · cases op with
    | retry =>
      simp only [List.map_append, List.map_cons, List.map_nil, retryState]
      rw [List.nodup_append_comm, List.singleton_append, List.nodup_cons]
      refine ⟨fun h => ?_, indexed.2⟩
      obtain ⟨r, hr, e⟩ := List.mem_map.1 h
      have := indexed.1 r hr
      omega
    | retryPull index r response held =>
      simp only [queue]
      rw [map_index_set held { r with armed := false } rfl]
      exact indexed.2
    | networkControl =>
      rw [List.map_map]
      convert indexed.2 using 1
      apply List.map_congr_left
      intro r _
      simp only [Function.comp]
      split <;> rfl
    | socketClosed => simp
    | _ =>
      (try subst_vars)
      (try simp only [queue, replace, closing, closingWith, resetAll])
      first
      | exact indexed.2
      | exact List.Sublist.nodup (List.Sublist.map _ List.filter_sublist) indexed.2

/-- A fresh nonzero ID under `Fresh` is the source's output at the counter,
below `idSpace`, or a reserved Retry ID at its own index. -/
theorem fresh_index {s : State} {la : Peer} {id : Bytes} (fresh : Fresh crypto s la id)
    (nonzero : id ≠ []) :
    s.next < crypto.idSpace ∧ (id = crypto.connectionId s.next ∨ ∃ r ∈ s.retries,
      r.retrySource = id ∧ r.index < crypto.idSpace ∧ id = crypto.connectionId r.index) := by
  obtain ⟨f1, -, -⟩ := fresh
  split at f1
  · exact absurd f1.1 nonzero
  · obtain ⟨src, _, _, _, space⟩ := f1
    exact ⟨space, src⟩

/-- The ID a step issues is the source's output at the counter, which the step
advances, or at a reserved Retry index, which the step consumes. -/
theorem operation_issues {s after : State} {action : Action} {output : Output} {id : Bytes}
    (op : Operation crypto port s action output after) (indexed : RetriesIndexed s)
    (issues : StepIssues s after id) :
    ∃ k, k < crypto.idSpace ∧ id = crypto.connectionId k ∧
      ((k = s.next ∧ s.next < after.next) ∨
        ∃ r ∈ s.retries, r.index = k ∧ ∀ r' ∈ after.retries, r'.index ≠ k) := by
  obtain ⟨nonzero, n, hn, hissue⟩ := issues
  cases op with
  | «open» localAddress peer server v cached pto oid destination space fresh owner retryFree =>
    subst_vars
    simp at hn
    subst hn
    obtain ⟨b', hb', conn, init⟩ := hissue
    rcases List.mem_append.1 hb' with old | new
    · exact absurd conn (fresh.2.2 b' old)
    rw [List.mem_singleton] at new
    subst new
    simp only [binding] at init
    subst init
    obtain ⟨space, src⟩ := fresh_index fresh nonzero
    rcases src with src | ⟨r, hr, same, _⟩
    · exact ⟨_, space, src, Or.inl ⟨rfl, Nat.lt_succ_self _⟩⟩
    · exact absurd same (retryFree r hr)
  | admit d v dcid scid token oid claims pto listening space initial unmatched notReset fresh
      owner reserved =>
    subst_vars
    simp at hn
    subst hn
    obtain ⟨b', hb', conn, init⟩ := hissue
    rcases List.mem_append.1 hb' with old | new
    · exact absurd conn (fresh.2.2 b' old)
    rw [List.mem_singleton] at new
    subst new
    simp only [binding, Binding.note] at init
    subst init
    obtain ⟨space, src⟩ := fresh_index fresh nonzero
    rcases src with src | ⟨r, hr, same, inSpace, src⟩
    · exact ⟨_, space, src, Or.inl ⟨rfl, by simp⟩⟩
    · refine ⟨r.index, inSpace, src, Or.inr ⟨r, hr, rfl, fun r' hr' e => ?_⟩⟩
      have kept := List.mem_filter.1 hr'
      have := List.inj_on_of_nodup_map indexed.2 kept.1 hr e
      subst this
      have := (reserved r' hr same).1
      simp [this] at kept
  | negotiateClient b d unused dcid scid versions v destination localId route notReset first
      valid selected source localFresh retryFree =>
    subst_vars
    simp [replace] at hn
    subst hn
    simp only [NoticeIssues] at hissue
    subst hissue
    obtain ⟨space, src⟩ := fresh_index localFresh nonzero
    rcases src with src | ⟨r, hr, same, _⟩
    · exact ⟨_, space, src, Or.inl ⟨rfl, by simp⟩⟩
    · exact absurd same (retryFree r hr)
  | issueId b rpt oid present active checked nonzeroId source owner length notReserved notAlias
      inSpace =>
    subst_vars
    simp [replace] at hn
    subst hn
    simp only [NoticeIssues] at hissue
    subst hissue
    exact ⟨_, inSpace, rfl, Or.inl ⟨rfl, by simp⟩⟩
  | preferred b oid present server beforeSending nonzeroId first storage source owner length
      notReserved notAlias inSpace =>
    subst_vars
    simp at hn
    subst hn
    simp only [NoticeIssues] at hissue
    subst hissue
    exact ⟨_, inSpace, rfl, Or.inl ⟨rfl, by simp⟩⟩
  | notice notice rest held => rw [held] at hn; simp at hn
  | cancelNotice notice rest held => rw [held] at hn; simp at hn
  | socketClosed => simp at hn
  | _ =>
    (try subst_vars)
    (try simp [queue, replace, closing, closingWith, resetAll] at hn)
    all_goals first
    | (subst hn; exact hissue.elim)
    | (obtain ⟨_, _, rfl⟩ := hn; exact hissue.elim)
    | (obtain ⟨_, _, _, rfl⟩ := hn; exact hissue.elim)

/-! ## One step -/

theorem beforeInput_fields (s : State) (action : Action) :
    (beforeInput port s action).next = s.next ∧
      (beforeInput port s action).retries = s.retries ∧
      (beforeInput port s action).notices = s.notices := by
  unfold beforeInput
  split
  · split <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem step_next {s after : State} {action : Action} {output : Output}
    (step : Step crypto port s action output after) : s.next ≤ after.next := by
  cases step with
  | perform _ _ op =>
    have := draw_advances op
    rw [(beforeInput_fields (port := port) s action).1] at this
    exact this
  | ignore _ => exact (beforeInput_fields (port := port) s action).1.ge

theorem step_retries {s after : State} {action : Action} {output : Output}
    (step : Step crypto port s action output after) :
    ∀ r' ∈ after.retries, (∃ r ∈ s.retries, r.index = r'.index) ∨
      (r'.index = s.next ∧ s.next < after.next ∧ after.notices = s.notices) := by
  obtain ⟨n, r, m⟩ := beforeInput_fields (port := port) s action
  cases step with
  | perform _ _ op =>
    have := operation_retries op
    rw [n, r, m] at this
    exact this
  | ignore _ =>
    intro r' hr'
    rw [r] at hr'
    exact Or.inl ⟨r', hr', rfl⟩

theorem step_indexed {s after : State} {action : Action} {output : Output}
    (step : Step crypto port s action output after) (indexed : RetriesIndexed s) :
    RetriesIndexed after := by
  obtain ⟨n, r, _⟩ := beforeInput_fields (port := port) s action
  have before : RetriesIndexed (beforeInput port s action) := by
    unfold RetriesIndexed
    rw [n, r]
    exact indexed
  cases step with
  | perform _ _ op => exact operation_indexed op before
  | ignore _ => exact before

theorem step_issues {s after : State} {action : Action} {output : Output} {id : Bytes}
    (step : Step crypto port s action output after) (indexed : RetriesIndexed s)
    (issues : StepIssues s after id) :
    ∃ k, k < crypto.idSpace ∧ id = crypto.connectionId k ∧
      ((k = s.next ∧ s.next < after.next) ∨
        ∃ r ∈ s.retries, r.index = k ∧ ∀ r' ∈ after.retries, r'.index ≠ k) := by
  obtain ⟨n, r, m⟩ := beforeInput_fields (port := port) s action
  cases step with
  | perform _ _ op =>
    have before : RetriesIndexed (beforeInput port s action) := by
      unfold RetriesIndexed
      rw [n, r]
      exact indexed
    have issues' : StepIssues (beforeInput port s action) after id := by
      unfold StepIssues
      rw [m]
      exact issues
    have := operation_issues op before issues'
    rw [n, r] at this
    exact this
  | ignore _ => exact absurd issues (no_issue_of_notices m)

/-! ## A run -/

/-- The IDs a run issues are the source's outputs at distinct indices below
`idSpace`, each the counter at its step or a Retry reserved before the run. -/
theorem issue_run_indices {s t : State} {ids : List Bytes} (indexed : RetriesIndexed s)
    (run : IssueRun crypto port s ids t) :
    ∃ ks : List Nat, ks.Nodup ∧ ids = ks.map crypto.connectionId ∧
      ∀ k ∈ ks, k < crypto.idSpace ∧ (s.next ≤ k ∨ ∃ r ∈ s.retries, r.index = k) := by
  induction run with
  | nil s => exact ⟨[], List.nodup_nil, rfl, by simp⟩
  | quiet step _ _ ih =>
    obtain ⟨ks, nodup, rfl, hk⟩ := ih (step_indexed step indexed)
    refine ⟨ks, nodup, rfl, fun k mem => ⟨(hk k mem).1, ?_⟩⟩
    rcases (hk k mem).2 with le | ⟨r', hr', e⟩
    · exact Or.inl (Nat.le_trans (step_next step) le)
    · rcases step_retries step r' hr' with ⟨r, hr, e'⟩ | ⟨e', _, _⟩
      · exact Or.inr ⟨r, hr, e'.trans e⟩
      · exact Or.inl (by omega)
  | issue step issues _ ih =>
    obtain ⟨ks, nodup, rfl, hk⟩ := ih (step_indexed step indexed)
    obtain ⟨k0, lt0, e0, cases0⟩ := step_issues step indexed issues
    subst e0
    refine ⟨k0 :: ks, List.nodup_cons.2 ⟨fun mem => ?_, nodup⟩, rfl, fun k mem => ?_⟩
    · rcases (hk k0 mem).2 with le | ⟨r', hr', e⟩
      · rcases cases0 with ⟨e', adv⟩ | ⟨r, hr, e', _⟩
        · omega
        · have := indexed.1 r hr
          have := step_next step
          omega
      · rcases cases0 with ⟨e', adv⟩ | ⟨r, hr, e', gone⟩
        · rcases step_retries step r' hr' with ⟨r, hr, e''⟩ | ⟨_, _, same⟩
          · have := indexed.1 r hr
            omega
          · exact no_issue_of_notices same issues
        · exact gone r' hr' e
    · rcases List.mem_cons.1 mem with e | mem
      · subst e
        rcases cases0 with ⟨e', _⟩ | ⟨r, hr, e', _⟩
        · exact ⟨lt0, Or.inl (by omega)⟩
        · exact ⟨lt0, Or.inr ⟨r, hr, e'⟩⟩
      · refine ⟨(hk k mem).1, ?_⟩
        rcases (hk k mem).2 with le | ⟨r', hr', e⟩
        · exact Or.inl (Nat.le_trans (step_next step) le)
        · rcases step_retries step r' hr' with ⟨r, hr, e'⟩ | ⟨e', _, _⟩
          · exact Or.inr ⟨r, hr, e'.trans e⟩
          · exact Or.inl (by omega)

theorem reachable_retries {s : State} (r : Reachable crypto port s) : RetriesIndexed s := by
  induction r with
  | start => exact ⟨by simp [initialState], by simp [initialState]⟩
  | step _ step ih => exact step_indexed step ih

/-- RFC 9000 5.1, 10.3.2: the nonzero IDs issued over a run of a reachable
endpoint are pairwise different, and so are their reset tokens. -/
theorem fresh_never_repeats {s t : State} {ids : List Bytes} (r : Reachable crypto port s)
    (run : IssueRun crypto port s ids t) :
    ids.Nodup ∧ (ids.map crypto.resetToken).Nodup := by
  obtain ⟨ks, nodup, rfl, hk⟩ := issue_run_indices (reachable_retries r) run
  refine ⟨List.Nodup.map_on (fun a ha b hb e => crypto.idsDistinct a b (hk a ha).1 (hk b hb).1 e)
    nodup, ?_⟩
  rw [List.map_map]
  exact List.Nodup.map_on
    (fun a ha b hb e => crypto.tokensDistinct a b (hk a ha).1 (hk b hb).1 e) nodup

/-- The same, for two issues at different positions of the run. -/
theorem issued_differ {s t : State} {ids : List Bytes} (r : Reachable crypto port s)
    (run : IssueRun crypto port s ids t) {i j : Nat} (hi : i < ids.length) (hj : j < ids.length)
    (ne : i ≠ j) :
    ids[i] ≠ ids[j] ∧ crypto.resetToken ids[i] ≠ crypto.resetToken ids[j] := by
  obtain ⟨ids_nodup, tokens_nodup⟩ := fresh_never_repeats r run
  refine ⟨fun e => ne ((List.Nodup.getElem_inj_iff ids_nodup).1 e), fun e => ne ?_⟩
  have hi' : i < (ids.map crypto.resetToken).length := by simpa using hi
  have hj' : j < (ids.map crypto.resetToken).length := by simpa using hj
  exact (List.Nodup.getElem_inj_iff tokens_nodup (i := i) (j := j) (hi := hi') (hj := hj')).1
    (by simpa using e)

/-- RFC 9000 5.1, 10.3.2: the discharge of the connection's
`QuicConnSpec.BoundaryContract.issueFresh`. `issueAt i cid token` says the
connection's event `i` is `.issue cid token`. The hand-off delivers each issued
ID once (`slot` is one-to-one on issue events) with the token the endpoint
queued beside it in NEW_CONNECTION_ID or the preferred address
(`crypto.resetToken id`). Then no two issue events carry the same ID or the
same token. -/
theorem issue_fresh_discharge {s t : State} {ids : List Bytes} (r : Reachable crypto port s)
    (run : IssueRun crypto port s ids t) (issueAt : Nat → Bytes → Bytes → Prop)
    (slot : Nat → Nat)
    (handoff : ∀ i cid token, issueAt i cid token →
      ∃ h : slot i < ids.length, cid = ids[slot i] ∧ token = crypto.resetToken ids[slot i])
    (once : ∀ i j cid token cid' token', issueAt i cid token → issueAt j cid' token' →
      slot i = slot j → i = j) :
    ∀ i j cid token cid' token', i < j → issueAt i cid token → issueAt j cid' token' →
      cid ≠ cid' ∧ token ≠ token' := by
  intro i j cid token cid' token' lt hi hj
  obtain ⟨bi, rfl, rfl⟩ := handoff i cid token hi
  obtain ⟨bj, rfl, rfl⟩ := handoff j cid' token' hj
  have ne : slot i ≠ slot j := fun e => Nat.ne_of_lt lt (once i j _ _ _ _ hi hj e)
  exact issued_differ r run bi bj ne

/-- Exhaustion: once the counter reaches `idSpace`, no NEW_CONNECTION_ID or
preferred-address ID can be issued. -/
theorem exhausted_no_issue {s : State} (full : crypto.idSpace ≤ s.next) :
    ¬ ∃ b rpt output after, Operation crypto port s (.issueId b rpt) output after := by
  rintro ⟨b, rpt, output, after, op⟩
  cases op
  omega

theorem exhausted_no_preferred {s : State} (full : crypto.idSpace ≤ s.next) :
    ¬ ∃ b output after, Operation crypto port s (.issuePreferred b) output after := by
  rintro ⟨b, output, after, op⟩
  cases op
  omega

/-- A restart with the same key that resumes at or above the old counter gives
new IDs and new tokens. -/
theorem restart_fresh {a b : Nat} (old : a < crypto.idSpace) (new : b < crypto.idSpace)
    (order : a < b) :
    crypto.connectionId a ≠ crypto.connectionId b ∧
      crypto.resetToken (crypto.connectionId a) ≠ crypto.resetToken (crypto.connectionId b) :=
  ⟨fun e => Nat.ne_of_lt order (crypto.idsDistinct a b old new e),
    fun e => Nat.ne_of_lt order (crypto.tokensDistinct a b old new e)⟩

#print axioms draw_advances
#print axioms fresh_never_repeats
#print axioms issued_differ
#print axioms exhausted_no_issue
#print axioms exhausted_no_preferred
#print axioms restart_fresh
#print axioms issue_fresh_discharge

end QuicEndpointSpec
