module

public import EntropySatisfiable.Engine

@[expose] public section

namespace EntropySpec.Satisfiable

open Wire EntropySpec

/-! ## The invariant -/

section
variable (G : Generator) (alg : PortAlgorithm) (src : ResetTokenSource)

/-- What holds in every state the engine created from `seed` reaches. -/
structure Inv (seed : Seed) (e : State) : Prop where
  root_seed : e.root.seed = seed
  root_start : rootStart alg ≤ e.root.pos
  root_bounded : e.root.pos ≤ keystreamLength
  row_seed : ∀ k r, e.rows k = some r → r.stream.seed = childSeed G ⟨seed, r.window⟩
  row_start : ∀ k r, e.rows k = some r → rootStart alg ≤ r.window
  row_behind : ∀ k r, e.rows k = some r → r.window + 32 ≤ e.root.pos
  row_bounded : ∀ k r, e.rows k = some r → r.stream.pos ≤ keystreamLength
  rows_apart : ∀ k k' r r', k ≠ k' → e.rows k = some r → e.rows k' = some r' →
    Apart r.window 32 r'.window 32
  ports_distinct : ∀ k k' r r' p, e.rows k = some r → e.rows k' = some r' → r.port = some p →
    r'.port = some p → k = k'
  issued_history : ∀ k r, e.rows k = some r → src = .keyed → r.issued ⊆ e.history
  /-- RFC 9000 5.1.1: what the engine remembers stays within its limit. -/
  recorded_le : (e.history ++ e.revealed).length ≤ cidCapacity
  issued_le : ∀ k r, e.rows k = some r → src = .random → r.issued.length ≤ cidCapacity
  key1 : e.ports.key1 = keyAt G seed 32
  key2 : e.ports.key2 = keyAt G seed 64

theorem inv_create (hfit : rootStart alg ≤ keystreamLength) (seed : Seed) :
    Inv G alg src seed (create G alg seed) where
  root_seed := rfl
  root_start := le_rfl
  root_bounded := hfit
  row_seed _ _ h := by cases h
  row_start _ _ h := by cases h
  row_behind _ _ h := by cases h
  row_bounded _ _ h := by cases h
  rows_apart _ _ _ _ _ h := by cases h
  ports_distinct _ _ _ _ _ h := by cases h
  issued_history _ _ h := by cases h
  recorded_le := Nat.zero_le _
  issued_le _ _ h := by cases h
  key1 := rfl
  key2 := rfl

/-- The port of a row after a selection on row `k` either stayed or is the
selected port, which no other row held. -/
theorem select_port {e : State} {k : Nat} {d : Option Destination} {r : Row}
    {a : (Call.spec G alg src (.select d)).Out} {s' : Stream}
    (hd : (Call.spec G alg src (.select d)).draw e k r.stream = some (a, s')) :
    ((Call.spec G alg src (.select d)).upd a { r with stream := s' }).port = r.port ∨
      ∃ p, a.1 = some p ∧ ((Call.spec G alg src (.select d)).upd a { r with stream := s' }).port = some p ∧
        ∀ k', k' ≠ k → ∀ r', e.rows k' = some r' → r'.port ≠ some p := by
  obtain ⟨res, st⟩ := a
  cases res with
  | none => exact Or.inl rfl
  | some p =>
    refine Or.inr ⟨p, rfl, rfl, ?_⟩
    have hs := (selectPort_sound G _ _ _ _ _ _ _ _ _ hd).1
    simpa [suitable] using hs

theorem inv_next {seed : Seed} {e e' : State} (h : Inv G alg src seed e) (hn : Next G alg src e e') :
    Inv G alg src seed e' := by
  cases hn with
  | openRow k ho =>
    obtain ⟨hk, hb, rfl⟩ := openRow_some G ho
    have hroot : e.root = ⟨seed, e.root.pos⟩ := by
      rw [← h.root_seed]
    -- the new row's facts
    refine
      { root_seed := h.root_seed
        root_start := by simp only [fork, Stream.skip]; have := h.root_start; omega
        root_bounded := by simp only [fork, Stream.skip]; exact hb
        row_seed := ?_
        row_start := ?_
        row_behind := ?_
        row_bounded := ?_
        rows_apart := ?_
        ports_distinct := ?_
        issued_history := ?_
        recorded_le := h.recorded_le
        issued_le := ?_
        key1 := h.key1
        key2 := h.key2 }
    · intro j r hj
      simp only [Function.update_apply] at hj
      split_ifs at hj with hjk
      · cases hj
        simp only [fork, Stream.new]
        rw [hroot]
      · exact h.row_seed j r hj
    · intro j r hj
      simp only [Function.update_apply] at hj
      split_ifs at hj with hjk
      · cases hj; exact h.root_start
      · exact h.row_start j r hj
    · intro j r hj
      simp only [fork, Stream.skip]
      simp only [Function.update_apply] at hj
      split_ifs at hj with hjk
      · cases hj; exact le_refl _
      · have := h.row_behind j r hj; omega
    · intro j r hj
      simp only [Function.update_apply] at hj
      split_ifs at hj with hjk
      · cases hj; simp [fork, Stream.new]
      · exact h.row_bounded j r hj
    · intro j j' r r' hne hj hj'
      simp only [Function.update_apply] at hj hj'
      split_ifs at hj hj' with h1 h2 h2
      · exact absurd (h1.trans h2.symm) hne
      · cases hj
        have := h.row_behind j' r' hj'
        right; dsimp only; omega
      · cases hj'
        have := h.row_behind j r hj
        left; dsimp only; omega
      · exact h.rows_apart j j' r r' hne hj hj'
    · intro j j' r r' p hj hj' hp hp'
      simp only [Function.update_apply] at hj hj'
      split_ifs at hj hj' with h1 h2 h2
      · exact h1.trans h2.symm
      · cases hj; cases hp
      · cases hj'; cases hp'
      · exact h.ports_distinct j j' r r' p hj hj' hp hp'
    · intro j r hj hkey
      simp only [Function.update_apply] at hj
      split_ifs at hj with hjk
      · cases hj; exact List.nil_subset _
      · exact h.issued_history j r hj hkey
    · intro j r hj hrand
      simp only [Function.update_apply] at hj
      split_ifs at hj with hjk
      · cases hj; exact Nat.zero_le _
      · exact h.issued_le j r hj hrand
  | closeRow k hc =>
    obtain ⟨r0, -, rfl⟩ := closeRow_some hc
    have up : ∀ j r, Function.update e.rows k none j = some r → e.rows j = some r := by
      intro j r hj
      simp only [Function.update_apply] at hj
      split_ifs at hj
      exact hj
    exact
      { root_seed := h.root_seed
        root_start := h.root_start
        root_bounded := h.root_bounded
        row_seed := fun j r hj => h.row_seed j r (up j r hj)
        row_start := fun j r hj => h.row_start j r (up j r hj)
        row_behind := fun j r hj => h.row_behind j r (up j r hj)
        row_bounded := fun j r hj => h.row_bounded j r (up j r hj)
        rows_apart := fun j j' r r' hne hj hj' => h.rows_apart j j' r r' hne (up j r hj) (up j' r' hj')
        ports_distinct := fun j j' r r' p hj hj' => h.ports_distinct j j' r r' p (up j r hj) (up j' r' hj')
        issued_history := fun j r hj => h.issued_history j r (up j r hj)
        recorded_le := h.recorded_le
        issued_le := fun j r hj => h.issued_le j r (up j r hj)
        key1 := h.key1
        key2 := h.key2 }
  | statelessReset cid t hs =>
    obtain ⟨rfl, -, hc⟩ := statelessReset_some G alg src hs
    exact
      { root_seed := h.root_seed
        root_start := h.root_start
        root_bounded := h.root_bounded
        row_seed := h.row_seed
        row_start := h.row_start
        row_behind := h.row_behind
        row_bounded := h.row_bounded
        rows_apart := h.rows_apart
        ports_distinct := h.ports_distinct
        issued_history := h.issued_history
        recorded_le := by
          show (e.history ++ (e.revealed ++ [cid])).length ≤ cidCapacity
          simp only [List.length_append, List.length_singleton] at hc ⊢
          omega
        issued_le := h.issued_le
        key1 := h.key1
        key2 := h.key2 }
  | draw c k a hs =>
    obtain ⟨r, s', hr, hd, hb, rfl⟩ := rowStep_some hs
    obtain ⟨hst, hwin⟩ := upd_stream G alg src c a { r with stream := s' }
    have hfw := draw_forward G alg src c e k r.stream a s' hd
    -- every row of the new state, and its old version
    have back : ∀ j r', (afterDraw _ e k r a s').rows j = some r' →
        ∃ r0, e.rows j = some r0 ∧ r'.window = r0.window ∧
          (j = k → r' = (Call.spec G alg src c).upd a { r with stream := s' } ∧ r0 = r) ∧
          (j ≠ k → r' = r0) := by
      intro j r' hj
      rw [afterDraw_rows] at hj
      split_ifs at hj with hjk
      · cases hj
        subst hjk
        exact ⟨r, hr, hwin, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩
      · exact ⟨r', hj, rfl, fun h => absurd h hjk, fun _ => rfl⟩
    have hports : (afterDraw _ e k r a s').ports = (Call.spec G alg src c).ports a e.ports := rfl
    refine
      { root_seed := h.root_seed
        root_start := h.root_start
        root_bounded := h.root_bounded
        row_seed := ?_
        row_start := fun j r' hj => by
          obtain ⟨r0, h0, hw, -⟩ := back j r' hj; rw [hw]; exact h.row_start j r0 h0
        row_behind := fun j r' hj => by
          obtain ⟨r0, h0, hw, -⟩ := back j r' hj; rw [hw]; exact h.row_behind j r0 h0
        row_bounded := ?_
        rows_apart := fun j j' r1 r2 hne hj hj' => by
          obtain ⟨r0, h0, hw, -⟩ := back j r1 hj
          obtain ⟨r0', h0', hw', -⟩ := back j' r2 hj'
          rw [hw, hw']; exact h.rows_apart j j' r0 r0' hne h0 h0'
        ports_distinct := ?_
        issued_history := ?_
        recorded_le := ?_
        issued_le := ?_
        key1 := ?_
        key2 := ?_ }
    · intro j r' hj
      obtain ⟨r0, h0, hw, hk, hnk⟩ := back j r' hj
      by_cases hjk : j = k
      · obtain ⟨rfl, rfl⟩ := hk hjk
        rw [hst, hwin]
        simp only
        rw [hfw.1]
        exact h.row_seed j r0 h0
      · rw [hnk hjk]; exact h.row_seed j r0 h0
    · intro j r' hj
      obtain ⟨r0, h0, -, hk, hnk⟩ := back j r' hj
      by_cases hjk : j = k
      · obtain ⟨rfl, rfl⟩ := hk hjk
        rw [hst]; exact hb
      · rw [hnk hjk]; exact h.row_bounded j r0 h0
    · -- the port of row `k` after the call, and the facts about it
      have hport : ((Call.spec G alg src c).upd a { r with stream := s' }).port = r.port ∨
          ∃ p, ((Call.spec G alg src c).upd a { r with stream := s' }).port = some p ∧
            ∀ k', k' ≠ k → ∀ r', e.rows k' = some r' → r'.port ≠ some p := by
        cases hc : c.isSelect
        · exact Or.inl (upd_port G alg src c hc a _).1
        · cases c with
          | select d =>
            rcases select_port G alg src hd with h1 | ⟨p, -, h2, h3⟩
            · exact Or.inl h1
            · exact Or.inr ⟨p, h2, h3⟩
          | _ => cases hc
      intro j j' r1 r2 p hj hj' hp hp'
      obtain ⟨r0, h0, -, hk, hnk⟩ := back j r1 hj
      obtain ⟨r0', h0', -, hk', hnk'⟩ := back j' r2 hj'
      by_cases hjk : j = k <;> by_cases hjk' : j' = k
      · exact hjk.trans hjk'.symm
      · obtain ⟨rfl, rfl⟩ := hk hjk
        rw [hnk' hjk'] at hp'
        rcases hport with h1 | ⟨q, h2, h3⟩
        · rw [h1] at hp; exact h.ports_distinct j j' r0 r0' p h0 h0' hp hp'
        · rw [h2] at hp; cases hp; exact absurd hp' (h3 j' hjk' r0' h0')
      · obtain ⟨rfl, rfl⟩ := hk' hjk'
        rw [hnk hjk] at hp
        rcases hport with h1 | ⟨q, h2, h3⟩
        · rw [h1] at hp'; exact h.ports_distinct j j' r0 r0' p h0 h0' hp hp'
        · rw [h2] at hp'; cases hp'; exact absurd hp (h3 j hjk r0 h0)
      · rw [hnk hjk] at hp; rw [hnk' hjk'] at hp'
        exact h.ports_distinct j j' r0 r0' p h0 h0' hp hp'
    · intro j r' hj hkey
      obtain ⟨r0, h0, -, hk, hnk⟩ := back j r' hj
      have hmono := record_mono G alg src c a e.history
      by_cases hjk : j = k
      · obtain ⟨rfl, rfl⟩ := hk hjk
        by_cases hc : c = .issueConnectionId
        · subst hc
          subst hkey
          exact fun x hx => (List.mem_append.1 hx).elim (fun h1 => List.mem_append_left _ (h.issued_history j r0 h0 rfl h1)) (fun h1 => List.mem_append_right _ h1)
        · rw [(upd_issued G alg src c hc a _).1]
          exact List.Subset.trans (h.issued_history j r0 h0 hkey) hmono
      · rw [hnk hjk]
        exact List.Subset.trans (h.issued_history j r0 h0 hkey) hmono
    · show ((Call.spec G alg src c).record a e.history ++ e.revealed).length ≤ cidCapacity
      by_cases hc : c = .issueConnectionId
      · subst hc
        have hlt := (issueConnectionIdWithin_some G _ _ _ _ _ _ hd).1
        cases src with
        | keyed =>
          change (e.history ++ e.revealed).length < cidCapacity at hlt
          have hrec : ((Call.spec G alg .keyed .issueConnectionId).record a e.history).length =
              e.history.length + 1 := by simp only [Call.spec, List.length_append]; rfl
          simp only [List.length_append, hrec] at hlt ⊢
          omega
        | random => exact h.recorded_le
      · rw [(upd_issued G alg src c hc a r).2]; exact h.recorded_le
    · intro j r' hj hrand
      obtain ⟨r0, h0, -, hk, hnk⟩ := back j r' hj
      by_cases hjk : j = k
      · subst hjk
        obtain ⟨rfl, rfl⟩ := hk rfl
        by_cases hc : c = .issueConnectionId
        · subst hc
          subst hrand
          have hlt := (issueConnectionIdWithin_some G _ _ _ _ _ _ hd).1
          change (((e.rows j).map Row.issued).getD []).length < cidCapacity at hlt
          rw [h0] at hlt
          have hup : ((Call.spec G alg .random .issueConnectionId).upd a { r0 with stream := s' }).issued.length =
              r0.issued.length + 1 := by simp only [Call.spec, List.length_append]; rfl
          simp only [Option.map_some, Option.getD_some] at hlt
          rw [hup]
          omega
        · rw [(upd_issued G alg src c hc a _).1]; exact h.issued_le j r0 h0 hrand
      · rw [hnk hjk]; exact h.issued_le j r0 h0 hrand
    · rw [hports]
      cases hc : c.isSelect
      · rw [(upd_port G alg src c hc a r).2.2.2]; exact h.key1
      · cases c with
        | select d => exact (selectPort_state G _ _ _ _ _ _ _ _ _ hd).1.trans h.key1
        | _ => cases hc
    · rw [hports]
      cases hc : c.isSelect
      · rw [(upd_port G alg src c hc a r).2.2.2]; exact h.key2
      · cases c with
        | select d => exact (selectPort_state G _ _ _ _ _ _ _ _ _ hd).2.1.trans h.key2
        | _ => cases hc

theorem reachable_inv (hfit : rootStart alg ≤ keystreamLength) {seed : Seed} {e : (engine G alg src).State}
    (h : (engine G alg src).Reachable seed e) : Inv G alg src seed e := by
  induction h with
  | create => exact inv_create G alg src hfit seed
  | next _ hn ih => exact inv_next G alg src ih hn

/-- Reset packets cannot add an arbitrarily long ID to the endpoint record. -/
theorem statelessReset_cid_length {e e' : State} {cid t : Bytes}
    (h : statelessReset G alg src e cid = some (t, e')) : cid.length = cidLength := by
  by_cases hc : (e.history ++ e.revealed).length < cidCapacity ∧ cid.length = cidLength
  · exact hc.2
  · simp only [statelessReset, ite_eq_right hc] at h
    cases h

/-- Every entry in the key's lifetime record has the configured wire length. -/
theorem record_lengths {seed : Seed} {e : (engine G alg src).State}
    (h : (engine G alg src).Reachable seed e) :
    ∀ cid ∈ e.history ++ e.revealed, cid.length = cidLength := by
  induction h with
  | create => simp [create]
  | @next e e' _ hn ih =>
    cases hn with
    | openRow k ho => obtain ⟨-, -, rfl⟩ := openRow_some G ho; exact ih
    | closeRow k hc => obtain ⟨-, -, rfl⟩ := closeRow_some hc; exact ih
    | statelessReset cid t hs =>
      have hl := statelessReset_cid_length G alg src hs
      obtain ⟨rfl, -⟩ := statelessReset_some G alg src hs
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact ih x (List.mem_append_left _ hx)
      · rcases List.mem_append.1 hx with hx | hx
        · exact ih x (List.mem_append_right _ hx)
        · exact (List.mem_singleton.1 hx) ▸ hl
    | draw c k a hs =>
      obtain ⟨r, s', -, hd, -, rfl⟩ := rowStep_some hs
      by_cases hc : c = .issueConnectionId
      · subst hc
        have hl := (drawFresh_fresh G _ _ _ _ _
          (issueConnectionIdWithin_some G _ _ _ _ _ _ hd).2).2
        cases src with
        | random => exact ih
        | keyed =>
          intro x hx
          change x ∈ List.append (List.append e.history [a]) e.revealed at hx
          rcases List.mem_append.1 hx with hx | hx
          · rcases List.mem_append.1 hx with hx | hx
            · exact ih x (List.mem_append_left _ hx)
            · simpa using (List.mem_singleton.1 hx) ▸ hl
          · exact ih x (List.mem_append_right _ hx)
      · change ∀ x ∈ (Call.spec G alg src c).record a e.history ++ e.revealed,
          x.length = cidLength
        rw [(upd_issued G alg src c hc a r).2]
        exact ih

/-- The endpoint record has a bound in bytes as well as in entries. Closing
removes the entire row; the bounded record belongs to the static key. -/
theorem record_capacity (hfit : rootStart alg ≤ keystreamLength) {seed : Seed}
    {e : (engine G alg src).State} (h : (engine G alg src).Reachable seed e) :
    (e.history ++ e.revealed).length ≤ cidCapacity ∧
      ((e.history ++ e.revealed).map List.length).sum ≤ cidCapacity * cidLength := by
  have hlen := (reachable_inv G alg src hfit h).recorded_le
  refine ⟨hlen, ?_⟩
  have sum_eq : ∀ xs : List Bytes, (∀ x ∈ xs, x.length = cidLength) →
      (xs.map List.length).sum = xs.length * cidLength := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro lengths
      have hx := lengths x (by simp)
      have hxs : ∀ y ∈ xs, y.length = cidLength := fun y hy => lengths y (by simp [hy])
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [hx, ih hxs, Nat.succ_mul, Nat.add_comm]
  rw [sum_eq _ (record_lengths G alg src h)]
  exact Nat.mul_le_mul_right cidLength hlen

/-- A close removes all of the connection's stream, port, ID, context and
token state. No tombstone row remains, and all other rows are unchanged. -/
theorem close_removes_row {e e' : State} {k : Nat} (h : closeRow e k = some e') :
    e'.rows k = none ∧ ∀ j, j ≠ k → e'.rows j = e.rows j := by
  obtain ⟨-, -, rfl⟩ := closeRow_some h
  constructor
  · simp
  · intro j hj
    simp [hj]

/-! ## The INTERFACE rule -/

theorem row_eq {e : State} {k : Nat} {s : Stream} (h : (engine G alg src).row e k = some s) :
    ∃ r, e.rows k = some r ∧ r.stream = s :=
  Option.map_eq_some_iff.1 h

theorem next_root {e e' : State} (hn : Next G alg src e e') :
    e'.root.seed = e.root.seed ∧ e.root.pos ≤ e'.root.pos := by
  cases hn with
  | openRow k ho =>
    obtain ⟨-, -, rfl⟩ := openRow_some G ho
    exact ⟨rfl, by simp [fork, Stream.skip]⟩
  | closeRow k hc =>
    obtain ⟨-, -, rfl⟩ := closeRow_some hc
    exact ⟨rfl, le_rfl⟩
  | statelessReset cid t hs =>
    obtain ⟨rfl, -, -⟩ := statelessReset_some G alg src hs
    exact ⟨rfl, le_rfl⟩
  | draw c k a hs =>
    obtain ⟨r, s', -, -, -, rfl⟩ := rowStep_some hs
    exact ⟨rfl, le_rfl⟩

/-- A transition keeps every row other than the one it acts on, and keeps the
window of every row it does not open. Opening gives the new row a window at
the engine's position. -/
theorem next_rows {e e' : State} (hn : Next G alg src e e') (j : Nat) :
    e'.rows j = e.rows j ∨
      (e.rows j = none ∧ ∃ r', e'.rows j = some r' ∧ r'.window = e.root.pos ∧ r'.port = none ∧
        r'.ephemeral = false ∧ r'.issued = [] ∧ r'.contexts = [] ∧
        r'.stream = Stream.new (childSeed G e.root)) ∨
      e'.rows j = none ∨
      (∃ c k a r s', rowStep (Call.spec G alg src c) e k = some (a, e') ∧ j = k ∧ e.rows k = some r ∧
        (Call.spec G alg src c).draw e k r.stream = some (a, s') ∧
        e'.rows j = some ((Call.spec G alg src c).upd a { r with stream := s' })) := by
  cases hn with
  | openRow k ho =>
    obtain ⟨hk, -, rfl⟩ := openRow_some G ho
    by_cases hjk : j = k
    · subst hjk
      right; left
      exact ⟨hk, ⟨(fork G e.root).1, e.root.pos, none, false, none, [], [], []⟩, by simp, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · left; simp [hjk]
  | closeRow k hc =>
    obtain ⟨-, -, rfl⟩ := closeRow_some hc
    by_cases hjk : j = k
    · subst hjk; right; right; left; simp
    · left; simp [hjk]
  | statelessReset cid t hs =>
    obtain ⟨rfl, -, -⟩ := statelessReset_some G alg src hs
    left; rfl
  | draw c k a hs =>
    obtain ⟨r, s', hr, hd, hb, he⟩ := rowStep_some hs
    by_cases hjk : j = k
    · subst hjk
      right; right; right
      exact ⟨c, j, a, r, s', hs, rfl, hr, hd, by rw [he, afterDraw_rows]; simp⟩
    · left; rw [he, afterDraw_rows]; simp [hjk]

theorem secret_end {K : Type} {s : Secret} {p : Nat} (h : secretWindow alg s = some p) :
    p + (WindowUse.secret s : WindowUse K).length ≤ rootStart alg := by
  cases s
  case portTable n =>
    simp only [secretWindow] at h
    split_ifs at h with hn
    cases h
    subst hn
    simp only [WindowUse.length, Secret.length, rootStart, resetPos, startPos]
    omega
  all_goals
    simp only [secretWindow, Option.some.injEq] at h
    subst h
    simp only [WindowUse.length, Secret.length, rootStart, resetPos, startPos]
    omega

theorem secrets_apart {K : Type} {s t : Secret} (hne : s ≠ t) {p q : Nat} (hp : secretWindow alg s = some p)
    (hq : secretWindow alg t = some q) :
    Apart p (WindowUse.secret s : WindowUse K).length q (WindowUse.secret t : WindowUse K).length := by
  unfold Apart
  cases s <;> cases t <;> simp only [secretWindow] at hp hq <;>
    (try split_ifs at hp with h1) <;> (try split_ifs at hq with h2) <;>
    (try simp only [Option.some.injEq] at hp hq) <;> (try subst_vars) <;>
    simp only [WindowUse.length, Secret.length, startPos, resetPos] <;>
    first | omega | exact absurd rfl hne

theorem separate (hfit : rootStart alg ≤ keystreamLength) : Separate G (engine G alg src) where
  create_stream _ := rfl
  stream_bounded _ _ h := (reachable_inv G alg src hfit h).root_bounded
  row_bounded _ _ k s h hs := by
    obtain ⟨r, hr, rfl⟩ := row_eq G alg src hs
    exact (reachable_inv G alg src hfit h).row_bounded k r hr
  stream_forward _ _ _ _ hn := next_root G alg src hn
  row_fork seed e k s h hs := by
    obtain ⟨r, hr, rfl⟩ := row_eq G alg src hs
    exact ⟨r.window, by show (e.rows k).map Row.window = _; rw [hr]; rfl,
      (reachable_inv G alg src hfit h).row_seed k r hr⟩
  window_none_of_row_none _ e k _ h := by
    show (e.rows k).map Row.window = none
    have : e.rows k = none := Option.map_eq_none_iff.1 h
    rw [this]; rfl
  behind seed e u p h hu := by
    have hi := reachable_inv G alg src hfit h
    cases u with
    | row k =>
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hu
      exact hi.row_behind k r hr
    | secret s =>
      have := secret_end (K := Nat) alg hu
      have := hi.root_start
      show p + _ ≤ e.root.pos
      omega
  apart seed e u v p q h hne hu hv := by
    have hi := reachable_inv G alg src hfit h
    cases u with
    | row k =>
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hu
      cases v with
      | row k' =>
        obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 hv
        exact hi.rows_apart k k' r r' (fun h => hne (by rw [h])) hr hr'
      | secret t =>
        have := secret_end (K := Nat) alg hv
        have := hi.row_start k r hr
        right; omega
    | secret s =>
      cases v with
      | row k' =>
        obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 hv
        have := secret_end (K := Nat) alg hu
        have := hi.row_start k' r' hr'
        left; omega
      | secret t =>
        exact secrets_apart alg (fun h => hne (by rw [h])) hu hv
  window_fresh seed e e' u p h hn hu := by
    cases u with
    | secret s => exact Or.inl hu
    | row j =>
      obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 hu
      rcases next_rows G alg src hn j with h1 | ⟨-, r2, h2, hw, -⟩ | h1 | ⟨c, k, a, r, s', -, hjk, hr, -, h2⟩
      · left; show (e.rows j).map Row.window = _; rw [← h1, hr']; rfl
      · right; rw [hr'] at h2; cases h2; rw [hw]
      · rw [hr'] at h1; cases h1
      · left
        subst hjk
        show (e.rows j).map Row.window = some r'.window
        rw [hr'] at h2
        cases h2
        simp [hr, (upd_stream G alg src c a _).2]
  row_forward seed e e' k s s' h hn hs hs' _ := by
    obtain ⟨r, hr, rfl⟩ := row_eq G alg src hs
    obtain ⟨r', hr', rfl⟩ := row_eq G alg src hs'
    rcases next_rows G alg src hn k with h1 | ⟨h1, -⟩ | h1 | ⟨c, k2, a, r2, s2, -, rfl, hr2, hd, h2⟩
    · rw [hr', hr] at h1; cases h1; exact le_rfl
    · rw [hr] at h1; cases h1
    · rw [hr'] at h1; cases h1
    · rw [hr] at hr2; cases hr2
      rw [hr'] at h2; cases h2
      rw [(upd_stream G alg src c a _).1]
      exact (draw_forward G alg src c e _ r.stream a s2 hd).2

/-! ## Draws on a row, and what rows remember -/

theorem realizes (c : Call)
    (d : Seed → (engine G alg src).State → Nat → Draw (Call.spec G alg src c).Out)
    (hd : ∀ seed e k, (engine G alg src).Reachable seed e → d seed e k = (Call.spec G alg src c).draw e k) :
    RealizesRow (engine G alg src) (rowStep (Call.spec G alg src c)) d := by
  intro seed e k s hr hs
  obtain ⟨r, hrow, rfl⟩ := row_eq G alg src hs
  rw [hd seed e k hr]
  have hstep := rowStep_of_draw (D := Call.spec G alg src c) hrow
  cases hdr : (Call.spec G alg src c).draw e k r.stream with
  | none => rw [hstep, hdr]
  | some x =>
    obtain ⟨a, s'⟩ := x
    rw [hdr] at hstep
    dsimp only at hstep ⊢
    split_ifs at hstep ⊢ with hb
    · refine ⟨afterDraw _ e k r a s', hstep, Next.draw c k a hstep, ?_, ?_, ?_⟩
      · show ((afterDraw _ e k r a s').rows k).map Row.stream = some s'
        rw [afterDraw_rows, ite_eq_left rfl]
        simp [(upd_stream G alg src c a _).1]
      · show ((afterDraw _ e k r a s').rows k).map Row.window = (e.rows k).map Row.window
        rw [afterDraw_rows, ite_eq_left rfl, hrow]
        simp [(upd_stream G alg src c a _).2]
      · intro j hj
        constructor
        · show ((afterDraw _ e k r a s').rows j).map Row.stream = (e.rows j).map Row.stream
          rw [afterDraw_rows, ite_eq_right hj]
        · show ((afterDraw _ e k r a s').rows j).map Row.window = (e.rows j).map Row.window
          rw [afterDraw_rows, ite_eq_right hj]
    · exact hstep

/-- A list a row remembers grows exactly by the values of one call. -/
theorem grows (c : Call) (proj : Row → List Bytes) (toBytes : (Call.spec G alg src c).Out → Bytes)
    (hc : ∀ a r, proj ((Call.spec G alg src c).upd a r) = proj r ++ [toBytes a])
    (hother : ∀ c', c' ≠ c → ∀ a r, proj ((Call.spec G alg src c').upd a r) = proj r)
    (hstream : ∀ r s', proj { r with stream := s' } = proj r) :
    Grows (engine G alg src) (fun e k => ((e.rows k).map proj).getD [])
      (fun e k => (rowStep (Call.spec G alg src c) e k).map fun x => (toBytes x.1, x.2)) := by
  intro seed e e' k _ hn hlive hwin
  constructor
  · intro b hb
    obtain ⟨⟨a, e2⟩, hs, he⟩ := Option.map_eq_some_iff.1 hb
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨r, s', hr, -, -, rfl⟩ := rowStep_some hs
    dsimp only
    rw [afterDraw_rows, ite_eq_left rfl, hr]
    simp [hc, hstream]
  · intro hno
    obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.1 hlive
    obtain ⟨r, hr, -⟩ := Option.map_eq_some_iff.1 hr0
    rcases next_rows G alg src hn k with h1 | ⟨h1, -⟩ | h1 | ⟨c', k2, a, r2, s2, hs, rfl, hr2, -, h2⟩
    · simp only; rw [h1]
    · rw [hr] at h1; cases h1
    · exfalso
      have : (e'.rows k).map Row.window = (e.rows k).map Row.window := hwin
      rw [h1, hr] at this; cases this
    · by_cases hcc : c' = c
      · subst hcc
        exact absurd (by dsimp only; rw [hs]; rfl) (hno (toBytes a))
      · simp only
        rw [h2, hr2]
        simp [hother c' hcc, hstream]

theorem map_pair_id {α : Type} (o : Option (α × State)) : o.map (fun x => (id x.1, x.2)) = o := by
  cases o <;> rfl

theorem next_history {e e' : State} (hn : Next G alg src e e') : e.history ⊆ e'.history := by
  cases hn with
  | openRow k ho => obtain ⟨-, -, rfl⟩ := openRow_some G ho; exact List.Subset.refl _
  | closeRow k hc => obtain ⟨-, -, rfl⟩ := closeRow_some hc; exact List.Subset.refl _
  | statelessReset cid t hs => obtain ⟨rfl, -, -⟩ := statelessReset_some G alg src hs; exact List.Subset.refl _
  | draw c k a hs =>
    obtain ⟨r, s', -, -, -, rfl⟩ := rowStep_some hs
    exact record_mono G alg src c a e.history

theorem next_revealed {e e' : State} (hn : Next G alg src e e') : e.revealed ⊆ e'.revealed := by
  cases hn with
  | openRow k ho => obtain ⟨-, -, rfl⟩ := openRow_some G ho; exact List.Subset.refl _
  | closeRow k hc => obtain ⟨-, -, rfl⟩ := closeRow_some hc; exact List.Subset.refl _
  | statelessReset cid t hs =>
    obtain ⟨rfl, -, -⟩ := statelessReset_some G alg src hs
    exact List.subset_append_left _ _
  | draw c k a hs =>
    obtain ⟨r, s', -, -, -, rfl⟩ := rowStep_some hs
    exact List.Subset.refl _

/-- A call that is not a port selection keeps the row's port, its mark and
its destination. -/
theorem keeps_port {c : Call} (hc : c.isSelect = false) {e e' : State} {k : Nat}
    {a : (Call.spec G alg src c).Out} (hs : rowStep (Call.spec G alg src c) e k = some (a, e')) :
    (e'.rows k).bind Row.port = (e.rows k).bind Row.port ∧
      (e'.rows k).bind Row.dest = (e.rows k).bind Row.dest := by
  obtain ⟨r, s', hr, -, -, rfl⟩ := rowStep_some hs
  rw [afterDraw_rows, ite_eq_left rfl, hr]
  obtain ⟨h1, -, h3, -⟩ := upd_port G alg src c hc a { r with stream := s' }
  simp [h1, h3]

end


end EntropySpec.Satisfiable
