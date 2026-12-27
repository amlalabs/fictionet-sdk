module

public import EntropySatisfiable.Invariant

@[expose] public section

namespace EntropySpec.Satisfiable

open Wire EntropySpec

/-! ## The roles -/

section
variable (G : Generator) (alg : PortAlgorithm) (src : ResetTokenSource)

/-- RFC 9293 3.4.1 and RFC 6528 3: the engine's ISN, under its drawn key. -/
def iss (ticksPerSecond : Nat) (e : State) (t : Nat) (p : SocketPair) : Nat :=
  isn G isnRate ticksPerSecond (keyAt G e.root.seed 0) t p

theorem isn_obligations (hfit : rootStart alg ≤ keystreamLength) (ticksPerSecond : Nat)
    (hticks : 0 < ticksPerSecond) :
    IsnObligations G (engine G alg src) ticksPerSecond isnRate (iss G ticksPerSecond) where
  separate := separate G alg src hfit
  ticks_pos := hticks
  rate_ok := by unfold IsnRate isnRate; norm_num
  iss_spec _ e h := ⟨0, rfl, fun t p => by rw [iss, (reachable_inv G alg src hfit h).root_seed]⟩

/-- RFC 6056 3.3: select a port for row `k` toward `d`. -/
noncomputable def select (e : State) (k : Nat) (d : Option Destination) : Option (Option Nat × State) :=
  (rowStep (Call.spec G alg src (.select d)) e k).map fun x => (x.1.1, x.2)

/-- The engine's port selection, as the spec sees it. Every row is a UDP
socket (protocol 17). -/
noncomputable def ports : PortImplementation (engine G alg src) where
  algorithm := alg
  range := portRange
  suitable := suitable
  portState e := e.ports
  select := select G alg src
  sourcePort e k := (e.rows k).bind Row.port
  ephemeral e k := ((e.rows k).map Row.ephemeral).getD false
  protocol _ := 17
  destination e k := (e.rows k).bind Row.dest

theorem select_map (e : State) (k : Nat) (d : Option Destination) :
    (select G alg src e k d).map (fun r => ((r.1, r.2.ports), r.2)) =
      rowStep (Call.spec G alg src (.select d)) e k := by
  unfold select
  cases h : rowStep (Call.spec G alg src (.select d)) e k with
  | none => rfl
  | some x =>
    obtain ⟨⟨res, st⟩, e'⟩ := x
    obtain ⟨r, s', -, -, -, he⟩ := rowStep_some h
    subst he
    rfl

theorem select_some {e e' : State} {k : Nat} {d : Option Destination} {res : Option Nat}
    (h : select G alg src e k d = some (res, e')) :
    ∃ st r s', rowStep (Call.spec G alg src (.select d)) e k = some ((res, st), e') ∧
      e.rows k = some r ∧ e'.rows k = some ((Call.spec G alg src (.select d)).upd (res, st) { r with stream := s' }) := by
  obtain ⟨⟨⟨res', st⟩, e2⟩, hs, he⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨r, s', hr, -, -, he⟩ := rowStep_some hs
  refine ⟨st, r, s', hs, hr, ?_⟩
  rw [he]; simp only [afterDraw, Function.update_self]

theorem port_obligations (hfit : rootStart alg ≤ keystreamLength) (config : PortConfig)
    (hallowed : alg.Allowed config) : PortObligations G (engine G alg src) config (ports G alg src) where
  separate := separate G alg src hfit
  port_live _ e k p _ h := by
    obtain ⟨r, hr, -⟩ := Option.bind_eq_some_iff.1 h
    show ((e.rows k).map Row.stream).isSome
    rw [hr]; rfl
  initial_explicit _ _ := rfl
  suitable_unique _ e k d p _ hs k' hne _ _ _ := by
    have hs' : ∀ k', k' ≠ k → ∀ r, e.rows k' = some r → r.port ≠ some p := by
      simpa [ports, suitable] using hs
    intro h
    obtain ⟨r, hr, hp⟩ := Option.bind_eq_some_iff.1 h
    exact hs' k' hne r hr hp
  tuples_unique seed e k k' _ p h hne _ _ _ hp hp' := by
    obtain ⟨r, hr, h1⟩ := Option.bind_eq_some_iff.1 hp
    obtain ⟨r', hr', h2⟩ := Option.bind_eq_some_iff.1 hp'
    exact hne ((reachable_inv G alg src hfit h).ports_distinct k' k r' r p hr' hr h2 h1)
  select_assigned _ e k d p e' _ hsel := by
    obtain ⟨st, r, s', -, -, h2⟩ := select_some G alg src hsel
    refine ⟨?_, ?_, ?_⟩ <;> simp [ports, h2, Call.spec]
  port_selected _ e e' k p _ hn heph hp := by
    change ((e'.rows k).map Row.ephemeral).getD false = true at heph
    change (e'.rows k).bind Row.port = some p at hp
    show ((e'.rows k).map Row.window = (e.rows k).map Row.window ∧
        ((e.rows k).map Row.ephemeral).getD false = true ∧ (e.rows k).bind Row.port = some p) ∨
      ∃ s d, (e.rows k).map Row.stream = some s ∧ select G alg src e k d = some (some p, e')
    rcases next_rows G alg src hn k with h1 | ⟨-, r', h2, -, -, h4, -⟩ | h1 |
        ⟨c, k2, a, r, s', hs, hjk, hr, hd, h2⟩
    · rw [h1] at heph hp
      exact Or.inl ⟨by rw [h1], heph, hp⟩
    · rw [h2] at heph; simp [h4] at heph
    · rw [h1] at heph; simp at heph
    · subst hjk
      have hwin : (e'.rows k).map Row.window = (e.rows k).map Row.window := by
        rw [h2, hr]; simp [(upd_stream G alg src c a _).2]
      rw [h2] at heph hp
      simp only [Option.map_some, Option.getD_some, Option.bind_some] at heph hp
      cases hc : c.isSelect
      · obtain ⟨h1, h3, -, -⟩ := upd_port G alg src c hc a { r with stream := s' }
        rw [h1] at hp
        rw [h3] at heph
        exact Or.inl ⟨hwin, by rw [hr]; exact heph, by rw [hr]; exact hp⟩
      · cases c with
        | select d =>
          obtain ⟨res, st⟩ := a
          cases res with
          | none => exact Or.inl ⟨hwin, by rw [hr]; exact heph, by rw [hr]; exact hp⟩
          | some q =>
            have hq : q = p := by simpa [Call.spec] using hp
            subst hq
            refine Or.inr ⟨r.stream, d, by rw [hr]; rfl, ?_⟩
            show (rowStep _ e k).map _ = _
            rw [hs]; rfl
        | _ => cases hc
  allowed := hallowed
  key1_drawn _ _ e h := ⟨32, rfl, (reachable_inv G alg src hfit h).key1⟩
  key2_drawn _ _ _ e h := ⟨64, rfl, (reachable_inv G alg src hfit h).key2⟩
  table_init n hn _ := by
    subst hn
    exact ⟨96, by simp [secretWindow, tableLen], rfl⟩
  start_init _ _ _ := ⟨startPos alg, rfl, rfl⟩
  state_kept _ e e' _ hn := by
    cases hn with
    | openRow k ho => obtain ⟨-, -, rfl⟩ := openRow_some G ho; exact Or.inl rfl
    | closeRow k hc => obtain ⟨-, -, rfl⟩ := closeRow_some hc; exact Or.inl rfl
    | statelessReset cid t hs => obtain ⟨rfl, -, -⟩ := statelessReset_some G alg src hs; exact Or.inl rfl
    | draw c k a hs =>
      obtain ⟨r, s', hr, -, -, he⟩ := rowStep_some hs
      cases hc : c.isSelect
      · left
        rw [he]
        show (Call.spec G alg src c).ports a e.ports = e.ports
        rw [(upd_port G alg src c hc a r).2.2.2]; rfl
      · cases c with
        | select d =>
          right
          refine ⟨k, r.stream, d, a.1, by show (e.rows k).map Row.stream = _; rw [hr]; rfl, ?_⟩
          show (rowStep _ e k).map _ = _
          rw [hs]; rfl
        | _ => cases hc
  select_spec d := by
    have h := realizes G alg src (.select d)
      (fun _ e k => selectPort G alg portRange (suitable e k d) d e.ports) (fun _ _ _ _ => rfl)
    have hfg : (fun e k => ((ports G alg src).select e k d).map
        fun r => ((r.1, (ports G alg src).portState r.2), r.2)) =
        rowStep (Call.spec G alg src (.select d)) :=
      funext fun e => funext fun k => select_map G alg src e k d
    rw [← hfg] at h
    exact h

/-- RFC 5452 9.2: one outgoing query attempt: select a port, then draw the
ID. -/
noncomputable def sendQuery (e : State) (k : Nat) (d : Option Destination) :
    Option ((Nat × Nat) × State) :=
  match select G alg src e k d with
  | some (some port, middle) =>
    (rowStep (Call.spec G alg src .queryId) middle k).map fun x => ((x.1, port), x.2)
  | _ => none

/-- The resolver: its query ID draw, and its query attempts. -/
noncomputable def resolver : ResolverImplementation (engine G alg src) :=
  { ports G alg src with
    queryId := rowStep (Call.spec G alg src .queryId)
    querySent := fun e k d id port e' => sendQuery G alg src e k d = some ((id, port), e') }

theorem resolver_obligations (config : PortConfig) (hallowed : alg.Allowed config)
    (hu : alg.Unpredictable) : ResolverObligations G (engine G alg src) config (resolver G alg src) := by
  have hfit : rootStart alg ≤ keystreamLength := by
    cases alg <;> simp [PortAlgorithm.Unpredictable] at hu <;>
      simp [rootStart, resetPos, startPos, tableLen, keystreamLength]
  exact
  { ports := port_obligations G alg src hfit config hallowed
    unpredictable := hu
    range := ⟨rfl, rfl⟩
    distinct := fun _ e h k k' p hp hp' => by
      obtain ⟨r, hr, h1⟩ := Option.bind_eq_some_iff.1 hp
      obtain ⟨r', hr', h2⟩ := Option.bind_eq_some_iff.1 hp'
      exact (reachable_inv G alg src hfit h).ports_distinct k k' r r' p hr hr' h1 h2
    queryId := realizes G alg src .queryId _ fun _ _ _ _ => rfl
    query_selected := fun _ e k d id port e' _ hsent => by
      change sendQuery G alg src e k d = some ((id, port), e') at hsent
      unfold sendQuery at hsent
      split at hsent
      · rename_i port' middle hsel
        obtain ⟨⟨id', e2⟩, hq, he⟩ := Option.map_eq_some_iff.1 hsent
        obtain ⟨h1, h3⟩ := Prod.mk.inj he
        obtain ⟨h4, h5⟩ := Prod.mk.inj h1
        subst h3; subst h4; subst h5
        obtain ⟨st, r, s', -, hr, h2⟩ := select_some G alg src hsel
        obtain ⟨hp, hdst⟩ := keeps_port G alg src (c := .queryId) rfl hq
        refine ⟨r.stream, middle, by show (e.rows k).map Row.stream = _; rw [hr]; rfl, hsel, hq, ?_, ?_⟩
        · show (e2.rows k).bind Row.port = some port'
          rw [hp, h2]; rfl
        · show (e2.rows k).bind Row.dest = d
          rw [hdst, h2]; rfl
      · cases hsent }

/-- The QUIC draws of the engine. -/
noncomputable def quic : QuicEndpointImplementation (engine G alg src) where
  cidLength := cidLength
  issued := issued
  avoid := avoid src
  cidCapacity := cidCapacity
  issueConnectionId := rowStep (Call.spec G alg src .issueConnectionId)
  pathChallengeData := rowStep (Call.spec G alg src .pathChallengeData)
  resetTokens := src
  resetToken e k cid := rowStep (Call.spec G alg src (.resetToken cid)) e k
  suppliedResetToken e cid t := ∃ k r, e.rows k = some r ∧ (cid, t) ∈ r.tokens
  statelessReset := statelessReset G alg src
  revealed e := e.revealed
  resetFiller e k len := rowStep (Call.spec G alg src (.resetFiller len)) e k
  spinDenominator := spinDenominator
  spinDisabled := rowStep (Call.spec G alg src .spinDisabled)
  spinValue := rowStep (Call.spec G alg src .spinValue)

theorem upd_tokens (c : Call) (hc : ∀ cid, c ≠ .resetToken cid)
    (a : (Call.spec G alg src c).Out) (r : Row) :
    ((Call.spec G alg src c).upd a r).tokens = r.tokens := by
  cases c
  case resetToken cid => exact absurd rfl (hc cid)
  case select d => obtain ⟨p, st⟩ := a; cases p <;> rfl
  all_goals rfl

/-- Only configured-length IDs are retained, and each retained random
token consumes sixteen bytes. Keyed token calls retain no record. -/
theorem token_capacity {seed : Seed} {e : (engine G alg src).State}
    (hr : (engine G alg src).Reachable seed e) :
    ∀ k r, e.rows k = some r →
      r.tokens.length * 16 ≤ r.stream.pos ∧
      (∀ cid t, (cid, t) ∈ r.tokens → cid.length = cidLength) ∧
      (src = .keyed → r.tokens = []) := by
  induction hr with
  | create => intro k r hk; cases hk
  | @next e e' hr hn ih =>
    cases hn with
    | openRow j ho =>
      obtain ⟨-, -, rfl⟩ := openRow_some G ho
      intro k r hk
      simp only [Function.update_apply] at hk
      split_ifs at hk
      · cases hk; exact ⟨Nat.zero_le _, (fun _ _ hm => by cases hm), fun _ => rfl⟩
      · exact ih k r hk
    | closeRow j hc =>
      obtain ⟨-, -, rfl⟩ := closeRow_some hc
      intro k r hk
      simp only [Function.update_apply] at hk
      split_ifs at hk
      exact ih k r hk
    | statelessReset cid t hs =>
      obtain ⟨rfl, -⟩ := statelessReset_some G alg src hs
      exact ih
    | draw c j a hs =>
      obtain ⟨r0, s', hj, hd, hb, rfl⟩ := rowStep_some hs
      intro k r hk
      rw [afterDraw_rows] at hk
      split_ifs at hk with hkj
      · cases hk
        obtain ⟨budget, lengths, keyed⟩ := ih j r0 hj
        rw [(upd_stream G alg src c a _).1]
        have forward := (draw_forward G alg src c e j r0.stream a s' hd).2
        by_cases hc : ∃ cid, c = .resetToken cid
        · obtain ⟨cid, rfl⟩ := hc
          cases src with
          | keyed => exact ⟨budget.trans forward, lengths, keyed⟩
          | random =>
            change drawBytes G 16 r0.stream = some (a, s') at hd
            have hstream : r0.stream.skip 16 = s' := congrArg Prod.snd (Option.some.inj hd)
            rw [← hstream]
            dsimp only [Call.spec]
            split_ifs with hlen
            · refine ⟨?_, ?_, fun h => by cases h⟩
              · simp only [List.length_append, List.length_singleton, Stream.skip]
                omega
              · intro id t hm
                rcases List.mem_append.1 hm with hm | hm
                · exact lengths id t hm
                · cases List.mem_singleton.1 hm; exact hlen
            · exact ⟨budget.trans (by simp [Stream.skip]), lengths, fun h => by cases h⟩
        · rw [upd_tokens G alg src c (by simpa using hc)]
          exact ⟨budget.trans forward, lengths, keyed⟩
      · exact ih k r hk

/-- Every retained random token was returned for this ID by an earlier
token call on the execution reaching the current state. -/
theorem tokens_supplied {seed : Seed} {e : (engine G alg src).State}
    (hr : (engine G alg src).Reachable seed e) :
    ∀ k r, e.rows k = some r → ∀ cid t, (cid, t) ∈ r.tokens →
      t.length = 16 ∧ ∃ before after j, (engine G alg src).Reachable seed before ∧
        (quic G alg src).resetToken before j cid = some (t, after) ∧
        Relation.ReflTransGen (Next G alg src) after e := by
  induction hr with
  | create => intro k r hk; cases hk
  | @next e e' hr hn ih =>
    have carry : ∀ k r cid t, e.rows k = some r → (cid, t) ∈ r.tokens →
        t.length = 16 ∧ ∃ before after j, (engine G alg src).Reachable seed before ∧
          (quic G alg src).resetToken before j cid = some (t, after) ∧
          Relation.ReflTransGen (Next G alg src) after e' := by
      intro k r cid t hk ht
      obtain ⟨hl, before, after, j, hb, hd, hp⟩ := ih k r hk cid t ht
      exact ⟨hl, before, after, j, hb, hd, hp.tail hn⟩
    cases hn with
    | openRow j ho =>
      obtain ⟨-, -, rfl⟩ := openRow_some G ho
      intro k r hk cid t ht
      simp only [Function.update_apply] at hk
      split_ifs at hk
      · cases hk; cases ht
      · exact carry k r cid t hk ht
    | closeRow j hc =>
      obtain ⟨-, -, rfl⟩ := closeRow_some hc
      intro k r hk cid t ht
      simp only [Function.update_apply] at hk
      split_ifs at hk
      exact carry k r cid t hk ht
    | statelessReset cid t hs =>
      obtain ⟨rfl, -⟩ := statelessReset_some G alg src hs
      exact fun k r hk cid t ht => carry k r cid t hk ht
    | draw c j a hs =>
      obtain ⟨r0, s', hj, hd, hb, rfl⟩ := rowStep_some hs
      intro k r hk cid t ht
      rw [afterDraw_rows] at hk
      split_ifs at hk with hkj
      · cases hk
        subst k
        have old : (cid, t) ∈ r0.tokens → _ := carry j r0 cid t hj
        cases c with
        | resetToken id =>
          cases src with
          | keyed => exact old ht
          | random =>
            dsimp only [Call.spec] at ht
            split_ifs at ht with hlen
            case neg => exact old ht
            rcases List.mem_append.1 ht with ht | ht
            · exact old ht
            · have he := List.mem_singleton.1 ht
              cases he
              exact ⟨resetToken_length G .random (keyAt G e.root.seed (resetPos alg)) cid _ _ _ hd,
                e, _, j, hr, hs, .refl⟩
        | select d => obtain ⟨p, st⟩ := a; cases p <;> exact old ht
        | _ => exact old ht
      · exact carry k r cid t hk ht

/-- Bounds the actual retained pairs, including their ID and token bytes.
The token-call interface still returns tokens for arbitrary input IDs;
only the configured ID length is retained for subsequent reset delivery. -/
theorem token_storage_bounded (hfit : rootStart alg ≤ keystreamLength) {seed : Seed}
    {e : (engine G alg src).State} (hr : (engine G alg src).Reachable seed e)
    {k : Nat} {r : Row} (hk : e.rows k = some r) :
    r.tokens.length ≤ keystreamLength / 16 ∧
      (r.tokens.map (fun p => p.1.length + p.2.length)).sum ≤
        keystreamLength / 16 * (cidLength + 16) ∧
      (src = .keyed → r.tokens = []) := by
  obtain ⟨budget, lengths, keyed⟩ := token_capacity G alg src hr k r hk
  have hb := (reachable_inv G alg src hfit hr).row_bounded k r hk
  have count : r.tokens.length ≤ keystreamLength / 16 := by omega
  have size : ∀ xs : List (Bytes × Bytes),
      (∀ p ∈ xs, p.1.length + p.2.length = cidLength + 16) →
      (xs.map (fun p => p.1.length + p.2.length)).sum = xs.length * (cidLength + 16) := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons p xs ih =>
      intro hp
      rw [List.map_cons, List.sum_cons, hp p (by simp),
        ih (fun q hq => hp q (by simp [hq])), List.length_cons, Nat.succ_mul, Nat.add_comm]
  refine ⟨count, ?_, keyed⟩
  rw [size r.tokens (by
    intro p hp
    rw [lengths p.1 p.2 hp, (tokens_supplied G alg src hr k r hk p.1 p.2 hp).1])]
  exact Nat.mul_le_mul_right _ count

/-- Repeated reset requests cannot grow the endpoint record past its
limit, including requests for a CID already in the record. -/
theorem reset_refused_at_capacity (e : State) (cid : Bytes)
    (hfull : cidCapacity ≤ (e.history ++ e.revealed).length) :
    statelessReset G alg src e cid = none := by
  unfold statelessReset
  rw [ite_eq_right (by omega)]

theorem quic_obligations (hfit : rootStart alg ≤ keystreamLength) :
    QuicEndpointObligations G (engine G alg src) (quic G alg src) where
  separate := separate G alg src hfit
  cid_length := by show CidLength 8; unfold CidLength; decide
  reset_cids := by cases src <;> simp [quic, ResetTokenSource.CidRule, cidLength]
  issueConnectionId := realizes G alg src .issueConnectionId _ fun _ _ _ _ => rfl
  avoid_bounded _ e k h _ := by
    have hi := reachable_inv G alg src hfit h
    show (avoid src e k).length ≤ cidCapacity
    cases src with
    | keyed => exact hi.recorded_le
    | random =>
      unfold avoid
      cases hr : e.rows k with
      | none => exact Nat.zero_le _
      | some r => exact hi.issued_le k r hr rfl
  avoid_own _ e k h _ := by
    show issued e k ⊆ avoid src e k
    cases src with
    | random => exact List.Subset.refl _
    | keyed =>
      unfold issued avoid
      cases hr : e.rows k with
      | none => exact List.nil_subset _
      | some r =>
        exact List.Subset.trans ((reachable_inv G alg _ hfit h).issued_history k r hr rfl)
          (List.subset_append_left _ _)
  avoid_others hkey _ before after e k k' cid _ hissued hpath _ := by
    change src = .keyed at hkey
    subst hkey
    obtain ⟨r, s', -, -, -, he⟩ := rowStep_some hissued
    have h0 : cid ∈ after.history := by
      rw [he]; exact List.mem_append_right _ (List.mem_singleton_self _)
    have hmono : ∀ x y, Relation.ReflTransGen (Next G alg .keyed) x y → x.history ⊆ y.history := by
      intro x y hxy
      induction hxy with
      | refl => exact List.Subset.refl _
      | tail _ hn ih => exact List.Subset.trans ih (next_history G alg _ hn)
    exact List.mem_append_left _ (hmono after e hpath h0)
  issued_grows := by
    have h := grows G alg src .issueConnectionId Row.issued id (fun _ _ => rfl)
      (fun c' hc' a r => (upd_issued G alg src c' hc' a r).1) (fun _ _ => rfl)
    have hf : (fun e k => (rowStep (Call.spec G alg src .issueConnectionId) e k).map
        fun x => (id x.1, x.2)) = rowStep (Call.spec G alg src .issueConnectionId) :=
      funext fun e => funext fun k => map_pair_id _
    show Grows (engine G alg src) (fun (e : State) (k : Nat) => ((e.rows k).map Row.issued).getD [])
      (rowStep (Call.spec G alg src .issueConnectionId))
    rw [← hf]
    exact h
  pathChallengeData := realizes G alg src .pathChallengeData _ fun _ _ _ _ => rfl
  reset_key _ _ _ _ := ⟨resetPos alg, rfl⟩
  reset_key_fixed _ _ _ _ _ _ _ h := h
  resetToken cid := realizes G alg src (.resetToken cid) _ fun _ e _ h => by
    show EntropySpec.resetToken G src (keyAt G _ (resetPos alg)) cid =
      EntropySpec.resetToken G src (keyAt G e.root.seed (resetPos alg)) cid
    rw [(reachable_inv G alg src hfit h).root_seed]
  statelessReset_spec _ e cid t e' h hs := by
    have rand : src = .random → (quic G alg src).suppliedResetToken e cid t := by
      intro hsrc
      subst src
      change statelessReset G alg .random e cid = some (t, e') at hs
      unfold statelessReset at hs
      split_ifs at hs with hc hx
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      rw [← hs.1]
      exact Classical.choose_spec hx
    have length : t.length = 16 := by
      cases src with
      | random =>
        obtain ⟨k, r, hk, hm⟩ := rand rfl
        exact (tokens_supplied G alg .random h k r hk cid t hm).1
      | keyed =>
        have ht := (statelessReset_some G alg .keyed hs).2.1 rfl
        rw [ht]
        simp [List.length_take, Seed.length_eq]
    obtain ⟨rfl, ht, -⟩ := statelessReset_some G alg src hs
    refine ⟨Next.statelessReset cid t hs, List.mem_append_right _ (List.mem_singleton_self _),
      length, ?_, fun hk => ?_⟩
    · intro hsrc
      obtain ⟨k, r, hk, hm⟩ := rand hsrc
      exact ⟨⟨k, r, hk, hm⟩, (tokens_supplied G alg src h k r hk cid t hm).2⟩
    refine ⟨resetPos alg, rfl, ?_⟩
    rw [ht hk, (reachable_inv G alg src hfit h).root_seed]
  revealed_grows _ _ _ _ hn := next_revealed G alg src hn
  avoid_revealed hkey _ e _ _ _ := by
    change src = .keyed at hkey
    subst hkey
    exact List.subset_append_right _ _
  resetFiller len := realizes G alg src (.resetFiller len) _ fun _ _ _ _ => rfl
  spin_denominator := by show SpinDenominator 16; unfold SpinDenominator; decide
  spinDisabled := realizes G alg src .spinDisabled _ fun _ _ _ _ => rfl
  spinValue := realizes G alg src .spinValue _ fun _ _ _ _ => rfl

noncomputable def quicClient : QuicClientImplementation (engine G alg src) where
  initialDcidLength := dcidLength
  initialDcid := rowStep (Call.spec G alg src .initialDcid)

theorem quic_client_obligations (hfit : rootStart alg ≤ keystreamLength) :
    QuicClientObligations G (engine G alg src) (quicClient G alg src) where
  separate := separate G alg src hfit
  initial_length := by show InitialDcidLength 8; unfold InitialDcidLength; decide
  initialDcid := realizes G alg src .initialDcid _ fun _ _ _ _ => rfl

noncomputable def quicServer : QuicServerImplementation (engine G alg src) where
  tokenNonceLength := nonceLength
  tokenNonce := rowStep (Call.spec G alg src .tokenNonce)

theorem quic_server_obligations (hfit : rootStart alg ≤ keystreamLength) :
    QuicServerObligations G (engine G alg src) (quicServer G alg src) where
  separate := separate G alg src hfit
  token_length := by show TokenNonceLength 16; unfold TokenNonceLength; decide
  tokenNonce := realizes G alg src .tokenNonce _ fun _ _ _ _ => rfl

noncomputable def tlsClient : TlsClientImplementation (engine G alg src) where
  clientRandom := rowStep (Call.spec G alg src .clientRandom)
  legacySessionId := rowStep (Call.spec G alg src .legacySessionId)

theorem tls_client_obligations (hfit : rootStart alg ≤ keystreamLength) :
    TlsClientObligations G (engine G alg src) (tlsClient G alg src) where
  separate := separate G alg src hfit
  clientRandom := realizes G alg src .clientRandom _ fun _ _ _ _ => rfl
  legacySessionId := realizes G alg src .legacySessionId _ fun _ _ _ _ => rfl

noncomputable def tlsServer : TlsServerImplementation (engine G alg src) where
  serverRandom e k sentinel := rowStep (Call.spec G alg src (.serverRandom sentinel)) e k
  ticketAgeAdd := rowStep (Call.spec G alg src .ticketAgeAdd)
  contextLength := contextLength
  usedContexts := usedContexts
  certificateRequestContext := rowStep (Call.spec G alg src .certificateRequestContext)

theorem tls_server_obligations (hfit : rootStart alg ≤ keystreamLength) :
    TlsServerObligations G (engine G alg src) (tlsServer G alg src) where
  separate := separate G alg src hfit
  serverRandom sentinel := realizes G alg src (.serverRandom sentinel) _ fun _ _ _ _ => rfl
  ticketAgeAdd := realizes G alg src .ticketAgeAdd _ fun _ _ _ _ => rfl
  context_length := by show CertificateRequestContextLength 8; unfold CertificateRequestContextLength; decide
  certificateRequestContext := realizes G alg src .certificateRequestContext _ fun _ _ _ _ => rfl
  contexts_grow := by
    have h := grows G alg src .certificateRequestContext Row.contexts id (fun _ _ => rfl)
      (fun c' hc' a r => upd_contexts G alg src c' hc' a r) (fun _ _ => rfl)
    have hf : (fun e k => (rowStep (Call.spec G alg src .certificateRequestContext) e k).map
        fun x => (id x.1, x.2)) = rowStep (Call.spec G alg src .certificateRequestContext) :=
      funext fun e => funext fun k => map_pair_id _
    show Grows (engine G alg src) (fun (e : State) (k : Nat) => ((e.rows k).map Row.contexts).getD [])
      (rowStep (Call.spec G alg src .certificateRequestContext))
    rw [← hf]
    exact h

end

/-! ## Every obligation at once -/

/-- RFC 6056 3.3.4 with the finite keystream: any engine meeting
`PortObligations` with Algorithm 4 has a table that fits in its keystream,
two bytes an entry. So `ports_satisfiable` needs a bound on TABLE_LENGTH;
the one it takes, 2^64 entries, is far below this limit and far above any
table a 32-bit index (`portHash`) can address. -/
theorem table_fits {G : Generator} {E : Engine} {config : PortConfig} {i : PortImplementation E}
    (h : PortObligations G E config i) (n : Nat) (hn : i.algorithm = .doubleHashed n) :
    2 * n ≤ keystreamLength := by
  let seed : Seed := ⟨List.replicate 32 (byte 0), by simp⟩
  obtain ⟨q, hq, -⟩ := h.table_init n hn seed
  have h1 := h.separate.behind seed (E.create seed) _ q .create hq
  have h2 := h.separate.stream_bounded seed (E.create seed) .create
  simp only [WindowUse.length, Secret.length] at h1
  omega

theorem fits_of_table {alg : PortAlgorithm} (h : ∀ n, alg = .doubleHashed n → n ≤ 2 ^ 64) :
    rootStart alg ≤ keystreamLength := by
  cases alg with
  | doubleHashed n =>
    have := h n rfl
    simp only [rootStart, resetPos, startPos, tableLen, keystreamLength]
    omega
  | _ => simp [rootStart, resetPos, startPos, tableLen, keystreamLength]

/-- The entropy spec is satisfiable: one stream and one engine meet every
obligation of every role at once, for every generator, every world clock
rate, every port configuration that allows the engine's algorithm, both
stateless reset token designs, and any algorithm a resolver may use (RFC
5452 9.2: Algorithm 1 or 2), together with the record capacity and row
removal on close. -/
theorem satisfiable (G : Generator) (config : PortConfig) (alg : PortAlgorithm)
    (src : ResetTokenSource) (hallowed : alg.Allowed config) (hu : alg.Unpredictable)
    (ticksPerSecond : Nat) (hticks : 0 < ticksPerSecond) :
    StreamObligations G (streamModel G) ∧
      IsnObligations G (engine G alg src) ticksPerSecond isnRate (iss G ticksPerSecond) ∧
      PortObligations G (engine G alg src) config (ports G alg src) ∧
      ResolverObligations G (engine G alg src) config (resolver G alg src) ∧
      QuicEndpointObligations G (engine G alg src) (quic G alg src) ∧
      QuicClientObligations G (engine G alg src) (quicClient G alg src) ∧
      QuicServerObligations G (engine G alg src) (quicServer G alg src) ∧
      TlsClientObligations G (engine G alg src) (tlsClient G alg src) ∧
      TlsServerObligations G (engine G alg src) (tlsServer G alg src) ∧
      (∀ seed e, (engine G alg src).Reachable seed e →
        (e.history ++ e.revealed).length ≤ cidCapacity ∧
          ((e.history ++ e.revealed).map List.length).sum ≤ cidCapacity * cidLength) ∧
      (∀ seed e k r, (engine G alg src).Reachable seed e → e.rows k = some r →
        r.tokens.length ≤ keystreamLength / 16 ∧
        (r.tokens.map (fun p => p.1.length + p.2.length)).sum ≤
          keystreamLength / 16 * (cidLength + 16) ∧
        (src = .keyed → r.tokens = [])) ∧
      (∀ e e' k, closeRow e k = some e' →
        e'.rows k = none ∧ ∀ j, j ≠ k → e'.rows j = e.rows j) := by
  have hfit : rootStart alg ≤ keystreamLength :=
    fits_of_table fun n hn => by subst hn; exact absurd hu id
  exact ⟨stream_obligations G, isn_obligations G alg src hfit ticksPerSecond hticks,
    port_obligations G alg src hfit config hallowed, resolver_obligations G alg src config hallowed hu,
    quic_obligations G alg src hfit, quic_client_obligations G alg src hfit,
    quic_server_obligations G alg src hfit, tls_client_obligations G alg src hfit,
    tls_server_obligations G alg src hfit,
    fun _ _ hr => record_capacity G alg src hfit hr,
    fun _ _ _ _ hr hk => token_storage_bounded G alg src hfit hr hk,
    fun _ _ _ hc => close_removes_row hc⟩

/-- RFC 6056 3.3 and 5: the same engine meets `PortObligations` with every
algorithm RFC 6056 5 allows, Algorithms 3, 4 and 5 included, so their key,
table and start obligations are met, not vacuous. -/
theorem ports_satisfiable (G : Generator) (config : PortConfig) (alg : PortAlgorithm)
    (src : ResetTokenSource) (hallowed : alg.Allowed config)
    (htable : ∀ n, alg = .doubleHashed n → n ≤ 2 ^ 64) :
    PortObligations G (engine G alg src) config (ports G alg src) :=
  port_obligations G alg src (fits_of_table htable) config hallowed


end EntropySpec.Satisfiable
