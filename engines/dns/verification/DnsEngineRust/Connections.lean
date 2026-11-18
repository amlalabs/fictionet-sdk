import DnsEngineRust.Steps

/-! # Connections: establishment, loss and abort

`established_step` and `closed_step`: the translated engine keeps a
confirmed connection and satisfies its pending open
(`DnsEngine.established`), and on loss drops the connection, its unsent
writes and the transmissions that were on it (`DnsEngine.loseConnection`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false

namespace DnsEngineRust

variable {L S A C Q : Usize} {cfg : DnsEngine.Config}

theorem established_step {st : Dns L S A C Q} {s : DnsEngine.State} (h : Rel cfg st s)
    (c : Connection) (room : DnsEngine.CreditRoom cfg s) :
    ∃ st', Dns.step st (.Established c) = ok (none, st') ∧
      Rel cfg st' (DnsEngine.established s (connView c)) := by
  obtain ⟨xs, hx, _⟩ := h.output
  have hr := retained_eq h xs hx
  unfold DnsEngine.CreditRoom at room
  have hlt : st.connection_count.val < C.val := by have := h.capC; omega
  have hlt' : st.connection_count < C := by scalar_tac
  obtain ⟨n1, hadd, hv⟩ := add_one_ok st.connection_count (by scalar_tac)
  let st1 := { st with connection_count := n1, connections := st.connections.set st.connection_count c }
  obtain ⟨i, a, run, hi, hvo⟩ := remove_opening_spec st1 c.local c.remote h.openingCount
  refine ⟨{ st1 with opening_count := i, opening := a }, ?_, { h with
    connectionCount := by simp only [st1]; omega
    connections := ?_
    openingCount := hi
    opening := ?_ }⟩
  · simp [Dns.step, Dns.established, hlt', update_ok _ _ _ hlt, hadd, run, st1]
  · simp only [DnsEngine.established, st1, Array.set_val_eq, hv]
    rw [take_set_succ _ _ _ (by rw [array_length]; exact hlt), h.connections]
    simp
  · simp only [DnsEngine.established]
    rw [hvo, h.opening]
    rfl

theorem keyIs_test (key : U64) (row : Connection) :
    table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection.test key row =
      ok (decide (row.key = key)) := rfl

theorem onTcp_test (key : U64) (row : Attempt) :
    table.OnTcp.Insts.Fictionet_engine_dnsTableTestAttempt.test key row =
      ok (decide (routeView row.route = .tcp key.val)) := by
  unfold table.OnTcp.Insts.Fictionet_engine_dnsTableTestAttempt.test Route.is_tcp
  cases row.route with
  | Udp l r => simp [routeView]
  | Tcp own =>
    simp only [routeView, DnsEngine.Route.tcp.injEq]
    congr 1
    exact decide_eq_decide.mpr ⟨fun e => by rw [e], fun e => UScalar.eq_of_val_eq e⟩

/-- What `loseConnection` does to one lookup. -/
def loseView (key now : Nat) (p : DnsEngine.Pending) : DnsEngine.Pending :=
  if p.attempts.any (fun a => a.route == .tcp key) then
    { p with attempts := p.attempts.filter (fun a => a.route != .tcp key), next := now }
  else p

theorem attempts_any (p : Pending S A) (key : U64) (q : Dns.Question) :
    ((p.attempts.val.take p.attempt_count.val).map (attemptView q)).any
        (fun a => a.route == .tcp key.val) =
      (p.attempts.val.take p.attempt_count.val).any
        (fun row => decide (routeView row.route = .tcp key.val)) := by
  rw [List.any_map]
  congr 1

theorem attempts_filter (l : List Attempt) (key : U64) (q : Dns.Question) :
    (l.map (attemptView q)).filter (fun a => a.route != .tcp key.val) =
      (l.filter (fun row => !decide (routeView row.route = .tcp key.val))).map (attemptView q) := by
  rw [List.filter_map]
  congr 1

theorem lose_spec (p : Pending S A) (key now : U64) (hc : p.attempt_count.val ≤ A.val) :
    ∃ p', lookup.lose p key now = ok p' ∧ pendView p' = loseView key.val now.val (pendView p) ∧
      p'.attempt_count.val ≤ A.val ∧ p'.remaining = p.remaining := by
  have hany := any_spec table.OnTcp.Insts.Fictionet_engine_dnsTableTestAttempt key
    (fun row => decide (routeView row.route = .tcp key.val)) (onTcp_test key) p.attempts
    p.attempt_count hc
  unfold lookup.lose
  rw [hany]
  simp only [bind_ok]
  cases hb : (p.attempts.val.take p.attempt_count.val).any
      (fun row => decide (routeView row.route = .tcp key.val)) with
  | false =>
    refine ⟨p, by simp, ?_, hc, rfl⟩
    have hcond : ¬ ((pendView p).attempts.any (fun a => a.route == .tcp key.val) = true) := by
      simp only [pendView]
      rw [attempts_any, hb]
      simp
    unfold loseView
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  | true =>
    obtain ⟨k, rows', run, hk, ht⟩ := remove_spec Attempt.Insts.CoreMarkerCopy
      table.OnTcp.Insts.Fictionet_engine_dnsTableTestAttempt key
      (fun row => decide (routeView row.route = .tcp key.val)) (onTcp_test key) p.attempts
      p.attempt_count hc
    refine ⟨{ p with attempts := rows', attempt_count := k, next := now }, by simp [run], ?_,
      by show k.val ≤ A.val; omega, rfl⟩
    have hcond : (pendView p).attempts.any (fun a => a.route == .tcp key.val) = true := by
      simp only [pendView]
      rw [attempts_any, hb]
    unfold loseView
    simp only [hcond, ↓reduceIte]
    simp only [pendView]
    rw [ht, attempts_filter]

theorem set_take_succ {α : Type} (l : List α) (k : Nat) (x : α) (hk : k < l.length) :
    (l.take (k + 1)).set k x = l.take k ++ [x] := by
  rw [← List.take_set, take_set_succ _ _ _ hk]

/-- The loop over the lookups applies `f` to each live row it has not yet
visited. -/
theorem lose_connection_loop_spec (key : U64) (f : Pending S A → Pending S A) :
    ∀ (n : Nat) (self : Dns L S A C Q) (at' : Usize),
      self.lookup_count.val - at'.val = n → at'.val ≤ self.lookup_count.val →
      self.lookup_count.val ≤ L.val →
      (∀ j (hj : j < L.val), at'.val ≤ j → j < self.lookup_count.val →
        lookup.lose (self.lookups.val[j]'(by rw [array_length]; exact hj)) key self.now =
          ok (f (self.lookups.val[j]'(by rw [array_length]; exact hj)))) →
      ∃ lk : Array (Pending S A) L, Dns.lose_connection_loop self key at' =
        ok (self.now, self.lookup_count, self.connection_count, self.opening_count,
          self.client_credits, self.draw, self.server_idle, self.output, self.config, lk,
          self.connections, self.opening) ∧
        lk.val.take self.lookup_count.val = self.lookups.val.take at'.val ++
          ((self.lookups.val.take self.lookup_count.val).drop at'.val).map f := by
  intro n
  induction n with
  | zero =>
    intro self at' hn hle hc hf
    have hnot : ¬ at' < self.lookup_count := by scalar_tac
    refine ⟨self.lookups, by rw [Dns.lose_connection_loop]; simp [hnot], ?_⟩
    have he : at'.val = self.lookup_count.val := by omega
    have : (self.lookups.val.take self.lookup_count.val).drop at'.val = [] := by
      apply List.drop_eq_nil_of_le; simp; omega
    rw [this, he]
    simp
  | succ n ih =>
    intro self at' hn hle hc hf
    have hlt : at' < self.lookup_count := by scalar_tac
    have hL : at' < L := by scalar_tac
    have hLv : at'.val < L.val := by scalar_tac
    obtain ⟨at1, hadd, hv⟩ := add_one_ok at' (by scalar_tac)
    have hrun := hf at'.val hLv (Nat.le_refl _) (by scalar_tac)
    have hlen1 : self.lookups.val.length = L.val := array_length _
    let p := self.lookups.val[at'.val]'(by rw [array_length]; exact hLv)
    let self1 : Dns L S A C Q := { self with lookups := self.lookups.set at' (f p) }
    obtain ⟨lk, run, ht⟩ := ih self1 at1 (by simp [self1]; omega) (by simp [self1]; omega)
      (by simpa [self1] using hc) (by
        intro j hj hj1 hjc
        have hne : at'.val ≠ j := by omega
        have := hf j hj (by omega) (by simpa [self1] using hjc)
        simpa [self1, Array.set_val_eq, List.getElem_set_ne hne] using this)
    refine ⟨lk, ?_, ?_⟩
    · rw [Dns.lose_connection_loop]
      simp only [hlt, hL, ↓reduceIte, Array.index_mut_usize, index_ok _ _ hLv, bind_ok]
      simpa [hrun, hadd, self1, p] using run
    · rw [ht]
      simp only [self1, Array.set_val_eq, hv]
      have hl1 : at'.val < (self.lookups.val.take self.lookup_count.val).length := by
        simp; omega
      have h2 : ((self.lookups.val.set at'.val (f p)).take self.lookup_count.val).drop (at'.val + 1) =
          (self.lookups.val.take self.lookup_count.val).drop (at'.val + 1) := by
        rw [List.take_set, List.drop_set_of_lt (by omega)]
      rw [take_set_succ _ _ _ (by omega), h2, List.drop_eq_getElem_cons hl1]
      simp [p]

/-- Every live row loses its transmissions on the connection, by one
function. -/
theorem lose_rows {st : Dns L S A C Q} {s : DnsEngine.State} (h : Rel cfg st s) (key : U64) :
    ∃ f : Pending S A → Pending S A,
      (∀ p ∈ st.lookups.val.take st.lookup_count.val, lookup.lose p key st.now = ok (f p) ∧
        pendView (f p) = loseView key.val st.now.val (pendView p) ∧
        (f p).attempt_count.val ≤ A.val ∧ (f p).remaining = p.remaining) := by
  classical
  refine ⟨fun p => if hp : p.attempt_count.val ≤ A.val then
    (lose_spec p key st.now hp).choose else p, ?_⟩
  intro p hm
  have hp := h.attemptsBound p hm
  simp only [hp, ↓reduceDIte]
  exact (lose_spec p key st.now hp).choose_spec

theorem uses_false (o : Output) (key : U64) : Output.uses o key = ok false := by
  cases o <;> rfl

theorem outView_uses (o : Output) (key : Nat) : (outView o).uses key = false := by
  cases o <;> rfl

theorem credits_lose (key now : Nat) (ps : List DnsEngine.Pending) :
    DnsEngine.clientCredits (ps.map (loseView key now)) = DnsEngine.clientCredits ps := by
  unfold DnsEngine.clientCredits
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, Admission.charge_cons, ih]
    congr 1
    unfold loseView DnsEngine.pendingCredits
    split <;> rfl

theorem loseConnection_lookups (s : DnsEngine.State) (k : Nat) :
    (DnsEngine.loseConnection s k).lookups = s.lookups.map (loseView k s.now) := rfl

theorem closed_step {st : Dns L S A C Q} {s : DnsEngine.State} (h : Rel cfg st s) (key : U64) :
    ∃ st', Dns.lose_connection st key = ok st' ∧ Rel cfg st' (DnsEngine.loseConnection s key.val) := by
  obtain ⟨xs, hx, hs⟩ := h.output
  obtain ⟨k, rows', runc, hk, htc⟩ := remove_spec Connection.Insts.CoreMarkerCopy
    table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection key
    (fun row => decide (row.key = key)) (keyIs_test key) st.connections st.connection_count
    h.connectionCount
  obtain ⟨q', rund, hq⟩ := drop_writes_spec
    { st with connection_count := k, connections := rows' } key (fun _ => false)
    (fun o => uses_false o key) xs hx
  obtain ⟨f, hf⟩ := lose_rows h key
  let st2 : Dns L S A C Q := { st with connection_count := k, connections := rows', output := q' }
  obtain ⟨lk, runl, htl⟩ := lose_connection_loop_spec key f (st.lookup_count.val - 0) st2 0#usize
    (by simp [st2]) (by simp) h.lookupCount (by
      intro j hj _ hjc
      simp only [st2] at hjc ⊢
      exact (hf _ (List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩)).1)
  refine ⟨{ st2 with lookups := lk }, ?_, ?_⟩
  · simp only [Dns.lose_connection]
    simp only [show table.remove Connection.Insts.CoreMarkerCopy
      table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection st.connections
      st.connection_count key = ok (k, rows') from runc, bind_ok]
    simp [rund, st2, runl]
  · have hrows : (lk.val.take st.lookup_count.val).map pendView =
        (s.lookups).map (loseView key.val s.now) := by
      rw [htl, h.lookups, h.now]
      simp only [st2, show (0#usize).val = 0 from rfl, List.take_zero, List.nil_append,
        List.drop_zero, List.map_map]
      apply List.map_congr_left
      intro p hm
      exact (hf p hm).2.1
    refine ⟨h.agrees, h.capL, h.capC, h.capQ, h.now, h.zones, ?_, h.rtts, h.nextHandle, h.idle,
      h.draws, h.lookupCount, ?_, ?_, ?_, hk.trans h.connectionCount, ?_, h.openingCount,
      h.opening, ?_⟩
    · show s.asked.filter _ = []
      rw [h.asked]
      rfl
    · rw [loseConnection_lookups]
      exact hrows.symm
    · intro p hm
      simp only [st2] at hm
      rw [htl] at hm
      simp only [show (0#usize).val = 0 from rfl, List.take_zero, List.nil_append,
        List.drop_zero, List.mem_map] at hm
      obtain ⟨q, hq, rfl⟩ := hm
      exact (hf q hq).2.2.1
    · rw [loseConnection_lookups, credits_lose, ← h.credits]
    · show s.connections.filter (fun c => c.key != key.val) = (rows'.val.take k.val).map connView
      rw [htc, h.connections, List.filter_map]
      congr 1
      apply List.filter_congr
      intro row _
      simp only [Function.comp, connView]
      by_cases e : row.key = key
      · simp [e]
      · have hv : row.key.val ≠ key.val := fun v => e (UScalar.eq_of_val_eq v)
        simp [e, hv]
    · refine ⟨xs, by simpa [st2] using hq, ?_⟩
      show s.output.filter (fun o => !o.uses key.val) = xs.map outView
      rw [hs]
      apply List.filter_eq_self.mpr
      intro o ho
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ho
      rw [outView_uses]
      rfl

end DnsEngineRust
