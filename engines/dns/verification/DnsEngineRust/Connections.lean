import DnsEngineRust.Steps

/-! # Connections: establishment, loss and abort

`established_step` and `closed_step`: the translated engine keeps a
confirmed connection and satisfies its pending open
(`DnsEngine.established`), and on loss drops the connection, its unsent
writes and the transmissions that were on it (`DnsEngine.loseConnection`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace DnsEngineRust

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

theorem established_step {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (c : Connection) (room : DnsEngine.CreditRoom cfg s) :
    ∃ st', Dns.step ob st (.Established c) = ok (none, st') ∧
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
      (RowOk cfg p → RowOk cfg p') ∧ p'.remaining = p.remaining ∧
      currentView p' = currentView p := by
  have hany := any_spec table.OnTcp.Insts.Fictionet_engine_dnsTableTestAttempt key
    (fun row => decide (routeView row.route = .tcp key.val)) (onTcp_test key) p.attempts
    p.attempt_count hc
  unfold lookup.lose
  rw [hany]
  simp only [bind_ok]
  cases hb : (p.attempts.val.take p.attempt_count.val).any
      (fun row => decide (routeView row.route = .tcp key.val)) with
  | false =>
    refine ⟨p, by simp, ?_, id, rfl, rfl⟩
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
      fun r => { r with attempts := Nat.le_trans hk r.attempts }, rfl, rfl⟩
    have hcond : (pendView p).attempts.any (fun a => a.route == .tcp key.val) = true := by
      simp only [pendView]
      rw [attempts_any, hb]
    unfold loseView
    simp only [hcond, ↓reduceIte]
    simp only [pendView]
    rw [ht, attempts_filter]
    rfl

/-- The loop over the live lookups applies `f` to the row of each live
slot from position `at` on, and leaves every other row as it was. -/
theorem lose_all_loop_spec (key now : U64) (f : Pending S A → Pending S A) :
    ∀ (n : Nat) (sl : slots.Slots (Pending S A) L) (at' : Usize),
      sl.count.val - at'.val = n → at'.val ≤ sl.count.val → SlotsOk sl →
      (∀ i ∈ (liveSlots sl).drop at'.val, ∀ p, sl.rows.val[i.val]? = some p →
        lookup.lose p key now = ok (f p)) →
      ∃ rows' : Array (Pending S A) L,
        lookup.lose_all_loop sl key now at' = ok (rows', sl.order, sl.count) ∧
        (∀ i ∈ (liveSlots sl).drop at'.val, rows'.val[i.val]? = (sl.rows.val[i.val]?).map f) ∧
        (∀ i : U16, i ∉ (liveSlots sl).drop at'.val → rows'.val[i.val]? = sl.rows.val[i.val]?) := by
  intro n
  induction n with
  | zero =>
    intro sl at' hn hle hok hf
    have hnot : ¬ at' < sl.count := by scalar_tac
    have hd : (liveSlots sl).drop at'.val = [] := by
      apply List.drop_eq_nil_of_le; rw [hok.liveSlots_length]; omega
    refine ⟨sl.rows, by rw [lookup.lose_all_loop]; simp [hnot], ?_, fun _ _ => rfl⟩
    rw [hd]; simp
  | succ n ih =>
    intro sl at' hn hle hok hf
    have hlt : at' < sl.count := by scalar_tac
    have hltv : at'.val < sl.count.val := by omega
    have hNv : at'.val < L.val := by have := hok.count; omega
    have hN : at' < L := by scalar_tac
    obtain ⟨at1, hadd, hv⟩ := add_one_ok at' (by scalar_tac)
    have hl : at'.val < (liveSlots sl).length := by rw [hok.liveSlots_length]; exact hltv
    obtain ⟨i, hi⟩ : ∃ i, i = sl.order.val[at'.val]'(by rw [array_length]; exact hNv) := ⟨_, rfl⟩
    have hget : (liveSlots sl)[at'.val]'hl = i := by simp [liveSlots, hi]
    have hdrop : (liveSlots sl).drop at'.val = i :: (liveSlots sl).drop (at'.val + 1) := by
      rw [List.drop_eq_getElem_cons hl, hget]
    have hiN : i.val < L.val := hok.mem_bound (by rw [← hget]; exact List.getElem_mem hl)
    have hnot : i ∉ (liveSlots sl).drop (at'.val + 1) := by
      have := (hok.liveSlots_nodup.sublist (List.drop_sublist at'.val _))
      rw [hdrop] at this
      exact (List.nodup_cons.mp this).1
    have hcast : (UScalar.cast .Usize i).val = i.val := cast_u16_usize i
    have hsN : UScalar.cast .Usize i < L := by scalar_tac
    have hsNv : (UScalar.cast .Usize i).val < L.val := by rw [hcast]; exact hiN
    obtain ⟨p, hp⟩ : ∃ p, p = sl.rows.val[i.val]'(by rw [array_length]; exact hiN) := ⟨_, rfl⟩
    have hp? : sl.rows.val[i.val]? = some p := by rw [hp, List.getElem?_eq_getElem]
    have hrun := hf i (by rw [hdrop]; exact List.mem_cons_self) p hp?
    let sl1 : slots.Slots (Pending S A) L :=
      { sl with rows := sl.rows.set (UScalar.cast .Usize i) (f p) }
    have hset : ∀ j : U16, j ≠ i → sl1.rows.val[j.val]? = sl.rows.val[j.val]? := by
      intro j hj
      simp only [sl1, Array.set_val_eq]
      rw [List.getElem?_set_ne]
      intro e; apply hj; apply UScalar.eq_of_val_eq; rw [← e, hcast]
    have hself : sl1.rows.val[i.val]? = some (f p) := by
      simp only [sl1, Array.set_val_eq]
      rw [← hcast, List.getElem?_set_self (by rw [array_length]; exact hsNv)]
    obtain ⟨rows', run, hin, hout⟩ := ih sl1 at1 (by simp [sl1]; omega) (by simp [sl1]; omega)
      ⟨hok.count, hok.nodup, hok.bound⟩ (by
        intro j hj q hq
        have hji : j ≠ i := fun e => hnot (by rw [← e]; simpa [hv, sl1, liveSlots] using hj)
        rw [hset j hji] at hq
        exact hf j (by rw [hdrop]; exact List.mem_cons_of_mem _ (by simpa [hv, sl1, liveSlots] using hj))
          q hq)
    have hls1 : liveSlots sl1 = liveSlots sl := rfl
    refine ⟨rows', ?_, ?_, ?_⟩
    · rw [lookup.lose_all_loop]
      have hidx : Array.index_usize sl.order at' = ok i := by rw [index_ok _ _ hNv, hi]
      simp only [hlt, hN, ↓reduceIte, hidx, bind_ok, lift, hsN, Array.index_mut_usize,
        index_ok _ _ hsNv, hadd]
      simpa [← hp, hrun, sl1] using run
    · intro j hj
      rw [hdrop] at hj
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [hout j (by rw [hls1, hv]; exact hnot), hself, hp?]; rfl
      · have hji : j ≠ i := fun e => hnot (e ▸ hj)
        rw [hin j (by rw [hls1, hv]; exact hj), hset j hji]
    · intro j hj
      have hji : j ≠ i := fun e => hj (by rw [e, hdrop]; exact List.mem_cons_self)
      have hj1 : j ∉ (liveSlots sl1).drop at1.val := by
        rw [hls1, hv]; intro hm; exact hj (by rw [hdrop]; exact List.mem_cons_of_mem _ hm)
      rw [hout j hj1, hset j hji]

/-- Every live row loses its transmissions on the connection, by one
function. -/
theorem lose_rows {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s) (key : U64) :
    ∃ f : Pending S A → Pending S A,
      (∀ p ∈ live st.lookups, lookup.lose p key st.now = ok (f p) ∧
        pendView (f p) = loseView key.val st.now.val (pendView p) ∧
        RowOk cfg (f p) ∧ (f p).remaining = p.remaining ∧ currentView (f p) = currentView p) := by
  classical
  refine ⟨fun p => if hp : p.attempt_count.val ≤ A.val then
    (lose_spec (cfg := cfg) p key st.now hp).choose else p, ?_⟩
  intro p hm
  have hp := h.attemptsBound p hm
  simp only [hp, ↓reduceDIte]
  obtain ⟨a, b, c, d, e⟩ := (lose_spec (cfg := cfg) p key st.now hp).choose_spec
  exact ⟨a, b, c (h.rows p hm), d, e⟩

/-- A live slot's row is a live row. -/
theorem mem_live_of_slot {sl : slots.Slots (Pending S A) L} {i : U16} (hi : i ∈ liveSlots sl)
    {p : Pending S A} (hp : sl.rows.val[i.val]? = some p) : p ∈ live sl := by
  unfold live
  exact List.mem_filterMap.mpr ⟨i, hi, hp⟩

theorem lose_all_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s) (key : U64)
    (f : Pending S A → Pending S A)
    (hf : ∀ p ∈ live st.lookups, lookup.lose p key st.now = ok (f p)) :
    ∃ sl', lookup.lose_all st.lookups key st.now = ok sl' ∧ SlotsOk sl' ∧
      liveSlots sl' = liveSlots st.lookups ∧ live sl' = (live st.lookups).map f ∧
      (∀ i ∈ liveSlots st.lookups, sl'.rows.val[i.val]? = (st.lookups.rows.val[i.val]?).map f) := by
  obtain ⟨rows', run, hin, _⟩ := lose_all_loop_spec key st.now f (st.lookups.count.val - 0)
    st.lookups 0#usize (by simp) (by simp) h.lookupsOk (by
      intro i hi p hp
      exact hf p (mem_live_of_slot (by simpa using hi) hp))
  have hin' : ∀ i ∈ liveSlots st.lookups,
      rows'.val[i.val]? = (st.lookups.rows.val[i.val]?).map f := fun i hi => hin i (by simpa using hi)
  refine ⟨{ rows := rows', order := st.lookups.order, count := st.lookups.count }, ?_,
    ⟨h.lookupsOk.count, h.lookupsOk.nodup, h.lookupsOk.bound⟩, rfl, ?_, hin'⟩
  · simp [lookup.lose_all, run]
  · exact live_congr f rfl hin'

/-- `Queued::uses` is the spec's `Queued.uses` of the output's view. -/
theorem uses_spec (rows : Array (Pending S A) L) (o : Queued B) (key : U64) :
    Queued.uses o key = ok ((outView cfg rows o).uses key.val) := by
  cases o with
  | Query r id q opt =>
    cases r with
    | Udp l r => rfl
    | Tcp k =>
      simp only [Queued.uses, Route.is_tcp, outView, routeView, DnsEngine.Output.uses]
      congr 1
      exact decide_eq_decide.mpr ⟨fun e => by rw [e], fun e => UScalar.eq_of_val_eq e⟩
  | Connect l r => rfl
  | Close k => rfl
  | Failed h w => rfl
  | Respond r o =>
    cases o with
    | Malformed b opt =>
      cases r with
      | Udp l r => rfl
      | Tcp k =>
        simp only [Queued.uses, Route.is_tcp, outView, respondView, DnsEngine.malformedOutput,
          routeView, DnsEngine.Output.uses]
        congr 1
        exact decide_eq_decide.mpr ⟨fun e => by rw [e], fun e => UScalar.eq_of_val_eq e⟩
    | Query b rcode =>
      cases r with
      | Udp l r => rfl
      | Tcp k =>
        simp only [Queued.uses, Route.is_tcp, outView, respondView, DnsEngine.serverOutput,
          routeView, DnsEngine.Output.uses]
        congr 1
        exact decide_eq_decide.mpr ⟨fun e => by rw [e], fun e => UScalar.eq_of_val_eq e⟩

theorem uses_test (rows : Array (Pending S A) L) (key : U64) (o : Queued B) :
    (table.Uses.Insts.Fictionet_engine_dnsTableTestQueued B).test key o =
      ok ((outView cfg rows o).uses key.val) := uses_spec rows o key

/-- `Route::is_tcp` is the spec's comparison with connection `key`. -/
theorem is_tcp_spec (r : Route) (key : U64) :
    Route.is_tcp r key = ok (routeView r == .tcp key.val) := by
  cases r with
  | Udp l r => rfl
  | Tcp k =>
    simp only [Route.is_tcp, routeView]
    by_cases e : k = key
    · subst e; simp
    · have hv : k.val ≠ key.val := fun v => e (UScalar.eq_of_val_eq v)
      simp [e, hv]

/-- A held question on connection `key` (`Uses` on the held-question
table) is one whose route is that connection. -/
theorem uses_asked_test (key : U64) (a : Asked B) :
    (table.Uses.Insts.Fictionet_engine_dnsTableTestAsked B).test key a =
      ok ((askedView a).route == .tcp key.val) := is_tcp_spec a.route key

/-- The spec's filter of the held questions, read through `askedView`. -/
theorem filter_askedView (ys : List (Asked B)) (p : DnsEngine.Asked → Bool) :
    (ys.map askedView).filter p = (ys.filter (fun a => p (askedView a))).map askedView := by
  rw [List.filter_map]
  rfl

/-- The held-question fields of `Rel` hold for any filter of the held
questions with the same handle counter. -/
theorem askedOne_filter {s : DnsEngine.State} (h : ∀ a ∈ s.asked, a.query.question.length = 1)
    (p : DnsEngine.Asked → Bool) : ∀ a ∈ s.asked.filter p, a.query.question.length = 1 :=
  fun a ha => h a (List.mem_of_mem_filter ha)

theorem askedHandles_filter {xs : List DnsEngine.Asked} (h : (xs.map (·.handle)).Nodup)
    (p : DnsEngine.Asked → Bool) : ((xs.filter p).map (·.handle)).Nodup :=
  h.sublist (List.filter_sublist.map _)

theorem askedBelow_filter {xs : List DnsEngine.Asked} {n : Nat} (h : ∀ a ∈ xs, a.handle < n)
    (p : DnsEngine.Asked → Bool) : ∀ a ∈ xs.filter p, a.handle < n :=
  fun a ha => h a (List.mem_of_mem_filter ha)

/-- The spec's filter of the queued outputs, read through `outView`. -/
theorem filter_outView (rows : Array (Pending S A) L) (xs : List (Queued B)) (p : DnsEngine.Output → Bool) :
    (xs.map (outView cfg rows)).filter p = (xs.filter (fun o => p (outView cfg rows o))).map (outView cfg rows) := by
  rw [List.filter_map]
  rfl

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

/-- Losing a connection keeps a subsequence of the transmissions. -/
theorem attemptKeys_lose (key now : Nat) (ps : List DnsEngine.Pending) :
    (attemptKeys (ps.map (loseView key now))).Sublist (attemptKeys ps) := by
  induction ps with
  | nil => exact List.Sublist.refl _
  | cons p ps ih =>
    simp only [attemptKeys, List.map_cons, List.flatMap_cons] at ih ⊢
    refine List.Sublist.append ?_ ih
    unfold loseView
    split
    · exact List.Sublist.map _ List.filter_sublist
    · exact List.Sublist.refl _

/-- A transmission not on the lost connection stays. -/
theorem loseView_keeps (key now : Nat) (p : DnsEngine.Pending) {r : DnsEngine.Route}
    {id : Fin (2^16)} (h : (r, id) ∈ p.attempts.map attemptKey) (hr : r ≠ .tcp key) :
    (r, id) ∈ (loseView key now p).attempts.map attemptKey := by
  unfold loseView
  split
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp h
    simp only [attemptKey, Prod.mk.injEq] at he
    refine List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, ?_⟩, by simp [attemptKey, he]⟩
    simp [he.1, hr]
  · exact h

theorem closed_step {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s) (key : U64) :
    ∃ st', Dns.lose_connection st key = ok st' ∧ Rel cfg st' (DnsEngine.loseConnection s key.val) := by
  obtain ⟨xs, hx, hs, hlive⟩ := h.output
  obtain ⟨k, rows', runc, hk, htc⟩ := remove_spec Connection.Insts.CoreMarkerCopy
    table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection key
    (fun row => decide (row.key = key)) (keyIs_test key) st.connections st.connection_count
    h.connectionCount
  obtain ⟨q', rund, hq⟩ := drop_where_spec (table.Uses.Insts.Fictionet_engine_dnsTableTestQueued B) key
    st.output (fun o => (outView cfg st.lookups.rows o).uses key.val) (uses_test st.lookups.rows key) xs hx
  obtain ⟨ys, hy, hask⟩ := h.asked
  obtain ⟨qa, runa, hqa⟩ := drop_where_spec (table.Uses.Insts.Fictionet_engine_dnsTableTestAsked B) key
    st.asked (fun a => (askedView a).route == .tcp key.val) (uses_asked_test key) ys hy
  obtain ⟨f, hf⟩ := lose_rows h key
  obtain ⟨sl', runl, hok', hls', hlive', hrows'⟩ := lose_all_spec h key f (fun p hp => (hf p hp).1)
  refine ⟨{ st with
    connection_count := k
    connections := rows'
    asked := qa
    output := q'
    lookups := sl' }, ?_, ?_⟩
  · simp only [Dns.lose_connection]
    simp only [show table.remove Connection.Insts.CoreMarkerCopy
      table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection st.connections
      st.connection_count key = ok (k, rows') from runc, bind_ok, runa, rund, runl]
    rfl
  · have hrows : (live sl').map pendView = (s.lookups).map (loseView key.val s.now) := by
      rw [hlive', h.lookups, h.now, List.map_map, List.map_map]
      apply List.map_congr_left
      intro p hm
      exact (hf p hm).2.1
    refine { h with
      asked := ?_
      askedOne := askedOne_filter h.askedOne _
      askedHandles := askedHandles_filter h.askedHandles _
      askedBelow := askedBelow_filter h.askedBelow _
      lookupsOk := hok'
      lookups := ?_
      lookupCount := by rw [loseConnection_lookups, List.length_map]; exact h.lookupCount
      rows := ?_
      handles := ?_
      credits := ?_
      connectionCount := hk.trans h.connectionCount
      connections := ?_
      output := ?_
      keys := ?_ }
    · refine ⟨_, hqa, ?_⟩
      show s.asked.filter (fun a => a.route != .tcp key.val) = _
      rw [hask, filter_askedView]
      rfl
    · rw [loseConnection_lookups]
      exact hrows.symm
    · intro p hm
      rw [hlive'] at hm
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
      exact (hf q hq).2.2.1
    · rw [loseConnection_lookups, List.map_map]
      have : (fun p : DnsEngine.Pending => p.request.handle) ∘ loseView key.val s.now =
          (fun p => p.request.handle) := by
        funext p; simp only [Function.comp, loseView]; split <;> rfl
      rw [this]
      exact h.handles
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
    · refine ⟨_, hq, ?_, ?_⟩
      · show s.output.filter (fun o => !o.uses key.val) = _
        rw [hs, filter_outView]
        simp only
        refine (outView_congr (sl := st.lookups) ?_ _ ?_).symm
        · intro i hi
          rw [hrows' i hi, Option.map_map]
          cases hr : st.lookups.rows.val[i.val]? with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Function.comp]
            exact congrArg some ((hf p (mem_live_of_slot hi hr)).2.2.2.2)
        · intro o ho; exact hlive o (List.mem_of_mem_filter ho)
      · intro o ho
        have hl := hlive o (List.mem_of_mem_filter ho)
        have hu := (List.mem_filter.mp ho).2
        cases o with
        | Query r id slot opt =>
          obtain ⟨hi, p, hp, ha⟩ := hl
          refine ⟨by rw [hls']; exact hi, f p, by rw [hrows' slot hi, hp]; rfl, ?_⟩
          rw [(hf p (mem_live_of_slot hi hp)).2.1]
          refine loseView_keeps key.val _ _ ha ?_
          intro e
          simp [outView, DnsEngine.Output.uses, e] at hu
        | _ => trivial
    · rw [loseConnection_lookups]
      exact h.keys.sublist (attemptKeys_lose _ _ _)

end DnsEngineRust
