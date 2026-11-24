import TcpLayerTopCloseUserRfc
import TcpLayerTopRecoverable

/-! # `RecReads` pair/address consistency and `IncReopens` preservation across close/abort (Phase 3)

Pure `TcpProtoSpec` + `HostForm` lemmas (zero Aeneas/Rust dependence):

* `hostReads_ends_match_pair`: in `HostReads`, for every `c ∈ cs nm`,
  1. every `.sent` / `.received` in `c.log` (including `c.carried`!) matches
     `c.pair`'s ports and `c.pair.localSocket.address`, and
  2. any prefix `c.log.take n` with `phase = .start` contains no event with
     `e.ends ≠ none`.
* `incReopens_extendLast_closeAbort`: extending the last incarnation `c` of
  `pre ++ [c]` with a non-received, non-SYN event `e` (e.g. `.user t .close`,
  `.user t .abort`, `.sent abortRstTx more`, `.wire (.closed t cause)`,
  `.report t .closing`) preserves `IncReopens` (via `ReopenOkUntimed`).
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim TcpLayerTopCloseUserRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseReopen

private theorem entries_append {M : Type} (xs ys : List (Ev M)) :
    entries (xs ++ ys) = entries xs ++ entries ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih => cases x <;> simp [entries, ih]

private theorem mem_entries_of_entry {M : Type} {xs : List (Ev M)} {e : Entry M}
    (h : Ev.entry e ∈ xs) : e ∈ entries xs := by
  induction xs with
  | nil => cases h
  | cons x rest ih =>
    rw [List.mem_cons] at h
    rcases h with rfl | hrest
    · exact List.mem_cons_self ..
    · cases x with
      | entry _ => exact List.mem_cons_of_mem _ (ih hrest)
      | dropped _ _ _ => exact ih hrest
      | reset _ _ _ => exact List.mem_cons_of_mem _ (ih hrest)

private theorem mem_proj_entries {M : Type} {xs : List (Ev M)} {ev : Event}
    (h : ev ∈ proj (entries xs)) :
    ∃ en : Entry M, Ev.entry en ∈ xs ∧ en.event? = some ev := by
  obtain ⟨en, hen, hpr⟩ := List.mem_filterMap.mp h
  suffices ∀ ys : List (Ev M), en ∈ entries ys → en.event? = some ev → Ev.entry en ∈ ys from
    ⟨en, this xs hen hpr, hpr⟩
  intro ys
  induction ys with
  | nil => intro h0 _; cases h0
  | cons x rest ih =>
    intro h0 hpr0
    cases x with
    | entry e0 =>
      simp only [entries, List.mem_cons] at h0
      rcases h0 with rfl | hrest
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih hrest hpr0)
    | dropped _ _ _ => exact List.mem_cons_of_mem _ (ih h0 hpr0)
    | reset _ _ _ =>
      simp only [entries, List.mem_cons] at h0
      rcases h0 with rfl | hrest
      · simp [Entry.event?] at hpr0
      · exact List.mem_cons_of_mem _ (ih hrest hpr0)

private theorem proj_append {M : Type} (xs ys : List (Entry M)) :
    proj (xs ++ ys) = proj xs ++ proj ys := by
  simp [proj, List.filterMap_append]

private theorem mem_of_mem_take {α : Type} {xs : List α} {n : Nat} {x : α} (h : x ∈ xs.take n) :
    x ∈ xs := by
  have : xs = xs.take n ++ xs.drop n := (List.take_append_drop n xs).symm
  rw [this]; exact List.mem_append_left _ h

private theorem peerSyn_none_of_phase_start {a : Agreed} {p : List Event}
    (h : phase a p = .start) : peerSyn p = none ∧ ourSyns p = [] := by
  unfold phase at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i h1 h2 h3
        constructor
        · cases hps : peerSyn p with
          | none => rfl
          | some _ => simp [hps] at h2
        · cases hos : ourSyns p with
          | nil => rfl
          | cons _ _ => simp [hos] at h3
      · cases h

private theorem peerSyn_none_prefix {p₁ p₂ : List Event}
    (h : peerSyn (p₁ ++ p₂) = none) : peerSyn p₁ = none := by
  unfold peerSyn at h ⊢
  rw [show rxs (p₁ ++ p₂) = rxs p₁ ++ rxs p₂ by simp [rxs, List.filterMap_append, Event.rx?]] at h
  rw [List.find?_append] at h
  cases hf : (rxs p₁).find? (fun r => r.seg.isSyn && r.d.action == .process) with
  | none => rfl
  | some _ => simp [hf] at h

private theorem ourSyns_nil_prefix {p₁ p₂ : List Event}
    (h : ourSyns (p₁ ++ p₂) = []) : ourSyns p₁ = [] := by
  unfold ourSyns at h ⊢
  rw [show txs (p₁ ++ p₂) = txs p₁ ++ txs p₂ by simp [txs, List.filterMap_append, Event.tx?]] at h
  rw [List.map_append, List.filter_append, List.append_eq_nil_iff] at h
  exact h.1

private theorem phase_start_prefix {a : Agreed} {p₁ p₂ : List Event}
    (h : phase a (p₁ ++ p₂) = .start) : phase a p₁ = .start := by
  obtain ⟨hps, hos⟩ := peerSyn_none_of_phase_start h
  have hps1 := peerSyn_none_prefix hps
  have hos1 := ourSyns_nil_prefix hos
  have hest : established a p₁ = false := by
    unfold established; rw [hps1]; rfl
  unfold phase
  simp [hest, hps1, hos1]

private theorem withPrefix_append_left {xs ys : List Event} {pe : List Event × Event}
    (h : pe ∈ withPrefix xs) : pe ∈ withPrefix (xs ++ ys) := by
  suffices ∀ acc xs ys, ∀ pe ∈ withPrefixAux acc xs, pe ∈ withPrefixAux acc (xs ++ ys) from
    this [] xs ys pe h
  intro acc xs ys
  induction xs generalizing acc with
  | nil => intro _ h0; cases h0
  | cons z zs ih =>
    intro pe hpe
    simp only [List.cons_append, withPrefixAux, List.mem_cons] at hpe ⊢
    rcases hpe with rfl | hrest
    · exact Or.inl rfl
    · exact Or.inr (ih (acc ++ [z]) pe hrest)

private theorem mem_of_mem_withPrefix_snd {xs : List Event} {q : List Event × Event}
    (h : q ∈ withPrefix xs) : q.2 ∈ xs := by
  suffices ∀ acc xs, ∀ q ∈ withPrefixAux acc xs, q.2 ∈ xs from this [] xs q h
  intro acc xs
  induction xs generalizing acc with
  | nil => intro _ h0; cases h0
  | cons z zs ih =>
    intro q hq
    simp only [withPrefixAux, List.mem_cons] at hq
    rcases hq with rfl | hrest
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih (acc ++ [z]) q hrest)

private theorem no_sent_of_eventOk_phase_start {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {a : Agreed} {p : List Event}
    (hEvs : ∀ pe ∈ withPrefix p, EventOk net (cfgOf secret) a pe)
    (hph : phase a p = .start)
    (hnorx : ∀ r, Event.received r ∉ p) :
    ∀ x, Event.sent x ∉ p := by
  intro x hx
  obtain ⟨pre, suf, hp⟩ := List.append_of_mem hx
  have hmem_wp : (pre, Event.sent x) ∈ withPrefix p := by
    rw [hp]
    have h1 : (pre, Event.sent x) ∈ withPrefix (pre ++ [Event.sent x]) := by
      rw [withPrefix_snoc]; exact List.mem_append_right _ (List.mem_singleton_self _)
    have h2 := withPrefix_append_left (xs := pre ++ [Event.sent x]) (ys := suf) h1
    simpa [List.append_assoc] using h2
  have hsr := (hEvs (pre, Event.sent x) hmem_wp).2.2.2.2.2.2.2.1
  have hph_pre : phase a pre = .start := by
    have h1 : phase a (pre ++ (Event.sent x :: suf)) = .start := by rwa [← hp]
    exact phase_start_prefix h1
  have hps_hos := peerSyn_none_of_phase_start hph
  have hsyn_false : x.seg.header.flags.syn = false := by
    by_contra hs
    have hst : x.seg.header.flags.syn = true := by cases h0 : x.seg.header.flags.syn <;> simp_all
    have hmem_tx : x ∈ txs p := List.mem_filterMap.mpr ⟨.sent x, hx, rfl⟩
    have hmem_syn : x.seg ∈ ourSyns p :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x, hmem_tx, rfl⟩, hst⟩
    rw [hps_hos.2] at hmem_syn; cases hmem_syn
  by_cases hrst : x.seg.header.flags.rst = true
  · have howed_nil : owedReplies a pre = [] := by
      have hnorx_pre : ∀ r, Event.received r ∉ pre := fun r hr =>
        hnorx r (by rw [hp]; exact List.mem_append_left _ hr)
      have hfold : ∀ (qs : List (List Event × Event)),
          (∀ q ∈ qs, ∀ r, q.2 ≠ Event.received r) →
          qs.foldl (TcpProtoSpec.owedStep a) [] = [] := by
        intro qs hqs
        induction qs with
        | nil => rfl
        | cons q rest ih =>
          simp only [List.foldl_cons]
          have hq := hqs q (List.mem_cons_self ..)
          have hstep : TcpProtoSpec.owedStep a [] q = [] := by
            cases hq2 : q.2 with
            | received r => exact absurd hq2 (hq r)
            | sent _ => simp [TcpProtoSpec.owedStep, hq2]
            | cwndReduced _ => simp [TcpProtoSpec.owedStep, hq2]
            | pathMtuReduced _ _ => simp [TcpProtoSpec.owedStep, hq2]
            | pathMtuConfirmed _ _ => simp [TcpProtoSpec.owedStep, hq2]
            | pathProbeRequested _ _ _ => simp [TcpProtoSpec.owedStep, hq2]
            | closed _ _ => simp [TcpProtoSpec.owedStep, hq2]
          rw [hstep]
          exact ih (fun q' hq' => hqs q' (List.mem_cons_of_mem _ hq'))
      unfold owedReplies
      apply hfold
      intro q hq r hr
      have hmem_pre := mem_of_mem_withPrefix_snd hq
      rw [hr] at hmem_pre
      exact hnorx_pre r hmem_pre
    have hab := hsr.2.2.1
    rw [howed_nil] at hab
    have habMay := (hab hrst).1
    unfold abortMayRst synced at habMay
    rw [hph_pre] at habMay
    simp at habMay
  · have hrst_false : x.seg.header.flags.rst = false := by
      cases h0 : x.seg.header.flags.rst <;> simp_all
    have hsync := (hsr.2.2.2.2.2.2.1 hsyn_false hrst_false).1
    unfold synced at hsync; rw [hph_pre] at hsync; cases hsync

/-! ## Walking `Linked`, `PairsLinked`, `IncReopens`, and locating events in `subLog` -/

private theorem linked_walk {M : Type} :
    ∀ (before : Option (Conn M)) (xs : List (Inc M)) (j : Nat) (x y : Inc M),
      Linked before (xs.map Inc.toConn) →
      xs[j]? = some x → xs[j + 1]? = some y →
      ∃ bf, Follows bf x.toConn y.toConn ∧
        (j = 0 → bf = before) ∧
        (∀ k, j = k + 1 → ∃ z, xs[k]? = some z ∧ bf = some z.toConn) := by
  intro before xs
  induction xs generalizing before with
  | nil => intro j _ _ _ h; simp at h
  | cons a rest ihx =>
    intro j x y hl hx hy
    cases rest with
    | nil => cases j <;> simp at hy
    | cons d ds =>
      simp only [List.map_cons, Linked] at hl
      cases j with
      | zero =>
        simp at hx hy; subst hx hy
        exact ⟨before, hl.1, (fun _ => rfl), (fun _ h => by cases h)⟩
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hx hy
        obtain ⟨bf, h1, h2, h3⟩ := ihx (some a.toConn) j' x y hl.2 hx hy
        refine ⟨bf, h1, (fun h => by cases h), fun k hk => ?_⟩
        cases hk
        cases j' with
        | zero => exact ⟨a, rfl, h2 rfl⟩
        | succ k' => exact h3 k' rfl

private theorem pairsLinked_walk {M : Type} :
    ∀ (xs : List (Inc M)) (j : Nat) (x y : Inc M),
      PairsLinked xs → xs[j]? = some x → xs[j + 1]? = some y →
      y.pair = x.pair ∨ ((y.start = .listen ∨ y.start = .fresh) ∧ y.own ≠ []) := by
  intro xs
  induction xs with
  | nil => intro j _ _ _ h; simp at h
  | cons a rest ihp =>
    intro j x y hp hx hy
    cases rest with
    | nil => cases j <;> simp at hy
    | cons d ds =>
      simp only [PairsLinked] at hp
      cases j with
      | zero => simp at hx hy; subst hx hy; exact hp.1
      | succ j' => exact ihp j' x y hp.2 hx hy

private theorem incReopens_walk {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} :
    ∀ (xs : List (Inc M)) (j : Nat) (x y : Inc M),
      IncReopens cfgOf secret tolPpm xs → xs[j]? = some x → xs[j + 1]? = some y →
      y.start = .reopened → ∀ net, network x.pair = some net →
        ReopenOkUntimed cfgOf secret net tolPpm x.agreed x.proto y.agreed y.proto
          (proj (entries (resumedOwn ((xs.drop (j + 2)).map Inc.toConn)))) := by
  intro xs
  induction xs with
  | nil => intro j _ _ _ h; simp at h
  | cons a rest ihr =>
    intro j x y hr hx hy
    cases rest with
    | nil => cases j <;> simp at hy
    | cons d ds =>
      simp only [IncReopens] at hr
      cases j with
      | zero =>
        simp at hx hy; subst hx hy
        exact hr.1
      | succ j' =>
        exact ihr j' x y hr.2 hx hy

private theorem subLog_locate {M : Type} (nm : Nat) :
    ∀ (L : List (HostEv M)) (mIdx : Nat), mIdx < (subLog nm L).length →
      ∃ j < L.length, ∃ x, L[j]? = some (HostEv.conn nm x) ∧
        (subLog nm (L.take j)).length = mIdx ∧ (subLog nm L)[mIdx]? = some x := by
  intro L
  induction L with
  | nil => intro _ hM; simp [subLog] at hM
  | cons e rest ih =>
    intro mIdx hM
    cases e with
    | conn n x =>
      by_cases hn : n = nm
      · subst hn
        cases mIdx with
        | zero => exact ⟨0, by simp, x, rfl, rfl, by simp [subLog]⟩
        | succ m =>
          simp only [subLog, ↓reduceIte, List.length_cons] at hM
          obtain ⟨j, hj, y, hLy, hsub_j, hsub_m⟩ := ih m (by omega)
          exact ⟨j + 1, by simp; omega, y, hLy, by simp [subLog, hsub_j], by simp [subLog, hsub_m]⟩
      · simp only [subLog, hn, ↓reduceIte] at hM ⊢
        obtain ⟨j, hj, y, hLy, hsub_j, hsub_m⟩ := ih mIdx hM
        exact ⟨j + 1, by simp; omega, y, hLy, by simp [subLog, hn, hsub_j], hsub_m⟩
    | _ =>
      simp only [subLog] at hM ⊢
      obtain ⟨j, hj, y, hLy, hsub_j, hsub_m⟩ := ih mIdx hM
      exact ⟨j + 1, by simp; omega, y, hLy, by simp [subLog, hsub_j], hsub_m⟩

private theorem ev_ends_of_mem_own {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (Tagged M)} {cs : List (Inc M)}
    (hrec : RecReads cfgOf secret tolPpm cfg log cs) :
    ∀ c ∈ cs, ∀ e ∈ c.own, ∀ lp rp la, e.ends = some (lp, rp, la) →
      lp = c.pair.localSocket.port ∧ rp = c.pair.remoteSocket.port ∧ la = c.pair.localSocket.address := by
  obtain ⟨-, -, -, -, -, hflat, -, htag, -⟩ := hrec
  suffices ∀ (k : Nat) (xs : List (Inc M)),
      (∀ i < ((xs.map fun c => c.own).flatten).length,
        ∃ x, log[k + i]? = some x ∧
          x.ev = (((xs.map fun c => c.own).flatten)[i]?).getD (.entry (.user 0 .close)) ∧
          ∃ c, incAt xs i = some c ∧ TagOk c.pair x) →
      ∀ c ∈ xs, ∀ e ∈ c.own, ∀ lp rp la, e.ends = some (lp, rp, la) →
        lp = c.pair.localSocket.port ∧ rp = c.pair.remoteSocket.port ∧ la = c.pair.localSocket.address by
    refine this 0 cs (fun i hi => ?_)
    have hlen : log.length = ((cs.map fun c => c.own).flatten).length := by
      have := congrArg List.length hflat; simpa using this
    have hilt : i < log.length := by omega
    obtain ⟨x, hx⟩ : ∃ x, log[i]? = some x := ⟨log[i]'hilt, List.getElem?_eq_getElem hilt⟩
    obtain ⟨c, hinc, htok⟩ := htag i x hx
    have hmap : (log.map Tagged.ev)[i]? = some x.ev := by simp [List.getElem?_map, hx]
    rw [hflat] at hmap
    exact ⟨x, by simpa using hx, by simp [hmap], c, hinc, htok⟩
  intro k xs
  induction xs generalizing k with
  | nil => intro _ _ hc; cases hc
  | cons d rest ih =>
    intro h c hc e he lp rp la hends
    rw [List.mem_cons] at hc
    rcases hc with rfl | hrest
    · obtain ⟨j, hje⟩ := List.mem_iff_getElem?.mp he
      have hj : j < c.own.length := (List.getElem?_eq_some_iff.mp hje).1
      have hj' : j < ((c :: rest).map fun c => c.own).flatten.length := by
        simp only [List.map_cons, List.flatten_cons, List.length_append]; omega
      obtain ⟨x, _, hxe, c0, hinc0, htok⟩ := h j hj'
      have hc0 : c0 = c := by
        simp only [incAt, hj, ↓reduceIte, Option.some.injEq] at hinc0
        exact hinc0.symm
      have hflat_j : (((c :: rest).map fun c => c.own).flatten)[j]? = some e := by
        simp only [List.map_cons, List.flatten_cons]
        rw [List.getElem?_append_left hj]; exact hje
      rw [hflat_j] at hxe
      simp only [Option.getD_some] at hxe
      rw [← hxe] at hends
      rw [← hc0]
      exact htok.2.2.1 lp rp la hends
    · refine ih (k + d.own.length) (fun i hi => ?_) c hrest e he lp rp la hends
      have hi' : d.own.length + i < ((d :: rest).map fun c => c.own).flatten.length := by
        simp only [List.map_cons, List.flatten_cons, List.length_append]; omega
      obtain ⟨x, hx, hxe, c0, hinc0, htok⟩ := h (d.own.length + i) hi'
      have hinc1 : incAt rest i = some c0 := by
        simp only [incAt] at hinc0
        have hnot : ¬ (d.own.length + i < d.own.length) := by omega
        simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left] at hinc0
        exact hinc0
      have hflat_i : (((d :: rest).map fun c => c.own).flatten)[d.own.length + i]? =
          ((rest.map fun c => c.own).flatten)[i]? := by
        simp only [List.map_cons, List.flatten_cons]
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      rw [hflat_i] at hxe
      exact ⟨x, by rwa [← Nat.add_assoc] at hx, hxe, c0, hinc1, htok⟩

/-! ## `hostReads_ends_match_pair` -/

/-- In `HostReads`, if a record `nm` has `c ∈ cs nm`, then:
1. EVERY `.sent` or `.received` in `c.log` (including `c.carried`!) matches
   `c.pair`'s ports and `c.pair.localSocket.address`, and
2. any prefix `c.log.take n` with `phase = .start` contains no event with
   `e.ends ≠ none`. -/
theorem hostReads_ends_match_pair {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs)
    {nm : Nat} (hnm : nm ∈ names L) :
    ∀ c ∈ cs nm,
      (∀ e ∈ c.log, ∀ lp rp la, e.ends = some (lp, rp, la) →
        lp = c.pair.localSocket.port ∧ rp = c.pair.remoteSocket.port ∧
        la = c.pair.localSocket.address) ∧
      (∀ n ≤ c.log.length,
        phase c.agreed (proj (entries (c.log.take n))) = .start →
        ∀ e ∈ c.log.take n, e.ends = none) := by
  have hrec := hR.1 nm hnm
  have hown := ev_ends_of_mem_own hrec
  obtain ⟨⟨c0, rest0, hcs0, hc0_start, hc0_car⟩, hlink, hpairs, hreop, -, hflat, -, htag, hok⟩ := hrec
  -- No `.received`, `.dropped`, or `.reset` occurs in `c.own` while `phase = .start`
  have hno_own_rx_drop : ∀ (pre_cs : List (Inc M)) (c : Inc M) (suf_cs : List (Inc M)),
      cs nm = pre_cs ++ [c] ++ suf_cs →
      ∀ k < c.own.length,
        phase c.agreed (proj (entries (c.carried ++ c.own.take (k + 1)))) = .start →
        (∀ r m, c.own[k]? ≠ some (.entry (.received r m))) ∧
        (∀ t s er, c.own[k]? ≠ some (.dropped t s er)) ∧
        (∀ t s er, c.own[k]? ≠ some (.reset t s er)) := by
    intro pre_cs c suf_cs hcs_eq k hk hph_k
    have hidx_total : TcpLayerTopRecoverable.total pre_cs + k < (subLog nm L).length := by
      have hlen : (subLog nm L).length = TcpLayerTopRecoverable.total (cs nm) := by
        have := congrArg List.length hflat
        simpa [TcpLayerTopRecoverable.total] using this
      rw [hlen, hcs_eq, TcpLayerTopRecoverable.total_append, TcpLayerTopRecoverable.total_append,
        TcpLayerTopRecoverable.total_cons, TcpLayerTopRecoverable.total_nil]
      omega
    obtain ⟨j, _, x, hLj, hsub_j, hsub_at⟩ := subLog_locate nm L _ hidx_total
    have hx_ev : x.ev = c.own[k]'hk := by
      have hm : ((subLog nm L).map Tagged.ev)[TcpLayerTopRecoverable.total pre_cs + k]? = some x.ev := by
        simp [List.getElem?_map, hsub_at]
      rw [hflat, hcs_eq] at hm
      simp only [List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton] at hm
      rw [List.getElem?_append_left (by simp [TcpLayerTopRecoverable.total]; omega)] at hm
      rw [List.getElem?_append_right (by simp [TcpLayerTopRecoverable.total])] at hm
      simp only [TcpLayerTopRecoverable.total, Nat.add_sub_cancel_left] at hm
      rw [List.getElem?_eq_getElem hk] at hm
      exact (Option.some.inj hm).symm
    have hcur_j : current (cs nm) (subLog nm (L.take j)).length =
        some (c, c.carried ++ c.own.take k) := by
      rw [hsub_j, hcs_eq]
      have hcur_app : ∀ (xs : List (Inc M)) (c : Inc M) (ys : List (Inc M)) (k : Nat),
          k < c.own.length →
          current (xs ++ [c] ++ ys) (TcpLayerTopRecoverable.total xs + k) =
            some (c, c.carried ++ c.own.take k) := by
        intro xs c ys k hk'
        induction xs with
        | nil =>
          simp only [List.nil_append, TcpLayerTopRecoverable.total_nil, Nat.zero_add]
          cases ys with
          | nil => rfl
          | cons d ds => simp [current, hk']
        | cons a rest ih =>
          simp only [List.cons_append, TcpLayerTopRecoverable.total_cons]
          have hnot : ¬ (a.own.length + TcpLayerTopRecoverable.total rest + k < a.own.length) := by omega
          have hne : rest ++ [c] ++ ys ≠ [] := by simp
          cases hrest : rest ++ [c] ++ ys with
          | nil => exact absurd hrest hne
          | cons d ds =>
            simp only [current, hnot, ↓reduceIte]
            rw [show a.own.length + TcpLayerTopRecoverable.total rest + k - a.own.length =
              TcpLayerTopRecoverable.total rest + k by omega]
            rw [← hrest]
            exact ih
      exact hcur_app pre_cs c suf_cs k hk
    have hph_prev : phase c.agreed (proj (entries (c.carried ++ c.own.take k))) = .start := by
      have htake_split : c.carried ++ c.own.take (k + 1) =
          (c.carried ++ c.own.take k) ++ [c.own[k]'hk] := by
        rw [List.take_succ_eq_append_getElem hk, List.append_assoc]
      rw [htake_split, entries_append, proj_append] at hph_k
      exact phase_start_prefix hph_k
    have htcbs_nil : (recordAt cs (L.take j) nm).tcbs = [] := by
      unfold recordAt stateOf
      rw [hcur_j]
      dsimp only
      split
      · rfl
      · rw [hph_prev]
        simp only [beq_self_eq_true, ↓reduceIte]
        cases awaitsAt nm (L.take j) with
        | none => rfl
        | some _ => by_cases hl : listens (c.carried ++ c.own.take k) <;> simp [hl]
    have hevok := hR.2.1 j (HostEv.conn nm x) hLj
    refine ⟨?_, ?_, ?_⟩
    · intro r m hr
      have hre : x.ev = .entry (.received r m) := by
        rw [hx_ev]; rw [List.getElem?_eq_getElem hk] at hr; exact Option.some.inj hr
      have hp_some : x.pair = some c.pair := by
        have hinc_eq : incAt (cs nm) (TcpLayerTopRecoverable.total pre_cs + k) = some c := by
          have : ∀ (xs : List (Inc M)) (c : Inc M) (ys : List (Inc M)) (k : Nat),
              k < c.own.length → incAt (xs ++ [c] ++ ys) (TcpLayerTopRecoverable.total xs + k) = some c := by
            intro xs c ys k hk'
            induction xs with
            | nil => simp [TcpLayerTopRecoverable.total_nil, incAt, hk']
            | cons a rest ih =>
              simp only [List.cons_append, TcpLayerTopRecoverable.total_cons, incAt]
              have hnot : ¬ (a.own.length + TcpLayerTopRecoverable.total rest + k < a.own.length) := by omega
              simp only [hnot, ↓reduceIte]
              rw [show a.own.length + TcpLayerTopRecoverable.total rest + k - a.own.length =
                TcpLayerTopRecoverable.total rest + k by omega]
              exact ih
          rw [hcs_eq]; exact this pre_cs c suf_cs k hk
        obtain ⟨c', hc', htok'⟩ := htag _ x hsub_at
        rw [hinc_eq] at hc'; cases hc'
        exact htok'.2.1 (by simp [hre, Ev.addressed])
      simp only [EvOk, hre, hp_some] at hevok
      obtain ⟨w, _, hholds, hll⟩ := hevok
      cases w with
      | tcb p => simp [Holds, htcbs_nil] at hholds
      | listen l =>
        obtain ⟨hact, _, _, _, hsyn⟩ := hll l rfl
        have hps_none := (peerSyn_none_of_phase_start hph_k).1
        have hmem_rx : r ∈ rxs (proj (entries (c.carried ++ c.own.take (k + 1)))) := by
          unfold rxs
          refine List.mem_filterMap.mpr ⟨.received r, ?_, rfl⟩
          unfold proj
          refine List.mem_filterMap.mpr ⟨.received r m, ?_, rfl⟩
          refine mem_entries_of_entry ?_
          rw [List.take_succ_eq_append_getElem hk]
          have : c.own[k]'hk = .entry (.received r m) := by rw [← hx_ev, hre]
          rw [this]; simp
        have his : (r.seg.isSyn && r.d.action == .process) = true := by
          simp [Segment.isSyn, hsyn, hact]
        unfold peerSyn at hps_none
        have := List.find?_eq_none.mp hps_none r hmem_rx
        simp [his] at this
      | closed _ => simp [Holds] at hholds
      | ignored => simp [Holds] at hholds
    · intro t s er hdrop
      have hde : x.ev = .dropped t s er := by
        rw [hx_ev]; rw [List.getElem?_eq_getElem hk] at hdrop; exact Option.some.inj hdrop
      obtain ⟨c', _, htok'⟩ := htag _ x hsub_at
      have hp_some := htok'.2.1 (by simp [hde, Ev.addressed])
      simp only [EvOk, hde, hp_some, Holds, htcbs_nil] at hevok
      cases hevok
    · intro t s er hres
      have hre : x.ev = .reset t s er := by
        rw [hx_ev]; rw [List.getElem?_eq_getElem hk] at hres; exact Option.some.inj hres
      obtain ⟨c', _, htok'⟩ := htag _ x hsub_at
      have hp_some := htok'.2.1 (by simp [hre, Ev.addressed])
      simp only [EvOk, hre, hp_some, Holds, htcbs_nil] at hevok
      cases hevok
  -- Prove both claims by strong induction over the incarnation index `idx`
  suffices ∀ (idx : Nat) (c : Inc M), (cs nm)[idx]? = some c →
      (∀ e ∈ c.log, ∀ lp rp la, e.ends = some (lp, rp, la) →
        lp = c.pair.localSocket.port ∧ rp = c.pair.remoteSocket.port ∧
        la = c.pair.localSocket.address) ∧
      (∀ n ≤ c.log.length,
        phase c.agreed (proj (entries (c.log.take n))) = .start →
        ∀ e ∈ c.log.take n, e.ends = none) by
    intro c hc
    obtain ⟨idx, hci⟩ := List.mem_iff_getElem?.mp hc
    exact this idx c hci
  intro idx
  induction idx using Nat.strong_induction_on with
  | h idx ih =>
    intro c hci
    have hidx_lt : idx < (cs nm).length := (List.getElem?_eq_some_iff.mp hci).1
    have hcs_split : cs nm = (cs nm).take idx ++ [c] ++ (cs nm).drop (idx + 1) := by
      conv_lhs => rw [← List.take_append_drop idx (cs nm)]
      have hdrop : (cs nm).drop idx = c :: (cs nm).drop (idx + 1) := by
        have h1 := List.getElem_cons_drop hidx_lt
        have h2 : (cs nm)[idx]'hidx_lt = c :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hidx_lt]; exact hci)
        rw [h2] at h1; exact h1.symm
      rw [hdrop]; simp
    have hc_mem : c ∈ cs nm := List.mem_of_getElem? hci
    have hcar_ok :
        (∀ e ∈ c.carried, ∀ lp rp la, e.ends = some (lp, rp, la) →
          lp = c.pair.localSocket.port ∧ rp = c.pair.remoteSocket.port ∧
          la = c.pair.localSocket.address) ∧
        (∀ n ≤ c.carried.length,
          phase c.agreed (proj (entries (c.carried.take n))) = .start →
          ∀ e ∈ c.carried.take n, e.ends = none) := by
      cases idx with
      | zero =>
        rw [hcs0] at hci; cases hci
        rw [hc0_car]
        exact ⟨(fun _ h => by cases h), (fun _ _ _ _ h => by simp at h)⟩
      | succ m =>
        have hm_lt : m < (cs nm).length := by omega
        obtain ⟨b, hbm⟩ : ∃ b, (cs nm)[m]? = some b :=
          ⟨(cs nm)[m]'hm_lt, List.getElem?_eq_getElem hm_lt⟩
        have hb_ih := ih m (by omega) b hbm
        obtain ⟨before, hfollow, hz, hs⟩ := linked_walk none (cs nm) m b c hlink hbm hci
        have hplink := pairsLinked_walk (cs nm) m b c hpairs hbm hci
        rcases hfollow with ⟨_, hnext_st, hcar_match⟩
        cases hst : c.start with
        | fresh =>
          simp only [hst] at hcar_match
          rw [hcar_match]
          exact ⟨(fun _ h => by cases h), (fun _ _ _ _ h => by simp at h)⟩
        | listen =>
          simp only [hst] at hcar_match
          rw [hcar_match]
          have hsp_none : ∀ e ∈ startPrefix b.agreed b.log, e.ends = none := by
            unfold startPrefix
            set flt := (List.range (b.log.length + 1)).filter
              (fun n => phase b.agreed (proj (entries (b.log.take n))) == .start)
            cases hgl : flt.getLast? with
            | none =>
              simp only [Option.getD_none, List.take_zero]
              intro _ h; cases h
            | some n0 =>
              simp only [Option.getD_some]
              have hmem_n0 : n0 ∈ flt := List.mem_of_getLast? hgl
              have hmem_flt := List.mem_filter.mp hmem_n0
              have hn0_le : n0 ≤ b.log.length := by
                have := List.mem_range.mp hmem_flt.1; omega
              have hn0_ph : phase b.agreed (proj (entries (b.log.take n0))) = .start :=
                eq_of_beq hmem_flt.2
              exact hb_ih.2 n0 hn0_le hn0_ph
          exact ⟨(fun e he lp rp la h => by rw [hsp_none e he] at h; cases h),
            (fun n _ _ e he => hsp_none e (mem_of_mem_take he))⟩
        | reopened =>
          simp only [hst] at hcar_match
          obtain ⟨x, y, m0, hblast, hcy⟩ := hcar_match
          have hpair_eq : c.pair = b.pair := by
            rcases hplink with h | ⟨h, _⟩
            · exact h
            · rw [hst] at h; rcases h with h | h <;> cases h
          obtain ⟨net_b, hnet_b, -, -⟩ := hok b (List.mem_of_getElem? hbm)
          have hro := incReopens_walk (cs nm) m b c hreop hbm hci hst net_b hnet_b
          obtain ⟨x', y', tail', hx'last, hx'reop, hopen_eq, _, _, hy'arr⟩ := hro.2.2.1
          have hy_eq : y = y' := by
            have hcp : c.proto = .received y :: proj (entries c.own) := by
              show proj (entries (c.carried ++ c.own)) = _
              rw [hcy]; simp [entries, proj, Entry.event?]
            rw [hcp] at hopen_eq
            exact Event.received.inj (List.cons.inj hopen_eq).1
          have hx_eq : x = x' := by
            have hbp : b.proto.getLast? = some (.received x) := by
              obtain ⟨preb, hb_eq⟩ := List.getLast?_eq_some_iff.mp hblast
              show (proj (entries b.log)).getLast? = _
              rw [hb_eq, entries_append, proj_append]
              simp [entries, proj, Entry.event?]
            rw [hbp] at hx'last
            exact Event.received.inj (Option.some.inj hx'last)
          have hy_seg : y.seg = x.seg := by
            show y.arrival.segment = x.arrival.segment
            rw [hy_eq, hx_eq, hy'arr]
          rw [hcy]
          refine ⟨fun e he lp rp la hends => ?_, fun n hn hph e he => ?_⟩
          · rw [List.mem_singleton] at he; subst he
            simp only [Ev.ends, Option.some.injEq, Prod.mk.injEq] at hends
            obtain ⟨hlp, hrp, hla⟩ := hends
            have hx_mem : Ev.entry (Entry.received x m0) ∈ b.log := List.mem_of_getLast? hblast
            have hxb := hb_ih.1 (.entry (.received x m0)) hx_mem
              x.seg.header.dstPort x.seg.header.srcPort m0.localAddress rfl
            rw [hpair_eq, ← hlp, ← hrp, ← hla, hy_seg]
            exact hxb
          · cases n with
            | zero => simp at he
            | succ n' =>
              exfalso
              have hxlast : b.proto.getLast? = some (.received x) := by rwa [hx_eq]
              obtain ⟨bpre, hbpre⟩ := List.getLast?_eq_some_iff.mp hxlast
              have hx_evok : EventOk net_b (cfgOf secret) b.agreed (bpre, .received x) :=
                hro.1.2.2.2.2.2.2.2.2.2.2 (bpre, .received x) (by
                  rw [hbpre, withPrefix_snoc]; exact List.mem_append_right _ (List.mem_singleton_self _))
              have hx_act := hx_evok.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              have hnot_disc : (discardsSyn x.arrival || (x.seg.header.flags.syn && net_b.localGroup)) = false := by
                by_contra hdisc
                have hdt : (discardsSyn x.arrival || (x.seg.header.flags.syn && net_b.localGroup)) = true := by
                  cases h0 : (discardsSyn x.arrival || (x.seg.header.flags.syn && net_b.localGroup)) with
                  | true => rfl
                  | false => exact absurd h0 hdisc
                simp only [hdt, ↓reduceIte] at hx_act
                have hreop_act : x.d.action = .reopen := by rwa [hx_eq]
                rw [hreop_act] at hx_act; cases hx_act
              have hy_evok : EventOk net_b (cfgOf secret) c.agreed ([], .received y) :=
                hro.2.1.2.2.2.2.2.2.2.2.2.2 ([], .received y) (by
                  rw [hopen_eq, ← hy_eq]; exact List.mem_cons_self ..)
              have hy_act := hy_evok.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              have hy_nd : (discardsSyn y.arrival || (y.seg.header.flags.syn && net_b.localGroup)) = false := by
                have hy_arr : y.arrival = x.arrival := by rw [hy_eq, hx_eq]; exact hy'arr
                rw [hy_arr, hy_seg]; exact hnot_disc
              simp only [hy_nd, Bool.false_eq_true, ↓reduceIte] at hy_act
              unfold ActionOk at hy_act
              have hph_nil : phase c.agreed [] = .start := rfl
              simp only [hph_nil, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hy_act
              obtain ⟨hy_is, -, hy_proc⟩ := hy_act
              have hps_none := (peerSyn_none_of_phase_start hph).1
              have hsyn_y : y.seg.isSyn = true := by
                unfold Segment.isInitialSyn at hy_is; unfold Segment.isSyn
                simp only [Bool.and_eq_true] at hy_is; exact hy_is.1
              simp [List.take_succ_cons, entries, proj, Entry.event?, peerSyn, rxs, Event.rx?,
                hsyn_y, hy_proc] at hps_none
        | resumed =>
          simp only [hst] at hcar_match
          obtain ⟨bf, hbef_eq, hcar_eq, hag_eq⟩ := hcar_match
          cases m with
          | zero => rw [hz rfl] at hbef_eq; cases hbef_eq
          | succ k =>
            obtain ⟨b0, hb0_at, hb0_conn⟩ := hs k rfl
            rw [hb0_conn] at hbef_eq; cases hbef_eq
            have hb0_ih := ih k (by omega) b0 hb0_at
            have hpair_cb : c.pair = b.pair := by
              rcases hplink with h | ⟨h, _⟩
              · exact h
              · rw [hst] at h; rcases h with h | h <;> cases h
            have hb_reop : b.start = .reopened := by
              have hns : nextStart b.toConn = .resumed := hnext_st.symm.trans hst
              unfold nextStart at hns
              cases hgl : b.proto.getLast? with
              | none => rw [hgl] at hns; cases hns
              | some ev =>
                rw [hgl] at hns
                cases ev with
                | received z =>
                  dsimp only at hns
                  split at hns
                  · split at hns
                    · assumption
                    · cases hns
                  · split at hns <;> cases hns
                | _ => cases hns
            have hpair_bb0 : b.pair = b0.pair := by
              rcases pairsLinked_walk (cs nm) k b0 b hpairs hb0_at hbm with h | ⟨h, _⟩
              · exact h
              · rw [hb_reop] at h; rcases h with h | h <;> cases h
            rw [hcar_eq, hag_eq, hpair_cb, hpair_bb0]
            have hdl_sub : ∀ e ∈ b0.log.dropLast, e ∈ b0.log := fun e he => by
              cases hl : b0.log with
              | nil => rw [hl] at he; cases he
              | cons a xs =>
                rw [hl] at he
                have hne : (a :: xs) ≠ [] := List.cons_ne_nil a xs
                rw [← List.dropLast_append_getLast hne]; exact List.mem_append_left _ he
            refine ⟨fun e he => hb0_ih.1 e (hdl_sub e he), fun n hn hph e he => ?_⟩
            have hn' : n ≤ b0.log.length := Nat.le_trans hn (by simp)
            have htk : b0.log.dropLast.take n = b0.log.take n := by
              cases hl : b0.log with
              | nil => simp
              | cons a xs =>
                rw [hl] at hn
                have hne : (a :: xs) ≠ [] := List.cons_ne_nil a xs
                have h1 := (List.dropLast_append_getLast hne).symm
                conv_rhs => rw [h1, List.take_append_of_le_length hn]
            rw [htk] at hph he
            exact hb0_ih.2 n hn' hph e he
    -- Combine `c.carried` and `c.own`
    refine ⟨fun e he lp rp la hends => ?_, fun n hn hph e he => ?_⟩
    · rw [show c.log = c.carried ++ c.own from rfl, List.mem_append] at he
      rcases he with hcar | hown_e
      · exact hcar_ok.1 e hcar lp rp la hends
      · exact hown c hc_mem e hown_e lp rp la hends
    · by_cases hnc : n ≤ c.carried.length
      · have htk : c.log.take n = c.carried.take n := List.take_append_of_le_length hnc
        rw [htk] at hph he
        exact hcar_ok.2 n hnc hph e he
      · have htk : c.log.take n = c.carried ++ c.own.take (n - c.carried.length) := by
          show (c.carried ++ c.own).take n = _
          rw [List.take_append]; simp [show c.carried.length ≤ n by omega]
        rw [htk] at hph he
        have hph_car : phase c.agreed (proj (entries c.carried)) = .start := by
          rw [entries_append, proj_append] at hph
          exact phase_start_prefix hph
        have hcar_none : ∀ e' ∈ c.carried, e'.ends = none := by
          have := hcar_ok.2 c.carried.length (Nat.le_refl _) (by simpa using hph_car)
          simpa using this
        obtain ⟨net_c, -, -, htr_c⟩ := hok c hc_mem
        have hnorx : ∀ r, Event.received r ∉ proj (entries (c.log.take n)) := by
          intro r hr
          rw [htk] at hr
          obtain ⟨en0, hev, hpr⟩ := mem_proj_entries hr
          cases en0 with
          | received r0 m0 =>
            simp only [Entry.event?, Option.some.injEq] at hpr; cases hpr
            rw [List.mem_append] at hev
            rcases hev with hc_m | ho_m
            · have := hcar_none _ hc_m; simp [Ev.ends] at this
            · obtain ⟨k, hkat⟩ := List.mem_iff_getElem?.mp ho_m
              have hk : k < (c.own.take (n - c.carried.length)).length :=
                (List.getElem?_eq_some_iff.mp hkat).1
              have hk' : k < c.own.length := by simp [List.length_take] at hk; omega
              have hph_k : phase c.agreed (proj (entries (c.carried ++ c.own.take (k + 1)))) = .start := by
                have hsub_tk : c.carried ++ c.own.take (n - c.carried.length) =
                    (c.carried ++ c.own.take (k + 1)) ++
                    (c.own.take (n - c.carried.length)).drop (k + 1) := by
                  rw [List.append_assoc]; congr 1
                  have hle : k + 1 ≤ n - c.carried.length := by simp [List.length_take] at hk; omega
                  conv_lhs => rw [← List.take_append_drop (k + 1) (c.own.take (n - c.carried.length))]
                  rw [List.take_take, Nat.min_eq_left hle]
                rw [hsub_tk, entries_append, proj_append] at hph
                exact phase_start_prefix hph
              have hkat' : c.own[k]? = some (.entry (.received r m0)) := by
                rw [List.getElem?_take] at hkat
                split at hkat
                · exact hkat
                · cases hkat
              exact (hno_own_rx_drop _ c _ hcs_split k hk' hph_k).1 r m0 hkat'
          | wire w =>
            simp only [Entry.event?, Option.some.injEq] at hpr; subst hpr
            have hev_log : Ev.entry (Entry.wire (.received r)) ∈ c.log := by
              rw [← htk] at hev; exact mem_of_mem_take hev
            exact htr_c.1 (.wire (.received r)) (mem_entries_of_entry hev_log)
          | _ => simp [Entry.event?] at hpr
        have hvu_c := htr_c.2.2.2.2.1
        have hnosent : ∀ x, Event.sent x ∉ proj (entries (c.log.take n)) := by
          have hsplit_p : c.proto = proj (entries (c.log.take n)) ++ proj (entries (c.log.drop n)) := by
            show proj (entries c.log) = _
            conv_lhs => rw [← List.take_append_drop n c.log, entries_append, proj_append]
          exact no_sent_of_eventOk_phase_start
            (fun pe hpe => hvu_c.2.2.2.2.2.2.2.2.2.2 pe (by
              change pe ∈ withPrefix c.proto; rw [hsplit_p]; exact withPrefix_append_left hpe))
            (by rwa [htk]) hnorx
        rw [List.mem_append] at he
        rcases he with hc_m | ho_m
        · exact hcar_none e hc_m
        · obtain ⟨k, hkat⟩ := List.mem_iff_getElem?.mp ho_m
          have hk : k < (c.own.take (n - c.carried.length)).length :=
            (List.getElem?_eq_some_iff.mp hkat).1
          have hk' : k < c.own.length := by simp [List.length_take] at hk; omega
          have hph_k : phase c.agreed (proj (entries (c.carried ++ c.own.take (k + 1)))) = .start := by
            have hsub_tk : c.carried ++ c.own.take (n - c.carried.length) =
                (c.carried ++ c.own.take (k + 1)) ++
                (c.own.take (n - c.carried.length)).drop (k + 1) := by
              rw [List.append_assoc]; congr 1
              have hle : k + 1 ≤ n - c.carried.length := by simp [List.length_take] at hk; omega
              conv_lhs => rw [← List.take_append_drop (k + 1) (c.own.take (n - c.carried.length))]
              rw [List.take_take, Nat.min_eq_left hle]
            rw [hsub_tk, entries_append, proj_append] at hph
            exact phase_start_prefix hph
          have hkat' : c.own[k]? = some e := by
            rw [List.getElem?_take] at hkat
            split at hkat
            · exact hkat
            · cases hkat
          have hnodr := hno_own_rx_drop _ c _ hcs_split k hk' hph_k
          cases e with
          | dropped t s er => exact absurd hkat' (hnodr.2.1 t s er)
          | reset t s er => exact absurd hkat' (hnodr.2.2 t s er)
          | entry en =>
            cases en with
            | received r m => exact absurd hkat' (hnodr.1 r m)
            | sent x m =>
              exfalso
              apply hnosent x
              rw [htk]
              exact List.mem_filterMap.mpr ⟨.sent x m,
                mem_entries_of_entry (List.mem_append_right _ ho_m), rfl⟩
            | _ => rfl

/-! ## `IncReopens` preservation when extending the last incarnation with non-received events -/

private theorem proto_extend_eq {M : Type} (c : Inc M) (e : Ev M) :
    (TcpLayerTopRecoverable.extendLast c e).proto =
      c.proto ++ proj (entries [e]) := by
  show proj (entries (c.carried ++ (c.own ++ [e]))) = _
  rw [← List.append_assoc, entries_append, proj_append]; rfl

private theorem proj_entries_dropLast_reopen {M : Type} (b : Inc M) (x : Rx) (m : RecvMore)
    (hlast : b.log.getLast? = some (.entry (.received x m))) :
    proj (entries b.log.dropLast) = b.proto.dropLast := by
  obtain ⟨pre, hpre⟩ := List.getLast?_eq_some_iff.mp hlast
  have h1 : b.log.dropLast = pre := by rw [hpre]; simp
  have h2 : b.proto = proj (entries pre) ++ [.received x] := by
    show proj (entries b.log) = _
    rw [hpre, entries_append, proj_append]
    simp [entries, proj, Entry.event?]
  rw [h1, h2]; simp

/-- Extending the last incarnation `c` of `pre ++ [c]` with any event `e` whose
protocol projection does not end in a `.toListen` reception (e.g., `.user`,
`.sent`, `.wire .closed`, `.report`, or any `.received` with `action ≠ .toListen`)
preserves `IncReopens` (via `ReopenOkUntimed`). -/
theorem incReopens_extendLast_nonToListen {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc M)} {c : Inc M} (hcs : cs nm = pre ++ [c])
    {t : Nat} {e : Ev M}
    (ht : ∀ ev ∈ L, ∀ ta, ev.time = some ta → ta ≤ t)
    (het : e.time = some t)
    (hntl : ∀ r m, e = .entry (.received r m) → r.d.action ≠ .toListen)
    (hiss : (sndState c.agreed (TcpLayerTopRecoverable.extendLast c e).proto).iss =
            (sndState c.agreed c.proto).iss)
    (hok : (TcpLayerTopRecoverable.extendLast c e).Ok cfgOf secret tolPpm cfg) :
    IncReopens cfgOf secret tolPpm (pre ++ [TcpLayerTopRecoverable.extendLast c e]) := by
  set c' := TcpLayerTopRecoverable.extendLast c e with hc'
  have hrec := hR.1 nm hnm
  obtain ⟨hfirst, hlink, hpairs, hreop, -, hflat, -, -, hok0⟩ := hrec
  rw [hcs] at hlink hpairs hreop hflat
  obtain ⟨net_c, hnet_c, -, htr_c'⟩ := hok
  have hvu_c' : ValidTraceUntimed cfgOf secret net_c tolPpm c.agreed c'.proto :=
    htr_c'.2.2.2.2.1
  have hproto_c' : c'.proto = c.proto ++ proj (entries [e]) := proto_extend_eq c e
  have hnot_tl_last : ∀ ev ∈ proj (entries [e]), ∀ z, ev = Event.received z → z.d.action ≠ .toListen := by
    intro ev hev z hz
    obtain ⟨en0, hev0, hpr⟩ := mem_proj_entries hev
    rw [List.mem_singleton] at hev0
    cases en0 with
    | received r m =>
      simp only [Entry.event?, Option.some.injEq] at hpr; rw [← hpr] at hz
      obtain rfl := Event.received.inj hz
      exact hntl r m hev0.symm
    | sent _ _ => simp [Entry.event?] at hpr; rw [← hpr] at hz; cases hz
    | wire w =>
      simp only [Entry.event?, Option.some.injEq] at hpr; subst hpr; subst hz
      have hmem_c' : Ev.entry (Entry.wire (.received z)) ∈ c'.log := by
        show Ev.entry (Entry.wire (.received z)) ∈ c.carried ++ (c.own ++ [e])
        rw [hev0]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))
      exact False.elim (htr_c'.1 (.wire (.received z)) (mem_entries_of_entry hmem_c'))
    | _ => simp [Entry.event?] at hpr
  have htime_e_proto : ∀ ev ∈ proj (entries [e]), ev.time = t := by
    intro ev hev
    obtain ⟨en0, hev0, hpr⟩ := mem_proj_entries hev
    rw [List.mem_singleton] at hev0
    rw [← hev0] at het
    simp only [Ev.time, Option.some.injEq] at het
    cases en0 with
    | sent s _ => simp [Entry.event?] at hpr; subst hpr; exact het
    | received r _ => simp [Entry.event?] at hpr; subst hpr; exact het
    | wire w => simp [Entry.event?] at hpr; subst hpr; exact het
    | _ => simp [Entry.event?] at hpr
  -- Every event in `b.proto` for any `b ∈ pre` has time ≤ `t`
  have hpre_time_le : ∀ b ∈ pre, ∀ last, b.proto.getLast? = some last → last.time ≤ t := by
    have hall_own : ∀ b ∈ cs nm, ∀ ev ∈ b.own, ∀ ta, ev.time = some ta → ta ≤ t := by
      intro b hb ev hev ta hta
      have hmem_flat : ev ∈ ((cs nm).map fun d => d.own).flatten :=
        List.mem_flatten.mpr ⟨b.own, List.mem_map.mpr ⟨b, hb, rfl⟩, hev⟩
      rw [hcs, ← hflat] at hmem_flat
      obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hmem_flat
      have hxL : HostEv.conn nm x ∈ L := TcpLayerTopRecoverable.mem_subLog hx
      exact ht (.conn nm x) hxL ta (by simpa [HostEv.time, hxe] using hta)
    have hall_log : ∀ (idx : Nat) (b : Inc M), (cs nm)[idx]? = some b →
        ∀ ev ∈ b.log, ∀ ta, ev.time = some ta → ta ≤ t := by
      intro idx
      induction idx using Nat.strong_induction_on with
      | h idx ih =>
        intro b hbi ev hev ta hta
        have hb_mem : b ∈ cs nm := List.mem_of_getElem? hbi
        rw [show b.log = b.carried ++ b.own from rfl, List.mem_append] at hev
        rcases hev with hcar | hown
        · cases idx with
          | zero =>
            obtain ⟨c0, rest0, hcs0, -, hc0_car⟩ := hfirst
            rw [hcs0] at hbi; cases hbi; rw [hc0_car] at hcar; cases hcar
          | succ m =>
            have hm_lt : m < (cs nm).length := by
              have := (List.getElem?_eq_some_iff.mp hbi).1; omega
            obtain ⟨p, hpm⟩ : ∃ p, (cs nm)[m]? = some p :=
              ⟨(cs nm)[m]'hm_lt, List.getElem?_eq_getElem hm_lt⟩
            obtain ⟨bf, ⟨_, _, hcm⟩, hz, hs⟩ :=
              linked_walk none (cs nm) m p b (by rw [hcs]; exact hlink) hpm hbi
            cases hst : b.start with
            | fresh => simp only [hst] at hcm; rw [hcm] at hcar; cases hcar
            | listen =>
              simp only [hst] at hcm; rw [hcm] at hcar
              exact ih m (by omega) p hpm ev (mem_of_mem_take hcar) ta hta
            | reopened =>
              simp only [hst] at hcm
              obtain ⟨x, y, m0, hplast, hby⟩ := hcm
              rw [hby, List.mem_singleton] at hcar; subst hcar
              obtain ⟨net_p, hnet_p, -, -⟩ := hok0 p (List.mem_of_getElem? hpm)
              have hro := incReopens_walk (cs nm) m p b (by rw [hcs]; exact hreop) hpm hbi hst net_p hnet_p
              obtain ⟨x', y', _, hx'last, _, hopen_eq, hyt, -, -⟩ := hro.2.2.1
              have hy_eq : y = y' := by
                have hbp : b.proto = .received y :: proj (entries b.own) := by
                  show proj (entries (b.carried ++ b.own)) = _
                  rw [hby]; simp [entries, proj, Entry.event?]
                rw [hbp] at hopen_eq
                exact Event.received.inj (List.cons.inj hopen_eq).1
              have hx_eq : x = x' := by
                have hpp : p.proto.getLast? = some (.received x) := by
                  obtain ⟨prep, hp_eq⟩ := List.getLast?_eq_some_iff.mp hplast
                  show (proj (entries p.log)).getLast? = _
                  rw [hp_eq, entries_append, proj_append]; simp [entries, proj, Entry.event?]
                rw [hpp] at hx'last
                exact Event.received.inj (Option.some.inj hx'last)
              have hta_eq : ta = y.t := by simpa [Ev.time, Entry.time] using hta.symm
              rw [hta_eq, hy_eq, hyt, ← hx_eq]
              exact ih m (by omega) p hpm (.entry (.received x m0)) (List.mem_of_getLast? hplast) x.t rfl
            | resumed =>
              simp only [hst] at hcm
              obtain ⟨bf0, hbf_eq, hcar_eq, -⟩ := hcm
              rw [hcar_eq] at hcar
              cases m with
              | zero => rw [hz rfl] at hbf_eq; cases hbf_eq
              | succ k =>
                obtain ⟨z, hz_at, hzb⟩ := hs k rfl
                rw [hzb] at hbf_eq; cases hbf_eq
                have hdl_sub : ev ∈ z.log := by
                  cases hl : z.log with
                  | nil => rw [hl] at hcar; cases hcar
                  | cons a0 xs0 =>
                    rw [hl] at hcar
                    have hne : (a0 :: xs0) ≠ [] := List.cons_ne_nil a0 xs0
                    rw [← List.dropLast_append_getLast hne]
                    exact List.mem_append_left _ hcar
                exact ih k (by omega) z hz_at ev hdl_sub ta hta
        · exact hall_own b hb_mem ev hown ta hta
    intro b hb last hlast
    have hb_mem : b ∈ cs nm := by rw [hcs]; exact List.mem_append_left _ hb
    obtain ⟨idx, hbi⟩ := List.mem_iff_getElem?.mp hb_mem
    have hmem_p : last ∈ b.proto := List.mem_of_getLast? hlast
    obtain ⟨en0, hev, hpr⟩ := mem_proj_entries hmem_p
    have hle := hall_log idx b hbi (.entry en0) hev en0.time rfl
    cases en0 with
    | sent s _ => simp [Entry.event?] at hpr; subst hpr; exact hle
    | received r _ => simp [Entry.event?] at hpr; subst hpr; exact hle
    | wire w => simp [Entry.event?] at hpr; subst hpr; exact hle
    | _ => simp [Entry.event?] at hpr
  -- Walk `pre` inductively to build `IncReopens (pre ++ [c'])`
  suffices ∀ (before : Option (Conn M)) (xs : List (Inc M)),
      (∀ b ∈ xs, b ∈ pre) →
      Linked before ((xs ++ [c]).map Inc.toConn) →
      PairsLinked (xs ++ [c]) →
      IncReopens cfgOf secret tolPpm (xs ++ [c]) →
      IncReopens cfgOf secret tolPpm (xs ++ [c']) by
    exact this none pre (fun _ h => h) hlink hpairs hreop
  intro before xs
  induction xs generalizing before with
  | nil => intro _ _ _ _; trivial
  | cons a rest ih =>
    intro hsub hlk hpl hrp
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, IncReopens] at hrp ⊢
      refine ⟨fun hreop_st net hnet_a => ?_, trivial⟩
      have hpair_eq : c.pair = a.pair := by
        simp only [List.cons_append, List.nil_append, PairsLinked] at hpl
        rcases hpl.1 with h | ⟨h, _⟩
        · exact h
        · rw [show c.start = .reopened from hreop_st] at h; rcases h with h | h <;> cases h
      have hnet_c0 : network c.pair = some net_c := hnet_c
      have hnet_eq : net = net_c := by
        rw [← hpair_eq, hnet_c0] at hnet_a; exact Option.some.inj hnet_a.symm
      subst hnet_eq
      obtain ⟨h1, _, ⟨x, y, tail, hxlast, hxreop, hopen, hyt, hyb, hyarr⟩, h4, h5⟩ :=
        hrp.1 hreop_st net hnet_a
      refine ⟨h1, hvu_c', ⟨x, y, tail ++ proj (entries [e]), hxlast, hxreop, ?_, hyt, hyb, hyarr⟩, ?_, ?_⟩
      · rw [hproto_c', hopen, List.cons_append]
      · intro iss hiss'
        change (sndState c.agreed c'.proto).iss = some iss at hiss'
        rw [hiss] at hiss'
        exact h4 iss hiss'
      · rintro ⟨z, hzlast, hzact⟩
        cases hpe : proj (entries [e]) with
        | nil =>
          have hpc_eq : c'.proto = c.proto := by rw [hproto_c', hpe, List.append_nil]
          rw [hpc_eq] at hzlast ⊢
          exact h5 ⟨z, hzlast, hzact⟩
        | cons ev0 evs =>
          rw [hproto_c', hpe, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hzlast
          have hmem_z : Event.received z ∈ proj (entries [e]) := by
            rw [hpe]; exact List.mem_of_getLast? hzlast
          exact absurd hzact (hnot_tl_last (.received z) hmem_z z rfl)
    | cons d ds =>
      cases ds with
      | nil =>
        simp only [List.cons_append, List.nil_append, IncReopens] at hrp ⊢
        refine ⟨fun hd_reop net hnet_a => ?_, ih (some a.toConn)
          (fun b hb => hsub b (List.mem_cons_of_mem _ hb))
          (by simpa [Linked] using hlk.2) (by simpa [PairsLinked] using hpl.2) hrp.2⟩
        have hro0 := hrp.1 hd_reop net hnet_a
        by_cases hcr : c.start = .resumed
        · simp only [List.map_cons, List.map_nil, resumedOwn, show c'.start = .resumed from hcr, ↓reduceIte]
          simp only [List.map_cons, List.map_nil, resumedOwn, hcr, ↓reduceIte] at hro0
          obtain ⟨h1, h2, h3, h4, h5⟩ := hro0
          refine ⟨h1, h2, h3, h4, ?_⟩
          intro htl
          obtain ⟨_, htim0⟩ := h5 htl
          have hfol_dc : Follows (some a.toConn) d.toConn c.toConn := by
            simp only [List.cons_append, List.nil_append, List.map_cons, Linked] at hlk
            exact hlk.2.1
          have hfol_ad : Follows before a.toConn d.toConn := by
            simp only [List.cons_append, List.nil_append, List.map_cons, Linked] at hlk
            exact hlk.1
          obtain ⟨_, _, hcar_c⟩ := hfol_dc
          simp only [hcr] at hcar_c
          obtain ⟨bf, hbf, hc_car, hc_ag⟩ := hcar_c
          cases hbf
          obtain ⟨_, _, hcar_d⟩ := hfol_ad
          simp only [hd_reop] at hcar_d
          obtain ⟨x0, _, m0, halast, -⟩ := hcar_d
          have hpair_cd : c.pair = d.pair := by
            simp only [List.cons_append, List.nil_append, PairsLinked] at hpl
            rcases hpl.2.1 with h | ⟨h, _⟩
            · exact h
            · rw [hcr] at h; rcases h with h | h <;> cases h
          have hpair_da : d.pair = a.pair := by
            simp only [List.cons_append, List.nil_append, PairsLinked] at hpl
            rcases hpl.1 with h | ⟨h, _⟩
            · exact h
            · rw [hd_reop] at h; rcases h with h | h <;> cases h
          have hnet_c0 : network c.pair = some net_c := hnet_c
          have hnet_eq : net = net_c := by
            rw [← hpair_da, ← hpair_cd, hnet_c0] at hnet_a; exact Option.some.inj hnet_a.symm
          subst hnet_eq
          have hproto_eq : a.proto.dropLast ++ proj (entries c'.own) = c'.proto := by
            rw [← proj_entries_dropLast_reopen a x0 m0 halast]
            show proj (entries a.log.dropLast) ++ proj (entries c'.own) =
              proj (entries (c'.carried ++ c'.own))
            rw [show c'.carried = c.carried from rfl, hc_car, entries_append, proj_append]
          refine ⟨?_, ?_⟩
          · rw [hproto_eq, ← hc_ag]; exact hvu_c'
          · intro last hlast ev hev
            rw [show c'.own = c.own ++ [e] from rfl, entries_append, proj_append, List.mem_append] at hev
            rcases hev with h_old | h_new
            · exact htim0 last hlast ev h_old
            · rw [htime_e_proto ev h_new]
              exact hpre_time_le d (hsub d (by simp)) last hlast
        · have hcr' : c'.start ≠ .resumed := hcr
          simpa [resumedOwn, hcr, hcr'] using hro0
      | cons e0 es =>
        simp only [List.cons_append, IncReopens] at hrp ⊢
        refine ⟨?_, ih (some a.toConn)
          (fun b hb => hsub b (List.mem_cons_of_mem _ hb))
          (by simpa [Linked] using hlk.2) (by simpa [PairsLinked] using hpl.2) hrp.2⟩
        intro hd_reop net hnet_a
        have hro0 := hrp.1 hd_reop net hnet_a
        simpa [resumedOwn] using hro0

/-- Extending the last incarnation `c` of `pre ++ [c]` with a non-received, non-SYN
event `e` preserves `IncReopens`. -/
theorem incReopens_extendLast_closeAbort {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc M)} {c : Inc M} (hcs : cs nm = pre ++ [c])
    {t : Nat} {e : Ev M}
    (ht : ∀ ev ∈ L, ∀ ta, ev.time = some ta → ta ≤ t)
    (het : e.time = some t)
    (hnrx : ∀ r m, e ≠ .entry (.received r m))
    (hiss : (sndState c.agreed (TcpLayerTopRecoverable.extendLast c e).proto).iss =
            (sndState c.agreed c.proto).iss)
    (hok : (TcpLayerTopRecoverable.extendLast c e).Ok cfgOf secret tolPpm cfg) :
    IncReopens cfgOf secret tolPpm (pre ++ [TcpLayerTopRecoverable.extendLast c e]) :=
  incReopens_extendLast_nonToListen hR hnm hcs ht het (fun r m he => absurd he (hnrx r m)) hiss hok

#print axioms TcpLayerTopCloseReopen.hostReads_ends_match_pair
#print axioms TcpLayerTopCloseReopen.incReopens_extendLast_nonToListen
#print axioms TcpLayerTopCloseReopen.incReopens_extendLast_closeAbort

end TcpLayerTopCloseReopen
