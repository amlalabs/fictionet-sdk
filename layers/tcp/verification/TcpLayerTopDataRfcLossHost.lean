import TcpLayerTopDataRfcLoss

/-! # Frozen `RecReads`, `HostReads`, and `EndpointTraceUntimed` snoc lemmas for `.lossDetected` and `.wire (.cwndReduced)`

Completes the frozen RFC snoc library for all Phase 2 arrival reaction-burst entries:
* `recReads_snoc_last_lossDetected`, `hostReads_snoc_conn_lossDetected`
* `endpointTraceUntimed_snoc_cwndReduced`
* `recReads_snoc_last_cwndReduced`, `hostReads_snoc_conn_cwndReduced`
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerUser (prefixes_snoc forall_snoc)
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcReact TcpLayerTopDataRfcReactTrace
open TcpLayerTopDataRfcLoss

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfcLossHost

variable {Message : Type}

/-! ## Shared local helpers -/

private theorem linked_snoc_last_lh {before : Option (Conn Message)} {init : List (Conn Message)}
    {last last' : Conn Message}
    (hlk : Linked before (init ++ [last]))
    (hst : last'.start = last.start)
    (hcar : last'.carried = last.carried)
    (hag : last'.agreed = last.agreed) :
    Linked before (init ++ [last']) := by
  induction init generalizing before with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hlk ⊢
      rcases hlk with ⟨⟨hend, hns, hmat⟩, -⟩
      refine ⟨⟨hend, ?_, ?_⟩, trivial⟩
      · rcases hns with hns | ⟨hl, hf⟩
        · exact Or.inl (hst.trans hns)
        · exact Or.inr ⟨hl, hst.trans hf⟩
      · rw [hst]
        cases h : last.start
        · rw [h] at hmat; rw [hcar]; exact hmat
        · rw [h] at hmat; rw [hcar]; exact hmat
        · rw [h] at hmat; rw [hcar]; exact hmat
        · rw [h] at hmat; rw [hcar, hag]; exact hmat
    | cons b t' =>
      simp only [List.cons_append] at hlk ⊢
      exact ⟨hlk.1, ih hlk.2⟩

private theorem pairsLinked_snoc_last_lh {init : List (Inc Message)} {last : Inc Message}
    {ev : Ev Message} (hpl : PairsLinked (init ++ [last])) :
    PairsLinked (init ++ [{ last with own := last.own ++ [ev] }]) := by
  induction init with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hpl ⊢
      refine ⟨?_, trivial⟩
      rcases hpl.1 with hp | ⟨hs, -⟩
      · exact Or.inl hp
      · exact Or.inr ⟨hs, by simp⟩
    | cons b t' =>
      simp only [List.cons_append] at hpl ⊢
      exact ⟨hpl.1, ih hpl.2⟩

private theorem incAt_append_last_tail_lh (init : List (Inc Message)) (last : Inc Message)
    (k : Nat) (hge : ¬ k < (init.map fun c => c.own).flatten.length)
    (hlt : k < (init.map fun c => c.own).flatten.length + last.own.length) :
    incAt (init ++ [last]) k = some last := by
  induction init generalizing k with
  | nil =>
    simp only [List.nil_append, List.map_nil, List.flatten_nil, List.length_nil, Nat.zero_add] at hlt ⊢
    unfold incAt; simp only [hlt, ↓reduceIte]
  | cons a t ih =>
    simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append] at hge hlt ⊢
    unfold incAt
    have hna : ¬ (k < a.own.length) := by omega
    simp only [hna, ↓reduceIte]
    exact ih (k - a.own.length) (by omega) (by omega)

private theorem current_append_last_at_end_lh (init : List (Inc Message)) (last : Inc Message) :
    current (init ++ [last]) ((init.map fun c => c.own).flatten.length + last.own.length) =
      some (last, last.carried ++ last.own) := by
  induction init with
  | nil => simp [current]
  | cons a t ih =>
    simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append]
    cases t with
    | nil =>
      simp only [List.nil_append, List.map_nil, List.flatten_nil, List.length_nil, Nat.add_zero]
      unfold current
      have hge : ¬ (a.own.length + last.own.length < a.own.length) := by omega
      simp only [hge, ↓reduceIte, current]
      have hsub : a.own.length + last.own.length - a.own.length = last.own.length := by omega
      rw [hsub, List.take_length]
    | cons b t' =>
      simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append] at ih ⊢
      unfold current
      have hge : ¬ (a.own.length + (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length < a.own.length) := by omega
      simp only [hge, ↓reduceIte]
      have hsub : a.own.length + (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length - a.own.length =
          (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length := by omega
      rw [hsub]
      exact ih

private theorem mem_of_mem_subLog_lh {nm : Nat} {log : List (HostEv Message)} {x : Tagged Message}
    (hx : x ∈ subLog nm log) : HostEv.conn nm x ∈ log := by
  induction log with
  | nil => simp [subLog] at hx
  | cons e rest ih =>
    cases e with
    | conn n y =>
      simp only [subLog] at hx
      by_cases hn : n = nm
      · subst hn
        simp only [↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | hrest
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hrest)
      · simp only [hn, ↓reduceIte] at hx
        exact List.mem_cons_of_mem _ (ih hx)
    | _ =>
      simp only [subLog] at hx
      exact List.mem_cons_of_mem _ (ih hx)

private theorem incReopens_snoc_last_none_ev {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {init : List (Inc Message)} {last : Inc Message} {e : Entry Message}
    (hev_none : e.event? = none)
    (hre : IncReopens cfgOf secret tolPpm (init ++ [last])) :
    IncReopens cfgOf secret tolPpm (init ++ [{ last with own := last.own ++ [.entry e] }]) := by
  have hproto : ({ last with own := last.own ++ [.entry e] } : Inc Message).proto = last.proto := by
    show proj (entries (last.carried ++ (last.own ++ [.entry e]))) = proj (entries (last.carried ++ last.own))
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_none _ e hev_none]
  induction init with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hre ⊢
      refine ⟨fun hs net hnet => ?_, trivial⟩
      have := hre.1 hs net hnet
      simpa only [hproto] using this
    | cons b t' =>
      cases t' with
      | nil =>
        simp only [List.cons_append, List.nil_append] at hre ⊢
        refine ⟨fun hs net hnet => ?_, ?_⟩
        · have := hre.1 hs net hnet
          unfold resumedOwn at this ⊢
          simp only [List.map_cons, List.map_nil] at this ⊢
          by_cases hres : last.start.isResumed = true
          · simp only [hres, ↓reduceIte] at this ⊢
            rw [entries_snoc_entry, proj_snoc_none _ e hev_none]
            exact this
          · simp only [hres, ↓reduceIte] at this ⊢
            exact this
        · exact ih hre.2
      | cons c t'' =>
        simp only [List.cons_append] at hre ⊢
        exact ⟨hre.1, ih hre.2⟩

/-! ## `RecReads` and `HostReads` snoc preservation for `.lossDetected t y` -/

private theorem listens_snoc_lossDetected (l : List (Ev Message)) (t : Nat) (y : UInt32) :
    listens (l ++ [.entry (.lossDetected t y)]) = listens l := by
  unfold listens
  rw [entries_snoc_entry]
  unfold lastCall
  simp

private theorem stateOf_append_last_snoc_lossDetected_end (init : List (Inc Message))
    (last : Inc Message) (t : Nat) (y : UInt32) (aw : Option (Lookup.Awaits Address)) :
    let n := (init.map fun c => c.own).flatten.length + last.own.length
    stateOf (init ++ [{ last with own := last.own ++ [.entry (.lossDetected t y)] }]) (n + 1) aw =
    stateOf (init ++ [last]) n aw := by
  intro n
  have h1 := current_append_last_snoc_end init last (.entry (.lossDetected t y))
  have h2 := current_append_last_at_end_lh init last
  unfold stateOf
  rw [h1, h2]
  have hproj : proj (entries (last.carried ++ (last.own ++ [.entry (.lossDetected t y)]))) =
      proj (entries (last.carried ++ last.own)) := by
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_none _ _ rfl]
  have hlis : listens (last.carried ++ (last.own ++ [.entry (.lossDetected t y)])) =
      listens (last.carried ++ last.own) := by
    rw [← List.append_assoc]; exact listens_snoc_lossDetected _ t y
  have hact : activeOpen (last.carried ++ (last.own ++ [.entry (.lossDetected t y)])) =
      activeOpen (last.carried ++ last.own) := by
    rw [← List.append_assoc]; unfold activeOpen; rw [entries_snoc_entry]; unfold lastCall; simp
  simp only [hproj, hlis, hact]

theorem recReads_snoc_last_lossDetected {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {init : List (Inc Message)} {last : Inc Message}
    {t : Nat} {y : UInt32}
    (hrec : RecReads cfgOf secret tolPpm cfg tl (init ++ [last]))
    (htime : ∀ x ∈ tl, ∀ tx, x.ev.time = some tx → tx ≤ t)
    (hlast_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg last.agreed
        (entries (last.carried ++ last.own) ++ [.lossDetected t y]) last.start.isReopened) :
    RecReads cfgOf secret tolPpm cfg (tl ++ [⟨none, none, .entry (.lossDetected t y)⟩])
      (init ++ [{ last with own := last.own ++ [.entry (.lossDetected t y)] }]) := by
  let last' : Inc Message := { last with own := last.own ++ [.entry (.lossDetected t y)] }
  have hproj_eq : last'.proto = last.proto := by
    show proj (entries (last.carried ++ (last.own ++ [.entry (.lossDetected t y)]))) =
      proj (entries (last.carried ++ last.own))
    rw [← List.append_assoc, entries_snoc_entry]
    exact proj_snoc_none _ _ rfl
  obtain ⟨hfirst, hlink, hpl, hreo, hlast_end, hmap, hpw, htags, hoks⟩ := hrec
  have hlen_tl : tl.length = (init.map fun c => c.own).flatten.length + last.own.length := by
    have hm := congrArg List.length hmap
    simp only [List.length_map, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append] at hm
    exact hm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨c0, rest, heq, hst, hcar⟩ := hfirst
    cases init with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨last', [], rfl, hst, hcar⟩
    | cons a tail =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨a, tail ++ [last'], rfl, hst, hcar⟩
  · rw [List.map_append, List.map_singleton] at hlink ⊢
    exact linked_snoc_last_lh hlink rfl rfl rfl
  · exact pairsLinked_snoc_last_lh hpl
  · exact incReopens_snoc_last_none_ev rfl hreo
  · intro c hc hend
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hc
    simp only [List.getLast?_singleton, Option.some.injEq] at hc
    subst hc
    have hprev := hlast_end last (by rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl)
    have hns : nextStart last'.toConn = nextStart last.toConn := by
      unfold nextStart; rw [hproj_eq]
    rw [hns]
    exact hprev (by rw [← hproj_eq]; exact hend)
  · simp only [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton] at hmap ⊢
    rw [hmap, List.append_assoc]
  · rw [List.map_append, List.map_singleton, List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb ta tb hta htb
    simp only [List.mem_singleton] at hb; subst hb
    simp only [Ev.time, Entry.time, Option.some.injEq] at htb; subst htb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact htime x hx ta hta
  · intro k x hx
    by_cases hlt : k < tl.length
    · rw [getElem?_snoc_lt hlt] at hx
      obtain ⟨c, hinc, htok⟩ := htags k x hx
      have hinc_eq := incAt_append_last_snoc init last (.entry (.lossDetected t y)) k (by omega)
      rw [hinc] at hinc_eq
      by_cases hlt_i : k < (init.map fun d => d.own).flatten.length
      · simp only [hlt_i, ↓reduceIte, Option.map_some] at hinc_eq
        exact ⟨c, hinc_eq, htok⟩
      · simp only [hlt_i, ↓reduceIte, Option.map_some] at hinc_eq
        have hc_eq : c = last := by
          have := incAt_append_last_tail_lh init last k hlt_i (by omega)
          rw [this] at hinc; exact (Option.some.inj hinc).symm
        subst hc_eq
        exact ⟨last', hinc_eq, htok⟩
    · by_cases heq : k = tl.length
      · subst heq
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at hx
        subst hx
        refine ⟨last', ?_, ?_⟩
        · rw [hlen_tl]; exact incAt_append_last_at_end init last (.entry (.lossDetected t y))
        · refine ⟨fun _ h => (by cases h), fun h => (by simp [Ev.addressed] at h), ?_⟩
          exact ⟨fun _ _ _ h => (by simp [Ev.ends] at h), trivial⟩
      · have hge : (tl ++ [(⟨none, none, .entry (.lossDetected t y)⟩ : Tagged Message)]).length ≤ k := by simp; omega
        rw [List.getElem?_eq_none hge] at hx; cases hx
  · intro c hc
    rw [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact hoks c (List.mem_append_left _ hc)
    · obtain ⟨net, hnet, hok, -⟩ := hoks last (List.mem_append_right _ List.mem_cons_self)
      refine ⟨net, hnet, ?_, ?_⟩
      · intro ev hev
        simp only [last', List.mem_append, List.mem_singleton] at hev
        rcases hev with hev | rfl
        · exact hok ev hev
        · trivial
      · simp only [last', Inc.toConn, Conn.log, ← List.append_assoc, entries_snoc_entry]
        exact hlast_ok net hnet

theorem hostReads_snoc_conn_lossDetected {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {nm : Nat} {init : List (Inc Message)} {last : Inc Message}
    {t : Nat} {y : UInt32}
    (hhr : HostReads cfgOf secret tolPpm cfg log cs)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (htime : ∀ e0 ∈ log, ∀ te, e0.time = some te → te ≤ t)
    (hlast_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg last.agreed
        (entries (last.carried ++ last.own) ++ [.lossDetected t y]) last.start.isReopened)
    (hnot_tl : ended last.proto = true → nextStart last.toConn ≠ .listen) :
    let ev : HostEv Message := .conn nm ⟨none, none, .entry (.lossDetected t y)⟩
    let cs' : Nat → List (Inc Message) := fun n =>
      if n = nm then init ++ [{ last with own := last.own ++ [.entry (.lossDetected t y)] }]
      else cs n
    HostReads cfgOf secret tolPpm cfg (log ++ [ev]) cs' := by
  intro ev cs'
  obtain ⟨hrecs, hevok, ⟨hopen1, hopen2⟩, huniq, hact, hlistUniq, htoListen, hpw⟩ := hhr
  have hrec_nm := hrecs nm hmem
  rw [hcs_nm] at hrec_nm
  have hsub_len : (subLog nm log).length = (init.map fun c => c.own).flatten.length + last.own.length := by
    have hm := congrArg List.length hrec_nm.2.2.2.2.2.1
    simp only [List.length_map, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append] at hm
    exact hm
  have hsub_le : ∀ i, i ≤ log.length → (subLog nm (log.take i)).length ≤ (subLog nm log).length := by
    intro i hi
    have hsplit : log = log.take i ++ log.drop i := (List.take_append_drop i log).symm
    conv_rhs => rw [hsplit, subLog_append, List.length_append]
    omega
  have hrecAt_le : ∀ i n, i ≤ log.length →
      recordAt cs' ((log ++ [ev]).take i) n = recordAt cs (log.take i) n := by
    intro i n hi
    rw [take_snoc_of_le hi]
    unfold recordAt
    by_cases hn : n = nm
    · subst hn
      simp only [cs', ↓reduceIte]
      rw [hcs_nm]
      exact stateOf_append_last_snoc_le init last (.entry (.lossDetected t y))
        (subLog n (log.take i)).length (awaitsAt n (log.take i)) (by have := hsub_le i hi; omega)
    · simp only [cs', hn, ↓reduceIte]
  have htsAt_le : ∀ i n, i ≤ log.length →
      tsForNewAt cs' ((log ++ [ev]).take i) n = tsForNewAt cs (log.take i) n := by
    intro i n hi
    rw [take_snoc_of_le hi]
    unfold tsForNewAt
    by_cases hn : n = nm
    · subst hn
      simp only [cs', ↓reduceIte]
      rw [hcs_nm]
      have hcur := current_append_last_snoc_le init last (.entry (.lossDetected t y)) (subLog n (log.take i)).length
        (by have := hsub_le i hi; omega)
      dsimp only at hcur
      cases h1 : current (init ++ [{ last with own := last.own ++ [.entry (.lossDetected t y)] }])
          (subLog n (log.take i)).length with
      | none =>
        cases h2 : current (init ++ [last]) (subLog n (log.take i)).length with
        | none => rfl
        | some q => rw [h1, h2] at hcur; simp at hcur
      | some p =>
        cases h2 : current (init ++ [last]) (subLog n (log.take i)).length with
        | none => rw [h1, h2] at hcur; simp at hcur
        | some q =>
          rw [h1, h2] at hcur
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcur
          obtain ⟨-, ha, hlog⟩ := hcur
          change timestampOfferNow p.1.agreed (entries p.2) =
            timestampOfferNow q.1.agreed (entries q.2)
          rw [ha, hlog]
    · simp only [cs', hn, ↓reduceIte]
  have hrecAt_end : ∀ n, recordAt cs' (log ++ [ev]) n = recordAt cs log n := by
    intro n
    unfold recordAt
    rw [awaitsAt_snoc_nonOpen n nm log ⟨none, none, .entry (.lossDetected t y)⟩ rfl]
    by_cases hn : n = nm
    · subst hn
      simp only [cs', ↓reduceIte]
      rw [hcs_nm, subLog_append]
      simp only [ev, subLog, ↓reduceIte, List.length_append, List.length_singleton, hsub_len]
      exact stateOf_append_last_snoc_lossDetected_end init last t y (awaitsAt n log)
    · simp only [cs', hn, ↓reduceIte]
      rw [subLog_append]
      have hne : nm ≠ n := Ne.symm hn
      simp only [ev, subLog, hne, ↓reduceIte, List.append_nil]
  have hheld_le : ∀ i, i ≤ log.length → held cs' ((log ++ [ev]).take i) = held cs (log.take i) := by
    intro i hi
    unfold held
    have htk : (log ++ [ev]).take i = log.take i := take_snoc_of_le hi
    have hrec_eq : ∀ n, recordAt cs' (log.take i) n = recordAt cs (log.take i) n := fun n => by
      have h := hrecAt_le i n hi
      rwa [htk] at h
    rw [htk]
    congr 1
    · apply List.flatMap_congr; intro n _; rw [hrec_eq n]
    · apply List.flatMap_congr; intro n _; rw [hrec_eq n]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [names_append] at hn
    simp only [ev, names, List.mem_append, List.mem_singleton] at hn
    by_cases heq : n = nm
    · subst heq
      simp only [cs', ↓reduceIte]
      rw [subLog_append]
      simp only [ev, subLog, ↓reduceIte]
      refine recReads_snoc_last_lossDetected hrec_nm ?_ hlast_ok
      intro x hx tx htx
      exact htime (.conn n x) (mem_of_mem_subLog_lh hx) tx htx
    · have hn_log : n ∈ names log := by rcases hn with h | h; exact h; exact absurd h heq
      simp only [cs', heq, ↓reduceIte]
      rw [subLog_append]
      have hne : nm ≠ n := Ne.symm heq
      simp only [ev, subLog, hne, ↓reduceIte, List.append_nil]
      exact hrecs n hn_log
  · intro i e0 hi
    by_cases hlt : i < log.length
    · rw [getElem?_snoc_lt hlt] at hi
      have h0 := hevok i e0 hi
      have hh : held cs' ((log ++ [ev]).take i) = held cs (log.take i) := hheld_le i (Nat.le_of_lt hlt)
      have hholds : ∀ n w, Holds cs' ((log ++ [ev]).take i) n w ↔ Holds cs (log.take i) n w := by
        intro n w; cases w <;> simp [Holds, hrecAt_le i n (Nat.le_of_lt hlt)]
      cases e0 with
      | conn n x =>
        simp only [EvOk] at h0 ⊢
        cases hx : x.ev with
        | entry en =>
          cases en with
          | received r m =>
            cases hp : x.pair with
            | none => simp only [hx, hp]
            | some p =>
              simp only [hx, hp] at h0 ⊢
              obtain ⟨w, hd, hho, hl⟩ := h0
              exact ⟨w, by rw [hh]; exact hd, (hholds n w).mpr hho,
                by rw [htsAt_le i n (Nat.le_of_lt hlt)]; exact hl⟩
          | icmp t0 ic =>
            simp only [hx] at h0 ⊢
            obtain ⟨p, h1, h2, hho, h3⟩ := h0
            exact ⟨p, h1, h2, (hholds n (.tcb p)).mpr hho, h3⟩
          | _ => simp only [hx]
        | dropped t0 s err =>
          cases hp : x.pair with
          | none => simp only [hx, hp]
          | some p =>
            simp only [hx, hp] at h0 ⊢
            exact (hholds n (.tcb p)).mpr h0
        | reset t0 s err =>
          cases hp : x.pair with
          | none => simp only [hx, hp]
          | some p =>
            simp only [hx, hp] at h0 ⊢
            exact (hholds n (.tcb p)).mpr h0
      | closed t0 a rep => simp only [EvOk] at h0 ⊢; rw [hh]; exact h0
      | listen t0 n a rep =>
        simp only [EvOk] at h0 ⊢
        obtain ⟨ha, hb, hc, l, hd, hho, hl⟩ := h0
        exact ⟨ha, hb, hc, l, by rw [hh]; exact hd, (hholds n (.listen l)).mpr hho,
          by rw [htsAt_le i n (Nat.le_of_lt hlt)]; exact hl⟩
      | ignored t0 a => simp only [EvOk] at h0 ⊢; rw [hh]; exact h0
      | discarded t0 src dst s err => exact h0
      | refused t0 l la why => exact h0
    · by_cases heq : i = log.length
      · subst heq; simp at hi; subst hi; trivial
      · have : (log ++ [ev]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
  · intro i n x hi hpass j hji x' hj
    by_cases hlt : i < log.length
    · rw [getElem?_snoc_lt hlt] at hi
      rw [getElem?_snoc_lt (by omega)] at hj
      exact hopen1 i n x hi hpass j hji x' hj
    · by_cases heq : i = log.length
      · subst heq; simp at hi; dsimp only [ev] at hi; cases hi
        obtain ⟨t0, la, h0⟩ := hpass; cases h0
      · have : (log ++ [ev]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
  · intro i t0 l la hi
    have hlt : i < log.length := by
      by_contra hge
      by_cases heq : i = log.length
      · subst heq; simp at hi
      · have : (log ++ [ev]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
    rw [getElem?_snoc_lt hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)]
    obtain ⟨n, hn, c, evs, hcur, hend, hp1, hp2, hdisj⟩ := hopen2 i t0 l la hi
    by_cases heqn : n = nm
    · subst heqn
      have hcur_eq := current_append_last_snoc_le init last (.entry (.lossDetected t y))
        (subLog n (log.take i)).length (by have := hsub_le i (Nat.le_of_lt hlt); omega)
      dsimp only at hcur_eq
      rw [hcs_nm] at hcur; rw [hcur] at hcur_eq
      cases hcur' : current (init ++ [{ last with own := last.own ++ [.entry (.lossDetected t y)] }])
          (subLog n (log.take i)).length with
      | none => rw [hcur'] at hcur_eq; simp at hcur_eq
      | some p =>
        rw [hcur'] at hcur_eq
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcur_eq
        rcases hcur_eq with ⟨hp_eq, ha_eq, hevs_eq⟩
        refine ⟨n, hn, p.1, p.2, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [cs', ↓reduceIte]; exact hcur'
        · rw [hevs_eq]; exact hend
        · rw [ha_eq, hevs_eq]; exact hp1
        · rw [ha_eq, hevs_eq]; exact hp2
        · rw [ha_eq, hevs_eq, hp_eq]; exact hdisj
    · exact ⟨n, hn, c, evs, by simp only [cs', heqn, ↓reduceIte]; exact hcur, hend, hp1, hp2, hdisj⟩
  · intro i n1 n2 p hne h1 h2
    by_cases hi : i ≤ log.length
    · rw [hrecAt_le i n1 hi] at h1; rw [hrecAt_le i n2 hi] at h2
      exact huniq i n1 n2 p hne h1 h2
    · have hge : (log ++ [ev]).length ≤ i := by simp; omega
      rw [List.take_of_length_le hge, hrecAt_end n1] at h1
      rw [List.take_of_length_le hge, hrecAt_end n2] at h2
      have h1' : p ∈ (recordAt cs (log.take log.length) n1).tcbs := by simpa [List.take_length] using h1
      have h2' : p ∈ (recordAt cs (log.take log.length) n2).tcbs := by simpa [List.take_length] using h2
      exact huniq log.length n1 n2 p hne h1' h2'
  · intro i n x t0 l b r p hi hx hp n' hne
    by_cases hlt : i < log.length
    · rw [getElem?_snoc_lt hlt] at hi
      rw [hrecAt_le i n' (Nat.le_of_lt hlt)]
      apply hact i n x t0 l b r p hi hx _ n' hne
      rcases hp with hp | ⟨c, hinc, hcp⟩
      · exact Or.inl hp
      · rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hinc
        by_cases heqn : n = nm
        · subst heqn
          simp only [cs', ↓reduceIte] at hinc
          have hsub_lt : (subLog n (log.take i)).length < (subLog n log).length := by
            have hsplit : log = log.take i ++ log[i]'(hlt) :: log.drop (i + 1) := by
              conv_lhs => rw [← List.take_append_drop i log]
              congr 1; exact (List.getElem_cons_drop hlt).symm
            have hhi : log[i]'(hlt) = HostEv.conn n x := by
              have := List.getElem?_eq_getElem hlt; rw [hi] at this; exact (Option.some.inj this).symm
            conv_rhs => rw [hsplit, hhi, subLog_append]
            simp [subLog]
          have hinc_eq := incAt_append_last_snoc init last (.entry (.lossDetected t y))
            (subLog n (log.take i)).length (by omega)
          rw [hinc] at hinc_eq
          cases hinc0 : incAt (init ++ [last]) (subLog n (log.take i)).length with
          | none => rw [hinc0] at hinc_eq; simp at hinc_eq
          | some c0 =>
            rw [hinc0] at hinc_eq
            simp only [Option.map_some, Option.some.injEq] at hinc_eq
            refine Or.inr ⟨c0, by rw [hcs_nm]; exact hinc0, ?_⟩
            by_cases hlt_i : (subLog n (log.take i)).length < (init.map fun d => d.own).flatten.length
            · simp only [hlt_i, ↓reduceIte] at hinc_eq; rw [← hinc_eq]; exact hcp
            · simp only [hlt_i, ↓reduceIte] at hinc_eq
              have hc0_eq : c0 = last := by
                have := incAt_append_last_tail_lh init last (subLog n (log.take i)).length hlt_i (by omega)
                rw [this] at hinc0; exact (Option.some.inj hinc0).symm
              rw [hc0_eq]; rw [hinc_eq] at hcp; exact hcp
        · simp only [cs', heqn, ↓reduceIte] at hinc
          exact Or.inr ⟨c, hinc, hcp⟩
    · by_cases heq : i = log.length
      · subst heq; simp at hi; dsimp only [ev] at hi; cases hi; cases hx
      · have : (log ++ [ev]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
  · intro i n1 n2 aw1 aw2 hne h1 h2
    by_cases hi : i ≤ log.length
    · rw [hrecAt_le i n1 hi] at h1
      rw [hrecAt_le i n2 hi] at h2
      exact hlistUniq i n1 n2 aw1 aw2 hne h1 h2
    · have hge : (log ++ [ev]).length ≤ i := by simp; omega
      rw [List.take_of_length_le hge, hrecAt_end n1] at h1
      rw [List.take_of_length_le hge, hrecAt_end n2] at h2
      have h1' : aw1 ∈ (recordAt cs (log.take log.length) n1).listening := by
        simpa [List.take_length] using h1
      have h2' : aw2 ∈ (recordAt cs (log.take log.length) n2).listening := by
        simpa [List.take_length] using h2
      exact hlistUniq log.length n1 n2 aw1 aw2 hne h1' h2'
  · intro n hn idx c hget hend hns
    have hn_log : n ∈ names log := by
      rw [names_append] at hn
      simp only [ev, names, List.mem_append, List.mem_singleton] at hn
      rcases hn with h | rfl
      · exact h
      · exact hmem
    have hrec_n := hrecs n hn_log
    have hblocked_eq : ∀ (k : Nat), 1 ≤ k → k ≤ (subLog n log).length →
        ((∃ aw, awaitsAt n (hostPrefixAt n (log ++ [ev]) k) = some aw ∧
          otherListenerAt cs' (hostPrefixAt n (log ++ [ev]) k) n aw) ↔
        (∃ aw, awaitsAt n (hostPrefixAt n log k) = some aw ∧
          otherListenerAt cs (hostPrefixAt n log k) n aw)) := by
      intro k hk1 hkle
      rw [hostPrefixAt_append_left n log [ev] k hk1 hkle]
      obtain ⟨m, hm, htk⟩ := hostPrefixAt_eq_take n log k
      have hrec_m : ∀ n', recordAt cs' (log.take m) n' = recordAt cs (log.take m) n' := fun n' => by
        have h := hrecAt_le m n' hm
        rwa [take_snoc_of_le hm] at h
      rw [htk]
      constructor
      · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
        exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [← hrec_m nm'], hov⟩
      · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
        exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [hrec_m nm'], hov⟩
    by_cases heqn : n = nm
    · subst heqn
      simp only [cs', ↓reduceIte] at hget ⊢
      by_cases hidx : idx < init.length
      · have hget_old : (cs n)[idx]? = some c := by
          rw [hcs_nm, List.getElem?_append_left hidx]
          rwa [List.getElem?_append_left hidx] at hget
        have htake_eq : (init ++ [{ last with own := last.own ++ [Ev.entry (.lossDetected t y)] }]).take (idx + 1) =
            (cs n).take (idx + 1) := by
          rw [hcs_nm, List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
        have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 :=
          foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget_old hend
        have hkle : ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 ≤ (subLog n log).length := by
          rw [foldl_own_length_eq, Nat.zero_add, hsub_len, hcs_nm,
            List.take_append_of_le_length (by omega)]
          have : ((init.take (idx + 1)).map fun x => x.own).flatten.length ≤
              (init.map fun x => x.own).flatten.length := by
            conv_rhs => rw [← List.take_append_drop (idx + 1) init]
            simp only [List.map_append, List.flatten_append, List.length_append]
            omega
          omega
        have h0 := htoListen n hn_log idx c hget_old hend hns
        have hbe := hblocked_eq _ hk1 hkle
        rw [htake_eq]
        by_cases hnext_lt : idx + 1 < init.length
        · have h1 : (init ++ [{ last with own := last.own ++ [.entry (.lossDetected t y)] }])[idx + 1]? = (cs n)[idx + 1]? := by
            rw [hcs_nm, List.getElem?_append_left hnext_lt, List.getElem?_append_left hnext_lt]
          rw [h1]
          cases h2 : (cs n)[idx + 1]? with
          | none => rw [h2] at h0; exact hbe.mpr h0
          | some d =>
            rw [h2] at h0
            exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
        · have hidx_eq : idx + 1 = init.length := by omega
          have h1 : (init ++ [{ last with own := last.own ++ [.entry (.lossDetected t y)] }])[idx + 1]? =
              some { last with own := last.own ++ [.entry (.lossDetected t y)] } := by
            rw [hidx_eq, List.getElem?_append_right (le_refl _)]; simp
          have h2 : (cs n)[idx + 1]? = some last := by
            rw [hcs_nm, hidx_eq, List.getElem?_append_right (le_refl _)]; simp
          rw [h1]; rw [h2] at h0
          exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
      · have hidx_eq : idx = init.length := by
          have hlt := (List.getElem?_eq_some_iff.mp hget).1
          simp only [List.length_append, List.length_singleton] at hlt
          omega
        subst hidx_eq
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hget
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        have hproto_eq : ({ last with own := last.own ++ [Ev.entry (.lossDetected t y)] } : Inc Message).toConn.proto =
            last.toConn.proto := by
          show proj (entries (last.carried ++ (last.own ++ [.entry (.lossDetected t y)]))) =
            proj (entries (last.carried ++ last.own))
          rw [← List.append_assoc, entries_snoc_entry, proj_snoc_none _ _ rfl]
        have hsame : nextStart ({ last with own := last.own ++ [.entry (.lossDetected t y)] } : Inc Message).toConn =
            nextStart last.toConn := by
          unfold nextStart
          rw [hproto_eq]
        have hend_old : ended last.proto = true := by
          change ended ({ last with own := last.own ++ [.entry (.lossDetected t y)] } : Inc Message).toConn.proto = true at hend
          rwa [hproto_eq] at hend
        exact False.elim (hnot_tl hend_old (hsame.symm.trans hns))
    · simp only [cs', heqn, ↓reduceIte] at hget ⊢
      have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 :=
        foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget hend
      have hkle : ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 ≤ (subLog n log).length := by
        rw [foldl_own_length_eq, Nat.zero_add]
        have hm := congrArg List.length hrec_n.2.2.2.2.2.1
        simp only [List.length_map] at hm
        rw [hm]
        conv_rhs => rw [← List.take_append_drop (idx + 1) (cs n)]
        simp only [List.map_append, List.flatten_append, List.length_append]
        omega
      have h0 := htoListen n hn_log idx c hget hend hns
      have hbe := hblocked_eq _ hk1 hkle
      cases h2 : (cs n)[idx + 1]? with
      | none => rw [h2] at h0; exact hbe.mpr h0
      | some d =>
        rw [h2] at h0
        exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
  · rw [List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb ta tb hta htb
    simp only [List.mem_singleton] at hb; subst hb
    simp only [ev, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at htb; subst htb
    exact htime a ha ta hta

/-! ## `EndpointTraceUntimed`, `RecReads`, and `HostReads` snoc preservation for `.wire (.cwndReduced t)` -/

theorem peerSyn_snoc_cwndReduced (p : List Event) (t : Nat) :
    peerSyn (p ++ [.cwndReduced t]) = peerSyn p := by
  unfold peerSyn; rw [rxs_snoc_cwndReduced]

theorem ourFinSeq_snoc_cwndReduced (p : List Event) (t : Nat) :
    ourFinSeq (p ++ [.cwndReduced t]) = ourFinSeq p := by
  unfold ourFinSeq; rw [txs_snoc_cwndReduced]

theorem phase_snoc_cwndReduced (a : Agreed) (p : List Event) (t : Nat) :
    phase a (p ++ [.cwndReduced t]) = phase a p := by
  unfold phase established
  rw [peerSyn_snoc_cwndReduced, sndState_snoc_cwndReduced,
    ourFinSeq_snoc_cwndReduced, ourSyns_snoc_cwndReduced]

private theorem cwr_ne_sent (t : Nat) (s : Tx) (n : SendMore) :
    (Entry.wire (.cwndReduced t) : Entry Message) ≠ .sent s n := by intro h; cases h
private theorem cwr_ne_received (t : Nat) (x : Rx) (m : RecvMore) :
    (Entry.wire (.cwndReduced t) : Entry Message) ≠ .received x m := by intro h; cases h
private theorem cwr_ne_timer (t t0 : Nat) :
    (Entry.wire (.cwndReduced t) : Entry Message) ≠ .timerExpired t0 := by intro h; cases h
private theorem cwr_ne_rtt (t t0 : Nat) (r : Nat) :
    (Entry.wire (.cwndReduced t) : Entry Message) ≠ .rtt t0 r := by intro h; cases h
private theorem cwr_ne_cong (t t0 : Nat) (c : CongestionVars) :
    (Entry.wire (.cwndReduced t) : Entry Message) ≠ .congestion t0 c := by intro h; cases h
private theorem cwr_ne_loss (t t0 : Nat) (y : UInt32) :
    (Entry.wire (.cwndReduced t) : Entry Message) ≠ .lossDetected t0 y := by intro h; cases h
private theorem cwr_ne_icmp (t t0 : Nat) (ic : IcmpError Message) :
    (Entry.wire (.cwndReduced t) : Entry Message) ≠ .icmp t0 ic := by intro h; cases h
private theorem cwr_ne_report (t t0 : Nat) (rep : Report) :
    (Entry.wire (.cwndReduced t) : Entry Message) ≠ .report t0 rep := by intro h; cases h
private theorem cwr_ne_user (t t0 : Nat) (c : UserCall) :
    (Entry.wire (.cwndReduced t) : Entry Message) ≠ .user t0 c := by intro h; cases h
private theorem cwr_ne_closed (t t0 : Nat) (cc : CloseCause) :
    (Entry.wire (.cwndReduced t) : Entry Message) ≠ .wire (.closed t0 cc) := by intro h; cases h

theorem endpointTraceUntimed_snoc_cwndReduced {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {t : Nat}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (htime : ∀ y ∈ tr, y.time ≤ t)
    (hptime : ∀ last, (proj tr).getLast? = some last → last.time ≤ t)
    (hev : EventOk net (cfgOf secret) a (proj tr, .cwndReduced t))
    -- No unfulfilled `i + 1 < tr.length` boundary obligations sitting at the tail of `tr`:
    (hclose_tail : ∀ i, i + 1 = tr.length →
      (∀ x m, tr[i]? = some (.received x m) → x.d.action = .reset → False) ∧
      (∀ t0 c, tr[i]? = some (.wire (.closed t0 c)) → (c = .finished ∨ c = .timeWaitDone) → False))
    (hicmp_tail : ∀ i t0 ic, i + 1 = tr.length → tr[i]? = some (.icmp t0 ic) →
      ic.soft = true → ic.seqInFlight a (proj (tr.take i)) = true →
      reportsOn cfg (tr.take i) = true → False)
    (hr2_tail : ∀ i t0, i + 1 = tr.length → tr[i]? = some (.timerExpired t0) →
      ∀ y, earliestOutstanding a (proj (tr.take i)) = some y →
      ∀ r2, (thresholds cfg a (tr.take i) y).2 = some r2 →
      r2ReachedAtTimeout a (tr.take i) y t0 r2 = true → probesAnswered a (proj (tr.take i)) = false → False)
    (hcloseCall_tail : ∀ i t0, tr[i]? = some (.user t0 .close) →
      connectionLive a (tr.take i) reopened = true →
      (phase a (proj (tr.take i)) = .start ∨ phase a (proj (tr.take i)) = .synSent) →
      i + 1 < tr.length ∧ (0 < queued a (tr.take i) → i + 2 < tr.length))
    (huserTo_tail : ∀ i t0, tr[i]? = some (.timerExpired t0) →
      userTimeoutExpiredAt a (tr.take i) t0 = true → i + 2 < tr.length)
    (huserTo_close_tail : ∀ i t0, i + 1 = tr.length → tr[i]? = some (.wire (.closed t0 .timeout)) →
      userTimeoutExpiredAt a (tr.take i) t0 = true → False)
    (hcwr_ok : ∃ j < tr.length,
      (∀ k, j < k → k < tr.length → ∀ t', tr[k]? ≠ some (.wire (.cwndReduced t'))) ∧
      ((∃ t' c pc, tr[j]? = some (.congestion t' c) ∧ congestionNow (tr.take j) = some pc ∧
          c.cwnd < pc.cwnd ∧ isRecoveryDeflation a (tr.take j) = false) ∨
       (∃ t', tr[j]? = some (.timerExpired t')) ∨
       (∃ t' y, tr[j]? = some (.lossDetected t' y)) ∨
       (∃ x m, tr[j]? = some (.received x m) ∧
          x.d.action = .process ∧ x.seg.header.flags.ece = true ∧
          ecnMayMark (proj (tr.take j)) = true ∧
          reducedThisWindow a (tr.take j) = false))) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.wire (.cwndReduced t)]) reopened := by
  let e : Entry Message := .wire (.cwndReduced t)
  have hreact : e.isReaction = true := rfl
  have hproj : proj (tr ++ [e]) = proj tr ++ [.cwndReduced t] := proj_snoc_cwndReduced tr t
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsNew, hValid,
     hRttClear, hRetrans, hTimeoutResend, hRttSamples, hRttPerRtt,
     hR1, hR2, hTimeoutClose, hKeepAlive,
     hCongRec, hCaPerRtt, hCwndBound, hEceTimer, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWndUpd,
     hUserState, hOpen, hPush, hIcmp, hIpFields, hLossRec, hLocalAddr, hRetRoute,
     hSendData, hSendAfterClose, hFinAfterClose, hAbortCall, hRecvData,
     hAbortClose, hRefused, hCloseCall, hLossDet, hSynReq, hUserTimeout, hRepSound, hTsOffer⟩
  refine ⟨?_, ?_, hCfgV, hTsNew, ?_,
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. ShapeOk
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hShape x hx
    · simp only [List.mem_singleton] at hx; subst hx; trivial
  -- 2. EntryTimesOk
  · intro i j hij x y hi hj
    by_cases hltj : j < tr.length
    · rw [getElem?_snoc_lt (by omega)] at hi
      rw [getElem?_snoc_lt hltj] at hj
      exact hTimes i j hij x y hi hj
    · by_cases heqj : j = tr.length
      · subst heqj; simp [e] at hj; subst hj
        rw [getElem?_snoc_lt hij] at hi
        exact htime x (List.mem_of_getElem? hi)
      · have : (tr ++ [e]).length ≤ j := by simp; omega
        rw [List.getElem?_eq_none this] at hj; cases hj
  -- 5. ValidTraceUntimed
  · rw [hproj]; exact validTraceUntimed_snoc_cwndReduced hValid hptime hev
  -- 6. RttClearOk
  · unfold RttClearOk; rw [forall_snoc]; exact ⟨hRttClear, trivial⟩
  -- 7. RetransmitTimingOk
  · unfold RetransmitTimingOk; rw [forall_snoc]; exact ⟨hRetrans, trivial⟩
  -- 8. TimeoutResendOk
  · intro i j t0 hij hi hout
    dsimp only
    intro x m hj hsack hmid hltuna hdata hret z hz
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (cwr_ne_sent t x m)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hout hsack hltuna
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hltuna hret hz
    have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
        r.d.action = .process → r.seg.sackValues = [] := by
      intro k hk1 hk2 r m' hk hact
      exact hmid k hk1 hk2 r m' (by rw [getElem?_snoc_lt (by omega)]; exact hk) hact
    obtain ⟨k, y, n, hk1, hk2, hk, hss, hocc⟩ :=
      hTimeoutResend i j t0 hij hi hout x m hj' hsack hmid' hltuna hdata hret z hz
    exact ⟨k, y, n, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk,
      by rw [take_snoc_of_le (by omega)]; exact hss, hocc⟩
  -- 9. RttSamplesOk
  · intro k t0 r hk
    obtain ⟨hltk, hk'⟩ := lt_length_of_getElem?_snoc_ne hk (cwr_ne_rtt t t0 r)
    obtain ⟨j, x, m, hjk, htrig, hno, hacks, hdisj⟩ := hRttSamples k t0 r hk'
    refine ⟨j, x, m, hjk, ?_, ?_, ?_, ?_⟩
    · rw [take_snoc_of_le (Nat.le_of_lt hltk)]; exact htrig
    · rw [take_snoc_of_le (Nat.le_of_lt hltk)]; exact hno
    · rw [take_snoc_of_le (by omega)]; exact hacks
    · rcases hdisj with ⟨i, s, n, hij, hi, hss, hocc, hdt, hok⟩ | ⟨hts, i, s, n, hij, hi, hdt, hech⟩
      · left
        refine ⟨i, s, n, hij, by rw [getElem?_snoc_lt (by omega)]; exact hi,
          by rw [take_snoc_of_le (by omega)]; exact hss,
          by rw [take_snoc_of_le (by omega)]; exact hocc,
          hdt, by rw [take_snoc_of_le (by omega)]; exact hok⟩
      · right
        exact ⟨by rw [take_snoc_of_le (by omega)]; exact hts,
          i, s, n, hij, by rw [getElem?_snoc_lt (by omega)]; exact hi, hdt, hech⟩
  -- 10. RttPerRttOk
  · intro i j s n x m hij hre hi hj hss hso hocc hno_ret
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (cwr_ne_received t x m)
    obtain ⟨hre_eq, hre_lt⟩ := reactionEnd_snoc_reaction_lt hltj hreact hre
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss
    rw [take_snoc_of_le (Nat.le_of_lt hltj), take_snoc_of_le (by omega)] at hocc
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hso
    have hno_ret' : tsOkNow a (proj (tr.take j)) = false →
        (∀ i' s' n', i' < j → tr[i']? = some (.sent s' n') →
          streamSend a (proj (tr.take i')) s'.seg = true →
          (∃ y', occupies s'.seg y' = true ∧
            outstanding (sndState a (proj (tr.take j))) y' = true ∧
            lt32 y' (sndState a (proj (tr.take (j + 1)))).una = true) →
          sentOnce a (tr.take j) i' s') ∧
        (∀ k e', i < k → k < j → tr[k]? = some e' →
          match e' with
          | .lossDetected _ _ | .timerExpired _ => False
          | .sent z _ => ∀ y', retransmits a (proj (tr.take k)) z.seg y' = false
          | _ => True) := by
      intro hts
      obtain ⟨h1, h2⟩ := hno_ret (by rw [take_snoc_of_le (Nat.le_of_lt hltj)]; exact hts)
      refine ⟨fun i' s' n' hi'j hi' hss' hocc' => ?_, fun k e' hk1 hk2 hk => ?_⟩
      · have hso' := h1 i' s' n' hi'j (by rw [getElem?_snoc_lt (by omega)]; exact hi')
          (by rw [take_snoc_of_le (by omega)]; exact hss')
          (by rw [take_snoc_of_le (Nat.le_of_lt hltj), take_snoc_of_le (by omega)]; exact hocc')
        rwa [take_snoc_of_le (Nat.le_of_lt hltj)] at hso'
      · have hm := h2 k e' hk1 hk2 (by rw [getElem?_snoc_lt (by omega)]; exact hk)
        cases e' with
        | sent z _ =>
          intro y'; have := hm y'; rwa [take_snoc_of_le (by omega)] at this
        | _ => exact hm
    obtain ⟨k, hik, hkre, t0, r, hk⟩ := hRttPerRtt i j s n x m hij hre_lt hi hj' hss hso hocc hno_ret'
    exact ⟨k, hik, by rw [hre_eq]; exact hkre, t0, r, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
  -- 11. R1Ok
  · intro i j x m z n y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (cwr_ne_sent t z n)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss1
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss2 hreach hpa ⊢
    have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
        streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false := by
      intro k hk1 hk2 w o hk hssk
      exact hmid k hk1 hk2 w o (by rw [getElem?_snoc_lt (by omega)]; exact hk)
        (by rw [take_snoc_of_le (by omega)]; exact hssk)
    obtain ⟨⟨k1, t1, hk1a, hk1b, hk1⟩, hrep⟩ := hR1 i j x m z n y hij hi hj' hss1 hocc1 hss2 hocc2 hreach hpa hmid'
    refine ⟨⟨k1, t1, hk1a, hk1b, by rw [getElem?_snoc_lt (by omega)]; exact hk1⟩, fun hron => ?_⟩
    obtain ⟨k2, t2, hk2a, hk2b, hk2⟩ := hrep hron
    have hltk2 : k2 < tr.length := Nat.lt_trans hk2a.1 hltj
    have hss_snoc : sameStall a (tr ++ [Entry.wire (.cwndReduced t)]) y k2 j := by
      obtain ⟨hk2j, h1, h2⟩ := hk2a
      refine ⟨hk2j, fun l hl1 hl2 => ?_, fun l r m' hl1 hl2 hl hack hact => ?_⟩
      · rw [take_snoc_of_le (by omega), take_snoc_of_le (Nat.le_of_lt hltj)]
        exact h1 l hl1 hl2
      · rw [getElem?_snoc_lt (by omega)] at hl
        rw [take_snoc_of_le (by omega), take_snoc_of_le (by omega)]
        exact h2 l r m' hl1 hl2 hl hack hact
    exact ⟨k2, t2, hss_snoc, by rw [take_snoc_of_le (Nat.le_of_lt hltk2)]; exact hk2b,
      by rw [getElem?_snoc_lt hltk2]; exact hk2⟩
  -- 12. R2Ok
  · refine ⟨?_, ?_⟩
    · intro j z n hj hss y hocc hout r2 hr2
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (cwr_ne_sent t z n)
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss hout hr2 ⊢
      exact hR2.1 j z n hj' hss y hocc hout r2 hr2
    · intro i t0 hi _ y hy r2 hr2 hreach hpa
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (cwr_ne_timer t t0)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hy hr2 hreach hpa
      by_cases hi1 : i + 1 < tr.length
      · obtain ⟨k, t', hresp, hk⟩ := hR2.2 i t0 hi' hi1 y hy r2 hr2 hreach hpa
        have hltk : k < tr.length := by
          rcases hk with hk | ⟨_, _, hk⟩ <;> exact (List.getElem?_eq_some_iff.mp hk).1
        refine ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp, ?_⟩
        rcases hk with hk | ⟨hp, hpo, hk⟩
        · exact Or.inl (by rw [getElem?_snoc_lt hltk]; exact hk)
        · exact Or.inr ⟨by rw [take_snoc_of_le (Nat.le_of_lt hlti)]; exact hp,
            by rw [take_snoc_of_le (Nat.le_of_lt hlti)]; exact hpo,
            by rw [getElem?_snoc_lt hltk]; exact hk⟩
      · exact False.elim (hr2_tail i t0 (by omega) hi' y hy r2 hr2 hreach hpa)
  -- 13. TimeoutCloseOk
  · intro i t0 cause hcause hi
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (cwr_ne_closed t t0 cause)
    rw [take_snoc_of_le (Nat.le_of_lt hlti)]
    rcases hTimeoutClose i t0 cause hcause hi' with ⟨j, te, y, r2, hresp, hj, hrest⟩ | h2 | h3
    · have hji := lt_of_inResponse hresp
      exact Or.inl ⟨j, te, y, r2,
        by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
        by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hrest⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  -- 14. KeepAliveOk
  · unfold KeepAliveOk; rw [forall_snoc]; exact ⟨hKeepAlive, trivial⟩
  -- 15. CongestionRecordsOk
  · unfold CongestionRecordsOk; refine ⟨?_, ?_, ?_⟩
    · rw [forall_snoc]; exact ⟨hCongRec.1, trivial⟩
    · intro i t0 hi hest hcn hout j x m hij hj hss hdata
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (cwr_ne_sent t x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hcn hout ⊢
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss
      obtain ⟨k, t', c, hk1, hk2, hk, hcw, hss2⟩ := hCongRec.2.1 i t0 hi hest hcn hout j x m hij hj' hss hdata
      exact ⟨k, t', c, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, hcw, hss2⟩
    · intro i x m hi hacks hrec hep pc hpc j s n hij hj hss hdata
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (cwr_ne_sent t s n)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hacks hrec hep hpc
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss
      obtain ⟨k, t', c, hk1, hk2, hk, hcw⟩ := hCongRec.2.2 i x m hi hacks hrec hep pc hpc j s n hij hj' hss hdata
      exact ⟨k, t', c, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, hcw⟩
  -- 16. CaPerRttOk
  · intro i j s n x m hij hi hj hss hocc
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (cwr_ne_received t x m)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss
    rw [take_snoc_of_le (Nat.le_of_lt hltj), take_snoc_of_le (by omega)] at hocc
    dsimp only
    rcases reactionEnd_snoc_reaction_eq_or_end hltj hreact with ⟨hre_lt, hre_eq⟩ | ⟨hre_end, hre_succ⟩
    · rw [hre_eq]
      have hre_pos : 0 < reactionEnd tr j := Nat.lt_of_le_of_lt (Nat.zero_le _) (reactionEnd_gt tr j)
      have hhi_lt : reactionEnd tr j - 1 < tr.length := by omega
      rw [maxSmssInRange_snoc_of_lt tr e i (reactionEnd tr j - 1) hhi_lt,
        List.length_append, List.length_singleton]
      have hflt : (List.range (tr.length + 1)).filter (fun k => decide (i < k ∧ k ≤ reactionEnd tr j - 1)) =
          (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ reactionEnd tr j - 1)) :=
        range_filter_snoc_lt tr.length _ (reactionEnd tr j - 1) hhi_lt (fun k hk => (of_decide_eq_true hk).2)
      rw [hflt]
      refine Nat.le_trans (Nat.le_of_eq ?_) (hCaPerRtt i j s n x m hij hi hj' hss hocc)
      congr 1
      apply List.map_congr_left
      intro k hk; rw [List.mem_filter] at hk
      have hkle : k ≤ reactionEnd tr j - 1 := (of_decide_eq_true hk.2).2
      rw [getElem?_snoc_lt (by omega), take_snoc_of_le (by omega)]
    · rw [hre_succ]
      have hsub : tr.length + 1 - 1 = tr.length := by omega
      rw [hsub, List.length_append, List.length_singleton]
      have hbase := hCaPerRtt i j s n x m hij hi hj' hss hocc
      rw [hre_end] at hbase
      have hmax_eq : maxSmssInRange (tr ++ [e]) i tr.length = maxSmssInRange tr i (tr.length - 1) := by
        unfold maxSmssInRange
        rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append, List.filterMap_append]
        simp only [List.filter_cons, List.filter_nil, hlti, Nat.le_refl, and_self, decide_true,
          ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, List.append_nil, e]
        congr 1
        have hflt_eq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length)) =
            (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
          apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
          have h1 : k ≤ tr.length := Nat.le_of_lt hk
          have h2 : k ≤ tr.length - 1 := by omega
          simp [h1, h2]
        rw [hflt_eq]
        apply List.filterMap_congr; intro k hk; rw [List.mem_filter, List.mem_range] at hk
        rw [getElem?_snoc_lt hk.1]
      rw [hmax_eq]
      refine Nat.le_trans (Nat.le_of_eq ?_) hbase
      rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
      simp only [List.filter_cons, List.filter_nil, hlti, Nat.le_refl, and_self, decide_true,
        ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Nat.add_zero, e]
      have hflt_eq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length)) =
          (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
        apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
        have h1 : k ≤ tr.length := Nat.le_of_lt hk
        have h2 : k ≤ tr.length - 1 := by omega
        simp [h1, h2]
      rw [hflt_eq]; congr 1
      apply List.map_congr_left; intro k hk; rw [List.mem_filter, List.mem_range] at hk
      rw [getElem?_snoc_lt hk.1, take_snoc_of_le (Nat.le_of_lt hk.1)]
  -- 17. CwndBoundOk
  · unfold CwndBoundOk; rw [forall_snoc]; exact ⟨hCwndBound, trivial⟩
  -- 18. EceTimerOk
  · refine ⟨?_, ?_⟩
    · intro i x m hi hact hece hecn hred c hcn hcw j s n hij hj hnew
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (cwr_ne_sent t s n)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hecn hred hcn
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew
      obtain ⟨k, t0, hk1, hk2, hk, hdt⟩ := hEceTimer.1 i x m hi hact hece hecn hred c hcn hcw j s n hij hj' hnew
      have hre_le_j : reactionEnd tr i ≤ j := reactionEnd_le_of_nonReaction hij hj' rfl
      refine ⟨k, t0, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, ?_⟩
      unfold rtoAtReaction at hdt ⊢
      rw [reactionEnd_snoc_reaction_of_lt hlti (by omega), take_snoc_of_le (by omega)]
      exact hdt
    · intro i x m hi hact hece hecn hred c hcn hcw k t0 hik hk hno
      obtain ⟨hltk, hk'⟩ := lt_length_of_getElem?_snoc_ne hk (cwr_ne_timer t t0)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hecn hred hcn
      have hno' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
          (match e' with | .timerExpired _ => False | _ => True) := by
        intro j hj1 hj2 e' hj
        exact hno j hj1 hj2 e' (by rw [getElem?_snoc_lt (by omega)]; exact hj)
      have hdt := hEceTimer.2 i x m hi hact hece hecn hred c hcn hcw k t0 hik hk' hno'
      have hre_le_k : reactionEnd tr i ≤ k := reactionEnd_le_of_nonReaction hik hk' rfl
      unfold rtoAtReaction at hdt ⊢
      rw [reactionEnd_snoc_reaction_of_lt hlti (by omega), take_snoc_of_le (by omega)]
      exact hdt
  -- 19. EcnResponseOk
  · intro i x m pc hi hact hece hest hecn hcn hred j s n hij hj hss hdata
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (cwr_ne_sent t s n)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hecn hcn hred ⊢
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss
    obtain ⟨k, t', c, hk1, hk2, hk, hss2, hcw2⟩ :=
      hEcnResp i x m pc hi hact hece hest hecn hcn hred j s n hij hj' hss hdata
    exact ⟨k, t', c, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, hss2, hcw2⟩
  -- 20. CwndReducedOk
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i t0 c pc hi hcn hcw hdef hect j s n hij hj hsyn hnew hpr
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (cwr_ne_sent t s n)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hcn hdef hect
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hpr
      obtain ⟨k, t', hk1, hk2, hk⟩ := hCwndRed.1 i t0 c pc hi hcn hcw hdef hect j s n hij hj' hsyn hnew hpr
      exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
    · intro i t0 hi hest hect j s n hij hj hsyn hnew hpr
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (cwr_ne_sent t s n)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hect
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hpr
      obtain ⟨k, t', hk1, hk2, hk⟩ := hCwndRed.2.1 i t0 hi hest hect j s n hij hj' hsyn hnew hpr
      exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
    · intro i x m pc hi hact hece hest hecn hect hcn hcw hred j s n hij hj hsyn hnew hpr
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (cwr_ne_sent t s n)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hecn hect hcn hred
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hpr
      obtain ⟨k, t', hk1, hk2, hk⟩ :=
        hCwndRed.2.2.1 i x m pc hi hact hece hest hecn hect hcn hcw hred j s n hij hj' hsyn hnew hpr
      exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
    · intro i t0 hi
      by_cases hlti : i < tr.length
      · rw [getElem?_snoc_lt hlti] at hi
        obtain ⟨j, hji, hno, hjust⟩ := hCwndRed.2.2.2 i t0 hi
        refine ⟨j, hji, fun k hk1 hk2 t' hk => by
          rw [getElem?_snoc_lt (by omega)] at hk; exact hno k hk1 hk2 t' hk, ?_⟩
        rcases hjust with ⟨t', c, pc, hj, hcn, hcw, hdef⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨x, m, hj, ha, hec, hmn, hrw⟩
        · exact Or.inl ⟨t', c, pc, by rw [getElem?_snoc_lt (by omega)]; exact hj,
            by rw [take_snoc_of_le (by omega)]; exact hcn, hcw,
            by rw [take_snoc_of_le (by omega)]; exact hdef⟩
        · exact Or.inr (Or.inl ⟨t', by rw [getElem?_snoc_lt (by omega)]; exact hj⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rw [getElem?_snoc_lt (by omega)]; exact hj⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨x, m, by rw [getElem?_snoc_lt (by omega)]; exact hj, ha, hec,
            by rw [take_snoc_of_le (by omega)]; exact hmn,
            by rw [take_snoc_of_le (by omega)]; exact hrw⟩))
      · by_cases heqi : i = tr.length
        · subst heqi
          obtain ⟨j, hjl, hno, hjust⟩ := hcwr_ok
          refine ⟨j, hjl, fun k hk1 hk2 t' hk => by
            rw [getElem?_snoc_lt hk2] at hk; exact hno k hk1 hk2 t' hk, ?_⟩
          rcases hjust with ⟨t', c, pc, hj, hcn, hcw, hdef⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨x, m, hj, ha, hec, hmn, hrw⟩
          · exact Or.inl ⟨t', c, pc, by rw [getElem?_snoc_lt hjl]; exact hj,
              by rw [take_snoc_of_le (Nat.le_of_lt hjl)]; exact hcn, hcw,
              by rw [take_snoc_of_le (Nat.le_of_lt hjl)]; exact hdef⟩
          · exact Or.inr (Or.inl ⟨t', by rw [getElem?_snoc_lt hjl]; exact hj⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rw [getElem?_snoc_lt hjl]; exact hj⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨x, m, by rw [getElem?_snoc_lt hjl]; exact hj, ha, hec,
              by rw [take_snoc_of_le (Nat.le_of_lt hjl)]; exact hmn,
              by rw [take_snoc_of_le (Nat.le_of_lt hjl)]; exact hrw⟩))
        · have : (tr ++ [e]).length ≤ i := by simp; omega
          rw [List.getElem?_eq_none this] at hi; cases hi
  -- 21. CloseReportOk
  · intro i hi_lt
    have hlti : i < tr.length := by simp at hi_lt; omega
    refine ⟨?_, ?_⟩
    · intro x m hi hact
      rw [getElem?_snoc_lt hlti] at hi
      by_cases hi1 : i + 1 < tr.length
      · obtain ⟨k, t0, hresp, hk⟩ := (hCloseRep i hi1).1 x m hi hact
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        exact ⟨k, t0, by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk, take_snoc_of_le (by omega)]; exact hk⟩
      · exact False.elim ((hclose_tail i (by omega)).1 x m hi hact)
    · intro t0 c hi hc
      rw [getElem?_snoc_lt hlti] at hi
      by_cases hi1 : i + 1 < tr.length
      · obtain ⟨k, t', hresp, hk⟩ := (hCloseRep i hi1).2 t0 c hi hc
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk⟩
      · exact False.elim ((hclose_tail i (by omega)).2 t0 c hi hc)
  -- 22. UrgentReportOk
  · intro i x m hi hre hact
    dsimp only
    intro hest hfin uOff hu hu_lt hup
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (cwr_ne_received t x m)
    obtain ⟨hre_eq, hre_lt⟩ := reactionEnd_snoc_reaction_lt hlti hreact hre
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hfin hu hu_lt hup ⊢
    obtain ⟨k, t0, n, hik, hkre, hk, hn⟩ := hUrgRep i x m hi' hre_lt hact hest hfin uOff hu hu_lt hup
    exact ⟨k, t0, n, hik, by rw [hre_eq]; exact hkre, by rw [getElem?_snoc_lt (by omega)]; exact hk, hn⟩
  -- 23. SendUrgentOk
  · unfold SendUrgentOk; rw [forall_snoc]; exact ⟨hSendUrg, trivial⟩
  -- 24. WindowUpdateBackedOk
  · intro i x m hi
    dsimp only
    intro hba hwu hall j t0 n hji hj hack hnsyn hnrst hmid
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (cwr_ne_sent t x m)
    rw [getElem?_snoc_lt (by omega)] at hj
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hba hwu hall ⊢
    rw [take_snoc_of_le (by omega)]
    have hmid' : ∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
        !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) := by
      intro k hk1 hk2 y o hk
      exact hmid k hk1 hk2 y o (by rw [getElem?_snoc_lt (by omega)]; exact hk)
    exact hWndUpd i x m hi' hba hwu hall j t0 n hji hj hack hnsyn hnrst hmid'
  -- 25. UserCallsStateOk
  · unfold UserCallsStateOk; rw [forall_snoc]; exact ⟨hUserState, trivial⟩
  -- 26. OpenOk
  · refine ⟨?_, ?_⟩
    · intro i t0 c hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (cwr_ne_user t t0 c)
      obtain ⟨ha, hb, hc⟩ := hOpen.1 i t0 c hi'
      refine ⟨?_, ?_, hc⟩
      · intro l hl
        obtain ⟨hnl, hs, hr⟩ := ha l hl
        refine ⟨hnl, ?_, ?_⟩
        · intro x m hmem
          rcases List.mem_append.mp hmem with hmem | hmem
          · exact hs x m hmem
          · simp only [List.mem_singleton] at hmem
            exact absurd hmem.symm (cwr_ne_sent t x m)
        · intro x m hmem
          rcases List.mem_append.mp hmem with hmem | hmem
          · exact hr x m hmem
          · simp only [List.mem_singleton] at hmem
            exact absurd hmem.symm (cwr_ne_received t x m)
      · intro b r hc0 hb0 hrem j x m hij hj hsyn hnosyn
        obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (cwr_ne_sent t x m)
        have hnosyn' : ∀ k, i < k → k < j → ∀ y n, tr[k]? = some (.sent y n) →
            y.seg.header.flags.syn = false := by
          intro k hk1 hk2 y n hk
          exact hnosyn k hk1 hk2 y n (by rw [getElem?_snoc_lt (by omega)]; exact hk)
        obtain ⟨k, s, addr, hk1, hk2, hk, haddr⟩ := hb b r hc0 hb0 hrem j x m hij hj' hsyn hnosyn'
        exact ⟨k, s, addr, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk,
          fun n hn => haddr n (by rw [getElem?_snoc_lt hltj] at hn; exact hn)⟩
    · intro i t0 c err hi l b r hc0 hinv j x m hij hj hsyn
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (cwr_ne_sent t x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      obtain ⟨k, t', l', b', r', hkj, hk⟩ := hOpen.2 i t0 c err hi l b r hc0 hinv j x m hij hj' hsyn
      exact ⟨k, t', l', b', r', hkj, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
  -- 27. PushOk
  · unfold PushOk; intro hpf; rw [forall_snoc]; exact ⟨hPush hpf, trivial⟩
  -- 28. IcmpOk
  · refine ⟨?_, ?_⟩
    · intro i t0 c hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (cwr_ne_report t t0 (.icmp false 4 c))
      exact hIcmp.1 i t0 c hi'
    · intro i t0 ic hi _
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (cwr_ne_icmp t t0 ic)
      refine ⟨?_, ?_⟩
      · intro hsoft hfl hrep
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hfl hrep
        by_cases hi1 : i + 1 < tr.length
        · obtain ⟨t', ht'⟩ := (hIcmp.2 i t0 ic hi' hi1).1 hsoft hfl hrep
          exact ⟨t', by rw [getElem?_snoc_lt hi1]; exact ht'⟩
        · exact False.elim (hicmp_tail i t0 ic (by omega) hi' hsoft hfl hrep)
      · intro hsoft k hik hmid
        by_cases hltk : k < tr.length
        · have hi1 : i + 1 < tr.length := by omega
          have hmid' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) := by
            intro j hj1 hj2
            obtain ⟨t', r, hj⟩ := hmid j hj1 hj2
            rw [getElem?_snoc_lt (by omega)] at hj
            exact ⟨t', r, hj⟩
          have hs := (hIcmp.2 i t0 ic hi' hi1).2 hsoft k hik hmid'
          refine ⟨fun x m hk hact => ?_, fun t' hk => ?_⟩
          · rw [getElem?_snoc_lt hltk] at hk
            rw [take_snoc_of_le (Nat.le_of_lt hltk)]
            exact hs.1 x m hk hact
          · rw [getElem?_snoc_lt hltk] at hk
            exact hs.2 t' hk
        · by_cases heqk : k = tr.length
          · subst heqk
            refine ⟨fun x m hk _ => by simp [e] at hk, fun t' hk => by simp [e] at hk⟩
          · have hge : (tr ++ [e]).length ≤ k := by simp; omega
            refine ⟨fun x m hk _ => (by rw [List.getElem?_eq_none hge] at hk; cases hk),
              fun t' hk => (by rw [List.getElem?_eq_none hge] at hk; cases hk)⟩
  -- 29. IpFieldsOk
  · unfold IpFieldsOk; rw [forall_snoc]; exact ⟨hIpFields, trivial⟩
  -- 30. LossRecoveryOk
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i t0 y hi hre hep
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (cwr_ne_loss t t0 y)
      obtain ⟨hre_eq, hre_lt⟩ := reactionEnd_snoc_reaction_lt hlti hreact hre
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hep ⊢
      obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := hLossRec.1 i t0 y hi' hre_lt hep
      exact ⟨k, t', c, hik, by rw [hre_eq]; exact hkre, by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
    · intro i j s n x m ep hij hi hj hss hep hocc
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (cwr_ne_received t x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss hep
      rw [take_snoc_of_le (Nat.le_of_lt hltj), take_snoc_of_le (by omega)] at hocc
      rw [List.length_append, List.length_singleton]
      refine Nat.le_trans (Nat.le_of_eq ?_) (hLossRec.2.1 i j s n x m ep hij hi hj' hss hep hocc)
      congr 1
      rw [range_filter_snoc_lt tr.length _ (j - 1) (by omega) (fun k hk => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hk; omega)]
      apply List.filter_congr
      intro k hk; rw [List.mem_range] at hk
      rw [getElem?_snoc_lt hk, take_snoc_of_le (Nat.le_of_lt hk),
        take_snoc_of_le (Nat.le_of_lt hlti)]
    · intro i x m hi hrep hre
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (cwr_ne_received t x m)
      obtain ⟨hre_eq, hre_lt⟩ := reactionEnd_snoc_reaction_lt hlti hreact hre
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
      obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := hLossRec.2.2.1 i x m hi' hrep hre_lt
      exact ⟨k, t', c, hik, by rw [hre_eq]; exact hkre, by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
    · intro i x m hi hrep k t0 c hrek hk hcub hmid pc hpc
      obtain ⟨hltk, hk'⟩ := lt_length_of_getElem?_snoc_ne hk (cwr_ne_cong t t0 c)
      have hlti : i < tr.length := by have := reactionEnd_gt (tr ++ [Entry.wire (.cwndReduced t)]) i; omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
      rw [take_snoc_of_le (Nat.le_of_lt hltk)] at hcub hpc
      have hre_mono : reactionEnd tr i ≤ k :=
        Nat.le_trans (reactionEnd_mono_reaction hlti hreact) hrek
      have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
          (match e' with
           | .lossDetected _ _ | .timerExpired _ => False
           | .congestion _ c' =>
               reactionEnd tr i ≤ j →
               ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
           | _ => True) := by
        intro j hj1 hj2 e' hj
        have hm := hmid j hj1 hj2 e' (by rw [getElem?_snoc_lt (by omega)]; exact hj)
        cases e' with
        | congestion t' c' =>
          intro hle pc' hpc'
          have hre_i_eq : reactionEnd (tr ++ [e]) i = reactionEnd tr i :=
            reactionEnd_snoc_reaction_of_lt hlti (by omega)
          exact hm (by rw [hre_i_eq]; exact hle) pc' (by rw [take_snoc_of_le (by omega)]; exact hpc')
        | _ => exact hm
      exact hLossRec.2.2.2.1 i x m hi hrep k t0 c hre_mono hk' hcub hmid' pc hpc
    · intro i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hocc
      dsimp only
      intro hmid
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (cwr_ne_received t x' m')
      have hlti : i < tr.length := by omega
      have hlti' : i' < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [getElem?_snoc_lt hlti'] at hi'
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
      rw [take_snoc_of_le (Nat.le_of_lt hlti')] at hss
      rw [take_snoc_of_le (Nat.le_of_lt hltj), take_snoc_of_le (by omega)] at hocc
      rcases reactionEnd_snoc_reaction_eq_or_end hltj hreact with ⟨hre_lt, hre_eq⟩ | ⟨hre_end, hre_succ⟩
      · have hre_pos : 0 < reactionEnd tr j := Nat.lt_of_le_of_lt (Nat.zero_le _) (reactionEnd_gt tr j)
        have hhi_lt : reactionEnd tr j - 1 < tr.length := by omega
        rw [hre_eq] at hmid ⊢
        have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ k →
                 ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro k hk1 hk2 e' hk
          have hm := hmid k hk1 hk2 e' (by rw [getElem?_snoc_lt (by omega)]; exact hk)
          cases e' with
          | congestion t' c' =>
            intro hle pc' hpc'
            have hre_i_eq : reactionEnd (tr ++ [e]) i = reactionEnd tr i :=
              reactionEnd_snoc_reaction_of_lt hlti (by omega)
            exact hm (by rw [hre_i_eq]; exact hle) pc' (by rw [take_snoc_of_le (by omega)]; exact hpc')
          | _ => exact hm
        rw [maxSmssInRange_snoc_of_lt tr e i' (reactionEnd tr j - 1) hhi_lt,
          List.length_append, List.length_singleton]
        have hflt : (List.range (tr.length + 1)).filter (fun k => decide (i' < k ∧ k ≤ reactionEnd tr j - 1)) =
            (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ reactionEnd tr j - 1)) :=
          range_filter_snoc_lt tr.length _ (reactionEnd tr j - 1) hhi_lt (fun k hk => (of_decide_eq_true hk).2)
        rw [hflt]
        refine Nat.le_trans (Nat.le_of_eq ?_)
          (hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj' hocc hmid')
        congr 1
        apply List.map_congr_left
        intro k hk; rw [List.mem_filter] at hk
        have hkle : k ≤ reactionEnd tr j - 1 := (of_decide_eq_true hk.2).2
        rw [getElem?_snoc_lt (by omega), take_snoc_of_le (by omega)]
      · rw [hre_succ] at hmid ⊢
        have hsub : tr.length + 1 - 1 = tr.length := by omega
        rw [hsub] at hmid ⊢
        have hmid' : ∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ k →
                 ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro k hk1 hk2 e' hk
          have hm := hmid k hk1 (Nat.le_of_lt hk2) e' (by rw [getElem?_snoc_lt hk2]; exact hk)
          cases e' with
          | congestion t' c' =>
            intro hle pc' hpc'
            have hre_i_eq : reactionEnd (tr ++ [e]) i = reactionEnd tr i :=
              reactionEnd_snoc_reaction_of_lt hlti (by omega)
            exact hm (by rw [hre_i_eq]; exact hle) pc' (by rw [take_snoc_of_le (Nat.le_of_lt hk2)]; exact hpc')
          | _ => exact hm
        rw [List.length_append, List.length_singleton]
        have hbase := hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj' hocc
          (fun k hk1 hk2 e' hk => by rw [hre_end] at hk2; exact hmid' k hk1 (by omega) e' hk)
        rw [hre_end] at hbase
        have hmax_eq : maxSmssInRange (tr ++ [e]) i' tr.length = maxSmssInRange tr i' (tr.length - 1) := by
          unfold maxSmssInRange
          rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append, List.filterMap_append]
          simp only [List.filter_cons, List.filter_nil, hlti', Nat.le_refl, and_self, decide_true,
            ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, List.append_nil, e]
          congr 1
          have hflt_eq : (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length)) =
              (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length - 1)) := by
            apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
            have h1 : k ≤ tr.length := Nat.le_of_lt hk
            have h2 : k ≤ tr.length - 1 := by omega
            simp [h1, h2]
          rw [hflt_eq]
          apply List.filterMap_congr; intro k hk; rw [List.mem_filter, List.mem_range] at hk
          rw [getElem?_snoc_lt hk.1]
        rw [hmax_eq]
        refine Nat.le_trans (Nat.le_of_eq ?_) hbase
        rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
        simp only [List.filter_cons, List.filter_nil, hlti', Nat.le_refl, and_self, decide_true,
          ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Nat.add_zero, e]
        have hflt_eq : (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length)) =
            (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length - 1)) := by
          apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
          have h1 : k ≤ tr.length := Nat.le_of_lt hk
          have h2 : k ≤ tr.length - 1 := by omega
          simp [h1, h2]
        rw [hflt_eq]; congr 1
        apply List.map_congr_left; intro k hk; rw [List.mem_filter, List.mem_range] at hk
        rw [getElem?_snoc_lt hk.1, take_snoc_of_le (Nat.le_of_lt hk.1)]
    · intro i t0 y hi hre
      dsimp only
      intro hcond
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (cwr_ne_loss t t0 y)
      obtain ⟨hre_eq, hre_lt⟩ := reactionEnd_snoc_reaction_lt hlti hreact hre
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hcond ⊢
      obtain ⟨k, t', c, pc, hik, hkre, hk, hpc, hcw, hss, hcw2, hss2⟩ := hLossRec.2.2.2.2.2.1 i t0 y hi' hre_lt hcond
      exact ⟨k, t', c, pc, hik, by rw [hre_eq]; exact hkre, by rw [getElem?_snoc_lt (by omega)]; exact hk,
        hpc, hcw, hss, hcw2, hss2⟩
    · intro i s n ep r hi hss hep hmin
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (cwr_ne_sent t s n)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss hep hmin
      rw [List.length_append, List.length_singleton]
      refine Nat.le_trans (Nat.le_of_eq ?_) (hLossRec.2.2.2.2.2.2 i s n ep r hi' hss hep hmin)
      congr 1
      rw [List.range_succ, List.filter_append]
      simp only [List.filter_cons, List.filter_nil, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        List.append_nil, e]
      apply List.filter_congr
      intro k hk; rw [List.mem_range] at hk
      rw [getElem?_snoc_lt hk, take_snoc_of_le (Nat.le_of_lt hk)]
  -- 31. LocalAddressOk
  · intro i j x m hij hj
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (cwr_ne_sent t x m)
    have hlti : i < tr.length := by omega
    obtain ⟨hs, hr⟩ := hLocalAddr i j x m hij hj'
    exact ⟨fun w n hi => hs w n (by rw [getElem?_snoc_lt hlti] at hi; exact hi),
      fun w n hi => hr w n (by rw [getElem?_snoc_lt hlti] at hi; exact hi)⟩
  -- 32. ReturnRouteOk
  · intro x m hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact hRetRoute x m hmem
    · simp only [List.mem_singleton] at hmem; exact absurd hmem.symm (cwr_ne_received t x m)
  -- 33-37. SendDataOk .. ReceiveDataOk
  · unfold SendDataOk; rw [forall_snoc]; exact ⟨hSendData, trivial⟩
  · unfold SendAfterCloseOk; rw [forall_snoc]; exact ⟨hSendAfterClose, trivial⟩
  · unfold FinAfterCloseOk; rw [forall_snoc]; exact ⟨hFinAfterClose, trivial⟩
  · unfold AbortCallOk; rw [forall_snoc]; exact ⟨hAbortCall, fun _ => trivial⟩
  · unfold ReceiveDataOk; rw [forall_snoc]; exact ⟨hRecvData, trivial⟩
  -- 38. AbortCloseOk
  · intro i t0 hi
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (cwr_ne_closed t t0 .abort)
    rw [hproj, txs_snoc_cwndReduced, rxs_snoc_cwndReduced, take_snoc_of_le (Nat.le_of_lt hlti)]
    rcases hAbortClose i t0 hi' with
      ⟨j, hji, t', hj⟩ | ⟨j, hji, t', bs, err, hj, hrx, htx, hrxs⟩ |
      ⟨j, hji, t', ic, hj, hh, hfl⟩ | ⟨j, hji, t', hj, hlen⟩ | ⟨j, hji, t', hj⟩ | ⟨j, hji, xr, mr, hj, hab⟩
    · exact Or.inl ⟨j, hji, t', by rw [getElem?_snoc_lt (by omega)]; exact hj⟩
    · exact Or.inr (Or.inl ⟨j, hji, t', bs, err, by rw [getElem?_snoc_lt (by omega)]; exact hj, hrx, htx, hrxs⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hji, t', ic, by rw [getElem?_snoc_lt (by omega)]; exact hj, hh,
        by rw [take_snoc_of_le (by omega)]; exact hfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, t', by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hlen⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, t', by rw [getElem?_snoc_lt (by omega)]; exact hj⟩))))
    · have hjl := TcpProtoSpec.lt_of_inResponse hji
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,
        by rw [TcpProtoSpec.inResponse_append _ _ j i (by omega)]; exact hji, xr, mr, by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hab⟩))))
  -- 39. RefusedOk
  · unfold RefusedOk; rw [forall_snoc]; exact ⟨hRefused, trivial⟩
  -- 40. CloseCallOk
  · refine ⟨?_, ?_⟩
    · intro i t0 hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (cwr_ne_closed t t0 .userClose)
      obtain ⟨j, t', hij, hj, hlive⟩ := hCloseCall.1 i t0 hi'
      exact ⟨j, t', hij, by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hlive⟩
    · intro i t0 hi hlive hph
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (cwr_ne_user t t0 .close)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hlive hph ⊢
      obtain ⟨hi1, hi2⟩ := hcloseCall_tail i t0 hi' hlive hph
      obtain ⟨ha, hb⟩ := hCloseCall.2 i t0 hi' hlive hph
      refine ⟨fun _ => ?_, fun hq _ => ?_⟩
      · obtain ⟨k, t', hresp, hk⟩ := ha hi1
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk⟩
      · obtain ⟨k, t', hresp, hk⟩ := hb hq (hi2 hq)
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk⟩
  -- 41. LossDetectedOk
  · unfold LossDetectedOk; rw [forall_snoc]; exact ⟨hLossDet, trivial⟩
  -- 42. SynRequiresOpenOk
  · unfold SynRequiresOpenOk; rw [forall_snoc]; exact ⟨hSynReq, trivial⟩
  -- 43. UserTimeoutOk
  · refine ⟨?_, ?_⟩
    · intro i t0 hi hexp
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (cwr_ne_timer t t0)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hexp
      have hi2 := huserTo_tail i t0 hi' hexp
      obtain ⟨ha, hb⟩ := hUserTimeout.1 i t0 hi' hexp
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · obtain ⟨k, t', hresp, hk, hnos⟩ := ha (by omega)
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        refine ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk, fun j hj1 hj2 x m hj => ?_⟩
        rw [getElem?_snoc_lt (by omega)] at hj
        exact hnos j hj1 hj2 x m hj
      · obtain ⟨k, t', hresp, hk⟩ := hb hi2
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk⟩
    · intro i t0 hi hexp _
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (cwr_ne_closed t t0 .timeout)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hexp
      by_cases hi1 : i + 1 < tr.length
      · obtain ⟨k, t', hk, hresp⟩ := hUserTimeout.2 i t0 hi' hexp hi1
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        refine ⟨k, t', by rw [getElem?_snoc_lt hltk]; exact hk, ?_⟩
        rcases hresp with hri | ⟨j, te, hji, hj, hr1, hr2⟩
        · exact Or.inl (by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hri)
        · exact Or.inr ⟨j, te, hji, by rw [getElem?_snoc_lt (by omega)]; exact hj,
            by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hr1,
            by rw [inResponse_snoc_of_le tr e j k (Nat.le_of_lt hltk)]; exact hr2⟩
      · exact False.elim (huserTo_close_tail i t0 (by omega) hi' hexp)
  -- 44. ReportSoundOk
  · intro i t0 r hi
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (cwr_ne_report t t0 r)
    have hsound := hRepSound i t0 r hi'
    cases r with
    | closedNormally =>
      obtain ⟨j, tc, c, hresp, hj, hc⟩ := hsound
      have hji := lt_of_inResponse hresp
      exact ⟨j, tc, c, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
        by rw [getElem?_snoc_lt (by omega)]; exact hj, hc⟩
    | aborted =>
      rcases hsound with ⟨j, x, m, hresp, hj, hact⟩ | ⟨j, tc, hresp, hj⟩ | ⟨j, tc, hresp, hj⟩ |
        ⟨j, tu, hresp, hj⟩ | ⟨j, trc, hresp, hj⟩
      · have hji := lt_of_inResponse hresp
        exact Or.inl ⟨j, x, m, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj, hact⟩
      · have hji := lt_of_inResponse hresp
        exact Or.inr (Or.inl ⟨j, tc, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj⟩)
      · have hji := lt_of_inResponse hresp
        exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj⟩))
      · have hji := lt_of_inResponse hresp
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj⟩)))
      · have hji := lt_of_inResponse hresp
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj⟩)))
    | refused =>
      obtain ⟨j, x, m, hresp, hj, hact, hph⟩ := hsound
      have hji := lt_of_inResponse hresp
      exact ⟨j, x, m, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
        by rw [getElem?_snoc_lt (by omega)]; exact hj, hact,
        by rw [take_snoc_of_le (by omega)]; exact hph⟩
    | closing =>
      obtain ⟨j, tu, hresp, hj, hph, hq⟩ := hsound
      have hji := lt_of_inResponse hresp
      exact ⟨j, tu, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
        by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hph,
        by rw [take_snoc_of_le (by omega)]; exact hq⟩
    | urgent n =>
      obtain ⟨j, x, m, hji, hire, hj, hact, hest, hfin, uOff, hu, hlt, hup, hn⟩ := hsound
      exact ⟨j, x, m, hji,
        Nat.lt_of_lt_of_le hire (reactionEnd_mono_reaction (by omega) hreact),
        by rw [getElem?_snoc_lt (by omega)]; exact hj, hact,
        by rw [take_snoc_of_le (by omega)]; exact hest,
        by rw [take_snoc_of_le (by omega)]; exact hfin,
        uOff, by rw [take_snoc_of_le (by omega)]; exact hu,
        by rw [take_snoc_of_le (by omega)]; exact hlt,
        by rw [take_snoc_of_le (by omega)]; exact hup,
        by rw [take_snoc_of_le (by omega)]; exact hn⟩
    | icmp ipv6 typ code =>
      obtain ⟨j, ti, ic, hresp, hj, h1, h2, h3, h4, h5⟩ := hsound
      have hji := lt_of_inResponse hresp
      exact ⟨j, ti, ic, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
        by rw [getElem?_snoc_lt (by omega)]; exact hj, h1, h2, h3, h4,
        by rw [take_snoc_of_le (by omega)]; exact h5⟩
    | excessiveRetransmission =>
      rw [take_snoc_of_le (Nat.le_of_lt hlti)]
      exact hsound
    | userTimeout =>
      rcases hsound with ⟨j, te, hresp, hj, hexp⟩ | ⟨j, tc, hresp, hj, hexp⟩
      · have hji := lt_of_inResponse hresp
        exact Or.inl ⟨j, te, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj,
          by rw [take_snoc_of_le (by omega)]; exact hexp⟩
      · have hji := lt_of_inResponse hresp
        exact Or.inr ⟨j, tc, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj,
          by rw [take_snoc_of_le (by omega)]; exact hexp⟩

  · exact timestampOfferOk_snoc (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) hTsOffer

private theorem listens_snoc_cwndReduced (l : List (Ev Message)) (t : Nat) :
    listens (l ++ [.entry (.wire (.cwndReduced t))]) = listens l := by
  unfold listens
  rw [entries_snoc_entry]
  unfold lastCall
  simp

private theorem stateOf_append_last_snoc_cwndReduced_end (init : List (Inc Message))
    (last : Inc Message) (t : Nat) (aw : Option (Lookup.Awaits Address)) :
    let n := (init.map fun c => c.own).flatten.length + last.own.length
    stateOf (init ++ [{ last with own := last.own ++ [.entry (.wire (.cwndReduced t))] }]) (n + 1) aw =
    stateOf (init ++ [last]) n aw := by
  intro n
  have h1 := current_append_last_snoc_end init last (.entry (.wire (.cwndReduced t)))
  have h2 := current_append_last_at_end_lh init last
  unfold stateOf
  rw [h1, h2]
  have hproj : proj (entries (last.carried ++ (last.own ++ [.entry (.wire (.cwndReduced t))]))) =
      proj (entries (last.carried ++ last.own)) ++ [.cwndReduced t] := by
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_cwndReduced]
  have hlis : listens (last.carried ++ (last.own ++ [.entry (.wire (.cwndReduced t))])) =
      listens (last.carried ++ last.own) := by
    rw [← List.append_assoc]; exact listens_snoc_cwndReduced _ t
  have hact : activeOpen (last.carried ++ (last.own ++ [.entry (.wire (.cwndReduced t))])) =
      activeOpen (last.carried ++ last.own) := by
    rw [← List.append_assoc]; unfold activeOpen; rw [entries_snoc_entry]; unfold lastCall; simp
  simp only [hproj, hlis, hact, ended_snoc_cwndReduced, phase_snoc_cwndReduced]

private theorem incReopens_snoc_last_cwndReduced {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {init : List (Inc Message)} {last : Inc Message} {t : Nat}
    (hre : IncReopens cfgOf secret tolPpm (init ++ [last]))
    (hreopen : ∀ prev, init.getLast? = some prev → last.start = .reopened →
      ∀ net, network prev.pair = some net →
        ReopenOkUntimed cfgOf secret net tolPpm prev.agreed prev.proto last.agreed
          (last.proto ++ [.cwndReduced t]) [])
    (hresumed : ∀ pre prev, init.drop (init.length - 2) = [pre, prev] →
      prev.start = .reopened → last.start.isResumed = true →
      ∀ net, network pre.pair = some net →
        ReopenOkUntimed cfgOf secret net tolPpm pre.agreed pre.proto prev.agreed prev.proto
          (proj (entries last.own) ++ [.cwndReduced t])) :
    IncReopens cfgOf secret tolPpm
      (init ++ [{ last with own := last.own ++ [.entry (.wire (.cwndReduced t))] }]) := by
  have hproto : ({ last with own := last.own ++ [.entry (.wire (.cwndReduced t))] } : Inc Message).proto =
      last.proto ++ [.cwndReduced t] := by
    show proj (entries (last.carried ++ (last.own ++ [.entry (.wire (.cwndReduced t))]))) =
      proj (entries (last.carried ++ last.own)) ++ [.cwndReduced t]
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_cwndReduced]
  induction init with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hre ⊢
      refine ⟨fun hs net hnet => ?_, trivial⟩
      simpa only [hproto, resumedOwn, entries, proj, List.map_nil, List.filterMap_nil] using hreopen a rfl hs net hnet
    | cons b t' =>
      cases t' with
      | nil =>
        simp only [List.cons_append, List.nil_append] at hre ⊢
        refine ⟨fun hs net hnet => ?_, ?_⟩
        · unfold resumedOwn
          simp only [List.map_cons, List.map_nil]
          by_cases hres : last.start.isResumed = true
          · simp only [hres, ↓reduceIte]
            rw [entries_snoc_entry, proj_snoc_cwndReduced]
            exact hresumed a b (by simp) hs hres net hnet
          · have hrf : last.start.isResumed = false := Bool.eq_false_iff.mpr hres
            simp only [hrf, Bool.false_eq_true, ↓reduceIte]
            have := hre.1 hs net hnet
            unfold resumedOwn at this
            simpa only [List.map_cons, List.map_nil, hrf, Bool.false_eq_true, ↓reduceIte] using this
        · exact ih hre.2 (fun prev hp => hreopen prev (by simpa using hp))
            (fun pre prev hdp => by simp at hdp)
      | cons c t'' =>
        simp only [List.cons_append] at hre ⊢
        refine ⟨hre.1, ih hre.2 (fun prev hp => hreopen prev (by simpa using hp))
          (fun pre prev hdp => hresumed pre prev ?_)⟩
        have hlen : (a :: b :: c :: t'').length - 2 = (b :: c :: t'').length - 2 + 1 := by simp
        rw [hlen, List.drop_succ_cons]
        exact hdp

theorem recReads_snoc_last_cwndReduced {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {init : List (Inc Message)} {last : Inc Message}
    {t : Nat}
    (hrec : RecReads cfgOf secret tolPpm cfg tl (init ++ [last]))
    (hend : ended last.proto = false)
    (htime : ∀ x ∈ tl, ∀ tx, x.ev.time = some tx → tx ≤ t)
    (hreopen : ∀ prev, init.getLast? = some prev → last.start = .reopened →
      ∀ net, network prev.pair = some net →
        ReopenOkUntimed cfgOf secret net tolPpm prev.agreed prev.proto last.agreed
          (last.proto ++ [.cwndReduced t]) [])
    (hresumed : ∀ pre prev, init.drop (init.length - 2) = [pre, prev] →
      prev.start = .reopened → last.start.isResumed = true →
      ∀ net, network pre.pair = some net →
        ReopenOkUntimed cfgOf secret net tolPpm pre.agreed pre.proto prev.agreed prev.proto
          (proj (entries last.own) ++ [.cwndReduced t]))
    (hlast_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg last.agreed
        (entries (last.carried ++ last.own) ++ [.wire (.cwndReduced t)]) last.start.isReopened) :
    RecReads cfgOf secret tolPpm cfg (tl ++ [⟨none, none, .entry (.wire (.cwndReduced t))⟩])
      (init ++ [{ last with own := last.own ++ [.entry (.wire (.cwndReduced t))] }]) := by
  let last' : Inc Message := { last with own := last.own ++ [.entry (.wire (.cwndReduced t))] }
  have hproj_eq : last'.proto = last.proto ++ [.cwndReduced t] := by
    show proj (entries (last.carried ++ (last.own ++ [.entry (.wire (.cwndReduced t))]))) =
      proj (entries (last.carried ++ last.own)) ++ [.cwndReduced t]
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_cwndReduced]
  obtain ⟨hfirst, hlink, hpl, hreo, -, hmap, hpw, htags, hoks⟩ := hrec
  have hlen_tl : tl.length = (init.map fun c => c.own).flatten.length + last.own.length := by
    have hm := congrArg List.length hmap
    simp only [List.length_map, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append] at hm
    exact hm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨c0, rest, heq, hst, hcar⟩ := hfirst
    cases init with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨last', [], rfl, hst, hcar⟩
    | cons a tail =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨a, tail ++ [last'], rfl, hst, hcar⟩
  · rw [List.map_append, List.map_singleton] at hlink ⊢
    exact linked_snoc_last_lh hlink rfl rfl rfl
  · exact pairsLinked_snoc_last_lh hpl
  · exact incReopens_snoc_last_cwndReduced hreo hreopen hresumed
  · intro c hc hend'
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hc
    simp only [List.getLast?_singleton, Option.some.injEq] at hc
    subst hc
    rw [hproj_eq, ended_snoc_cwndReduced, hend] at hend'
    cases hend'
  · simp only [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton] at hmap ⊢
    rw [hmap, List.append_assoc]
  · rw [List.map_append, List.map_singleton, List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb ta tb hta htb
    simp only [List.mem_singleton] at hb; subst hb
    simp only [Ev.time, Entry.time, Event.time, Option.some.injEq] at htb; subst htb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact htime x hx ta hta
  · intro k x hx
    by_cases hlt : k < tl.length
    · rw [getElem?_snoc_lt hlt] at hx
      obtain ⟨c, hinc, htok⟩ := htags k x hx
      have hinc_eq := incAt_append_last_snoc init last (.entry (.wire (.cwndReduced t))) k (by omega)
      rw [hinc] at hinc_eq
      by_cases hlt_i : k < (init.map fun d => d.own).flatten.length
      · simp only [hlt_i, ↓reduceIte, Option.map_some] at hinc_eq
        exact ⟨c, hinc_eq, htok⟩
      · simp only [hlt_i, ↓reduceIte, Option.map_some] at hinc_eq
        have hc_eq : c = last := by
          have := incAt_append_last_tail_lh init last k hlt_i (by omega)
          rw [this] at hinc; exact (Option.some.inj hinc).symm
        subst hc_eq
        exact ⟨last', hinc_eq, htok⟩
    · by_cases heq : k = tl.length
      · subst heq
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at hx
        subst hx
        refine ⟨last', ?_, ?_⟩
        · rw [hlen_tl]; exact incAt_append_last_at_end init last (.entry (.wire (.cwndReduced t)))
        · refine ⟨fun _ h => (by cases h), fun h => (by simp [Ev.addressed] at h), ?_⟩
          exact ⟨fun _ _ _ h => (by simp [Ev.ends] at h), trivial⟩
      · have hge : (tl ++ [(⟨none, none, .entry (.wire (.cwndReduced t))⟩ : Tagged Message)]).length ≤ k := by simp; omega
        rw [List.getElem?_eq_none hge] at hx; cases hx
  · intro c hc
    rw [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact hoks c (List.mem_append_left _ hc)
    · obtain ⟨net, hnet, hok, -⟩ := hoks last (List.mem_append_right _ List.mem_cons_self)
      refine ⟨net, hnet, ?_, ?_⟩
      · intro ev hev
        simp only [last', List.mem_append, List.mem_singleton] at hev
        rcases hev with hev | rfl
        · exact hok ev hev
        · trivial
      · simp only [last', Inc.toConn, Conn.log, ← List.append_assoc, entries_snoc_entry]
        exact hlast_ok net hnet

theorem hostReads_snoc_conn_cwndReduced {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {nm : Nat} {init : List (Inc Message)} {last : Inc Message}
    {t : Nat}
    (hhr : HostReads cfgOf secret tolPpm cfg log cs)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (hend : ended last.proto = false)
    (htime : ∀ e0 ∈ log, ∀ te, e0.time = some te → te ≤ t)
    (hreopen : ∀ prev, init.getLast? = some prev → last.start = .reopened →
      ∀ net, network prev.pair = some net →
        ReopenOkUntimed cfgOf secret net tolPpm prev.agreed prev.proto last.agreed
          (last.proto ++ [.cwndReduced t]) [])
    (hresumed : ∀ pre prev, init.drop (init.length - 2) = [pre, prev] →
      prev.start = .reopened → last.start.isResumed = true →
      ∀ net, network pre.pair = some net →
        ReopenOkUntimed cfgOf secret net tolPpm pre.agreed pre.proto prev.agreed prev.proto
          (proj (entries last.own) ++ [.cwndReduced t]))
    (hlast_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg last.agreed
        (entries (last.carried ++ last.own) ++ [.wire (.cwndReduced t)]) last.start.isReopened) :
    let ev : HostEv Message := .conn nm ⟨none, none, .entry (.wire (.cwndReduced t))⟩
    let cs' : Nat → List (Inc Message) := fun n =>
      if n = nm then init ++ [{ last with own := last.own ++ [.entry (.wire (.cwndReduced t))] }]
      else cs n
    HostReads cfgOf secret tolPpm cfg (log ++ [ev]) cs' := by
  intro ev cs'
  obtain ⟨hrecs, hevok, ⟨hopen1, hopen2⟩, huniq, hact, hlistUniq, htoListen, hpw⟩ := hhr
  have hrec_nm := hrecs nm hmem
  rw [hcs_nm] at hrec_nm
  have hsub_len : (subLog nm log).length = (init.map fun c => c.own).flatten.length + last.own.length := by
    have hm := congrArg List.length hrec_nm.2.2.2.2.2.1
    simp only [List.length_map, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append] at hm
    exact hm
  have hsub_le : ∀ i, i ≤ log.length → (subLog nm (log.take i)).length ≤ (subLog nm log).length := by
    intro i hi
    have hsplit : log = log.take i ++ log.drop i := (List.take_append_drop i log).symm
    conv_rhs => rw [hsplit, subLog_append, List.length_append]
    omega
  have hrecAt_le : ∀ i n, i ≤ log.length →
      recordAt cs' ((log ++ [ev]).take i) n = recordAt cs (log.take i) n := by
    intro i n hi
    rw [take_snoc_of_le hi]
    unfold recordAt
    by_cases hn : n = nm
    · subst hn
      simp only [cs', ↓reduceIte]
      rw [hcs_nm]
      exact stateOf_append_last_snoc_le init last (.entry (.wire (.cwndReduced t)))
        (subLog n (log.take i)).length (awaitsAt n (log.take i)) (by have := hsub_le i hi; omega)
    · simp only [cs', hn, ↓reduceIte]
  have htsAt_le : ∀ i n, i ≤ log.length →
      tsForNewAt cs' ((log ++ [ev]).take i) n = tsForNewAt cs (log.take i) n := by
    intro i n hi
    rw [take_snoc_of_le hi]
    unfold tsForNewAt
    by_cases hn : n = nm
    · subst hn
      simp only [cs', ↓reduceIte]
      rw [hcs_nm]
      have hcur := current_append_last_snoc_le init last (.entry (.wire (.cwndReduced t))) (subLog n (log.take i)).length
        (by have := hsub_le i hi; omega)
      dsimp only at hcur
      cases h1 : current (init ++ [{ last with own := last.own ++ [.entry (.wire (.cwndReduced t))] }])
          (subLog n (log.take i)).length with
      | none =>
        cases h2 : current (init ++ [last]) (subLog n (log.take i)).length with
        | none => rfl
        | some q => rw [h1, h2] at hcur; simp at hcur
      | some p =>
        cases h2 : current (init ++ [last]) (subLog n (log.take i)).length with
        | none => rw [h1, h2] at hcur; simp at hcur
        | some q =>
          rw [h1, h2] at hcur
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcur
          obtain ⟨-, ha, hlog⟩ := hcur
          change timestampOfferNow p.1.agreed (entries p.2) =
            timestampOfferNow q.1.agreed (entries q.2)
          rw [ha, hlog]
    · simp only [cs', hn, ↓reduceIte]
  have hrecAt_end : ∀ n, recordAt cs' (log ++ [ev]) n = recordAt cs log n := by
    intro n
    unfold recordAt
    rw [awaitsAt_snoc_nonOpen n nm log ⟨none, none, .entry (.wire (.cwndReduced t))⟩ rfl]
    by_cases hn : n = nm
    · subst hn
      simp only [cs', ↓reduceIte]
      rw [hcs_nm, subLog_append]
      simp only [ev, subLog, ↓reduceIte, List.length_append, List.length_singleton, hsub_len]
      exact stateOf_append_last_snoc_cwndReduced_end init last t (awaitsAt n log)
    · simp only [cs', hn, ↓reduceIte]
      rw [subLog_append]
      have hne : nm ≠ n := Ne.symm hn
      simp only [ev, subLog, hne, ↓reduceIte, List.append_nil]
  have hheld_le : ∀ i, i ≤ log.length → held cs' ((log ++ [ev]).take i) = held cs (log.take i) := by
    intro i hi
    unfold held
    have htk : (log ++ [ev]).take i = log.take i := take_snoc_of_le hi
    have hrec_eq : ∀ n, recordAt cs' (log.take i) n = recordAt cs (log.take i) n := fun n => by
      have h := hrecAt_le i n hi
      rwa [htk] at h
    rw [htk]
    congr 1
    · apply List.flatMap_congr; intro n _; rw [hrec_eq n]
    · apply List.flatMap_congr; intro n _; rw [hrec_eq n]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [names_append] at hn
    simp only [ev, names, List.mem_append, List.mem_singleton] at hn
    by_cases heq : n = nm
    · subst heq
      simp only [cs', ↓reduceIte]
      rw [subLog_append]
      simp only [ev, subLog, ↓reduceIte]
      refine recReads_snoc_last_cwndReduced hrec_nm hend ?_ hreopen hresumed hlast_ok
      intro x hx tx htx
      exact htime (.conn n x) (mem_of_mem_subLog_lh hx) tx htx
    · have hn_log : n ∈ names log := by rcases hn with h | h; exact h; exact absurd h heq
      simp only [cs', heq, ↓reduceIte]
      rw [subLog_append]
      have hne : nm ≠ n := Ne.symm heq
      simp only [ev, subLog, hne, ↓reduceIte, List.append_nil]
      exact hrecs n hn_log
  · intro i e0 hi
    by_cases hlt : i < log.length
    · rw [getElem?_snoc_lt hlt] at hi
      have h0 := hevok i e0 hi
      have hh : held cs' ((log ++ [ev]).take i) = held cs (log.take i) := hheld_le i (Nat.le_of_lt hlt)
      have hholds : ∀ n w, Holds cs' ((log ++ [ev]).take i) n w ↔ Holds cs (log.take i) n w := by
        intro n w; cases w <;> simp [Holds, hrecAt_le i n (Nat.le_of_lt hlt)]
      cases e0 with
      | conn n x =>
        simp only [EvOk] at h0 ⊢
        cases hx : x.ev with
        | entry en =>
          cases en with
          | received r m =>
            cases hp : x.pair with
            | none => simp only [hx, hp]
            | some p =>
              simp only [hx, hp] at h0 ⊢
              obtain ⟨w, hd, hho, hl⟩ := h0
              exact ⟨w, by rw [hh]; exact hd, (hholds n w).mpr hho,
                by rw [htsAt_le i n (Nat.le_of_lt hlt)]; exact hl⟩
          | icmp t0 ic =>
            simp only [hx] at h0 ⊢
            obtain ⟨p, h1, h2, hho, h3⟩ := h0
            exact ⟨p, h1, h2, (hholds n (.tcb p)).mpr hho, h3⟩
          | _ => simp only [hx]
        | dropped t0 s err =>
          cases hp : x.pair with
          | none => simp only [hx, hp]
          | some p =>
            simp only [hx, hp] at h0 ⊢
            exact (hholds n (.tcb p)).mpr h0
        | reset t0 s err =>
          cases hp : x.pair with
          | none => simp only [hx, hp]
          | some p =>
            simp only [hx, hp] at h0 ⊢
            exact (hholds n (.tcb p)).mpr h0
      | closed t0 a rep => simp only [EvOk] at h0 ⊢; rw [hh]; exact h0
      | listen t0 n a rep =>
        simp only [EvOk] at h0 ⊢
        obtain ⟨ha, hb, hc, l, hd, hho, hl⟩ := h0
        exact ⟨ha, hb, hc, l, by rw [hh]; exact hd, (hholds n (.listen l)).mpr hho,
          by rw [htsAt_le i n (Nat.le_of_lt hlt)]; exact hl⟩
      | ignored t0 a => simp only [EvOk] at h0 ⊢; rw [hh]; exact h0
      | discarded t0 src dst s err => exact h0
      | refused t0 l la why => exact h0
    · by_cases heq : i = log.length
      · subst heq; simp at hi; subst hi; trivial
      · have : (log ++ [ev]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
  · intro i n x hi hpass j hji x' hj
    by_cases hlt : i < log.length
    · rw [getElem?_snoc_lt hlt] at hi
      rw [getElem?_snoc_lt (by omega)] at hj
      exact hopen1 i n x hi hpass j hji x' hj
    · by_cases heq : i = log.length
      · subst heq; simp at hi; dsimp only [ev] at hi; cases hi
        obtain ⟨t0, la, h0⟩ := hpass; cases h0
      · have : (log ++ [ev]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
  · intro i t0 l la hi
    have hlt : i < log.length := by
      by_contra hge
      by_cases heq : i = log.length
      · subst heq; simp at hi
      · have : (log ++ [ev]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
    rw [getElem?_snoc_lt hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)]
    obtain ⟨n, hn, c, evs, hcur, hend', hp1, hp2, hdisj⟩ := hopen2 i t0 l la hi
    by_cases heqn : n = nm
    · subst heqn
      have hcur_eq := current_append_last_snoc_le init last (.entry (.wire (.cwndReduced t)))
        (subLog n (log.take i)).length (by have := hsub_le i (Nat.le_of_lt hlt); omega)
      dsimp only at hcur_eq
      rw [hcs_nm] at hcur; rw [hcur] at hcur_eq
      cases hcur' : current (init ++ [{ last with own := last.own ++ [.entry (.wire (.cwndReduced t))] }])
          (subLog n (log.take i)).length with
      | none => rw [hcur'] at hcur_eq; simp at hcur_eq
      | some p =>
        rw [hcur'] at hcur_eq
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcur_eq
        rcases hcur_eq with ⟨hp_eq, ha_eq, hevs_eq⟩
        refine ⟨n, hn, p.1, p.2, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [cs', ↓reduceIte]; exact hcur'
        · rw [hevs_eq]; exact hend'
        · rw [ha_eq, hevs_eq]; exact hp1
        · rw [ha_eq, hevs_eq]; exact hp2
        · rw [ha_eq, hevs_eq, hp_eq]; exact hdisj
    · exact ⟨n, hn, c, evs, by simp only [cs', heqn, ↓reduceIte]; exact hcur, hend', hp1, hp2, hdisj⟩
  · intro i n1 n2 p hne h1 h2
    by_cases hi : i ≤ log.length
    · rw [hrecAt_le i n1 hi] at h1; rw [hrecAt_le i n2 hi] at h2
      exact huniq i n1 n2 p hne h1 h2
    · have hge : (log ++ [ev]).length ≤ i := by simp; omega
      rw [List.take_of_length_le hge, hrecAt_end n1] at h1
      rw [List.take_of_length_le hge, hrecAt_end n2] at h2
      have h1' : p ∈ (recordAt cs (log.take log.length) n1).tcbs := by simpa [List.take_length] using h1
      have h2' : p ∈ (recordAt cs (log.take log.length) n2).tcbs := by simpa [List.take_length] using h2
      exact huniq log.length n1 n2 p hne h1' h2'
  · intro i n x t0 l b r p hi hx hp n' hne
    by_cases hlt : i < log.length
    · rw [getElem?_snoc_lt hlt] at hi
      rw [hrecAt_le i n' (Nat.le_of_lt hlt)]
      apply hact i n x t0 l b r p hi hx _ n' hne
      rcases hp with hp | ⟨c, hinc, hcp⟩
      · exact Or.inl hp
      · rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hinc
        by_cases heqn : n = nm
        · subst heqn
          simp only [cs', ↓reduceIte] at hinc
          have hsub_lt : (subLog n (log.take i)).length < (subLog n log).length := by
            have hsplit : log = log.take i ++ log[i]'(hlt) :: log.drop (i + 1) := by
              conv_lhs => rw [← List.take_append_drop i log]
              congr 1; exact (List.getElem_cons_drop hlt).symm
            have hhi : log[i]'(hlt) = HostEv.conn n x := by
              have := List.getElem?_eq_getElem hlt; rw [hi] at this; exact (Option.some.inj this).symm
            conv_rhs => rw [hsplit, hhi, subLog_append]
            simp [subLog]
          have hinc_eq := incAt_append_last_snoc init last (.entry (.wire (.cwndReduced t)))
            (subLog n (log.take i)).length (by omega)
          rw [hinc] at hinc_eq
          cases hinc0 : incAt (init ++ [last]) (subLog n (log.take i)).length with
          | none => rw [hinc0] at hinc_eq; simp at hinc_eq
          | some c0 =>
            rw [hinc0] at hinc_eq
            simp only [Option.map_some, Option.some.injEq] at hinc_eq
            refine Or.inr ⟨c0, by rw [hcs_nm]; exact hinc0, ?_⟩
            by_cases hlt_i : (subLog n (log.take i)).length < (init.map fun d => d.own).flatten.length
            · simp only [hlt_i, ↓reduceIte] at hinc_eq; rw [← hinc_eq]; exact hcp
            · simp only [hlt_i, ↓reduceIte] at hinc_eq
              have hc0_eq : c0 = last := by
                have := incAt_append_last_tail_lh init last (subLog n (log.take i)).length hlt_i (by omega)
                rw [this] at hinc0; exact (Option.some.inj hinc0).symm
              rw [hc0_eq]; rw [hinc_eq] at hcp; exact hcp
        · simp only [cs', heqn, ↓reduceIte] at hinc
          exact Or.inr ⟨c, hinc, hcp⟩
    · by_cases heq : i = log.length
      · subst heq; simp at hi; dsimp only [ev] at hi; cases hi; cases hx
      · have : (log ++ [ev]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
  · intro i n1 n2 aw1 aw2 hne h1 h2
    by_cases hi : i ≤ log.length
    · rw [hrecAt_le i n1 hi] at h1
      rw [hrecAt_le i n2 hi] at h2
      exact hlistUniq i n1 n2 aw1 aw2 hne h1 h2
    · have hge : (log ++ [ev]).length ≤ i := by simp; omega
      rw [List.take_of_length_le hge, hrecAt_end n1] at h1
      rw [List.take_of_length_le hge, hrecAt_end n2] at h2
      have h1' : aw1 ∈ (recordAt cs (log.take log.length) n1).listening := by
        simpa [List.take_length] using h1
      have h2' : aw2 ∈ (recordAt cs (log.take log.length) n2).listening := by
        simpa [List.take_length] using h2
      exact hlistUniq log.length n1 n2 aw1 aw2 hne h1' h2'
  · intro n hn idx c hget hend hns
    have hn_log : n ∈ names log := by
      rw [names_append] at hn
      simp only [ev, names, List.mem_append, List.mem_singleton] at hn
      rcases hn with h | rfl
      · exact h
      · exact hmem
    have hrec_n := hrecs n hn_log
    have hblocked_eq : ∀ (k : Nat), 1 ≤ k → k ≤ (subLog n log).length →
        ((∃ aw, awaitsAt n (hostPrefixAt n (log ++ [ev]) k) = some aw ∧
          otherListenerAt cs' (hostPrefixAt n (log ++ [ev]) k) n aw) ↔
        (∃ aw, awaitsAt n (hostPrefixAt n log k) = some aw ∧
          otherListenerAt cs (hostPrefixAt n log k) n aw)) := by
      intro k hk1 hkle
      rw [hostPrefixAt_append_left n log [ev] k hk1 hkle]
      obtain ⟨m, hm, htk⟩ := hostPrefixAt_eq_take n log k
      have hrec_m : ∀ n', recordAt cs' (log.take m) n' = recordAt cs (log.take m) n' := fun n' => by
        have h := hrecAt_le m n' hm
        rwa [take_snoc_of_le hm] at h
      rw [htk]
      constructor
      · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
        exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [← hrec_m nm'], hov⟩
      · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
        exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [hrec_m nm'], hov⟩
    by_cases heqn : n = nm
    · subst heqn
      simp only [cs', ↓reduceIte] at hget ⊢
      by_cases hidx : idx < init.length
      · have hget_old : (cs n)[idx]? = some c := by
          rw [hcs_nm, List.getElem?_append_left hidx]
          rwa [List.getElem?_append_left hidx] at hget
        have htake_eq : (init ++ [{ last with own := last.own ++ [Ev.entry (.wire (.cwndReduced t))] }]).take (idx + 1) =
            (cs n).take (idx + 1) := by
          rw [hcs_nm, List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
        have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 :=
          foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget_old hend
        have hkle : ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 ≤ (subLog n log).length := by
          rw [foldl_own_length_eq, Nat.zero_add, hsub_len, hcs_nm,
            List.take_append_of_le_length (by omega)]
          have : ((init.take (idx + 1)).map fun x => x.own).flatten.length ≤
              (init.map fun x => x.own).flatten.length := by
            conv_rhs => rw [← List.take_append_drop (idx + 1) init]
            simp only [List.map_append, List.flatten_append, List.length_append]
            omega
          omega
        have h0 := htoListen n hn_log idx c hget_old hend hns
        have hbe := hblocked_eq _ hk1 hkle
        rw [htake_eq]
        by_cases hnext_lt : idx + 1 < init.length
        · have h1 : (init ++ [{ last with own := last.own ++ [.entry (.wire (.cwndReduced t))] }])[idx + 1]? = (cs n)[idx + 1]? := by
            rw [hcs_nm, List.getElem?_append_left hnext_lt, List.getElem?_append_left hnext_lt]
          rw [h1]
          cases h2 : (cs n)[idx + 1]? with
          | none => rw [h2] at h0; exact hbe.mpr h0
          | some d =>
            rw [h2] at h0
            exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
        · have hidx_eq : idx + 1 = init.length := by omega
          have h1 : (init ++ [{ last with own := last.own ++ [.entry (.wire (.cwndReduced t))] }])[idx + 1]? =
              some { last with own := last.own ++ [.entry (.wire (.cwndReduced t))] } := by
            rw [hidx_eq, List.getElem?_append_right (le_refl _)]; simp
          have h2 : (cs n)[idx + 1]? = some last := by
            rw [hcs_nm, hidx_eq, List.getElem?_append_right (le_refl _)]; simp
          rw [h1]; rw [h2] at h0
          exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
      · have hidx_eq : idx = init.length := by
          have hlt := (List.getElem?_eq_some_iff.mp hget).1
          simp only [List.length_append, List.length_singleton] at hlt
          omega
        subst hidx_eq
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hget
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        have hproto_eq : ({ last with own := last.own ++ [Ev.entry (.wire (.cwndReduced t))] } : Inc Message).toConn.proto =
            last.proto ++ [.cwndReduced t] := by
          show proj (entries (last.carried ++ (last.own ++ [.entry (.wire (.cwndReduced t))]))) =
            last.proto ++ [.cwndReduced t]
          rw [← List.append_assoc, entries_snoc_entry, proj_snoc_cwndReduced]
          rfl
        unfold nextStart at hns
        rw [hproto_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hns
        simp only [List.getLast?_singleton] at hns
        cases hns
    · simp only [cs', heqn, ↓reduceIte] at hget ⊢
      have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 :=
        foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget hend
      have hkle : ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 ≤ (subLog n log).length := by
        rw [foldl_own_length_eq, Nat.zero_add]
        have hm := congrArg List.length hrec_n.2.2.2.2.2.1
        simp only [List.length_map] at hm
        rw [hm]
        conv_rhs => rw [← List.take_append_drop (idx + 1) (cs n)]
        simp only [List.map_append, List.flatten_append, List.length_append]
        omega
      have h0 := htoListen n hn_log idx c hget hend hns
      have hbe := hblocked_eq _ hk1 hkle
      cases h2 : (cs n)[idx + 1]? with
      | none => rw [h2] at h0; exact hbe.mpr h0
      | some d =>
        rw [h2] at h0
        exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
  · rw [List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb ta tb hta htb
    simp only [List.mem_singleton] at hb; subst hb
    simp only [ev, HostEv.time, Ev.time, Entry.time, Event.time, Option.some.injEq] at htb; subst htb
    exact htime a ha ta hta

#print axioms recReads_snoc_last_lossDetected
#print axioms hostReads_snoc_conn_lossDetected

#print axioms endpointTraceUntimed_snoc_cwndReduced
#print axioms recReads_snoc_last_cwndReduced
#print axioms hostReads_snoc_conn_cwndReduced

end TcpLayerTopDataRfcLossHost
