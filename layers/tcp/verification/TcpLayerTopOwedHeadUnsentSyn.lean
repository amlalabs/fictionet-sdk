import RfcFormTcp

/-! # The owed list while our SYN has not gone

`owedReplies_head_synAck_of_iss_none_le`: along a valid log (`ValidTraceUntimed`) that has not
ended, at every prefix where no SYN of ours has gone (`(sndState a _).iss = none`), the replies
owed are resets only (before the peer's SYN is processed) or resets followed by the `<SYN,ACK>`
the peer's SYN demanded. The prefix may be the whole log when it awaits no `rstClose` reset and
has no pending abort (the facts the next entry would give). Moved here from
`TcpLayerTopCloseArriveCommon` (where it covered proper prefixes only) for the owed-replies clause
of the row emit (`TcpLayerTopEmitSendHOwedReply`).

`sndState_iss_none_of_ourSyns_nil`: with no SYN of ours in the log, no ISS is recorded. -/

open TcpProtoSpec

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopOwedHeadUnsentSyn

private theorem withPrefix_snoc (p : List Event) (e : Event) :
    withPrefix (p ++ [e]) = withPrefix p ++ [(p, e)] := by
  suffices ∀ acc xs, withPrefixAux acc (xs ++ [e]) = withPrefixAux acc xs ++ [(acc ++ xs, e)] from
    by simpa [withPrefix] using this [] p
  intro acc xs
  induction xs generalizing acc with
  | nil => simp [withPrefixAux]
  | cons u v ih => simp only [List.cons_append, withPrefixAux]; rw [ih (acc ++ [u])]; simp [List.append_assoc]

private theorem withPrefix_take_snoc_ev (p : List Event) (k : Nat) (e : Event)
    (hk : p[k]? = some e) : (p.take k, e) ∈ withPrefix p := by
  suffices ∀ acc xs j, xs[j]? = some e → (acc ++ xs.take j, e) ∈ withPrefixAux acc xs from
    this [] p k hk
  intro acc xs
  induction xs generalizing acc with
  | nil => intro _ h; cases h
  | cons a rest ih =>
    intro j hj
    cases j with
    | zero => simp at hj; subst hj; simp [withPrefixAux]
    | succ j' =>
      simp only [List.getElem?_cons_succ] at hj
      simp only [withPrefixAux, List.mem_cons, List.take_succ_cons]
      right; simpa [List.append_assoc] using ih (acc ++ [a]) j' hj

private theorem sndState_snoc_eq (a : Agreed) (p : List Event) (e : Event) :
    sndState a (p ++ [e]) = sndStep a (sndState a p) (p, e) := by
  unfold sndState
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem sndState_iss_snoc_of_some (a : Agreed) (p : List Event) (e : Event) {i : UInt32}
    (h : (sndState a p).iss = some i) :
    (sndState a (p ++ [e])).iss = some i := by
  rw [sndState_snoc_eq]
  unfold sndStep
  cases e with
  | sent t =>
    dsimp only
    by_cases h1 : (t.seg.header.flags.rst || keepAliveForm (sndState a p) t.seg) = true
    · simp [h1, h]
    · simp [h1, h]
  | received r =>
    dsimp only
    split <;> (try split) <;> exact h
  | _ => exact h

/-- With no SYN of ours in the log, `sndState` has recorded no ISS. -/
theorem sndState_iss_none_of_ourSyns_nil (a : Agreed) (p : List Event)
    (h : ourSyns p = []) : (sndState a p).iss = none := by
  have hgen : ∀ (pre rest : List Event) (st : SndState), st.iss = none →
      (∀ e ∈ rest, match e with | .sent x => x.seg.isSyn = false | _ => True) →
      ((withPrefixAux pre rest).foldl (sndStep a) st).iss = none := by
    intro pre rest
    induction rest generalizing pre with
    | nil => intro st hiss _; exact hiss
    | cons e rs ih =>
      intro st hiss hns
      have he := hns e List.mem_cons_self
      have hrs := fun x hx => hns x (List.mem_cons_of_mem _ hx)
      simp only [withPrefixAux, List.foldl_cons]
      cases e with
      | sent x =>
        dsimp only at he
        have hstep : sndStep a st (pre, .sent x) = st := by
          dsimp only [sndStep]; split
          · rfl
          · rw [hiss]; simp [he]
        rw [hstep]; exact ih (pre ++ [.sent x]) st hiss hrs
      | received x =>
        have hstep : sndStep a st (pre, .received x) = st := by
          simp [sndStep, hiss]
        rw [hstep]; exact ih (pre ++ [.received x]) st hiss hrs
      | _ => exact ih _ st hiss hrs
  apply hgen [] p SndState.init rfl
  intro e he
  cases e with
  | sent x =>
    cases hsyn : x.seg.isSyn with
    | false => exact hsyn
    | true =>
      exfalso
      have hmem : x.seg ∈ ourSyns p := by
        unfold ourSyns
        exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x, List.mem_filterMap.mpr ⟨.sent x, he, rfl⟩, rfl⟩, hsyn⟩
      rw [h] at hmem; cases hmem
  | _ => trivial

private theorem removeAnsweredRst_isSome_of_any (s : Segment) :
    ∀ l, l.any (fun q => match q with | .rst orig => decide (RstFormOk orig s) | _ => false) = true →
      ∃ l', TcpProtoSpec.removeAnsweredRst s l = some l' := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons r rest ih =>
    intro h
    cases r with
    | rst orig =>
      unfold TcpProtoSpec.removeAnsweredRst
      by_cases hrf : RstFormOk orig s
      · simp [hrf]
      · simp only [hrf, ↓reduceIte]
        simp only [List.any_cons, decide_eq_false hrf, Bool.false_or] at h
        obtain ⟨l', hl'⟩ := ih h
        exact ⟨.rst orig :: l', by rw [hl']; rfl⟩
    | ack _ | ackData | synAck =>
      simp only [List.any_cons, Bool.false_or] at h
      obtain ⟨l', hl'⟩ := ih h
      exact ⟨_, by unfold TcpProtoSpec.removeAnsweredRst; rw [hl']; rfl⟩

private theorem removeAnsweredRst_subset (s : Segment) :
    ∀ o o', TcpProtoSpec.removeAnsweredRst s o = some o' → ∀ q ∈ o', q ∈ o := by
  intro o
  induction o with
  | nil => intro _ h; cases h
  | cons r rest ih =>
    intro o' h q hq
    cases r with
    | rst orig =>
      unfold TcpProtoSpec.removeAnsweredRst at h
      split at h
      · cases h; exact List.mem_cons_of_mem _ hq
      · cases hm : TcpProtoSpec.removeAnsweredRst s rest with
        | none => rw [hm] at h; cases h
        | some rest' =>
          rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h
          subst h
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih rest' hm q hq')
    | ack _ | ackData | synAck =>
      unfold TcpProtoSpec.removeAnsweredRst at h
      cases hm : TcpProtoSpec.removeAnsweredRst s rest with
      | none => rw [hm] at h; cases h
      | some rest' =>
        rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih rest' hm q hq')

private theorem removeAnsweredRst_rsts_synAck (s : Segment) :
    ∀ rsts rest,
      (∀ q ∈ rsts, ∃ o, q = .rst o) →
      (rsts ++ .synAck :: rest).any
        (fun q => match q with | .rst orig => decide (RstFormOk orig s) | _ => false) = true →
      ∃ rsts' rest',
        TcpProtoSpec.removeAnsweredRst s (rsts ++ .synAck :: rest) = some (rsts' ++ .synAck :: rest') ∧
        (∀ q ∈ rsts', ∃ o, q = .rst o) := by
  intro rsts
  induction rsts with
  | nil =>
    intro rest _ hany
    simp only [List.nil_append, List.any_cons, Bool.false_or] at hany ⊢
    obtain ⟨rest', hrest'⟩ := removeAnsweredRst_isSome_of_any s rest hany
    exact ⟨[], rest', by unfold TcpProtoSpec.removeAnsweredRst; rw [hrest']; rfl, fun _ h => by cases h⟩
  | cons r rsts ih =>
    intro rest hrsts hany
    obtain ⟨orig, rfl⟩ := hrsts r List.mem_cons_self
    have hrsts' : ∀ q ∈ rsts, ∃ o, q = .rst o := fun q hq => hrsts q (List.mem_cons_of_mem _ hq)
    simp only [List.cons_append] at hany ⊢
    unfold TcpProtoSpec.removeAnsweredRst
    by_cases hrf : RstFormOk orig s
    · simp only [hrf, ↓reduceIte]
      exact ⟨rsts, rest, rfl, hrsts'⟩
    · simp only [hrf, ↓reduceIte]
      simp only [List.any_cons, decide_eq_false hrf, Bool.false_or] at hany
      obtain ⟨rsts1, rest1, hrm1, hrsts1⟩ := ih rest hrsts' hany
      refine ⟨.rst orig :: rsts1, rest1, by rw [hrm1]; rfl, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨orig, rfl⟩
      · exact hrsts1 q hq'

private theorem owedStep_sent_all_rst {a : Agreed} {p : List Event} {tx : Tx} {o : List Reply}
    (hall : ∀ q ∈ o, ∃ orig, q = .rst orig) :
    ∀ q ∈ TcpProtoSpec.owedStep a o (p, .sent tx), ∃ orig, q = .rst orig := by
  unfold TcpProtoSpec.owedStep
  dsimp only
  have htail : ∀ q ∈ (match o with
      | [] => []
      | r :: rest => if r.isAck then rest.filter (fun (x : Reply) => !x.isAck) else rest), ∃ orig, q = .rst orig := by
    cases o with
    | nil => intro q hq; cases hq
    | cons r rest =>
      intro q hq
      dsimp only at hq
      have hq_rest : q ∈ rest := by
        split at hq
        · exact (List.mem_filter.mp hq).1
        · exact hq
      exact hall q (List.mem_cons_of_mem _ hq_rest)
  split
  · cases hrm : TcpProtoSpec.removeAnsweredRst tx.seg o with
    | some o' => exact fun q hq => hall q (removeAnsweredRst_subset tx.seg o o' hrm q hq)
    | none => exact htail
  · cases o with
    | nil => intro q hq; cases hq
    | cons r rest =>
      intro q hq
      exact hall q (List.mem_cons_of_mem _ (List.mem_of_mem_filter hq))

/-- Along a valid log not ended, at a prefix with no ISS recorded, the owed replies are resets
only, or resets then the `<SYN,ACK>` the peer's SYN demanded. The prefix may be the whole log
when it awaits no `rstClose` reset and has no pending abort. -/
theorem owedReplies_head_synAck_of_iss_none_le {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {a : Agreed} {p : List Event}
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hne : ended p = false) :
    ∀ n ≤ p.length,
      (n < p.length ∨ (awaitingRstClose p = false ∧ pendingAbort a p = false)) →
      (sndState a (p.take n)).iss = none →
      ((peerSyn (p.take n)).isNone = true ∧
        ∀ q ∈ owedReplies a (p.take n), ∃ o, q = .rst o) ∨
      ((peerSyn (p.take n)).isSome = true ∧
        ∃ rsts rest, owedReplies a (p.take n) = rsts ++ .synAck :: rest ∧
          ∀ q ∈ rsts, ∃ o, q = .rst o) := by
  have hEvs := hvu.2.2.2.2.2.2.2.2.2.2
  intro n
  induction n with
  | zero =>
    intro _ _ _
    exact Or.inl ⟨by simp [peerSyn, rxs], fun _ h => by simp [owedReplies, withPrefix, withPrefixAux] at h⟩
  | succ n ih =>
    intro hnle hlast hiss_succ
    have hlt_n : n < p.length := by omega
    obtain ⟨en, hen⟩ : ∃ en, p[n]? = some en := ⟨p[n]'hlt_n, List.getElem?_eq_getElem hlt_n⟩
    have htk : p.take (n + 1) = p.take n ++ [en] := by rw [List.take_add_one, hen, Option.toList_some]
    -- `iss = none` at `n + 1` implies `iss = none` at `n`
    have hiss_n : (sndState a (p.take n)).iss = none := by
      rw [htk] at hiss_succ
      cases h0 : (sndState a (p.take n)).iss with
      | none => rfl
      | some i0 =>
        have h1 := sndState_iss_snoc_of_some a (p.take n) en h0
        rw [h1] at hiss_succ; cases hiss_succ
    have hevOk := hEvs (p.take n, en) (withPrefix_take_snoc_ev p n en hen)
    have hlast_succ : ended (p.take (n + 1)) = false ∧ awaitingRstClose (p.take (n + 1)) = false ∧
        pendingAbort a (p.take (n + 1)) = false := by
      rcases Nat.lt_or_ge (n + 1) p.length with hnlt | hge
      · -- Also `n + 1 < p.length` means there is a next event `e_next` after `p.take (n + 1)`!
        obtain ⟨e_next, hnext⟩ : ∃ e_next, p[n + 1]? = some e_next := ⟨p[n + 1]'hnlt, List.getElem?_eq_getElem hnlt⟩
        have hevNext := hEvs (p.take (n + 1), e_next) (withPrefix_take_snoc_ev p (n + 1) e_next hnext)
        have hne_succ : ended (p.take (n + 1)) = false := hevNext.2.1
        have hno_aw_succ : awaitingRstClose (p.take (n + 1)) = false := by
          cases haw : awaitingRstClose (p.take (n + 1)) with
          | false => rfl
          | true =>
            exfalso
            have h1 := hevNext.2.2.1 haw
            have hend_t : ended p = true := by
              unfold ended
              apply List.any_eq_true.mpr
              refine ⟨(p.take (n + 1), e_next), withPrefix_take_snoc_ev p (n + 1) e_next hnext, ?_⟩
              cases e_next with
              | sent _ => exact haw
              | _ => simp at h1
            rw [hne] at hend_t; cases hend_t
        have hno_pab_succ : pendingAbort a (p.take (n + 1)) = false := by
          cases hpab : pendingAbort a (p.take (n + 1)) with
          | false => rfl
          | true =>
            exfalso
            have h1 := hevNext.2.2.2.1 hpab
            have hend_t : ended p = true := by
              unfold ended
              apply List.any_eq_true.mpr
              refine ⟨(p.take (n + 1), e_next), withPrefix_take_snoc_ev p (n + 1) e_next hnext, ?_⟩
              cases e_next with
              | closed _ _ => rfl
              | _ => simp at h1
            rw [hne] at hend_t; cases hend_t
        exact ⟨hne_succ, hno_aw_succ, hno_pab_succ⟩
      · have heq : p.take (n + 1) = p := List.take_of_length_le hge
        rcases hlast with hlt | ⟨haw, hpa⟩
        · omega
        · rw [heq]; exact ⟨hne, haw, hpa⟩
    obtain ⟨hne_succ, hno_aw_succ, hno_pab_succ⟩ := hlast_succ
    have hih := ih (by omega) (Or.inl hlt_n) hiss_n
    rw [htk]
    cases en with
    | received r =>
      have hact_ne_end : r.d.action ≠ .reset ∧ r.d.action ≠ .toListen ∧ r.d.action ≠ .reopen := by
        have h0 : ended (p.take n ++ [.received r]) = false := by rwa [← htk]
        unfold ended at h0
        rw [withPrefix_snoc, List.any_append, List.any_cons, List.any_nil] at h0
        simp only [Bool.or_eq_false_iff, Bool.or_false, beq_iff_eq] at h0
        refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp [h] at h0
      have hact_ne_rstc : r.d.action ≠ .rstClose := by
        intro h
        have h0 : awaitingRstClose (p.take n ++ [.received r]) = false := by rwa [← htk]
        unfold awaitingRstClose lastRxTx at h0
        rw [List.filter_append] at h0
        simp [List.getLast?_append_of_ne_nil, h] at h0
      have hnot_clear : (r.d.action == .reset || r.d.action == .toListen || r.d.action == .reopen) = false := by
        simp [hact_ne_end.1, hact_ne_end.2.1, hact_ne_end.2.2]
      have hnot_rc_b : (r.d.action == .rstClose) = false := beq_eq_false_iff_ne.mpr hact_ne_rstc
      have hno_syns_n : ourSyns (p.take n) = [] := by
        have hns_aux : ∀ m ≤ n, (sndState a (p.take m)).iss = none → ourSyns (p.take m) = [] := by
          intro m
          induction m with
          | zero => intro _ _; rfl
          | succ m ihm =>
            intro hm hiss_m1
            have hltm : m < p.length := by omega
            obtain ⟨em, hem⟩ : ∃ em, p[m]? = some em := ⟨p[m]'hltm, List.getElem?_eq_getElem hltm⟩
            have htkm : p.take (m + 1) = p.take m ++ [em] := by rw [List.take_add_one, hem, Option.toList_some]
            have hiss_m : (sndState a (p.take m)).iss = none := by
              rw [htkm] at hiss_m1
              cases h0 : (sndState a (p.take m)).iss with
              | none => rfl
              | some _ =>
                have h1 := sndState_iss_snoc_of_some a (p.take m) em h0
                rw [h1] at hiss_m1; cases hiss_m1
            have ihm0 := ihm (by omega) hiss_m
            rw [htkm]
            cases em with
            | sent txm =>
              have htxm_nsyn : txm.seg.isSyn = false := by
                cases hsyn : txm.seg.isSyn with
                | false => rfl
                | true =>
                  exfalso
                  have hevM := hEvs (p.take m, .sent txm) (withPrefix_take_snoc_ev p m (.sent txm) hem)
                  have hrf : txm.seg.header.flags.rst = false := by
                    cases hr : txm.seg.header.flags.rst with
                    | false => rfl
                    | true =>
                      have hrul := hevM.2.2.2.2.2.2.2.1.2.2.1
                      cases howm : owedReplies a (p.take m) with
                      | nil => rw [howm] at hrul; have := (hrul hr).2.2.2; unfold Segment.isSyn at hsyn; rw [this] at hsyn; cases hsyn
                      | cons rm0 _ =>
                        rw [howm] at hrul
                        rcases hrul with hrep | ⟨_, hany⟩ | ⟨_, _, _, _, hnsy⟩
                        · cases rm0 with
                          | ack _ => unfold TcpProtoSpec.ReplyOk at hrep; rw [hr] at hrep; cases hrep.2.2.1
                          | ackData => unfold TcpProtoSpec.ReplyOk at hrep; rw [hr] at hrep; cases hrep.2.2.1
                          | synAck => unfold TcpProtoSpec.ReplyOk at hrep; rw [hr] at hrep; cases hrep.2.2.1
                          | rst o =>
                            unfold TcpProtoSpec.ReplyOk RstFormOk at hrep
                            have hnsy := hrep.2.2.2.2.1; unfold Segment.isSyn at hsyn; rw [hnsy] at hsyn; cases hsyn
                        · obtain ⟨q, _, hq⟩ := List.any_eq_true.mp hany
                          cases q with
                          | rst orig =>
                            have hro : RstFormOk orig txm.seg := of_decide_eq_true hq
                            have hnsy := hro.2.2.2.2.1; unfold Segment.isSyn at hsyn; rw [hnsy] at hsyn; cases hsyn
                          | ack _ | ackData | synAck => cases hq
                        · unfold Segment.isSyn at hsyn; rw [hnsy] at hsyn; cases hsyn
                  have hka : keepAliveForm (sndState a (p.take m)) txm.seg = false := by
                    unfold keepAliveForm; unfold Segment.isSyn at hsyn; simp [hsyn]
                  rw [htkm] at hiss_m1
                  unfold sndState at hiss_m1
                  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at hiss_m1
                  have h1 : (withPrefix (p.take m)).foldl (sndStep a) SndState.init = sndState a (p.take m) := rfl
                  rw [h1] at hiss_m1
                  unfold sndStep at hiss_m1
                  simp [hrf, hka, hiss_m, hsyn] at hiss_m1
              unfold ourSyns txs at ihm0 ⊢
              rw [List.filterMap_append, List.map_append, List.filter_append]
              simpa [Event.tx?, htxm_nsyn] using ihm0
            | _ =>
              unfold ourSyns txs at ihm0 ⊢
              rw [List.filterMap_append, List.map_append, List.filter_append]
              simpa [Event.tx?] using ihm0
        exact hns_aux n (le_refl _) hiss_n
      rcases hih with ⟨hps_none, how_rst⟩ | ⟨hps_some, rsts, rest, how_cons, hrsts⟩
      · have hps0 : peerSyn (p.take n) = none := Option.isNone_iff_eq_none.mp hps_none
        have hph_start : phase a (p.take n) = .start := by
          unfold phase established; simp [hps0, hno_syns_n]
        have hrecv := hevOk.2.2.2.2.2.2
        have hps0_f : (rxs (p.take n)).find? (fun x => x.seg.isSyn && x.d.action == .process) = none := hps0
        have hdrop_case : r.d.action = .dropSilent →
            ((peerSyn (p.take n ++ [.received r])).isNone = true ∧
              ∀ q ∈ owedReplies a (p.take n ++ [.received r]), ∃ o, q = .rst o) := by
          intro hact_drop
          refine ⟨?_, ?_⟩
          · unfold peerSyn; rw [show rxs (p.take n ++ [.received r]) = rxs (p.take n) ++ [r] by
              simp [rxs, List.filterMap_append, Event.rx?]]
            rw [List.find?_append, hps0_f]; simp [hact_drop]
          · unfold owedReplies; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
            have h1 : (withPrefix (p.take n)).foldl (TcpProtoSpec.owedStep a) [] = owedReplies a (p.take n) := rfl
            rw [h1]; unfold TcpProtoSpec.owedStep demandedReply
            simp only [hact_drop, beq_self_eq_true, reduceCtorEq, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
              settleOwed_of_ourSyns_nil r _ hno_syns_n]
            exact how_rst
        have hreply_case (hreply : r.d.action = .replyRst) :
            ((peerSyn (p.take n ++ [.received r])).isNone = true ∧
              ∀ q ∈ owedReplies a (p.take n ++ [.received r]), ∃ o, q = .rst o) := by
          refine ⟨?_, ?_⟩
          · unfold peerSyn; rw [show rxs (p.take n ++ [.received r]) = rxs (p.take n) ++ [r] by
              simp [rxs, List.filterMap_append, Event.rx?]]
            rw [List.find?_append, hps0_f]; simp [hreply]
          · unfold owedReplies; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
            have h1 : (withPrefix (p.take n)).foldl (TcpProtoSpec.owedStep a) [] = owedReplies a (p.take n) := rfl
            rw [h1]; unfold TcpProtoSpec.owedStep demandedReply
            simp only [hreply, reduceCtorEq, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
              settleOwed_of_ourSyns_nil r _ hno_syns_n]
            intro q hq
            rcases List.mem_append.mp hq with hq1 | hq2
            · exact how_rst q hq1
            · simp only [List.mem_singleton] at hq2; exact ⟨r.seg, hq2⟩
        by_cases hdis : (discardsSyn r.arrival || (r.seg.header.flags.syn && net.localGroup)) = true
        · have hact_drop : r.d.action = .dropSilent := by
            have := hrecv.2.2.2.2.2.2.2.1; rw [hdis] at this; exact this
          exact Or.inl (hdrop_case hact_drop)
        · have hdis_f : (discardsSyn r.arrival || (r.seg.header.flags.syn && net.localGroup)) = false := by
            cases h0 : (discardsSyn r.arrival || (r.seg.header.flags.syn && net.localGroup)) <;> simp_all
          have hact := hrecv.2.2.2.2.2.2.2.1
          rw [hdis_f] at hact; simp only [Bool.false_eq_true, ↓reduceIte] at hact
          unfold ActionOk at hact; rw [hph_start] at hact
          simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hact
          cases hack : r.seg.header.flags.ack with
          | true =>
            simp only [hack, ↓reduceIte] at hact
            cases hrst : r.seg.header.flags.rst with
            | true =>
              simp only [hrst, ↓reduceIte] at hact
              exact Or.inl (hdrop_case hact)
            | false =>
              simp only [hrst, Bool.false_eq_true, ↓reduceIte] at hact
              exact Or.inl (hreply_case hact)
          | false =>
            simp only [hack, Bool.false_eq_true, ↓reduceIte] at hact
            cases hrst : r.seg.header.flags.rst with
            | true =>
              simp only [hrst, ↓reduceIte] at hact
              exact Or.inl (hdrop_case hact)
            | false =>
              simp only [hrst, Bool.false_eq_true, ↓reduceIte] at hact
              cases hsyn_r : r.seg.header.flags.syn with
              | true =>
                simp only [hsyn_r, ↓reduceIte] at hact
                rcases hact with hact | ⟨_, hreply⟩
                · right
                  refine ⟨?_, owedReplies a (p.take n), [], ?_, how_rst⟩
                  · unfold peerSyn; rw [show rxs (p.take n ++ [.received r]) = rxs (p.take n) ++ [r] by
                      simp [rxs, List.filterMap_append, Event.rx?]]
                    rw [List.find?_append, hps0_f]; simp [Segment.isSyn, hsyn_r, hact]
                  · unfold owedReplies; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
                    have h1 : (withPrefix (p.take n)).foldl (TcpProtoSpec.owedStep a) [] = owedReplies a (p.take n) := rfl
                    rw [h1]; unfold TcpProtoSpec.owedStep demandedReply
                    simp [hact, hph_start, settleOwed_of_ourSyns_nil r _ hno_syns_n]
                · exact Or.inl (hreply_case hreply)
              | false =>
                simp only [hsyn_r, Bool.false_eq_true, ↓reduceIte] at hact
                exact Or.inl (hdrop_case hact)
      · right
        have hps_s' : (peerSyn (p.take n ++ [.received r])).isSome = true := by
          obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp hps_some
          unfold peerSyn at hps ⊢
          rw [show rxs (p.take n ++ [.received r]) = rxs (p.take n) ++ [r] by
            simp [rxs, List.filterMap_append, Event.rx?]]
          rw [List.find?_append, hps]; rfl
        refine ⟨hps_s', ?_⟩
        unfold owedReplies; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have h1 : (withPrefix (p.take n)).foldl (TcpProtoSpec.owedStep a) [] = rsts ++ .synAck :: rest := how_cons
        rw [h1]; unfold TcpProtoSpec.owedStep
        simp only [hnot_clear, Bool.false_eq_true, ↓reduceIte, settleOwed_of_ourSyns_nil r _ hno_syns_n]
        cases demandedReply a (p.take n) r with
        | none => exact ⟨rsts, rest, rfl, hrsts⟩
        | some dr =>
          simp only [hnot_rc_b, Bool.false_eq_true, ↓reduceIte]
          exact ⟨rsts, rest ++ [dr], by simp [List.append_assoc], hrsts⟩
    | sent tx =>
      rcases hih with ⟨hps_none, how_rst⟩ | ⟨hps_some, rsts, rest, how_cons, hrsts⟩
      · left
        have hps' : (peerSyn (p.take n ++ [.sent tx])).isNone = true := by
          unfold peerSyn at hps_none ⊢
          simpa [rxs, List.filterMap_append, Event.rx?] using hps_none
        refine ⟨hps', ?_⟩
        unfold owedReplies; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have h1 : (withPrefix (p.take n)).foldl (owedStep a) [] = owedReplies a (p.take n) := rfl
        rw [h1]
        exact owedStep_sent_all_rst how_rst
      · have hps_s' : (peerSyn (p.take n ++ [.sent tx])).isSome = true := by
          unfold peerSyn at hps_some ⊢
          simpa [rxs, List.filterMap_append, Event.rx?] using hps_some
        have hrf_or : tx.seg.header.flags.rst = true := by
          have hrul := hevOk.2.2.2.2.2.2.2.1.2.2.1
          rw [how_cons] at hrul
          cases rsts with
          | nil =>
            simp only [List.nil_append] at hrul
            rcases hrul with hrep | ⟨hrst, _⟩ | ⟨hrst, _, _, _, _⟩
            · exfalso
              unfold TcpProtoSpec.ReplyOk at hrep
              have hsyn_t : tx.seg.isSyn = true := hrep.1
              have hrf : tx.seg.header.flags.rst = false := hrep.2.2.1
              have hka : keepAliveForm (sndState a (p.take n)) tx.seg = false := by
                unfold keepAliveForm; simp [hrep.1]
              rw [htk] at hiss_succ
              unfold sndState at hiss_succ
              rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at hiss_succ
              have h1 : (withPrefix (p.take n)).foldl (sndStep a) SndState.init = sndState a (p.take n) := rfl
              rw [h1] at hiss_succ; unfold sndStep at hiss_succ
              simp [hrf, hka, hiss_n, hsyn_t] at hiss_succ
            · exact hrst
            · exact hrst
          | cons q0 rsts' =>
            obtain ⟨o0, rfl⟩ := hrsts q0 List.mem_cons_self
            simp only [List.cons_append] at hrul
            rcases hrul with hrep | ⟨hrst, _⟩ | ⟨hrst, _, _, _, _⟩
            · unfold TcpProtoSpec.ReplyOk RstFormOk at hrep; exact hrep.2.2.2.1
            · exact hrst
            · exact hrst
        have hany : (rsts ++ .synAck :: rest).any
            (fun q => match q with | .rst orig => decide (RstFormOk orig tx.seg) | _ => false) = true := by
          by_contra hnf
          have hbf : ((rsts ++ .synAck :: rest).any
              (fun q => match q with | .rst orig => decide (RstFormOk orig tx.seg) | _ => false)) = false := by
            cases h0 : (rsts ++ .synAck :: rest).any
              (fun q => match q with | .rst orig => decide (RstFormOk orig tx.seg) | _ => false) <;> simp_all
          have hpab_t : pendingAbort a (p.take (n + 1)) = true := by
            rw [htk]; unfold pendingAbort
            rw [List.getLast?_concat, List.dropLast_concat]
            dsimp only
            rw [hrf_or, how_cons]
            simp only [Bool.true_and, Bool.not_eq_true']
            exact hbf
          rw [hno_pab_succ] at hpab_t; cases hpab_t
        obtain ⟨rsts', rest', hrm, hrsts'⟩ := removeAnsweredRst_rsts_synAck tx.seg rsts rest hrsts hany
        right
        refine ⟨hps_s', rsts', rest', ?_, hrsts'⟩
        unfold owedReplies; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have h1 : (withPrefix (p.take n)).foldl (TcpProtoSpec.owedStep a) [] = rsts ++ .synAck :: rest := how_cons
        rw [h1]; unfold TcpProtoSpec.owedStep; simp [hrf_or, hrm]
    | closed t c =>
      exfalso
      have hend_t : ended (p.take (n + 1)) = true := by
        rw [htk]; unfold ended; rw [withPrefix_snoc, List.any_append]; simp
      rw [hne_succ] at hend_t; cases hend_t
    | cwndReduced t =>
      have hps_eq : peerSyn (p.take n ++ [.cwndReduced t]) = peerSyn (p.take n) := by
        unfold peerSyn; simp [rxs, List.filterMap_append, Event.rx?]
      have how_eq : owedReplies a (p.take n ++ [.cwndReduced t]) = owedReplies a (p.take n) := by
        unfold owedReplies; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
      rw [hps_eq, how_eq]; exact hih
    | pathMtuReduced t v =>
      have hps_eq : peerSyn (p.take n ++ [.pathMtuReduced t v]) = peerSyn (p.take n) := by
        unfold peerSyn; simp [rxs, List.filterMap_append, Event.rx?]
      have how_eq : owedReplies a (p.take n ++ [.pathMtuReduced t v]) = owedReplies a (p.take n) := by
        unfold owedReplies; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
      rw [hps_eq, how_eq]; exact hih
    | pathMtuConfirmed t v =>
      have hps_eq : peerSyn (p.take n ++ [.pathMtuConfirmed t v]) = peerSyn (p.take n) := by
        unfold peerSyn; simp [rxs, List.filterMap_append, Event.rx?]
      have how_eq : owedReplies a (p.take n ++ [.pathMtuConfirmed t v]) = owedReplies a (p.take n) := by
        unfold owedReplies; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
      rw [hps_eq, how_eq]; exact hih
    | pathProbeRequested t v u =>
      have hps_eq : peerSyn (p.take n ++ [.pathProbeRequested t v u]) = peerSyn (p.take n) := by
        unfold peerSyn; simp [rxs, List.filterMap_append, Event.rx?]
      have how_eq : owedReplies a (p.take n ++ [.pathProbeRequested t v u]) = owedReplies a (p.take n) := by
        unfold owedReplies; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
      rw [hps_eq, how_eq]; exact hih
    | closeRequested t =>
      have hps_eq : peerSyn (p.take n ++ [.closeRequested t]) = peerSyn (p.take n) := by
        unfold peerSyn; simp [rxs, List.filterMap_append, Event.rx?]
      have how_eq : owedReplies a (p.take n ++ [.closeRequested t]) = owedReplies a (p.take n) := by
        unfold owedReplies; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
      rw [hps_eq, how_eq]; exact hih

end TcpLayerTopOwedHeadUnsentSyn
