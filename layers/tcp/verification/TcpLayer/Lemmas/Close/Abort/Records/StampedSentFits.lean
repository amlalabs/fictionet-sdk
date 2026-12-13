import RfcFormTcpReading

/-! # A timestamped segment sent puts MMS_S at 32 octets or more

A segment carrying the Timestamps option is at least 32 octets
(`encodes_timestamps_len`: the 20-octet header and the 10-octet option), and
every segment sent fits the MMS_S of its moment (`SendOk`), which is at most
the configuration's initial path limit (`mmsSFor_le_initial`). A log whose
Timestamps state is set sent such a segment (`tsState_isSome_exists_sent_ts`),
so the device of the TCP layer carries at least 32 octets
(`tcpDeviceMms_ge_32_of_tsState`, RFC 9293 section 3.7.1, RFC 7323 section 3).
-/

open Aeneas Aeneas.Std
open TcpProtoSpec TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopCloseAbort

theorem parseOptions_timestamps_len : ∀ n bs os, bs.length ≤ n →
    TcpProtoSpec.parseOptions bs = .ok os →
    (∃ v e, TcpProtoSpec.TcpOption.timestamps v e ∈ os) →
    10 ≤ bs.length
  | _, [], os, _, hpo, ⟨v, e, hmem⟩ => by
      simp [TcpProtoSpec.parseOptions] at hpo; subst hpo; cases hmem
  | _, [k], os, _, hpo, ⟨v, e, hmem⟩ => by
      unfold TcpProtoSpec.parseOptions at hpo
      split_ifs at hpo <;> simp at hpo
      all_goals subst hpo; cases hmem
  | 0, _ :: _ :: _, _, hlen, _, _ => by simp at hlen
  | n + 1, k :: l :: body, os, hlen, hpo, hmem => by
      unfold TcpProtoSpec.parseOptions at hpo
      by_cases heol : k = TcpProtoSpec.kindEol
      · simp only [heol, ↓reduceIte] at hpo
        split_ifs at hpo; simp at hpo
        subst hpo; obtain ⟨_, _, hm⟩ := hmem; cases hm
      · simp only [heol, ↓reduceIte] at hpo
        by_cases hnop : k = TcpProtoSpec.kindNop
        · simp only [hnop, ↓reduceIte] at hpo
          have hrec := parseOptions_timestamps_len n (l :: body) os (by simp at hlen ⊢; omega) hpo hmem
          simp at hrec ⊢; omega
        · simp only [hnop, ↓reduceIte] at hpo
          split at hpo
          · cases hpo
          · rename_i hbad
            split at hpo
            · cases hpo
            · rename_i hwl
              cases hnext : TcpProtoSpec.parseOptions (body.drop (l.toNat - 2)) with
              | error err => simp [hnext] at hpo
              | ok os' =>
                simp only [hnext, Except.ok.injEq] at hpo
                subst hpo
                obtain ⟨v, e, hm⟩ := hmem
                rcases List.mem_cons.mp hm with hhead | htail
                · have hk : k = TcpProtoSpec.kindTimestamps := by
                    unfold TcpProtoSpec.decodeOption at hhead
                    split_ifs at hhead with h1 h2 h3 h4 h5
                    exact h5
                  subst hk
                  have hl10 : l.toNat = 10 := by
                    simp [TcpProtoSpec.wrongLength, TcpProtoSpec.lengthRule,
                      TcpProtoSpec.kindTimestamps, TcpProtoSpec.kindMss,
                      TcpProtoSpec.kindWindowScale, TcpProtoSpec.kindSackPermitted] at hwl
                    exact hwl
                  simp only [List.length_cons]
                  omega
                · have hlen' : (body.drop (l.toNat - 2)).length ≤ n := by
                    rw [List.length_drop]; simp at hlen; omega
                  have hrec := parseOptions_timestamps_len n (body.drop (l.toNat - 2)) os' hlen' hnext ⟨v, e, htail⟩
                  rw [List.length_drop] at hrec
                  simp only [List.length_cons]
                  omega

theorem encodes_timestamps_len {net : Network} {seg : TcpProtoSpec.Segment} {bs : TcpProtoSpec.Bytes}
    (henc : TcpProtoSpec.Encodes net seg bs) (hts : !seg.tsValues.isEmpty = true) :
    32 ≤ bs.length := by
  have hdec := henc.1
  unfold TcpProtoSpec.decode at hdec
  by_cases h1 : bs.length < TcpProtoSpec.fixedHeaderLen
  · simp [h1] at hdec
  · simp only [h1, ↓reduceIte] at hdec
    by_cases h2 : TcpProtoSpec.maxSegmentLen net < bs.length
    · simp [h2] at hdec
    · simp only [h2, ↓reduceIte] at hdec
      by_cases h3 : (TcpProtoSpec.parseHeader bs).dataOffset < 5
      · simp [h3] at hdec
      · simp only [h3, ↓reduceIte] at hdec
        by_cases h4 : bs.length < 4 * (TcpProtoSpec.parseHeader bs).dataOffset
        · simp [h4] at hdec
        · simp only [h4, ↓reduceIte] at hdec
          by_cases h5 : TcpProtoSpec.checksumOk net bs = true
          · simp only [h5, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdec
            cases hpo : TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea bs) with
            | error err => simp [hpo] at hdec
            | ok os =>
              simp only [hpo, Except.ok.injEq] at hdec
              subst hdec
              have hne : (TcpProtoSpec.Segment.tsValues
                  { header := TcpProtoSpec.parseHeader bs, options := os,
                    data := TcpProtoSpec.payload bs }).isEmpty = false := by
                simpa using hts
              obtain ⟨⟨v, e⟩, hmem⟩ := List.exists_mem_of_ne_nil
                (TcpProtoSpec.Segment.tsValues
                  { header := TcpProtoSpec.parseHeader bs, options := os,
                    data := TcpProtoSpec.payload bs })
                (by intro hnil; simp [hnil] at hne)
              unfold TcpProtoSpec.Segment.tsValues at hmem
              obtain ⟨opt, hopt_mem, hopt_eq⟩ := List.mem_filterMap.mp hmem
              have hts_mem : ∃ v' e', TcpProtoSpec.TcpOption.timestamps v' e' ∈ os := by
                cases opt with
                | timestamps v' e' => exact ⟨v', e', hopt_mem⟩
                | _ => simp at hopt_eq
              have hoa := parseOptions_timestamps_len (TcpProtoSpec.optionArea bs).length
                (TcpProtoSpec.optionArea bs) os (Nat.le_refl _) hpo hts_mem
              have hoa_le : (TcpProtoSpec.optionArea bs).length ≤
                  TcpProtoSpec.headerLen bs - TcpProtoSpec.fixedHeaderLen := by
                unfold TcpProtoSpec.optionArea
                rw [List.length_take]
                exact Nat.min_le_left _ _
              have hhl : TcpProtoSpec.headerLen bs = 4 * (TcpProtoSpec.parseHeader bs).dataOffset := rfl
              have hfh : TcpProtoSpec.fixedHeaderLen = 20 := rfl
              omega
          · have h5f : TcpProtoSpec.checksumOk net bs = false := Bool.eq_false_iff.mpr h5
            simp [h5f] at hdec

theorem pathLimit_le_initial (cfg : TcpProtoSpec.LocalConfig) (p : List TcpProtoSpec.Event) :
    TcpProtoSpec.pathLimit cfg p ≤ cfg.initialPathLimit := by
  unfold TcpProtoSpec.pathLimit
  suffices h : ∀ (xs : List TcpProtoSpec.Event) (acc : Nat), acc ≤ cfg.initialPathLimit →
      xs.foldl (fun limit e => match e with
        | .pathMtuReduced _ n => min limit n
        | .pathMtuConfirmed _ n => min cfg.initialPathLimit n
        | _ => limit) acc ≤ cfg.initialPathLimit from h p cfg.initialPathLimit (Nat.le_refl _)
  intro xs
  induction xs with
  | nil => intro acc h; exact h
  | cons e rest ih =>
    intro acc h
    apply ih
    cases e <;> dsimp only <;> omega

theorem withPrefixAux_split : ∀ (acc xs : List TcpProtoSpec.Event) (p1 : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event),
    (p1, e) ∈ TcpProtoSpec.withPrefixAux acc xs → ∃ suf, acc ++ xs = p1 ++ e :: suf
  | _, [], _, _, h => by simp [TcpProtoSpec.withPrefixAux] at h
  | acc, a :: rest, p1, e, h => by
      simp only [TcpProtoSpec.withPrefixAux, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | htail
      · exact ⟨rest, rfl⟩
      · obtain ⟨suf, hsuf⟩ := withPrefixAux_split (acc ++ [a]) rest p1 e htail
        exact ⟨suf, by simpa [List.append_assoc] using hsuf⟩

theorem withPrefixAux_append : ∀ (acc p q : List TcpProtoSpec.Event),
    TcpProtoSpec.withPrefixAux acc (p ++ q) =
      TcpProtoSpec.withPrefixAux acc p ++ TcpProtoSpec.withPrefixAux (acc ++ p) q
  | acc, [], q => by simp [TcpProtoSpec.withPrefixAux]
  | acc, a :: rest, q => by
      simp only [List.cons_append, TcpProtoSpec.withPrefixAux]
      rw [withPrefixAux_append (acc ++ [a]) rest q]
      simp [List.append_assoc]

theorem mem_withPrefixAux_of_split : ∀ (acc pre : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event) (suf : List TcpProtoSpec.Event),
    (acc ++ pre, e) ∈ TcpProtoSpec.withPrefixAux acc (pre ++ e :: suf)
  | acc, [], e, suf => by simp [TcpProtoSpec.withPrefixAux]
  | acc, a :: rest, e, suf => by
      simp only [List.cons_append, TcpProtoSpec.withPrefixAux, List.mem_cons]
      right
      simpa [List.append_assoc] using mem_withPrefixAux_of_split (acc ++ [a]) rest e suf

theorem mem_withPrefix_of_split (pre : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event) (suf : List TcpProtoSpec.Event) :
    (pre, e) ∈ TcpProtoSpec.withPrefix (pre ++ e :: suf) := by
  simpa [TcpProtoSpec.withPrefix] using mem_withPrefixAux_of_split [] pre e suf

theorem sndStep_synAcked_mono (a : Agreed) (st : TcpProtoSpec.SndState)
    (pe : List TcpProtoSpec.Event × TcpProtoSpec.Event) (h : st.synAcked = true) :
    (TcpProtoSpec.sndStep a st pe).synAcked = true := by
  cases hev : pe.2 with
  | sent t =>
    simp only [TcpProtoSpec.sndStep, hev]
    split
    · exact h
    · cases st.iss with
      | none => split_ifs <;> exact h
      | some _ => exact h
  | received r =>
    simp only [TcpProtoSpec.sndStep, hev]
    split_ifs <;> simp [h]
  | _ => simp [TcpProtoSpec.sndStep, hev, h]

theorem foldl_sndStep_synAcked_mono (a : Agreed)
    (L : List (List TcpProtoSpec.Event × TcpProtoSpec.Event))
    (st : TcpProtoSpec.SndState) (h : st.synAcked = true) :
    (L.foldl (TcpProtoSpec.sndStep a) st).synAcked = true := by
  induction L generalizing st with
  | nil => exact h
  | cons pe rest ih => exact ih _ (sndStep_synAcked_mono a st pe h)

theorem keepAlivesUnanswered_pos_synAcked {a : Agreed} {p : List TcpProtoSpec.Event}
    (h : 0 < TcpProtoSpec.keepAlivesUnanswered a p) :
    (TcpProtoSpec.sndState a p).synAcked = true := by
  have hex : ∃ p1 x, (p1, TcpProtoSpec.Event.sent x) ∈ TcpProtoSpec.withPrefix p ∧
      TcpProtoSpec.keepAliveForm (TcpProtoSpec.sndState a p1) x.seg = true := by
    unfold TcpProtoSpec.keepAlivesUnanswered at h
    suffices hsuf : ∀ (L : List (List TcpProtoSpec.Event × TcpProtoSpec.Event)) (n : Nat),
        0 < L.foldl (fun n pe => match pe.2 with
          | .sent x => if TcpProtoSpec.keepAliveForm (TcpProtoSpec.sndState a pe.1) x.seg then n + 1 else n
          | .received r => if r.d.action == .process then 0 else n
          | _ => n) n →
        0 < n ∨ ∃ p1 x, (p1, TcpProtoSpec.Event.sent x) ∈ L ∧
          TcpProtoSpec.keepAliveForm (TcpProtoSpec.sndState a p1) x.seg = true by
      rcases hsuf (TcpProtoSpec.withPrefix p) 0 h with h0 | h1
      · omega
      · exact h1
    intro L
    induction L with
    | nil => intro n hn; exact Or.inl hn
    | cons pe rest ih =>
      intro n hn
      rcases ih _ hn with hstep | ⟨p1, x, hmem, hka⟩
      · cases hev : pe.2 with
        | sent x =>
          simp only [hev] at hstep
          by_cases hka : TcpProtoSpec.keepAliveForm (TcpProtoSpec.sndState a pe.1) x.seg = true
          · exact Or.inr ⟨pe.1, x, by cases pe; simp at hev; subst hev; exact List.mem_cons_self, hka⟩
          · simp only [hka] at hstep; exact Or.inl hstep
        | received r =>
          simp only [hev] at hstep
          split_ifs at hstep
          · omega
          · exact Or.inl hstep
        | _ => simp only [hev] at hstep; exact Or.inl hstep
      · exact Or.inr ⟨p1, x, List.mem_cons_of_mem _ hmem, hka⟩
  obtain ⟨p1, x, hmem, hka⟩ := hex
  have hsyn1 : (TcpProtoSpec.sndState a p1).synAcked = true := by
    unfold TcpProtoSpec.keepAliveForm at hka
    simp only [Bool.and_eq_true] at hka
    exact hka.1.1.1.1.1.1.1.1
  obtain ⟨suf, hsuf⟩ := withPrefixAux_split [] p p1 (.sent x) hmem
  simp only [List.nil_append] at hsuf
  rw [hsuf]
  unfold TcpProtoSpec.sndState TcpProtoSpec.withPrefix
  rw [withPrefixAux_append, List.foldl_append]
  exact foldl_sndStep_synAcked_mono a _ _ hsyn1

theorem agreedOk_tsOk_exists_sent_ts {v : IpVersion} {r : Nat} {a : Agreed}
    {p : List TcpProtoSpec.Event}
    (hOk : ∀ pe ∈ TcpProtoSpec.withPrefix p, TcpProtoSpec.AgreedOk v r (pe.1 ++ [pe.2]) a)
    (hest : TcpProtoSpec.established a p = true)
    (hts : a.tsOk = true)
    (hcross : TcpProtoSpec.crossingSyns p = true → TcpProtoSpec.crossingOptionsSettled p = true) :
    ∃ p1 x, (p1, TcpProtoSpec.Event.sent x) ∈ TcpProtoSpec.withPrefix p ∧ !x.seg.tsValues.isEmpty = true := by
  have hpeer : (TcpProtoSpec.peerSyn p).isSome = true := by
    unfold TcpProtoSpec.established at hest
    exact (Bool.and_eq_true _ _ |>.mp hest).1
  have hsyn_ack : (TcpProtoSpec.sndState a p).synAcked = true := by
    unfold TcpProtoSpec.established at hest
    exact (Bool.and_eq_true _ _ |>.mp hest).2
  have hours_ne : TcpProtoSpec.ourSyns p ≠ [] := by
    intro hnil
    have hst := sndState_init_of_ourSyns_nil a p hnil
    rw [hst] at hsyn_ack
    exact Bool.noConfusion hsyn_ack
  have hseen : TcpProtoSpec.handshakeSeen p = true := by
    unfold TcpProtoSpec.handshakeSeen
    cases h : TcpProtoSpec.ourSyns p with
    | nil => exact absurd h hours_ne
    | cons _ _ => simp [hpeer]
  have hp_ne : p ≠ [] := by
    intro hnil; subst hnil; exact hours_ne (by simp [TcpProtoSpec.ourSyns, TcpProtoSpec.txs])
  have hag : TcpProtoSpec.AgreedOk v r p a := by
    rcases List.eq_nil_or_concat p with rfl | ⟨q, e, rfl⟩
    · exact absurd rfl hp_ne
    · rw [List.concat_eq_append] at hOk ⊢
      exact hOk (q, e) (mem_withPrefix_of_split q e [])
  have hagTs := (hag.2 hseen).2
  have hours_ts : (TcpProtoSpec.ourSyns p).any (fun o => !o.tsValues.isEmpty) = true := by
    cases hc : TcpProtoSpec.crossingSyns p with
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte, hts, Bool.true_eq_false, false_and,
        false_or, true_and] at hagTs
      exact hagTs.2
    | true =>
      have hset := hcross hc
      simp only [hc, ↓reduceIte] at hagTs
      by_cases hboth : ((TcpProtoSpec.peerSyns p).any (fun o => !o.tsValues.isEmpty) &&
          (TcpProtoSpec.ourSyns p).any (fun o => !o.tsValues.isEmpty)) = true
      · exact (Bool.and_eq_true _ _ |>.mp hboth).2
      · simp only [hboth, ↓reduceIte, hset, hts] at hagTs
        exact Bool.noConfusion hagTs
  obtain ⟨seg, hseg_mem, hseg_ts⟩ := List.any_eq_true.mp hours_ts
  unfold TcpProtoSpec.ourSyns at hseg_mem
  have hseg_tx := (List.mem_filter.mp hseg_mem).1
  obtain ⟨x, hx_mem, hx_eq⟩ := List.mem_map.mp hseg_tx
  subst hx_eq
  unfold TcpProtoSpec.txs at hx_mem
  obtain ⟨ev', hev'_mem, hev'_eq⟩ := List.mem_filterMap.mp hx_mem
  have hx_ev : TcpProtoSpec.Event.sent x ∈ p := by
    cases ev' with
    | sent y =>
      cases hev'_eq
      exact hev'_mem
    | _ => cases hev'_eq
  obtain ⟨p1, suf1, hp_eq⟩ := List.append_of_mem hx_ev
  refine ⟨p1, x, ?_, hseg_ts⟩
  rw [hp_eq]
  exact mem_withPrefix_of_split p1 (.sent x) suf1

/-- A log whose Timestamps state is set sent a segment carrying Timestamps:
the Timestamps state starts at an arrival after our SYN offered them. -/
theorem tsState_isSome_exists_sent_ts {a : Agreed} {p : List TcpProtoSpec.Event}
    (hs : (TcpProtoSpec.tsState a p).isSome = true) :
    ∃ p1 x, (p1, TcpProtoSpec.Event.sent x) ∈ TcpProtoSpec.withPrefix p ∧ !x.seg.tsValues.isEmpty = true := by
  have hstep : ∃ pe ∈ TcpProtoSpec.withPrefix p, (TcpProtoSpec.tsStep a none pe).isSome = true := by
    unfold TcpProtoSpec.tsState at hs
    suffices h : ∀ (L : List (List TcpProtoSpec.Event × TcpProtoSpec.Event)),
        (L.foldl (TcpProtoSpec.tsStep a) none).isSome = true →
        ∃ pe ∈ L, (TcpProtoSpec.tsStep a none pe).isSome = true from h _ hs
    intro L
    induction L with
    | nil => intro h; simp at h
    | cons pe rest ih =>
      intro h
      cases h0 : TcpProtoSpec.tsStep a none pe with
      | some c => exact ⟨pe, List.mem_cons_self, by rw [h0]; rfl⟩
      | none =>
        simp only [List.foldl_cons, h0] at h
        obtain ⟨pe', hmem', hok'⟩ := ih h
        exact ⟨pe', List.mem_cons_of_mem _ hmem', hok'⟩
  obtain ⟨⟨p0, ev⟩, hmem0, hsome0⟩ := hstep
  cases ev with
  | received r =>
    unfold TcpProtoSpec.tsStep TcpProtoSpec.rxEffect at hsome0
    dsimp only at hsome0
    have hts_ok : TcpProtoSpec.tsOkNow a (p0 ++ [.received r]) = true := by
      by_cases hcond : TcpProtoSpec.tsOkNow a (p0 ++ [.received r]) = true
      · exact hcond
      · simp [hcond] at hsome0
    unfold TcpProtoSpec.tsOkNow at hts_ok
    have hours : (TcpProtoSpec.ourSyns (p0 ++ [.received r])).any (fun s => !s.tsValues.isEmpty) = true := by
      simp only [Bool.and_eq_true] at hts_ok
      exact hts_ok.2
    obtain ⟨seg, hseg_mem, hseg_ts⟩ := List.any_eq_true.mp hours
    unfold TcpProtoSpec.ourSyns at hseg_mem
    have hseg_tx := (List.mem_filter.mp hseg_mem).1
    obtain ⟨x, hx_mem, hx_eq⟩ := List.mem_map.mp hseg_tx
    subst hx_eq
    unfold TcpProtoSpec.txs at hx_mem
    obtain ⟨ev', hev'_mem, hev'_eq⟩ := List.mem_filterMap.mp hx_mem
    have hx_ev : TcpProtoSpec.Event.sent x ∈ p0 := by
      cases ev' with
      | sent y =>
        simp only [Option.some.injEq] at hev'_eq
        subst hev'_eq
        rcases List.mem_append.mp hev'_mem with hin | hin
        · exact hin
        · simp at hin
      | _ => simp at hev'_eq
    obtain ⟨suf, hsuf⟩ := withPrefixAux_split [] p p0 (.received r) hmem0
    simp only [List.nil_append] at hsuf
    obtain ⟨p1, suf1, hp0⟩ := List.append_of_mem hx_ev
    refine ⟨p1, x, ?_, hseg_ts⟩
    have hp_eq : p = p1 ++ TcpProtoSpec.Event.sent x :: (suf1 ++ TcpProtoSpec.Event.received r :: suf) := by
      rw [hsuf, hp0]; simp [List.append_assoc]
    rw [hp_eq]
    exact mem_withPrefix_of_split p1 (.sent x) _
  | sent _ => simp [TcpProtoSpec.tsStep] at hsome0
  | cwndReduced _ => simp [TcpProtoSpec.tsStep] at hsome0
  | closeRequested _ => simp [TcpProtoSpec.tsStep] at hsome0
  | pathMtuReduced _ _ => simp [TcpProtoSpec.tsStep] at hsome0
  | pathMtuConfirmed _ _ => simp [TcpProtoSpec.tsStep] at hsome0
  | pathProbeRequested _ _ _ => simp [TcpProtoSpec.tsStep] at hsome0
  | closed _ _ => simp [TcpProtoSpec.tsStep] at hsome0

theorem mmsSFor_le_initial {net : Network} {cfg : TcpProtoSpec.LocalConfig} {a : Agreed}
    {p p1 : List TcpProtoSpec.Event} {x : Tx}
    (hOk : ∀ pe ∈ TcpProtoSpec.withPrefix p, TcpProtoSpec.EventOk net cfg a pe)
    (hmem : (p1, TcpProtoSpec.Event.sent x) ∈ TcpProtoSpec.withPrefix p) :
    TcpProtoSpec.mmsSFor (cfg.pathVersion net.version) p1 x ≤ (cfg.pathVersion net.version).initialPathLimit := by
  unfold TcpProtoSpec.mmsSFor
  cases hpl : x.pathProbeLimit with
  | none => exact pathLimit_le_initial _ _
  | some limit =>
    dsimp only
    by_cases hauth : TcpProtoSpec.probeAuthorized p1 x limit = true
    · simp only [hauth, ↓reduceIte]
      unfold TcpProtoSpec.probeAuthorized at hauth
      cases hlast : p1.getLast? with
      | none => simp [hlast] at hauth
      | some ev =>
        simp only [hlast, Option.any_some] at hauth
        cases ev with
        | pathProbeRequested t seq n =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hauth
          obtain ⟨_, rfl⟩ := hauth
          obtain ⟨pre1, hpre1⟩ := List.getLast?_eq_some_iff.mp hlast
          obtain ⟨suf, hsuf⟩ := withPrefixAux_split [] p p1 (.sent x) hmem
          simp only [List.nil_append] at hsuf
          have hp_eq : p = pre1 ++ TcpProtoSpec.Event.pathProbeRequested t seq n :: (.sent x :: suf) := by
            rw [hsuf, hpre1]; simp [List.append_assoc]
          have hmem_pr : (pre1, TcpProtoSpec.Event.pathProbeRequested t seq n) ∈ TcpProtoSpec.withPrefix p := by
            rw [hp_eq]; exact mem_withPrefix_of_split pre1 (.pathProbeRequested t seq n) _
          exact (hOk _ hmem_pr).2.2.2.2.2.2.2.2.1
        | _ => simp at hauth
    · simp only [hauth, Bool.false_eq_true, ↓reduceIte]
      exact pathLimit_le_initial _ _

/-- A log whose Timestamps state is set, every event of it correct at the TCP
layer's configuration, sent a timestamped segment of at least 32 octets within
MMS_S, so the device carries at least 32 octets. -/
theorem tcpDeviceMms_ge_32_of_tsState {deviceMtu : U32} {rb : Usize} {key : Std.Array U8 32#usize}
    {net : Network} {a : Agreed} {p : List TcpProtoSpec.Event}
    (hOk : ∀ pe ∈ TcpProtoSpec.withPrefix p, TcpProtoSpec.EventOk net (tcpLocalConfigOf rb deviceMtu key) a pe)
    (hts : (TcpProtoSpec.tsState a p).isSome = true) :
    32 ≤ tcpDeviceMms net.version deviceMtu.val := by
  obtain ⟨p1, x1, hx1_mem, hx1_ts⟩ := tsState_isSome_exists_sent_ts hts
  have hSendOk : TcpProtoSpec.SendOk net (tcpLocalConfigOf rb deviceMtu key) a p1 x1 :=
    (hOk (p1, .sent x1) hx1_mem).2.2.2.2.2.2
  have h32 : 32 ≤ x1.bytes.length := encodes_timestamps_len hSendOk.1 hx1_ts
  have hmms_le : x1.bytes.length + x1.loc.ipOptionSize ≤
      TcpProtoSpec.mmsSFor ((tcpLocalConfigOf rb deviceMtu key).pathVersion net.version) p1 x1 :=
    hSendOk.2.2.2.2.1
  have hinit_le := mmsSFor_le_initial hOk hx1_mem
  have hpl := tcpLocalConfigOf_path_limits rb deviceMtu key
  cases hv : net.version with
  | v4 =>
    have h1 := hpl.1; simp only [TcpProtoSpec.pathLimit, List.foldl_nil] at h1
    rw [hv] at hmms_le hinit_le; omega
  | v6 =>
    have h1 := hpl.2; simp only [TcpProtoSpec.pathLimit, List.foldl_nil] at h1
    rw [hv] at hmms_le hinit_le; omega

end TcpLayerTopCloseAbort

#print axioms TcpLayerTopCloseAbort.tcpDeviceMms_ge_32_of_tsState
