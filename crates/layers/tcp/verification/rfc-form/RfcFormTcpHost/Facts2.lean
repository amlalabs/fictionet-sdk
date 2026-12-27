import RfcFormTcpHost.Facts1

open Machines

namespace TcpProtoSpec

variable {Message : Type}

namespace HostForm

open Lookup
open PrivateHelpers

section Facts

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

private theorem peerSyn_isSome_mono' (p q : List Event)
    (hp : (peerSyn p).isSome = true) : (peerSyn (p ++ q)).isSome = true := by
  unfold peerSyn at hp ⊢
  rw [rxs_append']
  exact find?_append_isSome' _ (rxs p) (rxs q) hp

private theorem withPrefixAux_append_snoc' (acc xs : List Event) (e : Event) :
    withPrefixAux acc (xs ++ [e]) = withPrefixAux acc xs ++ [(acc ++ xs, e)] := by
  induction xs generalizing acc with
  | nil => simp [withPrefixAux]
  | cons x rest ih =>
    simp only [List.cons_append, withPrefixAux, ih, List.append_assoc, List.nil_append]

private theorem withPrefix_snoc' (xs : List Event) (e : Event) :
    withPrefix (xs ++ [e]) = withPrefix xs ++ [(xs, e)] := by
  unfold withPrefix
  simpa using withPrefixAux_append_snoc' [] xs e

private theorem mem_withPrefix_of_getElem?' (xs : List Event) {k : Nat} {e : Event}
    (hk : xs[k]? = some e) : (xs.take k, e) ∈ withPrefix xs := by
  have hsplit : xs = xs.take (k + 1) ++ xs.drop (k + 1) :=
    (List.take_append_drop (k + 1) xs).symm
  have hwp : ∀ (acc a b : List Event), withPrefixAux acc (a ++ b) =
      withPrefixAux acc a ++ withPrefixAux (acc ++ a) b := by
    intro acc a b
    induction a generalizing acc with
    | nil => simp [withPrefixAux]
    | cons x r ih => simp [withPrefixAux, ih, List.append_assoc]
  unfold withPrefix
  have h1 : withPrefixAux [] xs = withPrefixAux [] (xs.take (k + 1) ++ xs.drop (k + 1)) := by
    rw [← hsplit]
  rw [h1, hwp [] (xs.take (k + 1)) (xs.drop (k + 1)),
    show xs.take (k + 1) = xs.take k ++ [e] by rw [List.take_add_one, hk, Option.toList_some],
    withPrefixAux_append_snoc']
  simp

private theorem syn_of_actionOk_process_start_or_synSent {net : TcpProtoSpec.Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} {x : Rx} (hp : phase a p = .start ∨ phase a p = .synSent)
    (hok : ActionOk net cfg a p x) (hproc : x.d.action = .process) : x.seg.isSyn = true := by
  unfold ActionOk at hok
  rcases hp with hph | hph <;> rw [hph] at hok <;> dsimp only at hok
  all_goals
    try simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hok
    split_ifs at hok <;> first
      | exact ‹x.seg.header.flags.syn = true›
      | rw [hok] at hproc; contradiction

namespace PrivateHelpers
theorem find?_append_singleton_isSome' {α : Type} (f : α → Bool) (y : α)
    (hy : f y = true) : ∀ xs : List α, ((xs ++ [y]).find? f).isSome = true
  | [] => by simp [hy]
  | a :: rest => by
    simp only [List.cons_append, List.find?]
    cases f a
    · exact find?_append_singleton_isSome' f y hy rest
    · rfl
end PrivateHelpers

private theorem phase_ne_start_of_timeWait_valid {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {a : Agreed} {p : List Event} {q : List Event}
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a (p ++ q))
    (htw : timeWait a p = true) : phase a p ≠ .start := by
  unfold timeWait at htw
  simp only [Bool.and_eq_true] at htw
  obtain ⟨⟨-, -⟩, hpf⟩ := htw
  unfold peerFinSeq at hpf
  have hrs : (receiveState a p).isSome = true := by
    cases hr : receiveState a p with
    | none => rw [hr] at hpf; cases hpf
    | some _ => rfl
  have hpeer : (peerSyn p).isSome = true := by
    suffices hstep : ∀ (n : Nat), n ≤ p.length →
        (receiveState a (p.take n)).isSome = true → (peerSyn (p.take n)).isSome = true by
      simpa using hstep p.length (Nat.le_refl _) (by simpa using hrs)
    intro n
    induction n with
    | zero =>
      intro _ hz; simp [receiveState, withPrefix, withPrefixAux] at hz
    | succ k ih =>
      intro hle hsk
      have hklt : k < p.length := Nat.lt_of_succ_le hle
      have htake : p.take (k + 1) = p.take k ++ [p[k]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hklt]; rfl
      rw [htake] at hsk ⊢
      by_cases hprev : (receiveState a (p.take k)).isSome = true
      · exact peerSyn_isSome_mono' (p.take k) [p[k]] (ih (Nat.le_of_lt hklt) hprev)
      · have hnone : receiveState a (p.take k) = none := by
          cases h0 : receiveState a (p.take k) with
          | none => rfl
          | some _ => simp [h0] at hprev
        have hfold : receiveState a (p.take k ++ [p[k]]) =
            receiveStep a (receiveState a (p.take k)) (p.take k, p[k]) := by
          unfold receiveState
          rw [withPrefix_snoc', List.foldl_append]
          rfl
        rw [hfold, hnone] at hsk
        cases hev : p[k] with
        | received r =>
          rw [hev] at hsk
          simp only [receiveStep, Option.isSome_map] at hsk
          cases ha : receiveArrival a (p.take k) none r with
          | none => rw [ha] at hsk; cases hsk
          | some _ =>
            have htaken := receiveArrival_none_isSome_isSyn ha
            have hproc : r.d.action = .process := by
              simp only [Rx.taken, Bool.and_eq_true, beq_iff_eq] at htaken
              exact htaken.2
            have hmem : (p.take k, Event.received r) ∈ withPrefix (p ++ q) := by
              have hget : (p ++ q)[k]? = some (.received r) := by
                rw [List.getElem?_append_left hklt, List.getElem?_eq_getElem hklt, hev]
              have := mem_withPrefix_of_getElem?' (p ++ q) hget
              rwa [List.take_append_of_le_length (Nat.le_of_lt hklt)] at this
            have hevOk := hv.event_ok hmem
            have hact := hevOk.received_action
            cases hd : (discardsSyn r.arrival || (r.seg.header.flags.syn && net.localGroup)) with
            | true => simp only [hd, ↓reduceIte] at hact; rw [hact] at hproc; cases hproc
            | false =>
              simp only [hd, Bool.false_eq_true, ↓reduceIte] at hact
              by_cases hpk : (peerSyn (p.take k)).isSome = true
              · exact peerSyn_isSome_mono' (p.take k) [Event.received r] hpk
              · have hph_st : phase a (p.take k) = .start ∨ phase a (p.take k) = .synSent := by
                  have hpn : (peerSyn (p.take k)).isSome = false := Bool.eq_false_iff.mpr hpk
                  unfold phase; simp only [established, hpn, Bool.false_and,
                    Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                  split <;> simp
                have hsyn := syn_of_actionOk_process_start_or_synSent hph_st hact hproc
                unfold peerSyn
                rw [show rxs (p.take k ++ [Event.received r]) = rxs (p.take k) ++ [r] by
                  simp [rxs, List.filterMap_append, Event.rx?]]
                exact find?_append_singleton_isSome' _ r (by simp [hsyn, hproc]) (rxs (p.take k))
        | sent _ => rw [hev] at hsk; simp [receiveStep] at hsk
        | cwndReduced _ => rw [hev] at hsk; simp [receiveStep] at hsk
        | pathMtuReduced _ _ => rw [hev] at hsk; simp [receiveStep] at hsk
        | pathMtuConfirmed _ _ => rw [hev] at hsk; simp [receiveStep] at hsk
        | pathProbeRequested _ _ _ => rw [hev] at hsk; simp [receiveStep] at hsk
        | closeRequested _ => rw [hev] at hsk; simp [receiveStep] at hsk
        | closed _ _ => rw [hev] at hsk; simp [receiveStep] at hsk
  unfold phase
  simp only [hpeer]
  split <;> exact Phase.noConfusion

namespace PrivateHelpers
theorem evIdxOfEntry_spec : ∀ (evs : List (Ev Message)) (k n : Nat),
    evIdxOfEntry evs k = some n →
    n < evs.length ∧ entries (evs.take n) = (entries evs).take k
  | [], _, _, h => by simp [evIdxOfEntry] at h
  | .entry _ :: _, 0, n, h => by
    simp only [evIdxOfEntry, Option.some.injEq] at h; subst h
    exact ⟨Nat.zero_lt_succ _, rfl⟩
  | .entry e :: rest, k + 1, n, h => by
    simp only [evIdxOfEntry, Option.map_eq_some_iff] at h
    obtain ⟨m, hm, rfl⟩ := h
    obtain ⟨hlt, htake⟩ := evIdxOfEntry_spec rest k m hm
    exact ⟨Nat.succ_lt_succ hlt, by simp [entries, htake]⟩
  | .rebuilt _ :: _, 0, n, h => by
    simp only [evIdxOfEntry, Option.some.injEq] at h; subst h
    exact ⟨Nat.zero_lt_succ _, rfl⟩
  | .rebuilt e :: rest, k + 1, n, h => by
    simp only [evIdxOfEntry, Option.map_eq_some_iff] at h
    obtain ⟨m, hm, rfl⟩ := h
    obtain ⟨hlt, htake⟩ := evIdxOfEntry_spec rest k m hm
    exact ⟨Nat.succ_lt_succ hlt, by simp [entries, htake]⟩
  | .dropped _ _ _ :: rest, k, n, h => by
    simp only [evIdxOfEntry, Option.map_eq_some_iff] at h
    obtain ⟨m, hm, rfl⟩ := h
    obtain ⟨hlt, htake⟩ := evIdxOfEntry_spec rest k m hm
    exact ⟨Nat.succ_lt_succ hlt, by simp [entries, htake]⟩
  | .reset _ _ _ :: _, 0, n, h => by simp [evIdxOfEntry] at h
  | .reset t s e :: rest, k + 1, n, h => by
    simp only [evIdxOfEntry, Option.map_eq_some_iff] at h
    obtain ⟨m, hm, rfl⟩ := h
    obtain ⟨hlt, htake⟩ := evIdxOfEntry_spec rest k m hm
    exact ⟨Nat.succ_lt_succ hlt, by simp [entries, htake]⟩
end PrivateHelpers

private theorem hostIdxOfSub_conn (nm : Nat) :
    ∀ (tl : List (Tagged Message)) (k n : Nat),
      hostIdxOfSub nm (tl.map (HostEv.conn nm)) k = some n → n = k ∧ n < tl.length
  | [], _, _, h => by simp [hostIdxOfSub] at h
  | _ :: rest, 0, n, h => by
    simp only [List.map_cons, hostIdxOfSub, ↓reduceIte, Option.some.injEq] at h
    exact ⟨h.symm, by simp [← h]⟩
  | _ :: rest, k + 1, n, h => by
    simp only [List.map_cons, hostIdxOfSub, ↓reduceIte, Option.map_eq_some_iff] at h
    obtain ⟨m, hm, rfl⟩ := h
    obtain ⟨rfl, hlt⟩ := hostIdxOfSub_conn nm rest k m hm
    exact ⟨rfl, Nat.succ_lt_succ hlt⟩

namespace PrivateHelpers
theorem incPriorLens_go_split : ∀ (cs : List (Inc Message)) (acc : Nat)
    (c : Inc Message) (p : Nat),
    p ∈ incPriorLens.go c acc cs →
    ∃ before after, cs = before ++ c :: after ∧
      p = before.foldl (fun a d => a + d.own.length) acc
  | [], _, _, _, h => by simp [incPriorLens.go] at h
  | d :: rest, acc, c, p, h => by
    simp only [incPriorLens.go] at h
    split at h
    · rename_i heq
      rcases List.mem_cons.mp h with rfl | hr
      · cases heq; exact ⟨[], rest, rfl, rfl⟩
      · obtain ⟨b, a, hsp, hp_eq⟩ := incPriorLens_go_split rest (acc + d.own.length) c p hr
        exact ⟨d :: b, a, by rw [hsp]; rfl, by rw [List.foldl_cons]; exact hp_eq⟩
    · obtain ⟨b, a, hsp, hp_eq⟩ := incPriorLens_go_split rest (acc + d.own.length) c p h
      exact ⟨d :: b, a, by rw [hsp]; rfl, by rw [List.foldl_cons]; exact hp_eq⟩
end PrivateHelpers

namespace PrivateHelpers
theorem current_append_add : ∀ (before after : List (Inc Message)) (c : Inc Message)
    (k : Nat), k < c.own.length →
    current (before ++ c :: after) (before.foldl (fun a d => a + d.own.length) 0 + k) =
      some (c, c.carried ++ c.own.take k)
  | [], [], c, k, _ => by simp [current]
  | [], d :: rest, c, k, hk => by simp [current, hk]
  | b :: before, after, c, k, hk => by
    have hfold : (b :: before).foldl (fun a d => a + d.own.length) 0 =
        b.own.length + before.foldl (fun a d => a + d.own.length) 0 := by
      rw [List.foldl_cons, Nat.zero_add, foldl_own_length_eq, foldl_own_length_eq, Nat.zero_add]
    have hrec : before ++ c :: after ≠ [] := by cases before <;> simp
    obtain ⟨hd, tl, hcons⟩ := List.exists_cons_of_ne_nil hrec
    rw [List.cons_append, hcons]
    simp only [current]
    have hge : ¬ (b.own.length + before.foldl (fun a d => a + d.own.length) 0 + k < b.own.length) := by omega
    simp only [hfold, hge, ↓reduceIte]
    rw [show b.own.length + before.foldl (fun a d => a + d.own.length) 0 + k - b.own.length =
      before.foldl (fun a d => a + d.own.length) 0 + k by omega]
    rw [← hcons]
    exact current_append_add before after c k hk
end PrivateHelpers

/-- A connection's recorded offset selects its carried history and the
prefix of its own events before that offset. -/
theorem current_incPriorLens {xs : List (Inc Message)} {c : Inc Message} {prior k : Nat}
    (atPrior : prior ∈ incPriorLens xs c) (within : k < c.own.length) :
    current xs (prior + k) = some (c, c.carried ++ c.own.take k) := by
  obtain ⟨before, after, split, offset⟩ := incPriorLens_go_split xs 0 c prior atPrior
  rw [split, offset]
  exact current_append_add before after c k within

namespace PrivateHelpers
theorem hostStaleOffer_one_record_agree {nm : Nat} {tl : List (Tagged Message)}
    {cs : Nat → List (Inc Message)}
    (hvalid : ∀ c ∈ cs nm, ∃ net, ValidTraceUntimed cfgOf secret net tolPpm c.agreed c.proto) :
    ∀ c ∈ cs nm, ∀ i x m, (entries c.log)[i]? = some (.received x m) →
      isTwSynDrop c.agreed (proj ((entries c.log).take i)) x = true →
      ∀ o ∈ hostStaleOffer (tl.map (HostEv.conn nm)) cs nm c i, o = none := by
  intro c hc i x m _ hdrop o ho
  unfold hostStaleOffer at ho
  obtain ⟨prior, hpr, hof⟩ := List.mem_map.mp ho
  subst hof
  unfold hostOfferAtOffset
  dsimp only
  split
  · rfl
  · rename_i hge
    cases hev : evIdxOfEntry c.own (i - (entries c.carried).length) with
    | none => simp
    | some ownEvIdx =>
      simp only
      cases hh : hostIdxOfSub nm (tl.map (HostEv.conn nm)) (prior + ownEvIdx) with
      | none => simp
      | some hIdx =>
        simp only [Option.map_eq_none_iff]
        cases hfl : firstMatchingListener cs ((tl.map (HostEv.conn nm)).take hIdx) c.pair with
        | none => rfl
        | some lrNm =>
          exfalso
          have hmem_ml : lrNm ∈ matchingListeners cs ((tl.map (HostEv.conn nm)).take hIdx) c.pair :=
            firstMatchingListener_mem hfl
          unfold matchingListeners at hmem_ml
          obtain ⟨hmem_names, hlist⟩ := List.mem_filter.mp hmem_ml
          have hmem_names' := List.mem_eraseDups.mp hmem_names
          have htake_eq : (tl.map (HostEv.conn nm)).take hIdx = (tl.take hIdx).map (HostEv.conn nm) := by
            rw [← List.map_take]
          rw [htake_eq, names_conn] at hmem_names'
          obtain ⟨_, -, hlr_eq⟩ := List.mem_map.mp hmem_names'
          obtain ⟨rfl, hlt_tl⟩ := hostIdxOfSub_conn nm tl (prior + ownEvIdx) hIdx hh
          have hsub_len : (subLog nm ((tl.map (HostEv.conn nm)).take (prior + ownEvIdx))).length =
              prior + ownEvIdx := by
            rw [htake_eq, subLog_conn, List.length_take]
            exact Nat.min_eq_left (Nat.le_of_lt hlt_tl)
          obtain ⟨hown_lt, hown_ent⟩ := evIdxOfEntry_spec c.own (i - (entries c.carried).length) ownEvIdx hev
          have hcur : current (cs nm) (subLog nm ((tl.map (HostEv.conn nm)).take (prior + ownEvIdx))).length =
              some (c, c.carried ++ c.own.take ownEvIdx) := by
            rw [hsub_len]
            exact current_incPriorLens hpr hown_lt
          unfold recordAt stateOf at hlist
          rw [← hlr_eq, hcur] at hlist
          have hent_eq : entries (c.carried ++ c.own.take ownEvIdx) = (entries c.log).take i := by
            unfold Conn.log
            rw [HostCalls.Uniq.entries_append, HostCalls.Uniq.entries_append, hown_ent,
              List.take_append, List.take_of_length_le (Nat.le_of_not_lt hge)]
          have hphase_eq : phase c.agreed (proj (entries (c.carried ++ c.own.take ownEvIdx))) =
              phase c.agreed (proj ((entries c.log).take i)) := by rw [hent_eq]
          obtain ⟨net, hvt⟩ := hvalid c hc
          have htw_i : timeWait c.agreed (proj ((entries c.log).take i)) = true := by
            unfold isTwSynDrop at hdrop
            simp only [Bool.and_eq_true] at hdrop
            exact hdrop.1.1.1
          have hsp_drop : (entries c.log).take i ++ (entries c.log).drop i = entries c.log :=
            List.take_append_drop i (entries c.log)
          have hvt' : ValidTraceUntimed cfgOf secret net tolPpm c.agreed
              (proj ((entries c.log).take i) ++ proj ((entries c.log).drop i)) := by
            rw [← HostCalls.Uniq.proj_append, hsp_drop]; exact hvt
          have hne_start := phase_ne_start_of_timeWait_valid hvt' htw_i
          rw [← hphase_eq] at hne_start
          dsimp only at hlist
          split at hlist
          · simp at hlist
          · split at hlist
            · rename_i hst; exact hne_start (beq_iff_eq.mp hst)
            · simp at hlist
end PrivateHelpers

theorem hostIdxOfSub_append_left (nm : Nat) :
    ∀ (log suf : List (HostEv Message)) (k : Nat),
      k < (subLog nm log).length →
      hostIdxOfSub nm (log ++ suf) k = hostIdxOfSub nm log k
  | [], _, _, hk => by simp [subLog] at hk
  | .conn n x :: rest, suf, k, hk => by
    simp only [List.cons_append, subLog] at hk ⊢
    by_cases hn : n = nm
    · subst hn
      simp only [↓reduceIte] at hk
      cases k with
      | zero => simp [hostIdxOfSub]
      | succ k =>
        simp only [List.length_cons] at hk
        simp only [hostIdxOfSub, ↓reduceIte, hostIdxOfSub_append_left n rest suf k (by omega)]
    · simp only [hn, ↓reduceIte] at hk
      cases k <;> simp only [hostIdxOfSub, hn, ↓reduceIte] <;>
        rw [hostIdxOfSub_append_left nm rest suf _ hk]
  | .closed .. :: rest, suf, k, hk | .listen .. :: rest, suf, k, hk
  | .ignored .. :: rest, suf, k, hk | .discarded .. :: rest, suf, k, hk
  | .refused .. :: rest, suf, k, hk | .cookie .. :: rest, suf, k, hk
  | .cookieHeld .. :: rest, suf, k, hk | .dropped .. :: rest, suf, k, hk => by
    simp only [List.cons_append, hostIdxOfSub, subLog] at hk ⊢
    rw [hostIdxOfSub_append_left nm rest suf k hk]

theorem hostIdxOfSub_lt (nm : Nat) :
    ∀ (log : List (HostEv Message)) (k n : Nat),
      hostIdxOfSub nm log k = some n → n < log.length
  | [], _, _, h => by cases h
  | .conn m x :: rest, k, n, h => by
    cases k with
    | zero =>
      simp only [hostIdxOfSub] at h
      split at h
      · cases h; exact Nat.zero_lt_succ _
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨r, hr, rfl⟩ := h
        exact Nat.succ_lt_succ (hostIdxOfSub_lt nm rest 0 r hr)
    | succ k =>
      simp only [hostIdxOfSub] at h
      split at h <;>
        (simp only [Option.map_eq_some_iff] at h
         obtain ⟨r, hr, rfl⟩ := h
         exact Nat.succ_lt_succ (hostIdxOfSub_lt nm rest _ r hr))
  | .closed .. :: rest, k, n, h | .listen .. :: rest, k, n, h
  | .ignored .. :: rest, k, n, h | .discarded .. :: rest, k, n, h
  | .refused .. :: rest, k, n, h | .cookie .. :: rest, k, n, h
  | .cookieHeld .. :: rest, k, n, h | .dropped .. :: rest, k, n, h => by
    simp only [hostIdxOfSub, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    exact Nat.succ_lt_succ (hostIdxOfSub_lt nm rest k r hr)

theorem firstMatchingListener_congr_prefix {cs₁ cs₂ : Nat → List (Inc Message)}
    {before after : List (HostEv Message)} {pair : Pair Address}
    (sameNames : names before = names after)
    (listening : ∀ n ∈ names after, (recordAt cs₁ before n).listening = (recordAt cs₂ after n).listening) :
    firstMatchingListener cs₁ before pair = firstMatchingListener cs₂ after pair := by
  have matching : matchingListeners cs₁ before pair = matchingListeners cs₂ after pair := by
    unfold matchingListeners
    rw [sameNames]
    apply List.filter_congr
    intro n named
    rw [listening n (List.mem_eraseDups.mp named)]
  have bound : boundListeners cs₁ before pair = boundListeners cs₂ after pair := by
    unfold boundListeners
    rw [matching]
    apply List.filter_congr
    intro n named
    rw [listening n (List.mem_eraseDups.mp (List.mem_filter.mp named).1)]
  unfold firstMatchingListener
  rw [matching, bound]

theorem firstMatchingListener_congr {cs₁ cs₂ : Nat → List (Inc Message)}
    {pre : List (HostEv Message)} {pair : Pair Address}
    (hrec : ∀ n ∈ names pre, (recordAt cs₁ pre n).listening = (recordAt cs₂ pre n).listening) :
    firstMatchingListener cs₁ pre pair = firstMatchingListener cs₂ pre pair :=
  firstMatchingListener_congr_prefix rfl hrec

theorem hostOfferAtOffset_congr {log : List (HostEv Message)}
    {cs₁ cs₂ : Nat → List (Inc Message)} {nm prior : Nat} {c : Inc Message} {entryIdx : Nat}
    (records : ∀ i, i < log.length → ∀ recordId ∈ names (log.take i),
      (recordAt cs₁ (log.take i) recordId).listening = (recordAt cs₂ (log.take i) recordId).listening ∧
      tsForNewAt cs₁ (log.take i) recordId = tsForNewAt cs₂ (log.take i) recordId) :
    hostOfferAtOffset log cs₁ nm prior c entryIdx = hostOfferAtOffset log cs₂ nm prior c entryIdx := by
  unfold hostOfferAtOffset
  dsimp only
  split
  · rfl
  · cases evIdxOfEntry c.own (entryIdx - (entries c.carried).length) with
    | none => rfl
    | some localIndex =>
      dsimp only
      cases atHost : hostIdxOfSub nm log (prior + localIndex) with
      | none => rfl
      | some i =>
        dsimp only
        have bound := hostIdxOfSub_lt nm log _ i atHost
        rw [firstMatchingListener_congr (fun recordId named => (records i bound recordId named).1)]
        cases selected : firstMatchingListener cs₂ (log.take i) c.pair with
        | none => rfl
        | some recordId =>
          have listed := firstMatchingListener_mem selected
          unfold matchingListeners at listed
          have named := List.mem_eraseDups.mp (List.mem_filter.mp listed).1
          simp only [Option.map_some, (records i bound recordId named).2]

theorem hostStaleOffer_congr {log : List (HostEv Message)}
    {cs₁ cs₂ : Nat → List (Inc Message)} {nm : Nat} {c : Inc Message} {entryIdx : Nat}
    (own : cs₁ nm = cs₂ nm)
    (records : ∀ i, i < log.length → ∀ recordId ∈ names (log.take i),
      (recordAt cs₁ (log.take i) recordId).listening = (recordAt cs₂ (log.take i) recordId).listening ∧
      tsForNewAt cs₁ (log.take i) recordId = tsForNewAt cs₂ (log.take i) recordId) :
    hostStaleOffer log cs₁ nm c entryIdx = hostStaleOffer log cs₂ nm c entryIdx := by
  unfold hostStaleOffer
  rw [own]
  apply List.map_congr_left
  intro _ _
  exact hostOfferAtOffset_congr records

theorem hostOfferAtOffset_append_congr {log suf : List (HostEv Message)}
    {cs₁ cs₂ : Nat → List (Inc Message)} {nm prior : Nat}
    {c : Inc Message} {entryIdx : Nat}
    (hlen : ∀ ownEvIdx, (entries c.carried).length ≤ entryIdx →
      evIdxOfEntry c.own (entryIdx - (entries c.carried).length) = some ownEvIdx →
      prior + ownEvIdx < (subLog nm log).length)
    (hrec : ∀ hIdx, hIdx < log.length → ∀ m ∈ names (log.take hIdx),
      (recordAt cs₁ (log.take hIdx) m).listening = (recordAt cs₂ (log.take hIdx) m).listening ∧
      tsForNewAt cs₁ (log.take hIdx) m = tsForNewAt cs₂ (log.take hIdx) m) :
    hostOfferAtOffset (log ++ suf) cs₁ nm prior c entryIdx =
      hostOfferAtOffset log cs₂ nm prior c entryIdx := by
  calc
    hostOfferAtOffset (log ++ suf) cs₁ nm prior c entryIdx =
        hostOfferAtOffset log cs₁ nm prior c entryIdx := by
      unfold hostOfferAtOffset
      dsimp only
      split
      · rfl
      · rename_i pastCarried
        cases own : evIdxOfEntry c.own (entryIdx - (entries c.carried).length) with
        | none => rfl
        | some localIndex =>
          dsimp only
          rw [hostIdxOfSub_append_left nm log suf _ (hlen _ (Nat.le_of_not_lt pastCarried) own)]
          cases atHost : hostIdxOfSub nm log (prior + localIndex) with
          | none => rfl
          | some i =>
            dsimp only
            rw [List.take_append_of_le_length (Nat.le_of_lt (hostIdxOfSub_lt nm log _ i atHost))]
    _ = hostOfferAtOffset log cs₂ nm prior c entryIdx := hostOfferAtOffset_congr hrec

namespace PrivateHelpers
theorem incPriorLens_go_append (c : Inc Message) (xs ys : List (Inc Message)) (acc : Nat) :
    incPriorLens.go c acc (xs ++ ys) =
      incPriorLens.go c acc xs ++
        incPriorLens.go c (xs.foldl (fun a d => a + d.own.length) acc) ys := by
  induction xs generalizing acc with
  | nil => simp [incPriorLens.go]
  | cons d rest ih =>
    simp only [List.cons_append, incPriorLens.go, List.foldl_cons]
    split <;> simp [ih]
end PrivateHelpers

namespace PrivateHelpers
theorem incPriorLens_append_singleton (xs : List (Inc Message)) (inc c : Inc Message) :
    incPriorLens (xs ++ [inc]) c =
      incPriorLens xs c ++ (haveI := Classical.propDecidable; if c = inc then [xs.foldl (fun a d => a + d.own.length) 0] else []) := by
  unfold incPriorLens
  rw [incPriorLens_go_append]
  simp only [incPriorLens.go]
end PrivateHelpers

theorem incPriorLens_mem_lt_total {xs : List (Inc Message)} {c : Inc Message} {prior k : Nat}
    (hpr : prior ∈ incPriorLens xs c) (hk : k < c.own.length) :
    prior + k < xs.foldl (fun a d => a + d.own.length) 0 := by
  obtain ⟨before, after, hsp, rfl⟩ := incPriorLens_go_split xs 0 c prior hpr
  have hsum : xs.foldl (fun a d => a + d.own.length) 0 =
      before.foldl (fun a d => a + d.own.length) 0 + c.own.length +
        after.foldl (fun a d => a + d.own.length) 0 := by
    rw [hsp, foldl_own_length_eq, Nat.zero_add, foldl_own_length_eq, Nat.zero_add,
      foldl_own_length_eq, Nat.zero_add]
    simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
      List.length_append]
    omega
  rw [hsum]
  omega

theorem hostStaleOffer_append_same {log suf : List (HostEv Message)}
    {cs₁ cs₂ : Nat → List (Inc Message)} {n : Nat}
    (hcs : cs₁ n = cs₂ n)
    (hflat : (subLog n log).map Tagged.ev = ((cs₂ n).map fun c => c.own).flatten)
    (hrec : ∀ hIdx, hIdx < log.length → ∀ m ∈ names (log.take hIdx),
      (recordAt cs₁ (log.take hIdx) m).listening = (recordAt cs₂ (log.take hIdx) m).listening ∧
      tsForNewAt cs₁ (log.take hIdx) m = tsForNewAt cs₂ (log.take hIdx) m) :
    ∀ c ∈ cs₁ n, ∀ entryIdx,
      hostStaleOffer (log ++ suf) cs₁ n c entryIdx = hostStaleOffer log cs₂ n c entryIdx := by
  intro c hc entryIdx
  unfold hostStaleOffer
  rw [hcs] at hc ⊢
  apply List.map_congr_left
  intro prior hpr
  refine hostOfferAtOffset_append_congr (fun ownEvIdx _ hev => ?_) hrec
  have hown_lt := (evIdxOfEntry_spec c.own _ ownEvIdx hev).1
  have hlt := incPriorLens_mem_lt_total hpr hown_lt
  have hlen_sub : (subLog n log).length = ((cs₂ n).foldl (fun a d => a + d.own.length) 0) := by
    rw [foldl_own_length_eq, Nat.zero_add]
    simpa using congrArg List.length hflat
  omega

namespace PrivateHelpers
theorem hostOfferAtOffset_extendLast_eq_old {log suf : List (HostEv Message)}
    {cs₁ cs₂ : Nat → List (Inc Message)} {nm prior entryIdx : Nat}
    {inc inc' : Inc Message} {tail : List (Ev Message)}
    (hcar : inc'.carried = inc.carried)
    (hpair : inc'.pair = inc.pair) (hown : inc'.own = inc.own ++ tail)
    (hi_lt : entryIdx < (entries inc.log).length)
    (hlen : ∀ ownEvIdx, (entries inc.carried).length ≤ entryIdx →
      evIdxOfEntry inc.own (entryIdx - (entries inc.carried).length) = some ownEvIdx →
      prior + ownEvIdx < (subLog nm log).length)
    (hrec : ∀ hIdx, hIdx < log.length → ∀ m ∈ names (log.take hIdx),
      (recordAt cs₁ (log.take hIdx) m).listening = (recordAt cs₂ (log.take hIdx) m).listening ∧
      tsForNewAt cs₁ (log.take hIdx) m = tsForNewAt cs₂ (log.take hIdx) m) :
    hostOfferAtOffset (log ++ suf) cs₁ nm prior inc' entryIdx =
      hostOfferAtOffset log cs₂ nm prior inc entryIdx := by
  have hev_eq : ∀ k, k < (entries inc.own).length →
      evIdxOfEntry (inc.own ++ tail) k = evIdxOfEntry inc.own k := by
    intro k
    induction inc.own generalizing k with
    | nil => intro hk; simp [entries] at hk
    | cons e es ih =>
      intro hk
      cases e with
      | entry e0 =>
        cases k with
        | zero => rfl
        | succ k' =>
          simp only [List.cons_append, evIdxOfEntry, entries, List.length_cons] at hk ⊢
          rw [ih k' (by omega)]
      | dropped _ _ _ =>
        simp only [List.cons_append, evIdxOfEntry, entries] at hk ⊢
        rw [ih k hk]
      | reset _ _ _ =>
        cases k with
        | zero => rfl
        | succ k' =>
          simp only [List.cons_append, evIdxOfEntry, entries, List.length_cons] at hk ⊢
          rw [ih k' (by omega)]
      | rebuilt e0 =>
        cases k with
        | zero => rfl
        | succ k' =>
          simp only [List.cons_append, evIdxOfEntry, entries, List.length_cons] at hk ⊢
          rw [ih k' (by omega)]
  unfold hostOfferAtOffset
  simp only [hcar, hpair]
  split
  · rfl
  · rename_i hge
    have hge' : (entries inc.carried).length ≤ entryIdx := Nat.le_of_not_lt hge
    have hlog_eq : entries inc.log = entries inc.carried ++ entries inc.own := by
      unfold Conn.log; rw [HostCalls.Uniq.entries_append]
    have hsub_lt : entryIdx - (entries inc.carried).length < (entries inc.own).length := by
      rw [hlog_eq, List.length_append] at hi_lt; omega
    rw [hown, hev_eq _ hsub_lt]
    cases hev : evIdxOfEntry inc.own (entryIdx - (entries inc.carried).length) with
    | none => rfl
    | some ownEvIdx =>
      dsimp only
      have hlt_sub := hlen ownEvIdx hge' hev
      rw [hostIdxOfSub_append_left nm log suf _ hlt_sub]
      cases hh : hostIdxOfSub nm log (prior + ownEvIdx) with
      | none => rfl
      | some hIdx =>
        dsimp only
        have hh_lt : hIdx < log.length := hostIdxOfSub_lt nm log _ hIdx hh
        have htake : (log ++ suf).take hIdx = log.take hIdx :=
          List.take_append_of_le_length (Nat.le_of_lt hh_lt)
        rw [htake, firstMatchingListener_congr (fun n hn => (hrec hIdx hh_lt n hn).1)]
        cases hfl : firstMatchingListener cs₂ (log.take hIdx) inc.pair with
        | none => rfl
        | some lrNm =>
          have hmem : lrNm ∈ names (log.take hIdx) := by
            have hm := firstMatchingListener_mem hfl
            unfold matchingListeners at hm
            exact List.mem_eraseDups.mp (List.mem_filter.mp hm).1
          simp only [Option.map_some, (hrec hIdx hh_lt lrNm hmem).2]
end PrivateHelpers

theorem hostStaleOffer_extendLast_old_agree {log suf : List (HostEv Message)}
    {cs cs' : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {inc inc' : Inc Message} {tail : List (Ev Message)}
    (hcs : cs nm = init ++ [inc]) (hcs' : cs' nm = init ++ [inc'])
    (hflat : (subLog nm log).map Tagged.ev = ((cs nm).map fun c => c.own).flatten)
    (hcar : inc'.carried = inc.carried) (hag : inc'.agreed = inc.agreed)
    (hpair : inc'.pair = inc.pair) (hstart : inc'.start = inc.start)
    (hown : inc'.own = inc.own ++ tail)
    (hok_all : ∀ d ∈ cs nm, TimestampOfferOkWith (hostStaleOffer log cs nm d) d.agreed (entries d.log) d.start.isReopened)
    (hrec : ∀ hIdx, hIdx < log.length → ∀ m ∈ names (log.take hIdx),
      (recordAt cs' (log.take hIdx) m).listening = (recordAt cs (log.take hIdx) m).listening ∧
      tsForNewAt cs' (log.take hIdx) m = tsForNewAt cs (log.take hIdx) m) :
    ∀ i x m, i < (entries inc.log).length → (entries inc'.log)[i]? = some (.received x m) →
      isTwSynDrop inc'.agreed (proj ((entries inc'.log).take i)) x = true →
      ∀ o ∈ hostStaleOffer (log ++ suf) cs' nm inc' i,
        x.d.timestampOffer = o.getD (tsOfferSetting inc'.agreed ((entries inc'.log).take i) inc'.start.isReopened) := by
  intro i x m hi_lt hget hdrop o ho
  have hent_eq : entries inc'.log = entries inc.log ++ entries tail := by
    unfold Conn.log; rw [hcar, hown, ← List.append_assoc, HostCalls.Uniq.entries_append]
  have htake_eq : (entries inc'.log).take i = (entries inc.log).take i := by
    rw [hent_eq, List.take_append_of_le_length (Nat.le_of_lt hi_lt)]
  have hget_old : (entries inc.log)[i]? = some (.received x m) := by
    rwa [hent_eq, List.getElem?_append_left hi_lt] at hget
  have hdrop_old : isTwSynDrop inc.agreed (proj ((entries inc.log).take i)) x = true := by
    rwa [← hag, ← htake_eq]
  rw [hag, htake_eq, hstart]
  have hlen_sub : (subLog nm log).length = (init ++ [inc]).foldl (fun a d => a + d.own.length) 0 := by
    rw [foldl_own_length_eq, Nat.zero_add, ← hcs]
    simpa using congrArg List.length hflat
  have hsum : (init ++ [inc]).foldl (fun a d => a + d.own.length) 0 =
      init.foldl (fun a d => a + d.own.length) 0 + inc.own.length := by
    rw [List.foldl_append]; simp
  unfold hostStaleOffer at ho
  rw [hcs', incPriorLens_append_singleton] at ho
  simp only [↓reduceIte, List.mem_map] at ho
  obtain ⟨prior, hpr, rfl⟩ := ho
  rw [List.mem_append, List.mem_singleton] at hpr
  rcases hpr with hpr_init | rfl
  · have hmem_inc' : inc' ∈ init := by
      obtain ⟨b, a, hsp, -⟩ := incPriorLens_go_split init 0 inc' prior hpr_init
      rw [hsp]; simp
    have hmem_cs : inc' ∈ cs nm := by rw [hcs]; exact List.mem_append_left _ hmem_inc'
    have hts := (hok_all inc' hmem_cs).2 i x m hget (Or.inl (by
      unfold isTwSynDrop at hdrop; simp only [Bool.and_eq_true] at hdrop; exact hdrop.1.1.1))
    simp only [hdrop, ↓reduceIte] at hts
    have hpr_old : prior ∈ incPriorLens (cs nm) inc' := by
      rw [hcs, incPriorLens_append_singleton]
      exact List.mem_append_left _ hpr_init
    have ho_eq : hostOfferAtOffset (log ++ suf) cs' nm prior inc' i =
        hostOfferAtOffset log cs nm prior inc' i := by
      refine hostOfferAtOffset_append_congr (fun ownEvIdx _ hev => ?_) hrec
      have hown_lt := (evIdxOfEntry_spec inc'.own _ ownEvIdx hev).1
      have hlt_init := incPriorLens_mem_lt_total hpr_init hown_lt
      rw [hlen_sub, hsum]
      omega
    rw [ho_eq, ← hag, ← htake_eq, ← hstart]
    have hne_st : hostStaleOffer log cs nm inc' i ≠ [] := by
      unfold hostStaleOffer
      intro hemp
      exact absurd (List.mem_map_of_mem (f := fun p => hostOfferAtOffset log cs nm p inc' i) hpr_old)
        (by rw [hemp]; simp)
    cases hst : hostStaleOffer log cs nm inc' i with
    | nil => exact absurd hst hne_st
    | cons _ _ =>
      rw [hst] at hts
      exact hts _ (hst ▸ List.mem_map_of_mem hpr_old)
  · have ho_eq : hostOfferAtOffset (log ++ suf) cs' nm (init.foldl (fun a d => a + d.own.length) 0) inc' i =
        hostOfferAtOffset log cs nm (init.foldl (fun a d => a + d.own.length) 0) inc i := by
      refine hostOfferAtOffset_extendLast_eq_old hcar hpair hown hi_lt (fun ownEvIdx _ hev => ?_) hrec
      have hown_lt := (evIdxOfEntry_spec inc.own _ ownEvIdx hev).1
      rw [hlen_sub, hsum]
      omega
    rw [ho_eq]
    have hmem_cs : inc ∈ cs nm := by rw [hcs]; exact List.mem_append_right _ (by simp)
    have hts := (hok_all inc hmem_cs).2 i x m hget_old (Or.inl (by
      unfold isTwSynDrop at hdrop_old; simp only [Bool.and_eq_true] at hdrop_old; exact hdrop_old.1.1.1))
    simp only [hdrop_old, ↓reduceIte] at hts
    have hpr_inc : init.foldl (fun a d => a + d.own.length) 0 ∈ incPriorLens (cs nm) inc := by
      rw [hcs, incPriorLens_append_singleton]
      simp only [↓reduceIte]
      exact List.mem_append_right _ (by simp)
    have hne_st : hostStaleOffer log cs nm inc i ≠ [] := by
      unfold hostStaleOffer
      intro hemp
      exact absurd (List.mem_map_of_mem (f := fun p => hostOfferAtOffset log cs nm p inc i) hpr_inc)
        (by rw [hemp]; simp)
    cases hst : hostStaleOffer log cs nm inc i with
    | nil => exact absurd hst hne_st
    | cons _ _ =>
      rw [hst] at hts
      exact hts _ (hst ▸ List.mem_map_of_mem hpr_inc)

theorem timestampOfferOkWith_extendLast {log suf : List (HostEv Message)}
    {cs cs' : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {inc inc' : Inc Message} {tail : List (Ev Message)}
    (hcs : cs nm = init ++ [inc]) (hcs' : cs' nm = init ++ [inc'])
    (hflat : (subLog nm log).map Tagged.ev = ((cs nm).map fun c => c.own).flatten)
    (hcar : inc'.carried = inc.carried) (hag : inc'.agreed = inc.agreed)
    (hpair : inc'.pair = inc.pair) (hstart : inc'.start = inc.start)
    (hown : inc'.own = inc.own ++ tail)
    (hok_all : ∀ d ∈ cs nm, TimestampOfferOkWith (hostStaleOffer log cs nm d) d.agreed (entries d.log) d.start.isReopened)
    (hrec : ∀ hIdx, hIdx < log.length → ∀ m ∈ names (log.take hIdx),
      (recordAt cs' (log.take hIdx) m).listening = (recordAt cs (log.take hIdx) m).listening ∧
      tsForNewAt cs' (log.take hIdx) m = tsForNewAt cs (log.take hIdx) m)
    (htrace_old : TimestampOfferOkWith (hostStaleOffer log cs nm inc) inc'.agreed (entries inc'.log) inc'.start.isReopened)
    (hnew : ∀ i x m, (entries inc.log).length ≤ i → (entries inc'.log)[i]? = some (.received x m) →
      (timeWait inc'.agreed (proj ((entries inc'.log).take i)) = true ∨
        (phase inc'.agreed (proj ((entries inc'.log).take i)) = .start ∧ x.seg.isInitialSyn = true ∧
          x.d.action = .replyRst)) →
      if isTwSynDrop inc'.agreed (proj ((entries inc'.log).take i)) x then
        match hostStaleOffer (log ++ suf) cs' nm inc' i with
        | [] => x.d.timestampOffer = tsOfferSetting inc'.agreed ((entries inc'.log).take i) inc'.start.isReopened
        | opts => ∀ o ∈ opts, x.d.timestampOffer = o.getD (tsOfferSetting inc'.agreed ((entries inc'.log).take i) inc'.start.isReopened)
      else x.d.timestampOffer = tsOfferSetting inc'.agreed ((entries inc'.log).take i) inc'.start.isReopened) :
    TimestampOfferOkWith (hostStaleOffer (log ++ suf) cs' nm inc') inc'.agreed (entries inc'.log) inc'.start.isReopened := by
  refine ⟨htrace_old.1, fun i x m hget hcond => ?_⟩
  by_cases hi_lt : i < (entries inc.log).length
  · by_cases hdrop : isTwSynDrop inc'.agreed (proj ((entries inc'.log).take i)) x = true
    · simp only [hdrop, ↓reduceIte]
      have hagree := hostStaleOffer_extendLast_old_agree (suf := suf) hcs hcs' hflat hcar hag hpair hstart hown
        hok_all hrec i x m hi_lt hget hdrop
      cases hst : hostStaleOffer (log ++ suf) cs' nm inc' i with
      | nil =>
        exfalso
        unfold hostStaleOffer at hst
        rw [hcs', incPriorLens_append_singleton] at hst
        simp at hst
      | cons _ _ =>
        intro o ho
        exact hagree o (by rw [hst]; exact ho)
    · have h := htrace_old.2 i x m hget hcond
      simpa [hdrop] using h
  · exact hnew i x m (Nat.le_of_not_lt hi_lt) hget hcond

namespace PrivateHelpers
theorem evIdxOfEntry_append_entry (e : Entry Message) :
    ∀ (evs : List (Ev Message)),
      evIdxOfEntry (evs ++ [.entry e]) (entries evs).length = some evs.length
  | [] => rfl
  | .entry _ :: rest => by
    simp only [List.cons_append, entries, List.length_cons, evIdxOfEntry]
    rw [evIdxOfEntry_append_entry e rest]
    rfl
  | .dropped .. :: rest => by
    simp only [List.cons_append, entries, evIdxOfEntry]
    rw [evIdxOfEntry_append_entry e rest]
    rfl
  | .reset .. :: rest => by
    simp only [List.cons_append, entries, List.length_cons, evIdxOfEntry]
    rw [evIdxOfEntry_append_entry e rest]
    rfl
  | .rebuilt _ :: rest => by
    simp only [List.cons_append, entries, List.length_cons, evIdxOfEntry]
    rw [evIdxOfEntry_append_entry e rest]
    rfl
end PrivateHelpers

namespace PrivateHelpers
theorem hostIdxOfSub_append_self (nm : Nat) (t : Tagged Message) :
    ∀ (log : List (HostEv Message)),
      hostIdxOfSub nm (log ++ [HostEv.conn nm t]) (subLog nm log).length = some log.length
  | [] => by simp [subLog, hostIdxOfSub]
  | a :: rest => by
    match a with
    | .conn m _ =>
      by_cases hmn : m = nm
      · subst hmn
        simp only [List.cons_append, subLog, ↓reduceIte, List.length_cons]
        rw [hostIdxOfSub]
        simp only [↓reduceIte, Option.map_eq_some_iff]
        exact ⟨rest.length, hostIdxOfSub_append_self m t rest, rfl⟩
      · simp only [List.cons_append, subLog, hmn, ↓reduceIte, List.length_cons]
        cases hlen : (subLog nm rest).length <;>
        · rw [hostIdxOfSub]
          simp only [hmn, ↓reduceIte, Option.map_eq_some_iff]
          exact ⟨rest.length, by simpa [hlen] using hostIdxOfSub_append_self nm t rest, rfl⟩
    | .closed .. | .listen .. | .ignored .. | .discarded .. | .refused .. | .cookie .. | .cookieHeld .. | .dropped .. =>
      simp only [List.cons_append, subLog, List.length_cons]
      cases hlen : (subLog nm rest).length <;>
      · rw [hostIdxOfSub]
        simp only [Option.map_eq_some_iff]
        exact ⟨rest.length, by simpa [hlen] using hostIdxOfSub_append_self nm t rest, rfl⟩
end PrivateHelpers

namespace PrivateHelpers
theorem incPriorLens_go_not_mem (c : Inc Message) :
    ∀ (xs : List (Inc Message)) (acc : Nat), c ∉ xs → incPriorLens.go c acc xs = []
  | [], _, _ => rfl
  | d :: rest, acc, hc => by
    have hne : c ≠ d := fun h => hc (h ▸ List.mem_cons_self)
    have hnr : c ∉ rest := fun h => hc (List.mem_cons_of_mem _ h)
    simp only [incPriorLens.go, hne, ↓reduceIte]
    exact incPriorLens_go_not_mem c rest _ hnr
end PrivateHelpers

end Facts

end HostForm

end TcpProtoSpec
