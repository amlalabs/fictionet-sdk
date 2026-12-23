import RfcFormTcpHost.Facts2

open Machines

namespace TcpProtoSpec

variable {Message : Type}

namespace HostForm

open Lookup
open PrivateHelpers

section Facts

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

theorem hostStaleOffer_snoc_new_entry {log : List (HostEv Message)}
    {cs cs' : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {inc : Inc Message} {t : Tagged Message} {x : Rx} {m : RecvMore}
    (ht : t.ev = .entry (.received x m))
    (hcs : cs nm = init ++ [inc])
    (hcs' : cs' nm = init ++ [{ inc with own := inc.own ++ [t.ev] }])
    (hflat : (subLog nm log).map Tagged.ev = ((cs nm).map fun c => c.own).flatten)
    (hnot_in_init : { inc with own := inc.own ++ [t.ev] } ∉ init)
    (hrec : ∀ n ∈ names log, (recordAt cs' log n).listening = (recordAt cs log n).listening ∧
      tsForNewAt cs' log n = tsForNewAt cs log n) :
    hostStaleOffer (log ++ [HostEv.conn nm t]) cs' nm
        { inc with own := inc.own ++ [t.ev] } (entries inc.log).length =
      [(firstMatchingListener cs log inc.pair).map (tsForNewAt cs log)] := by
  let inc' : Inc Message := { inc with own := inc.own ++ [t.ev] }
  have hent_len : (entries inc.log).length = (entries inc.carried).length + (entries inc.own).length := by
    unfold Conn.log; rw [HostCalls.Uniq.entries_append, List.length_append]
  have hge : ¬ (entries inc.log).length < (entries inc'.carried).length := by
    change ¬ (entries inc.log).length < (entries inc.carried).length; omega
  have hsub_idx : (entries inc.log).length - (entries inc'.carried).length = (entries inc.own).length := by
    change (entries inc.log).length - (entries inc.carried).length = (entries inc.own).length; omega
  have hsub_len : (subLog nm log).length =
      init.foldl (fun a d => a + d.own.length) 0 + inc.own.length := by
    have hm := congrArg List.length hflat
    rw [List.length_map, hcs, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append] at hm
    rw [hm, foldl_own_length_eq, Nat.zero_add]
  have hpr : incPriorLens (cs' nm) inc' = [init.foldl (fun a d => a + d.own.length) 0] := by
    rw [hcs', incPriorLens_append_singleton]
    have hemp : incPriorLens init inc' = [] := incPriorLens_go_not_mem inc' init 0 hnot_in_init
    have h1 : { inc with own := inc.own ++ [t.ev] } = inc' := rfl
    rw [h1]
    simp only [hemp, List.nil_append, ↓reduceIte]
  unfold hostStaleOffer
  rw [hpr, List.map_singleton]
  congr 1
  unfold hostOfferAtOffset
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h => absurd h hge)]
  change (match evIdxOfEntry (inc.own ++ [t.ev]) ((entries inc.log).length - (entries inc'.carried).length) with
    | none => none
    | some ownEvIdx =>
      match hostIdxOfSub nm (log ++ [HostEv.conn nm t])
          (init.foldl (fun a d => a + d.own.length) 0 + ownEvIdx) with
      | none => none
      | some hIdx =>
        let pre := (log ++ [HostEv.conn nm t]).take hIdx
        (firstMatchingListener cs' pre inc.pair).map (tsForNewAt cs' pre)) =
    (firstMatchingListener cs log inc.pair).map (tsForNewAt cs log)
  rw [hsub_idx, ht, evIdxOfEntry_append_entry (.received x m) inc.own]
  dsimp only
  rw [← hsub_len, hostIdxOfSub_append_self nm t log]
  dsimp only
  rw [List.take_left, firstMatchingListener_congr (fun n hn => (hrec n hn).1)]
  cases hfl : firstMatchingListener cs log inc.pair with
  | none => rfl
  | some lrNm =>
    have hmem_ml := firstMatchingListener_mem hfl
    unfold matchingListeners at hmem_ml
    have hmem_names : lrNm ∈ names log := List.mem_eraseDups.mp (List.mem_filter.mp hmem_ml).1
    exact congrArg some ((hrec lrNm hmem_names).2)

theorem timestampOfferOkWith_extendLast_of_sent {log suf : List (HostEv Message)}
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
    (hsent : ∀ j x m, (entries inc'.log)[j]? = some (.sent x m) → x.seg.isSynAck = true →
      !(ourSyns (proj ((entries inc'.log).take j))).any (·.isInitialSyn) = true →
      ∀ s, peerInitialSyn (proj ((entries inc'.log).take j)) = some s →
        (!x.seg.tsValues.isEmpty) =
          (match (txs (proj ((entries inc'.log).take j))).find? (fun tx => tx.seg.isSynAck) with
          | some first => !first.seg.tsValues.isEmpty
          | none => passiveSynOffer inc'.agreed ((entries inc'.log).take j) inc'.start.isReopened &&
              !s.tsValues.isEmpty))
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
  refine ⟨hsent, fun i x m hget hcond => ?_⟩
  by_cases hi_lt : i < (entries inc.log).length
  · have hent_eq : entries inc'.log = entries inc.log ++ entries tail := by
      unfold Conn.log; rw [hcar, hown, ← List.append_assoc, HostCalls.Uniq.entries_append]
    have htake_eq : (entries inc'.log).take i = (entries inc.log).take i := by
      rw [hent_eq, List.take_append_of_le_length (Nat.le_of_lt hi_lt)]
    have hget_old : (entries inc.log)[i]? = some (.received x m) := by
      rwa [hent_eq, List.getElem?_append_left hi_lt] at hget
    by_cases hdrop : isTwSynDrop inc'.agreed (proj ((entries inc'.log).take i)) x = true
    · simp only [hdrop, ↓reduceIte]
      have hagree := hostStaleOffer_extendLast_old_agree (suf := suf) hcs hcs' hflat hcar hag hpair hstart hown
        hok_all hrec i x m hi_lt hget hdrop
      cases hst : hostStaleOffer (log ++ suf) cs' nm inc' i with
      | nil =>
        exfalso; unfold hostStaleOffer at hst; rw [hcs', incPriorLens_append_singleton] at hst; simp at hst
      | cons _ _ => intro o ho; exact hagree o (by rw [hst]; exact ho)
    · have hdrop_old : isTwSynDrop inc.agreed (proj ((entries inc.log).take i)) x = false := by
        simpa [hag, htake_eq] using hdrop
      have hndrop_new : isTwSynDrop inc'.agreed (proj ((entries inc'.log).take i)) x = false :=
        Bool.eq_false_iff.mpr hdrop
      have hinc_ts := (hok_all inc (by rw [hcs]; exact List.mem_append_right _ (by simp))).2
        i x m hget_old (by simpa [hag, htake_eq] using hcond)
      simp only [hdrop_old, Bool.false_eq_true, ↓reduceIte] at hinc_ts
      simp only [hndrop_new, Bool.false_eq_true, ↓reduceIte]
      simpa [hag, htake_eq, hstart] using hinc_ts
  · exact hnew i x m (Nat.le_of_not_lt hi_lt) hget hcond

theorem timestampOfferOkWith_extendLast_no_recv {log suf : List (HostEv Message)}
    {cs cs' : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {inc inc' : Inc Message} {tail : List (Ev Message)}
    (hcs : cs nm = init ++ [inc]) (hcs' : cs' nm = init ++ [inc'])
    (hflat : (subLog nm log).map Tagged.ev = ((cs nm).map fun c => c.own).flatten)
    (hcar : inc'.carried = inc.carried) (hag : inc'.agreed = inc.agreed)
    (hpair : inc'.pair = inc.pair) (hstart : inc'.start = inc.start)
    (hown : inc'.own = inc.own ++ tail)
    (hno_recv : ∀ r m, Entry.received r m ∉ entries tail)
    (hok_all : ∀ d ∈ cs nm, TimestampOfferOkWith (hostStaleOffer log cs nm d) d.agreed (entries d.log) d.start.isReopened)
    (hrec : ∀ hIdx, hIdx < log.length → ∀ m ∈ names (log.take hIdx),
      (recordAt cs' (log.take hIdx) m).listening = (recordAt cs (log.take hIdx) m).listening ∧
      tsForNewAt cs' (log.take hIdx) m = tsForNewAt cs (log.take hIdx) m)
    (htrace_old : TimestampOfferOkWith (hostStaleOffer log cs nm inc) inc'.agreed (entries inc'.log) inc'.start.isReopened) :
    TimestampOfferOkWith (hostStaleOffer (log ++ suf) cs' nm inc') inc'.agreed (entries inc'.log) inc'.start.isReopened := by
  refine timestampOfferOkWith_extendLast hcs hcs' hflat hcar hag hpair hstart hown hok_all hrec htrace_old
    fun i x m hge hget _ => ?_
  have hent_eq : entries inc'.log = entries inc.log ++ entries tail := by
    unfold Conn.log; rw [hcar, hown, ← List.append_assoc, HostCalls.Uniq.entries_append]
  rw [hent_eq, List.getElem?_append_right hge] at hget
  exact absurd (List.mem_of_getElem? hget) (hno_recv x m)

private theorem foldl_own_add (xs : List (Inc Message)) (acc : Nat) :
    xs.foldl (fun a d => a + d.own.length) acc = acc + xs.foldl (fun a d => a + d.own.length) 0 := by
  induction xs generalizing acc with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (acc + x.own.length), ih x.own.length]
    omega

namespace PrivateHelpers
theorem mem_incPriorLens_init_mem {xs : List (Inc Message)} {c : Inc Message} {prior : Nat}
    (hpr : prior ∈ incPriorLens xs c) : c ∈ xs := by
  obtain ⟨before, after, hsp, -⟩ := incPriorLens_go_split xs 0 c prior hpr
  rw [hsp]
  simp
end PrivateHelpers

theorem incPriorLens_last_of_not_mem {pre : List (Inc Message)} {c : Inc Message}
    (new : c ∉ pre) :
    incPriorLens (pre ++ [c]) c = [pre.foldl (fun n d => n + d.own.length) 0] := by
  have absent : incPriorLens pre c = [] := by
    cases offsets : incPriorLens pre c with
    | nil => rfl
    | cons n rest =>
      have member : n ∈ incPriorLens pre c := by rw [offsets]; exact List.mem_cons_self
      exact (new (mem_incPriorLens_init_mem member)).elim
  rw [incPriorLens_append_singleton, absent]
  simp

namespace PrivateHelpers
theorem incPriorLens_ne_nil_of_mem {xs : List (Inc Message)} {c : Inc Message}
    (hmem : c ∈ xs) : incPriorLens xs c ≠ [] := by
  obtain ⟨before, after, hsp⟩ := List.mem_iff_append.mp hmem
  intro hemp
  have hp_in : before.foldl (fun acc x => acc + x.own.length) 0 ∈ incPriorLens xs c := by
    unfold incPriorLens
    rw [hsp, incPriorLens_go_append, incPriorLens.go]
    simp only [↓reduceIte]
    exact List.mem_append_right _ List.mem_cons_self
  rw [hemp] at hp_in
  cases hp_in
end PrivateHelpers

theorem hostHandedOff_eq_true_iff {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {nm : Nat} {c : Inc Message} :
    hostHandedOff log cs nm c = true ↔
      incPriorLens (cs nm) c ≠ [] ∧
      ∀ prior ∈ incPriorLens (cs nm) c, hostHandedOffAtOffset log cs nm prior c = true := by
  unfold hostHandedOff
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]

theorem hostHandedOffAtOffset_of_own_nil {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {nm prior : Nat} {c : Inc Message}
    (hown : c.own = []) :
    hostHandedOffAtOffset log cs nm prior c = false := by
  cases h : hostHandedOffAtOffset log cs nm prior c
  · rfl
  · obtain ⟨receipt⟩ := hostHandedOffAtOffset_receipt.mp h
    have bound := receipt.ownBound
    rw [hown] at bound
    cases bound

theorem hostHandedOff_of_own_nil {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {nm : Nat} {c : Inc Message}
    (hown : c.own = []) :
    hostHandedOff log cs nm c = false := by
  unfold hostHandedOff
  cases hne : incPriorLens (cs nm) c with
  | nil => simp
  | cons prior _ =>
    simp [List.all_cons, hostHandedOffAtOffset_of_own_nil hown]

theorem hostHandedOff_one_record_false {nm : Nat} {tl : List (Tagged Message)}
    {cs : Nat → List (Inc Message)} (c : Inc Message) :
    hostHandedOff (tl.map (HostEv.conn nm)) cs nm c = false := by
  cases h : hostHandedOff (tl.map (HostEv.conn nm)) cs nm c
  · rfl
  · exfalso
    obtain ⟨hne, hall⟩ := hostHandedOff_eq_true_iff.mp h
    obtain ⟨prior, hpr⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨receipt⟩ := hostHandedOffAtOffset_receipt.mp (hall prior hpr)
    have atClose := receipt.atClose
    rw [List.getElem?_map] at atClose
    cases read : tl[receipt.index]? with
    | none => rw [read] at atClose; simp at atClose
    | some y =>
      rw [read, Option.map_some, Option.some.injEq] at atClose
      exact receipt.different (HostEv.conn.inj atClose).1.symm

private theorem hostHandedOffAtOffset_congr_step {log₁ log₂ : List (HostEv Message)}
    {cs₁ cs₂ : Nat → List (Inc Message)} {nm prior : Nat} {c₁ c₂ : Inc Message}
    (hpair_c : c₁.pair = c₂.pair) (hag_c : c₁.agreed = c₂.agreed)
    (hown_take : ∀ k < c₁.own.length, c₁.own[k]? = c₂.own[k]?)
    (hlog : ∀ i, i + 1 < log₁.length → i + 1 < log₂.length →
      log₁[i]? = log₂[i]? ∧ log₁[i + 1]? = log₂[i + 1]? ∧
      log₁.take i = log₂.take i ∧ log₁.take (i + 1) = log₂.take (i + 1))
    (hno_extra : ∀ i twNm x t y k,
      twNm ≠ nm → i + 1 < log₁.length → log₁[i]? = some (.conn twNm x) →
      x.ev = .entry (.wire (.closed t .handOff)) →
      log₁[i + 1]? = some (.conn nm y) →
      (subLog nm (log₁.take (i + 1))).length = prior + k →
      k < c₁.own.length →
      i + 1 < log₂.length ∧ k < c₂.own.length)
    (htw_cur : ∀ i twNm x t, i + 1 < log₁.length → i + 1 < log₂.length →
      log₁[i]? = some (.conn twNm x) → log₂[i]? = some (.conn twNm x) →
      x.ev = .entry (.wire (.closed t .handOff)) →
      (current (cs₁ twNm) (subLog twNm (log₂.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)) =
      (current (cs₂ twNm) (subLog twNm (log₂.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)))
    (hrec : ∀ i twNm x t, i + 1 < log₁.length → i + 1 < log₂.length →
      log₁[i]? = some (.conn twNm x) → log₂[i]? = some (.conn twNm x) →
      x.ev = .entry (.wire (.closed t .handOff)) →
      ∀ m ∈ names (log₂.take i),
        (recordAt cs₁ (log₂.take i) m).listening = (recordAt cs₂ (log₂.take i) m).listening)
    (hself_cur : ∀ k < c₁.own.length,
      (current (cs₁ nm) (prior + k)).map (fun p => (p.1 = c₁, entries p.2)) =
      (current (cs₂ nm) (prior + k)).map (fun p => (p.1 = c₂, entries p.2)))
    (h1 : hostHandedOffAtOffset log₁ cs₁ nm prior c₁ = true) :
    hostHandedOffAtOffset log₂ cs₂ nm prior c₂ = true := by
  obtain ⟨receipt⟩ := hostHandedOffAtOffset_receipt.mp h1
  obtain ⟨newSuccessor, newOwnBound⟩ := hno_extra receipt.index receipt.previousName receipt.close
    receipt.time receipt.recipient receipt.ownIndex receipt.different receipt.hasRecipient
    receipt.atClose receipt.closes receipt.atRecipient receipt.offset receipt.ownBound
  obtain ⟨atCloseEq, atRecipientEq, closePrefixEq, recipientPrefixEq⟩ :=
    hlog receipt.index receipt.hasRecipient newSuccessor
  have atClose := atCloseEq.symm.trans receipt.atClose
  have atRecipient := atRecipientEq.symm.trans receipt.atRecipient
  have previousCurrent := receipt.previousCurrent
  have selects := receipt.selects
  have offset := receipt.offset
  rw [closePrefixEq] at previousCurrent selects
  rw [recipientPrefixEq] at offset
  have previousEq := htw_cur receipt.index receipt.previousName receipt.close receipt.time
    receipt.hasRecipient newSuccessor receipt.atClose atClose receipt.closes
  rw [previousCurrent] at previousEq
  cases currentPrevious : current (cs₂ receipt.previousName)
      (subLog receipt.previousName (log₂.take receipt.index)).length with
  | none => rw [currentPrevious] at previousEq; simp at previousEq
  | some previous =>
    obtain ⟨old, oldLog⟩ := previous
    rw [currentPrevious] at previousEq
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at previousEq
    obtain ⟨pairEq, agreedEq, logEq⟩ := previousEq
    rw [firstMatchingListener_congr (hrec receipt.index receipt.previousName receipt.close receipt.time
      receipt.hasRecipient newSuccessor receipt.atClose atClose receipt.closes)] at selects
    have listenerEq := hself_cur receipt.ownIndex receipt.ownBound
    rw [receipt.listenerCurrent] at listenerEq
    cases currentListener : current (cs₂ nm) (prior + receipt.ownIndex) with
    | none => rw [currentListener] at listenerEq; simp at listenerEq
    | some listener =>
      obtain ⟨inc, listenLog⟩ := listener
      rw [currentListener] at listenerEq
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, eq_iff_iff, true_iff] at listenerEq
      obtain ⟨rfl, listenEq⟩ := listenerEq
      have protoEq : proj (entries listenLog) = proj (entries receipt.listenLog) := by rw [listenEq]
      refine hostHandedOffAtOffset_receipt.mpr ⟨{
        receipt with
        previous := old
        previousLog := oldLog
        hasRecipient := newSuccessor
        atClose := atClose
        previousCurrent := currentPrevious
        selects := by rwa [← pairEq]
        atRecipient := atRecipient
        recipientPair := by rw [← pairEq]; exact receipt.recipientPair
        connectionPair := by rw [← hpair_c, ← pairEq, receipt.connectionPair]
        eligible := by rw [← agreedEq, ← logEq]; exact receipt.eligible
        offset := offset
        ownBound := newOwnBound
        ownEvent := by rw [← hown_take receipt.ownIndex receipt.ownBound]; exact receipt.ownEvent
        listenLog := listenLog
        listenerCurrent := currentListener
        listenerLive := by rw [protoEq]; exact receipt.listenerLive
        listenerStart := by rw [← hag_c, protoEq]; exact receipt.listenerStart
        listenerPassivelyOpen := by unfold listens; rw [← listenEq]; exact receipt.listenerPassivelyOpen }⟩

theorem hostHandedOff_append_same {log suf : List (HostEv Message)}
    {cs₁ cs₂ : Nat → List (Inc Message)} {n : Nat}
    (hcs : cs₁ n = cs₂ n)
    (inPrefix : ∀ i donor close t recipient,
      (log ++ suf)[i]? = some (.conn donor close) →
      close.ev = .entry (.wire (.closed t .handOff)) →
      (log ++ suf)[i + 1]? = some (.conn n recipient) → i + 1 < log.length)
    (htw_cur : ∀ i twNm x t, i + 1 < log.length → log[i]? = some (.conn twNm x) →
      x.ev = .entry (.wire (.closed t .handOff)) →
      (current (cs₁ twNm) (subLog twNm (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)) =
      (current (cs₂ twNm) (subLog twNm (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)))
    (hrec : ∀ hIdx, hIdx < log.length → ∀ m ∈ names (log.take hIdx),
      (recordAt cs₁ (log.take hIdx) m).listening = (recordAt cs₂ (log.take hIdx) m).listening) :
    ∀ c ∈ cs₁ n, hostHandedOff (log ++ suf) cs₁ n c = hostHandedOff log cs₂ n c := by
  intro c _
  unfold hostHandedOff
  rw [hcs]
  cases incPriorLens (cs₂ n) c != []
  · simp
  · simp only [Bool.true_and]
    apply List.all_congr rfl
    intro prior
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h1
      refine hostHandedOffAtOffset_congr_step rfl rfl (fun _ _ => rfl)
        (fun i _ hi2 => by
          have hi0 : i < log.length := by omega
          exact ⟨List.getElem?_append_left hi0, List.getElem?_append_left hi2,
            List.take_append_of_le_length (Nat.le_of_lt hi0),
            List.take_append_of_le_length (Nat.le_of_lt hi2)⟩)
        (fun i donor close t recipient _ _ _ atClose closes atRecipient _ within =>
          ⟨inPrefix i donor close t recipient atClose closes atRecipient, within⟩)
        (fun i twNm x t _ hi2 _ hi hx => htw_cur i twNm x t hi2 hi hx)
        (fun i _ _ _ _ hi2 _ _ _ m hm => hrec i (by omega) m hm)
        (fun _ _ => by rw [hcs]) h1
    · intro h2
      refine hostHandedOffAtOffset_congr_step rfl rfl (fun _ _ => rfl)
        (fun i hi1 _ => by
          have hi0 : i < log.length := by omega
          exact ⟨(List.getElem?_append_left hi0).symm, (List.getElem?_append_left hi1).symm,
            (List.take_append_of_le_length (Nat.le_of_lt hi0)).symm,
            (List.take_append_of_le_length (Nat.le_of_lt hi1)).symm⟩)
        (fun i twNm x t _ _ _ hi1 _ _ _ _ hk =>
          ⟨by simp only [List.length_append]; omega, hk⟩)
        (fun i twNm x t hi1 _ hi _ hx => by
          rw [List.take_append_of_le_length (by omega)]
          exact (htw_cur i twNm x t hi1 hi hx).symm)
        (fun i _ _ _ hi1 _ _ _ _ m hm => by
          rw [List.take_append_of_le_length (by omega)] at hm ⊢
          exact (hrec i (by omega) m hm).symm)
        (fun _ _ => by rw [hcs]) h2

theorem twCur_map_extendLast {init : List (Inc Message)} {c c' : Inc Message}
    {tail : List (Ev Message)}
    (hcar : c'.carried = c.carried) (hag : c'.agreed = c.agreed) (hpair : c'.pair = c.pair)
    (hown : c'.own = c.own ++ tail) {k : Nat} (hk : k < init.foldl (fun a d => a + d.own.length) 0 + c.own.length) :
    (current (init ++ [c']) k).map (fun p => (p.1.pair, p.1.agreed, entries p.2)) =
    (current (init ++ [c]) k).map (fun p => (p.1.pair, p.1.agreed, entries p.2)) := by
  induction init generalizing k with
  | nil =>
    have hk' : k < c.own.length := by simpa using hk
    simp only [List.nil_append, current, Option.map_some, Option.some.injEq, Prod.mk.injEq]
    refine ⟨hpair, hag, ?_⟩
    rw [hcar, hown, List.take_append_of_le_length (Nat.le_of_lt hk')]
  | cons d rest ih =>
    simp only [List.foldl_cons, Nat.zero_add] at hk
    rw [foldl_own_add rest d.own.length] at hk
    have hemp1 : rest ++ [c'] ≠ [] := by simp
    have hemp2 : rest ++ [c] ≠ [] := by simp
    obtain ⟨h1, t1, ht1⟩ := List.exists_cons_of_ne_nil hemp1
    obtain ⟨h2, t2, ht2⟩ := List.exists_cons_of_ne_nil hemp2
    rw [List.cons_append, List.cons_append, ht1, ht2]
    simp only [current]
    by_cases hkd : k < d.own.length
    · simp [hkd]
    · simp only [hkd, ↓reduceIte]
      rw [← ht1, ← ht2]
      exact ih (by omega)

theorem twCur_map_reincarnate {init : List (Inc Message)} {c c' d : Inc Message}
    {tail : List (Ev Message)}
    (hcar : c'.carried = c.carried) (hag : c'.agreed = c.agreed) (hpair : c'.pair = c.pair)
    (hown : c'.own = c.own ++ tail) {k : Nat} (hk : k < init.foldl (fun a d => a + d.own.length) 0 + c.own.length) :
    (current (init ++ [c', d]) k).map (fun p => (p.1.pair, p.1.agreed, entries p.2)) =
    (current (init ++ [c]) k).map (fun p => (p.1.pair, p.1.agreed, entries p.2)) := by
  induction init generalizing k with
  | nil =>
    have hk' : k < c.own.length := by simpa using hk
    have hk'' : k < c'.own.length := by rw [hown, List.length_append]; omega
    simp only [List.nil_append, current, hk'', ↓reduceIte,
      Option.map_some, Option.some.injEq, Prod.mk.injEq]
    refine ⟨hpair, hag, ?_⟩
    rw [hcar, hown, List.take_append_of_le_length (Nat.le_of_lt hk')]
  | cons e rest ih =>
    simp only [List.foldl_cons, Nat.zero_add] at hk
    rw [foldl_own_add rest e.own.length] at hk
    have hemp1 : rest ++ [c', d] ≠ [] := by simp
    have hemp2 : rest ++ [c] ≠ [] := by simp
    obtain ⟨h1, t1, ht1⟩ := List.exists_cons_of_ne_nil hemp1
    obtain ⟨h2, t2, ht2⟩ := List.exists_cons_of_ne_nil hemp2
    rw [List.cons_append, List.cons_append, ht1, ht2]
    simp only [current]
    by_cases hke : k < e.own.length
    · simp [hke]
    · simp only [hke, ↓reduceIte]
      rw [← ht1, ← ht2]
      exact ih (by omega)

/-- A completion outside the old host log cannot belong to an earlier incarnation. -/
theorem handoff_init_recipient_in_prefix {log suffix : List (HostEv Message)}
    {nm : Nat} {init : List (Inc Message)}
    (complete : ∀ i donor close t, log[i]? = some (.conn donor close) →
      close.ev = .entry (.wire (.closed t .handOff)) → i + 1 < log.length)
    (newOffsets : ∀ i donor close t received, log.length ≤ i →
      (log ++ suffix)[i]? = some (.conn donor close) →
      close.ev = .entry (.wire (.closed t .handOff)) →
      (log ++ suffix)[i + 1]? = some (.conn nm received) →
      init.foldl (fun a c => a + c.own.length) 0 ≤ (subLog nm ((log ++ suffix).take (i + 1))).length)
    (i donor : Nat) (close : Tagged Message) (t : Nat) (received : Tagged Message)
    (got : (log ++ suffix)[i]? = some (.conn donor close))
    (closes : close.ev = .entry (.wire (.closed t .handOff)))
    (next : (log ++ suffix)[i + 1]? = some (.conn nm received))
    (earlier : (subLog nm ((log ++ suffix).take (i + 1))).length <
      init.foldl (fun a c => a + c.own.length) 0) : i + 1 < log.length := by
  have before : i < log.length := by
    by_contra outside
    exact (Nat.not_le_of_lt earlier) (newOffsets i donor close t received (Nat.le_of_not_lt outside)
      got closes next)
  rw [List.getElem?_append_left before] at got
  exact complete i donor close t got closes

theorem hostHandedOffAtOffset_init_congr {log suf : List (HostEv Message)}
    {cs cs' : Nat → List (Inc Message)} {nm prior : Nat}
    {init tail₁ tail₂ : List (Inc Message)} {u : Inc Message}
    (hcs : cs nm = init ++ tail₁) (hcs' : cs' nm = init ++ tail₂)
    (hpr : prior ∈ incPriorLens init u)
    (previousRecipient : ∀ i donor close t received,
      (log ++ suf)[i]? = some (.conn donor close) →
      close.ev = .entry (.wire (.closed t .handOff)) →
      (log ++ suf)[i + 1]? = some (.conn nm received) →
      (subLog nm ((log ++ suf).take (i + 1))).length <
        init.foldl (fun a c => a + c.own.length) 0 → i + 1 < log.length)
    (htw_cur : ∀ i twNm x t, i + 1 < log.length → log[i]? = some (.conn twNm x) →
      x.ev = .entry (.wire (.closed t .handOff)) →
      (current (cs' twNm) (subLog twNm (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)) =
      (current (cs twNm) (subLog twNm (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)))
    (hrec : ∀ hIdx, hIdx < log.length → ∀ m ∈ names (log.take hIdx),
      (recordAt cs' (log.take hIdx) m).listening = (recordAt cs (log.take hIdx) m).listening) :
    hostHandedOffAtOffset (log ++ suf) cs' nm prior u =
      hostHandedOffAtOffset log cs nm prior u := by
  obtain ⟨before, after, hinit_eq, rfl⟩ := incPriorLens_go_split init 0 u prior hpr
  have hcur_init : ∀ k < u.own.length,
      (current (cs' nm) (before.foldl (fun a d => a + d.own.length) 0 + k)).map
        (fun p => (p.1 = u, entries p.2)) =
      (current (cs nm) (before.foldl (fun a d => a + d.own.length) 0 + k)).map
        (fun p => (p.1 = u, entries p.2)) := by
    intro k hk
    rw [hcs', hcs, hinit_eq, List.append_assoc, List.cons_append, List.append_assoc, List.cons_append]
    rw [current_append_add before (after ++ tail₂) u k hk,
      current_append_add before (after ++ tail₁) u k hk]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h1
    refine hostHandedOffAtOffset_congr_step rfl rfl (fun _ _ => rfl)
      (fun i _ hi2 => by
        have hi0 : i < log.length := by omega
        exact ⟨List.getElem?_append_left hi0, List.getElem?_append_left hi2,
          List.take_append_of_le_length (Nat.le_of_lt hi0),
          List.take_append_of_le_length (Nat.le_of_lt hi2)⟩)
      (fun i twNm x t y k _ _ hi hx hi1 hsub hk => by
        have hlt_init := incPriorLens_mem_lt_total hpr hk
        exact ⟨previousRecipient i twNm x t y hi hx hi1 (by rwa [hsub]), hk⟩)
      (fun i twNm x t _ hi2 _ hi hx => htw_cur i twNm x t hi2 hi hx)
      (fun i _ _ _ _ hi2 _ _ _ m hm => hrec i (by omega) m hm) hcur_init h1
  · intro h2
    refine hostHandedOffAtOffset_congr_step rfl rfl (fun _ _ => rfl)
      (fun i hi1 _ => by
        have hi0 : i < log.length := by omega
        exact ⟨(List.getElem?_append_left hi0).symm, (List.getElem?_append_left hi1).symm,
          (List.take_append_of_le_length (Nat.le_of_lt hi0)).symm,
          (List.take_append_of_le_length (Nat.le_of_lt hi1)).symm⟩)
      (fun i twNm x t _ _ _ hi1 _ _ _ _ hk =>
        ⟨by simp only [List.length_append]; omega, hk⟩)
      (fun i twNm x t hi1 _ hi _ hx => by
        rw [List.take_append_of_le_length (by omega)]
        exact (htw_cur i twNm x t hi1 hi hx).symm)
      (fun i _ _ _ hi1 _ _ _ _ m hm => by
        rw [List.take_append_of_le_length (by omega)] at hm ⊢
        exact (hrec i (by omega) m hm).symm)
      (fun k hk => (hcur_init k hk).symm) h2

theorem hostHandedOffAtOffset_last_extend_imp {log suf : List (HostEv Message)}
    {cs cs' : Nat → List (Inc Message)} {nm : Nat}
    {init tail' : List (Inc Message)} {inc inc' : Inc Message} {tail : List (Ev Message)}
    (hcs : cs nm = init ++ [inc]) (hcs' : cs' nm = init ++ inc' :: tail')
    (hcar : inc'.carried = inc.carried) (hag : inc'.agreed = inc.agreed)
    (hpair : inc'.pair = inc.pair) (hown : inc'.own = inc.own ++ tail)
    (htw_cur : ∀ i twNm x t, i + 1 < log.length → log[i]? = some (.conn twNm x) →
      x.ev = .entry (.wire (.closed t .handOff)) →
      (current (cs' twNm) (subLog twNm (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)) =
      (current (cs twNm) (subLog twNm (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)))
    (hrec : ∀ hIdx, hIdx < log.length → ∀ m ∈ names (log.take hIdx),
      (recordAt cs' (log.take hIdx) m).listening = (recordAt cs (log.take hIdx) m).listening)
    (h_old : hostHandedOffAtOffset log cs nm (init.foldl (fun a d => a + d.own.length) 0) inc = true) :
    hostHandedOffAtOffset (log ++ suf) cs' nm (init.foldl (fun a d => a + d.own.length) 0) inc' = true := by
  refine hostHandedOffAtOffset_congr_step hpair.symm hag.symm
    (fun k hk => by rw [hown, List.getElem?_append_left hk])
    (fun i hi1 _ => by
      have hi0 : i < log.length := by omega
      exact ⟨(List.getElem?_append_left hi0).symm, (List.getElem?_append_left hi1).symm,
        (List.take_append_of_le_length (Nat.le_of_lt hi0)).symm,
        (List.take_append_of_le_length (Nat.le_of_lt hi1)).symm⟩)
    (fun i twNm x t _ _ _ hi1 _ _ _ _ hk =>
      ⟨by simp only [List.length_append]; omega, by rw [hown, List.length_append]; omega⟩)
    (fun i twNm x t hi1 _ hi _ hx => by
      rw [List.take_append_of_le_length (by omega)]
      exact (htw_cur i twNm x t hi1 hi hx).symm)
    (fun i _ _ _ hi1 _ _ _ _ m hm => by
      rw [List.take_append_of_le_length (by omega)] at hm ⊢
      exact (hrec i (by omega) m hm).symm)
    (fun k hk => by
      have hk' : k < inc'.own.length := by rw [hown, List.length_append]; omega
      rw [hcs, hcs', show init ++ [inc] = init ++ inc :: [] from rfl]
      rw [current_append_add init [] inc k hk, current_append_add init tail' inc' k hk']
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      refine ⟨by simp, ?_⟩
      rw [hcar, hown, List.take_append_of_le_length (Nat.le_of_lt hk)])
    h_old

theorem incOk_replace_handedOff_extendLast {log suf : List (HostEv Message)}
    {cs cs' : Nat → List (Inc Message)} {nm : Nat}
    {init tail' : List (Inc Message)} {inc inc' : Inc Message} {tail : List (Ev Message)}
    {s' : Nat → List (Option Bool)}
    (hcs : cs nm = init ++ [inc]) (hcs' : cs' nm = init ++ inc' :: tail')
    (htail'_nil : ∀ u ∈ tail', u.own = [])
    (_hflat : (subLog nm log).map Tagged.ev = ((cs nm).map fun c => c.own).flatten)
    (hcar : inc'.carried = inc.carried) (hag : inc'.agreed = inc.agreed)
    (hpair : inc'.pair = inc.pair) (hown : inc'.own = inc.own ++ tail)
    (hok_old : ∀ d ∈ cs nm, d.Ok cfgOf secret tolPpm cfg (hostStaleOffer log cs nm d) (hostHandedOff log cs nm d))
    (hok_inc' : inc'.Ok cfgOf secret tolPpm cfg s' (hostHandedOff log cs nm inc))
    (hcomp : ∀ i twNm x t, log[i]? = some (.conn twNm x) →
      x.ev = .entry (.wire (.closed t .handOff)) → i + 1 < log.length)
    (newOffsets : ∀ j twNm x t y, log.length ≤ j →
      (log ++ suf)[j]? = some (.conn twNm x) → x.ev = .entry (.wire (.closed t .handOff)) →
      (log ++ suf)[j + 1]? = some (.conn nm y) →
      init.foldl (fun a d => a + d.own.length) 0 ≤ (subLog nm ((log ++ suf).take (j + 1))).length)
    (htw_cur : ∀ i twNm x t, i + 1 < log.length → log[i]? = some (.conn twNm x) →
      x.ev = .entry (.wire (.closed t .handOff)) →
      (current (cs' twNm) (subLog twNm (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)) =
      (current (cs twNm) (subLog twNm (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)))
    (hrec : ∀ hIdx, hIdx < log.length → ∀ m ∈ names (log.take hIdx),
      (recordAt cs' (log.take hIdx) m).listening = (recordAt cs (log.take hIdx) m).listening) :
    inc'.Ok cfgOf secret tolPpm cfg s' (hostHandedOff (log ++ suf) cs' nm inc') := by
  obtain ⟨net, hnet, hev, htr⟩ := hok_inc'
  refine ⟨net, hnet, hev, htr.replace_isnClockDrivenOk fun hf => ?_⟩
  by_cases h_all : hostHandedOff (log ++ suf) cs' nm inc' = true
  · rw [h_all] at hf; cases hf
  · have hf' : ¬ (incPriorLens (cs' nm) inc' ≠ [] ∧
        ∀ prior ∈ incPriorLens (cs' nm) inc', hostHandedOffAtOffset (log ++ suf) cs' nm prior inc' = true) :=
      fun h => h_all (hostHandedOff_eq_true_iff.mpr h)
    have hne' : incPriorLens (cs' nm) inc' ≠ [] :=
      incPriorLens_ne_nil_of_mem (by rw [hcs']; exact List.mem_append_right _ List.mem_cons_self)
    have hex : ∃ prior ∈ incPriorLens (cs' nm) inc',
        hostHandedOffAtOffset (log ++ suf) cs' nm prior inc' = false := by
      by_contra hno
      push Not at hno
      exact hf' ⟨hne', fun p hp => Bool.eq_true_of_not_eq_false (hno p hp)⟩
    obtain ⟨prior, hpr, hp_false⟩ := hex
    rw [hcs', show init ++ inc' :: tail' = (init ++ [inc']) ++ tail' by simp] at hpr
    have hpr' : prior ∈ incPriorLens init inc' ∨ prior = init.foldl (fun a d => a + d.own.length) 0 ∨
        prior ∈ incPriorLens.go inc' ((init ++ [inc']).foldl (fun a d => a + d.own.length) 0) tail' := by
      unfold incPriorLens at hpr
      rw [incPriorLens_go_append, incPriorLens_go_append] at hpr
      simp only [incPriorLens.go, ↓reduceIte, List.mem_append, List.mem_singleton] at hpr
      rcases hpr with (h1 | h2) | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    rcases hpr' with h_init | rfl | h_tail'
    · have hmem_init : inc' ∈ init := mem_incPriorLens_init_mem h_init
      have h_eq := hostHandedOffAtOffset_init_congr (tail₁ := [inc]) (tail₂ := inc' :: tail')
        hcs hcs' h_init (handoff_init_recipient_in_prefix hcomp newOffsets) htw_cur hrec
      rw [h_eq] at hp_false
      have hold_false : hostHandedOff log cs nm inc' = false := by
        cases hh : hostHandedOff log cs nm inc'
        · rfl
        · exfalso
          obtain ⟨_, hall⟩ := hostHandedOff_eq_true_iff.mp hh
          have hpr_old : prior ∈ incPriorLens (cs nm) inc' := by
            rw [hcs, incPriorLens_append_singleton]; exact List.mem_append_left _ h_init
          exact absurd (hall prior hpr_old) (by rw [hp_false]; simp)
      obtain ⟨net1, hnet1, -, htr1⟩ := hok_old inc' (by rw [hcs]; exact List.mem_append_left _ hmem_init)
      rw [hnet] at hnet1; obtain rfl := Option.some.inj hnet1
      exact htr1.isnClockDrivenOk hold_false
    · have h_old_last_false : hostHandedOffAtOffset log cs nm (init.foldl (fun a d => a + d.own.length) 0) inc = false := by
        cases h_old : hostHandedOffAtOffset log cs nm (init.foldl (fun a d => a + d.own.length) 0) inc
        · rfl
        · exfalso
          have h_new_true := hostHandedOffAtOffset_last_extend_imp (suf := suf) hcs hcs' hcar hag hpair hown
            htw_cur hrec h_old
          rw [hp_false] at h_new_true; cases h_new_true
      have h_old_false : hostHandedOff log cs nm inc = false := by
        cases hh : hostHandedOff log cs nm inc
        · rfl
        · exfalso
          obtain ⟨_, hall⟩ := hostHandedOff_eq_true_iff.mp hh
          have hpr_inc : init.foldl (fun a d => a + d.own.length) 0 ∈ incPriorLens (cs nm) inc := by
            rw [hcs, incPriorLens_append_singleton]; simp
          exact absurd (hall _ hpr_inc) (by rw [h_old_last_false]; simp)
      exact htr.isnClockDrivenOk h_old_false
    · obtain ⟨b, _, hsp, -⟩ := incPriorLens_go_split tail' _ inc' prior h_tail'
      have hinc'_nil : inc'.own = [] := htail'_nil inc' (by rw [hsp]; simp)
      have hinc_nil : inc.own = [] := by
        have := congrArg List.length hown
        rw [hinc'_nil] at this
        simp only [List.length_nil, List.length_append] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      have h_old_false : hostHandedOff log cs nm inc = false := hostHandedOff_of_own_nil hinc_nil
      exact htr.isnClockDrivenOk h_old_false

theorem recReads_extendLast_preserve_init {log suf : List (HostEv Message)}
    {cs cs' : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {inc inc' : Inc Message}
    (hcs : cs nm = init ++ [inc]) (hcs' : cs' nm = init ++ [inc'])
    (hflat : (subLog nm log).map Tagged.ev = ((cs nm).map fun c => c.own).flatten)
    (hok_old : ∀ d ∈ cs nm, d.Ok cfgOf secret tolPpm cfg (hostStaleOffer log cs nm d) (hostHandedOff log cs nm d))
    (hok_inc' : inc'.Ok cfgOf secret tolPpm cfg (hostStaleOffer (log ++ suf) cs' nm inc') (hostHandedOff (log ++ suf) cs' nm inc'))
    (previousRecipient : ∀ i donor close t received,
      (log ++ suf)[i]? = some (.conn donor close) →
      close.ev = .entry (.wire (.closed t .handOff)) →
      (log ++ suf)[i + 1]? = some (.conn nm received) →
      (subLog nm ((log ++ suf).take (i + 1))).length <
        init.foldl (fun a c => a + c.own.length) 0 → i + 1 < log.length)
    (htw_cur : ∀ i twNm x t, i + 1 < log.length → log[i]? = some (.conn twNm x) →
      x.ev = .entry (.wire (.closed t .handOff)) →
      (current (cs' twNm) (subLog twNm (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)) =
      (current (cs twNm) (subLog twNm (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)))
    (hrec : ∀ hIdx, hIdx < log.length → ∀ m ∈ names (log.take hIdx),
      (recordAt cs' (log.take hIdx) m).listening = (recordAt cs (log.take hIdx) m).listening ∧
      tsForNewAt cs' (log.take hIdx) m = tsForNewAt cs (log.take hIdx) m) :
    ∀ d ∈ cs' nm, d.Ok cfgOf secret tolPpm cfg (hostStaleOffer (log ++ suf) cs' nm d) (hostHandedOff (log ++ suf) cs' nm d) := by
  intro d hd
  rw [hcs', List.mem_append, List.mem_singleton] at hd
  rcases hd with hd_init | rfl
  · by_cases heq : d = inc'
    · subst heq; exact hok_inc'
    · have hd_cs : d ∈ cs nm := by rw [hcs]; exact List.mem_append_left _ hd_init
      obtain ⟨net, hnet, hev, htr⟩ := hok_old d hd_cs
      have hts_new : TimestampOfferOkWith (hostStaleOffer (log ++ suf) cs' nm d) d.agreed (entries d.log) d.start.isReopened := by
        have hts_old := htr.timestampOfferOk
        refine ⟨hts_old.1, fun i x m hget hcond => ?_⟩
        have h2 := hts_old.2 i x m hget hcond
        by_cases hdrop : isTwSynDrop d.agreed (proj ((entries d.log).take i)) x = true
        · simp only [hdrop, ↓reduceIte] at h2 ⊢
          have hpr_ne : incPriorLens init d ≠ [] := incPriorLens_ne_nil_of_mem hd_init
          have hst_new : hostStaleOffer (log ++ suf) cs' nm d i ≠ [] := by
            unfold hostStaleOffer
            rw [hcs', incPriorLens_append_singleton]
            simp only [heq, ↓reduceIte, List.append_nil]
            intro hemp
            obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _ hpr_ne
            exact absurd (List.mem_map_of_mem (f := fun p => hostOfferAtOffset (log ++ suf) cs' nm p d i) hp0)
              (by rw [hemp]; simp)
          cases hst' : hostStaleOffer (log ++ suf) cs' nm d i with
          | nil => exact absurd hst' hst_new
          | cons o₀ os₀ =>
            intro o ho
            have ho' : o ∈ hostStaleOffer (log ++ suf) cs' nm d i := by rw [hst']; exact ho
            unfold hostStaleOffer at ho'
            rw [hcs', incPriorLens_append_singleton] at ho'
            simp only [heq, ↓reduceIte, List.append_nil, List.mem_map] at ho'
            obtain ⟨prior, hpr, rfl⟩ := ho'
            have hlen_sub : (subLog nm log).length = (init ++ [inc]).foldl (fun a c => a + c.own.length) 0 := by
              rw [foldl_own_length_eq, Nat.zero_add, ← hcs]
              simpa using congrArg List.length hflat
            have hsum : (init ++ [inc]).foldl (fun a c => a + c.own.length) 0 =
                init.foldl (fun a c => a + c.own.length) 0 + inc.own.length := by
              rw [List.foldl_append]; simp
            have ho_eq : hostOfferAtOffset (log ++ suf) cs' nm prior d i =
                hostOfferAtOffset log cs nm prior d i := by
              refine hostOfferAtOffset_append_congr (fun ownEvIdx _ hev => ?_) hrec
              have hown_lt := (evIdxOfEntry_spec d.own _ ownEvIdx hev).1
              have hlt_init := incPriorLens_mem_lt_total hpr hown_lt
              rw [hlen_sub, hsum]; omega
            rw [ho_eq]
            have hpr_old : prior ∈ incPriorLens (cs nm) d := by
              rw [hcs, incPriorLens_append_singleton]
              exact List.mem_append_left _ hpr
            have hst_old_ne : hostStaleOffer log cs nm d i ≠ [] := by
              unfold hostStaleOffer
              intro hemp
              exact absurd (List.mem_map_of_mem (f := fun p => hostOfferAtOffset log cs nm p d i) hpr_old)
                (by rw [hemp]; simp)
            cases hst_old : hostStaleOffer log cs nm d i with
            | nil => exact absurd hst_old hst_old_ne
            | cons _ _ =>
              rw [hst_old] at h2
              exact h2 _ (hst_old ▸ List.mem_map_of_mem hpr_old)
        · simpa [hdrop] using h2
      have hisn_new : IsnClockDrivenOkWith (hostHandedOff (log ++ suf) cs' nm d) (d.own.any Ev.isRebuilt) net (cfgOf secret) d.agreed (entries d.log) d.start.isReopened := by
        intro hf
        have hold_false : hostHandedOff log cs nm d = false := by
          cases hh : hostHandedOff log cs nm d
          · rfl
          · exfalso
            obtain ⟨_, hall⟩ := hostHandedOff_eq_true_iff.mp hh
            have hpr_ne : incPriorLens (cs' nm) d ≠ [] := by
              rw [hcs', incPriorLens_append_singleton]; simp only [heq, ↓reduceIte, List.append_nil]
              exact incPriorLens_ne_nil_of_mem hd_init
            have hf' : ¬ (incPriorLens (cs' nm) d ≠ [] ∧
                ∀ prior ∈ incPriorLens (cs' nm) d, hostHandedOffAtOffset (log ++ suf) cs' nm prior d = true) :=
              fun h => by rw [hostHandedOff_eq_true_iff.mpr h] at hf; cases hf
            have hex : ∃ prior ∈ incPriorLens (cs' nm) d,
                hostHandedOffAtOffset (log ++ suf) cs' nm prior d = false := by
              by_contra hno; push Not at hno
              exact hf' ⟨hpr_ne, fun p hp => Bool.eq_true_of_not_eq_false (hno p hp)⟩
            obtain ⟨prior, hpr, hp_f⟩ := hex
            rw [hcs', incPriorLens_append_singleton] at hpr
            simp only [heq, ↓reduceIte, List.append_nil] at hpr
            have h_eq := hostHandedOffAtOffset_init_congr (tail₁ := [inc]) (tail₂ := [inc'])
              hcs hcs' hpr previousRecipient htw_cur (fun hIdx hlt m hm => (hrec hIdx hlt m hm).1)
            rw [h_eq] at hp_f
            have hpr_old : prior ∈ incPriorLens (cs nm) d := by
              rw [hcs, incPriorLens_append_singleton]; exact List.mem_append_left _ hpr
            exact absurd (hall prior hpr_old) (by rw [hp_f]; simp)
        exact htr.isnClockDrivenOk hold_false
      exact ⟨net, hnet, hev, (htr.replace_timestampOfferOk hts_new).replace_isnClockDrivenOk hisn_new⟩
  · exact hok_inc'

theorem hostOfferAtOffset_of_own_nil {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {nm prior entryIdx : Nat} {c : Inc Message} (hown : c.own = []) :
    hostOfferAtOffset log cs nm prior c entryIdx = none := by
  unfold hostOfferAtOffset
  dsimp only
  split
  · rfl
  · cases hev : evIdxOfEntry c.own (entryIdx - (entries c.carried).length) with
    | none => rfl
    | some idx =>
      have := (evIdxOfEntry_spec c.own _ idx hev).1
      rw [hown] at this
      cases this

end Facts

end HostForm

end TcpProtoSpec
