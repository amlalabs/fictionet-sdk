import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Data.EndpointFinish
import TcpLayer.Lemmas.Data.Align
import TcpLayer.Lemmas.Data.Kept
/-! # Universal `OnTime` / `Recoverable` constructor (`TcpLayerTopDataOnTime`)

Combines:
* `TcpLayerTopDataEndpointFinish.endpoint_reclaim_finish_with` (pure endpoint finish suffix),
* `TcpLayerTopRecoverable` (`HostReads` helpers),
* `TcpLayerTopDataAlign.ackDeadlines_and_fresh_of_recoverable` (prefix alignment & ACK deadline extraction),
* `HostCalls.drainAll` (draining owed resets & pending reports)

to prove:
* `finishEntryToCalls`: maps each `ValidFinishEntry` to an `Own` `CallsEv` at time `t`.
* `hostReads_append_finish`: extending a live record's last incarnation by a `ValidFinishEntry`
  suffix preserves `HostReads` (including `IncReopens` for all 4 `Start` cases!).
* `host_finish_live_records`: finishes any finite set of live records + drains `owedState`
  and `pendingReports` at time `t`, yielding `(HostCalls.form ...).Recoverable l' t`!
-/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv (Msg)
open TcpLayerTopRecoverable
open TcpLayerTopDataEndpointFinish TcpLayerTopDataAlign TcpLayerTopDataKept

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataOnTime

variable {Message : Type}

private theorem proj_append (xs ys : List (Entry Message)) :
    proj (xs ++ ys) = proj xs ++ proj ys :=
  List.filterMap_append

private theorem withPrefixAux_append (acc xs ys : List Event) :
    withPrefixAux acc (xs ++ ys) = withPrefixAux acc xs ++ withPrefixAux (acc ++ xs) ys := by
  induction xs generalizing acc with
  | nil => simp [withPrefixAux]
  | cons a t ih =>
    simp only [List.cons_append, withPrefixAux, ih, List.append_assoc, List.nil_append]

private theorem withPrefix_append (xs ys : List Event) :
    withPrefix (xs ++ ys) = withPrefix xs ++ withPrefixAux xs ys := by
  simpa [withPrefix] using withPrefixAux_append [] xs ys

private theorem sndState_snoc_rst (a : Agreed) (p : List Event) (tx : Tx)
    (hrst : tx.seg.header.flags.rst = true) :
    sndState a (p ++ [.sent tx]) = sndState a p := by
  unfold sndState
  rw [withPrefix_append, List.foldl_append]
  simp only [withPrefixAux, List.foldl_cons, List.foldl_nil, sndStep, hrst, Bool.true_or, ↓reduceIte]

/-! ## `finishEntryToCalls`: converting `ValidFinishEntry` to `CallsEv` -/

def finishEntryToCalls (nm : Nat) (p : Pair Address) : Entry Message → CallsEv Message
  | .report t r => .queueReport nm t r
  | .sent tx m => .host (.conn nm ⟨some p, none, .entry (.sent tx m)⟩)
  | e => .host (.conn nm ⟨none, none, .entry e⟩)

def finishEntryToTag (p : Pair Address) : Entry Message → Tagged Message
  | .report t r => ⟨none, none, .entry (.report t r)⟩
  | .sent tx m => ⟨some p, none, .entry (.sent tx m)⟩
  | e => ⟨none, none, .entry e⟩

theorem finishEntryToCalls_toHostLog (nm : Nat) (p : Pair Address) (suf : List (Entry Message)) :
    toHostLog (suf.map (finishEntryToCalls nm p)) =
      suf.map (fun e => HostEv.conn nm (finishEntryToTag p e)) := by
  induction suf with
  | nil => rfl
  | cons e rest ih =>
    cases e <;> simp [finishEntryToCalls, finishEntryToTag, toHostLog, ih]

theorem finishEntryToTag_ev (p : Pair Address) (e : Entry Message) :
    (finishEntryToTag p e).ev = .entry e := by
  cases e <;> rfl

theorem finishEntryToCalls_own {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {net : Network} {p : Pair Address} {t : Nat} {nm : Nat} {e : Entry Message}
    (hvf : ValidFinishEntry net p t e) :
    (HostCalls.form Message cfgOf secret tolPpm cfg).Own (finishEntryToCalls nm p e) := by
  rcases hvf.2.2.2.2.2 with ⟨t0, rfl⟩ | ⟨tx, m, rfl⟩ | ⟨t0, c, rfl⟩ | ⟨t0, r, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem finishEntryToCalls_time {net : Network} {p : Pair Address} {t : Nat} {nm : Nat}
    {e : Entry Message} (hvf : ValidFinishEntry net p t e) :
    (finishEntryToCalls nm p e).time = some t := by
  have ht : e.time = t := hvf.2.2.1
  rcases hvf.2.2.2.2.2 with ⟨t0, rfl⟩ | ⟨tx, m, rfl⟩ | ⟨t0, c, rfl⟩ | ⟨t0, r, rfl⟩
  · simpa [finishEntryToCalls, CallsEv.time, HostEv.time, Ev.time, Entry.time] using ht
  · simpa [finishEntryToCalls, CallsEv.time, HostEv.time, Ev.time, Entry.time] using ht
  · simpa [finishEntryToCalls, CallsEv.time, HostEv.time, Ev.time, Entry.time] using ht
  · simpa [finishEntryToCalls, CallsEv.time, Entry.time] using ht

theorem finishEntryToCalls_owedStep {net : Network} {p : Pair Address} {t : Nat} {nm : Nat}
    {e : Entry Message} (hvf : ValidFinishEntry net p t e) (st : OwedState) :
    HostCalls.owedStep st (finishEntryToCalls nm p e) = some st := by
  rcases hvf.2.2.2.2.2 with ⟨t0, rfl⟩ | ⟨tx, m, rfl⟩ | ⟨t0, c, rfl⟩ | ⟨t0, r, rfl⟩ <;> rfl

theorem finishEntryToCalls_owedFrom {net : Network} {p : Pair Address} {t : Nat} {nm : Nat}
    {suf : List (Entry Message)} (hvf : ∀ e ∈ suf, ValidFinishEntry net p t e) (st : OwedState) :
    owedFrom st (suf.map (finishEntryToCalls nm p)) = some st := by
  induction suf with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, owedFrom, finishEntryToCalls_owedStep (hvf e List.mem_cons_self)]
    exact ih (fun x hx => hvf x (List.mem_cons_of_mem _ hx))

theorem finishEntryToCalls_pendingReportsFrom {net : Network} {p : Pair Address} {t : Nat} {nm : Nat}
    {suf : List (Entry Message)} (hvf : ∀ e ∈ suf, ValidFinishEntry net p t e)
    (prs : List (Nat × Report)) :
    ∃ prs', pendingReportsFrom prs (suf.map (finishEntryToCalls nm p)) = some prs' := by
  induction suf generalizing prs with
  | nil => exact ⟨prs, rfl⟩
  | cons e rest ih =>
    rcases (hvf e List.mem_cons_self).2.2.2.2.2 with ⟨t0, rfl⟩ | ⟨tx, m, rfl⟩ | ⟨t0, c, rfl⟩ | ⟨t0, r, rfl⟩
    · exact ih (fun x hx => hvf x (List.mem_cons_of_mem _ hx)) prs
    · exact ih (fun x hx => hvf x (List.mem_cons_of_mem _ hx)) prs
    · exact ih (fun x hx => hvf x (List.mem_cons_of_mem _ hx)) prs
    · exact ih (fun x hx => hvf x (List.mem_cons_of_mem _ hx)) (upsertReport prs nm r)

theorem finishEntryToTag_tagOk {net : Network} {p : Pair Address} {t : Nat}
    {e : Entry Message} (hvf : ValidFinishEntry net p t e) :
    TagOk p (finishEntryToTag p e) := by
  rcases hvf.2.2.2.2.2 with ⟨t0, rfl⟩ | ⟨tx, m, rfl⟩ | ⟨t0, c, rfl⟩ | ⟨t0, r, rfl⟩
  · refine ⟨fun q h => by simp [finishEntryToTag] at h,
      fun h => by simp [finishEntryToTag, Ev.addressed] at h,
      fun lp rp la h => by simp [finishEntryToTag, Ev.ends] at h, trivial⟩
  · obtain ⟨hsp, hdp, hloc, _, _⟩ := hvf.2.2.2.2.1 tx m rfl
    refine ⟨fun q h => by simp [finishEntryToTag] at h; exact h.symm,
      fun _ => rfl,
      fun lp rp la h => by
        simp only [finishEntryToTag, Ev.ends, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hsp, hdp, hloc⟩,
      trivial⟩
  · refine ⟨fun q h => by simp [finishEntryToTag] at h,
      fun h => by simp [finishEntryToTag, Ev.addressed] at h,
      fun lp rp la h => by simp [finishEntryToTag, Ev.ends] at h, trivial⟩
  · refine ⟨fun q h => by simp [finishEntryToTag] at h,
      fun h => by simp [finishEntryToTag, Ev.addressed] at h,
      fun lp rp la h => by simp [finishEntryToTag, Ev.ends] at h, trivial⟩

/-! ## `HostReads` extension by a `ValidFinishEntry` suffix -/

/-- Extending `c` by a list of `Ev`s. -/
def extendOwn (c : Inc Message) (evs : List (Ev Message)) : Inc Message :=
  { c with own := c.own ++ evs }

private theorem incAt_pair_extendOwn (pre : List (Inc Message)) (c : Inc Message)
    (evs : List (Ev Message)) (k : Nat) (hk : k < total pre + c.own.length) :
    (incAt (pre ++ [extendOwn c evs]) k).map Inc.pair = (incAt (pre ++ [c]) k).map Inc.pair := by
  rw [incAt_append, incAt_append]
  by_cases hlt : k < total pre
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    have h1 : k - total pre < c.own.length := by omega
    have h2 : k - total pre < (extendOwn c evs).own.length := by simp [extendOwn]; omega
    simp only [incAt, h1, h2, ↓reduceIte, Option.map_some]
    rfl

private theorem incAt_new_extendOwn (pre : List (Inc Message)) (c : Inc Message)
    (evs : List (Ev Message)) (k : Nat)
    (hge : total pre + c.own.length ≤ k) (hlt : k < total pre + c.own.length + evs.length) :
    incAt (pre ++ [extendOwn c evs]) k = some (extendOwn c evs) := by
  rw [incAt_append]
  have h1 : ¬ k < total pre := by omega
  have h2 : k - total pre < (extendOwn c evs).own.length := by simp [extendOwn]; omega
  simp [h1, h2, incAt]

private theorem current_key_extendOwn (c : Inc Message) (evs : List (Ev Message)) :
    ∀ (pre : List (Inc Message)) (k : Nat), k ≤ total pre + c.own.length →
      (current (pre ++ [extendOwn c evs]) k).map TcpLayerTopRecoverable.key =
        (current (pre ++ [c]) k).map TcpLayerTopRecoverable.key
  | [], k, hk => by
    have hk' : k ≤ c.own.length := by simpa [total] using hk
    simp [current, TcpLayerTopRecoverable.key, extendOwn, List.take_append_of_le_length hk']
  | a :: pre, k, hk => by
    rw [List.cons_append, List.cons_append, current_cons_ne (by simp), current_cons_ne (by simp)]
    split
    · rfl
    · rw [total_cons] at hk
      exact current_key_extendOwn c evs pre (k - a.own.length) (by omega)

private theorem current_tail_extendOwn (c : Inc Message) (evs : List (Ev Message)) :
    ∀ (pre : List (Inc Message)) (k : Nat), total pre + c.own.length ≤ k →
      current (pre ++ [extendOwn c evs]) k =
        some (extendOwn c evs, c.carried ++ (c.own ++ evs).take (k - total pre))
  | [], k, _ => by simp [current, extendOwn, total]
  | a :: pre, k, hk => by
    rw [total_cons] at hk
    rw [List.cons_append, current_cons_ne (by simp), total_cons]
    have hnot : ¬ k < a.own.length := by omega
    simp only [hnot, ↓reduceIte]
    have hsub : k - a.own.length - total pre = k - (a.own.length + total pre) := by omega
    rw [current_tail_extendOwn c evs pre (k - a.own.length) (by omega), hsub]

private theorem names_map_conn (nm : Nat) (xs : List (Tagged Message)) :
    names (xs.map (HostEv.conn nm)) = xs.map (fun _ => nm) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [names, ih]

private theorem subLog_map_conn (n nm : Nat) (xs : List (Tagged Message)) :
    subLog n (xs.map (HostEv.conn nm)) = if nm = n then xs else [] := by
  induction xs with
  | nil => simp [subLog]
  | cons x rest ih =>
    by_cases h : nm = n
    · subst h; simp [subLog, ih]
    · have hne : n ≠ nm := Ne.symm h
      simp [subLog, h, hne, ih]

private theorem awaitsAt_append_nonOpen (n nm : Nat) (xs : List (Tagged Message))
    (L : List (HostEv Message)) (hno : ∀ x ∈ xs, x.ev.isOpen = false) :
    awaitsAt n (L ++ xs.map (HostEv.conn nm)) = awaitsAt n L := by
  unfold awaitsAt
  rw [subLog_append, subLog_map_conn]
  by_cases h : nm = n
  · simp only [h, ↓reduceIte]
    congr 1
    rw [List.filterMap_append]
    suffices h2 : List.filterMap _ xs = [] by rw [h2, List.append_nil]
    exact List.filterMap_eq_nil_iff.mpr (fun x hx => by simp [hno x hx])
  · simp [h]

private theorem phase_snoc_finish_rst (a : Agreed) (p : List Event) (tx : Tx)
    (hrst : tx.seg.header.flags.rst = true) (hsyn : tx.seg.isSyn = false) :
    phase a (p ++ [.sent tx]) = phase a p := by
  have hrxs : rxs (p ++ [.sent tx]) = rxs p := by simp [rxs, List.filterMap_append, Event.rx?]
  have hpsyn : peerSyn (p ++ [.sent tx]) = peerSyn p := by unfold peerSyn; rw [hrxs]
  have htxs : txs (p ++ [.sent tx]) = txs p ++ [tx] := by simp [txs, List.filterMap_append, Event.tx?]
  have hsyns : ourSyns (p ++ [.sent tx]) = ourSyns p := by
    unfold ourSyns; rw [htxs, List.map_append, List.filter_append]; simp [hsyn]
  have hfin : ourFinSeq (p ++ [.sent tx]) = ourFinSeq p := by
    unfold ourFinSeq; rw [htxs, List.find?_append]; simp [hrst]
  unfold phase established
  rw [hpsyn, hsyns, hfin, sndState_snoc_rst _ _ _ hrst]

private theorem phase_snoc_finish_closed (a : Agreed) (p : List Event) (t : Nat) (cl : CloseCause) :
    phase a (p ++ [.closed t cl]) = phase a p := by
  have hrxs : rxs (p ++ [.closed t cl]) = rxs p := by simp [rxs, List.filterMap_append, Event.rx?]
  have htxs : txs (p ++ [.closed t cl]) = txs p := by simp [txs, List.filterMap_append, Event.tx?]
  have hs : sndState a (p ++ [.closed t cl]) = sndState a p := by
    unfold sndState
    rw [withPrefix_append, List.foldl_append]
    simp only [withPrefixAux, List.foldl_cons, List.foldl_nil, sndStep]
  unfold phase established peerSyn ourSyns ourFinSeq
  rw [hrxs, htxs, hs]

private theorem phase_append_finish {net : Network} {p : Pair Address} {t : Nat}
    (a : Agreed) (before : List Event) {suf : List (Entry Message)}
    (hvf : ∀ e ∈ suf, ValidFinishEntry net p t e)
    (hrst_only : ∀ tx m, .sent tx m ∈ suf → tx.seg.header.flags.rst = true ∧ tx.seg.isSyn = false) :
    phase a (before ++ proj suf) = phase a before := by
  induction suf using List.reverseRecOn with
  | nil => simp [proj]
  | append_singleton init e ih =>
    rw [proj_append, ← List.append_assoc]
    have hpre := ih (fun x hx => hvf x (List.mem_append_left _ hx))
      (fun tx m hm => hrst_only tx m (List.mem_append_left _ hm))
    rcases (hvf e (List.mem_append_right _ List.mem_cons_self)).2.2.2.2.2 with
      ⟨t0, rfl⟩ | ⟨tx, m, rfl⟩ | ⟨t0, cl, rfl⟩ | ⟨t0, r, rfl⟩
    · change phase a (before ++ proj init ++ []) = _
      rw [List.append_nil]; exact hpre
    · obtain ⟨hrst, hsyn⟩ := hrst_only tx m (List.mem_append_right _ List.mem_cons_self)
      change phase a (before ++ proj init ++ [.sent tx]) = _
      rw [phase_snoc_finish_rst _ _ _ hrst hsyn]; exact hpre
    · change phase a (before ++ proj init ++ [.closed t0 cl]) = _
      rw [phase_snoc_finish_closed]; exact hpre
    · change phase a (before ++ proj init ++ []) = _
      rw [List.append_nil]; exact hpre

/-- **Multi-event finish step through `HostReads`:** appending a non-empty `ValidFinishEntry`
suffix (with every `.sent` being a non-SYN RST) to record `nm`'s last incarnation `c` at time `t`
preserves `HostReads`. -/
theorem hostReads_append_finish {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {net : Network} {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Message)} {c : Inc Message} (hcs : cs nm = pre ++ [c])
    {t : Nat} {suf : List (Entry Message)} (hne : suf ≠ [])
    (hvf : ∀ e ∈ suf, ValidFinishEntry net c.pair t e)
    (noHardIcmp : ∀ t passive, Entry.wire (.closed t (.hardIcmp passive)) ∉ suf)
    (hrst_only : ∀ tx m, .sent tx m ∈ suf → tx.seg.header.flags.rst = true ∧ tx.seg.isSyn = false)
    (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (hnext : nextStart (extendOwn c (suf.map Ev.entry)).toConn = .fresh)
    (hok : (extendOwn c (suf.map Ev.entry)).Ok cfgOf secret tolPpm cfg)
    (hre : IncReopens cfgOf secret tolPpm (pre ++ [extendOwn c (suf.map Ev.entry)])) :
    let xs : List (Tagged Message) := suf.map (finishEntryToTag c.pair)
    let cs' : Nat → List (Inc Message) := fun n =>
      if n = nm then pre ++ [extendOwn c (suf.map Ev.entry)] else cs n
    HostReads cfgOf secret tolPpm cfg (L ++ xs.map (HostEv.conn nm)) cs' := by
  intro xs cs'
  set c' := extendOwn c (suf.map Ev.entry) with hc'
  obtain ⟨hrec, hrules⟩ := hR
  have hcs'nm : cs' nm = pre ++ [c'] := by simp [cs', hc']
  have hcs'ne : ∀ n, n ≠ nm → cs' n = cs n := fun n h => by simp [cs', h]
  have hxs_ev : xs.map Tagged.ev = suf.map Ev.entry := by
    simp only [xs, List.map_map]
    apply List.map_congr_left
    intro e _; exact finishEntryToTag_ev c.pair e
  have hxs_len : xs.length = suf.length := List.length_map _
  have hxs_noOpen : ∀ x ∈ xs, x.ev.isOpen = false := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    rw [finishEntryToTag_ev]
    rcases (hvf e he).2.2.2.2.2 with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hxs_noCall : ∀ x ∈ xs, x.ev.openCall = none := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    rw [finishEntryToTag_ev]
    rcases (hvf e he).2.2.2.2.2 with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hxs_time : ∀ x ∈ xs, x.ev.time = some t := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    rw [finishEntryToTag_ev]
    simp only [Ev.time, (hvf e he).2.2.1]
  have hxs_tag : ∀ x ∈ xs, TagOk c.pair x := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact finishEntryToTag_tagOk (hvf e he)
  have hxs_evOk : ∀ x ∈ xs, ∀ (cs₀ : Nat → List (Inc Message)) P, EvOk cs₀ P (.conn nm x) := by
    intro x hx cs₀ P
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    rcases (hvf e he).2.2.2.2.2 with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨t0, cause, rfl⟩ | ⟨_, _, rfl⟩
    · simp [EvOk, finishEntryToTag]
    · simp [EvOk, finishEntryToTag]
    · cases cause with
      | hardIcmp passive => exact False.elim (noHardIcmp t0 passive he)
      | _ => simp [EvOk, finishEntryToTag]
    · simp [EvOk, finishEntryToTag]
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9⟩ := hrec nm hnm
  rw [hcs] at hR1 hR2 hR3 hR4 hR5 hR6 hR8 hR9
  have hlen : (subLog nm L).length = total pre + c.own.length := by
    have := congrArg List.length hR6
    simp only [List.length_map] at this
    rw [this]; simp [total]
  have hrecAt : ∀ i n, recordAt cs' (L.take i) n = recordAt cs (L.take i) n := by
    intro i n; unfold recordAt
    by_cases hn : n = nm
    · subst hn; rw [hcs'nm, hcs]
      apply stateOf_congr
      exact current_key_extendOwn c (suf.map Ev.entry) pre _ (by have := subLog_take_length_le n L i; omega)
    · rw [hcs'ne n hn]
  have hcurr : ∀ i n, (current (cs' n) (subLog n (L.take i)).length).map TcpLayerTopRecoverable.key =
      (current (cs n) (subLog n (L.take i)).length).map TcpLayerTopRecoverable.key := by
    intro i n
    by_cases hn : n = nm
    · subst hn; rw [hcs'nm, hcs]
      exact current_key_extendOwn c (suf.map Ev.entry) pre _ (by have := subLog_take_length_le n L i; omega)
    · rw [hcs'ne n hn]
  have htsAt : ∀ i n, tsForNewAt cs' (L.take i) n = tsForNewAt cs (L.take i) n := by
    intro i n
    have read (cs₀ : Nat → List (Inc Message)) :
        tsForNewAt cs₀ (L.take i) n =
          (((current (cs₀ n) (subLog n (L.take i)).length).map TcpLayerTopRecoverable.key).map
            (fun k => timestampOfferNow k.1 (entries k.2.2))).getD false := by
      unfold tsForNewAt
      generalize current (cs₀ n) (subLog n (L.take i)).length = cur
      cases cur <;> rfl
    rw [read cs', read cs, hcurr i n]
  -- TCB monotonicity for any prefix `j` of `xs` appended to `L`
  have htcbs_sub : ∀ j p,
      p ∈ (recordAt cs' (L ++ (xs.take j).map (HostEv.conn nm)) nm).tcbs →
      p ∈ (recordAt cs L nm).tcbs := by
    intro j p hp
    unfold recordAt at hp ⊢
    have hno_tk : ∀ x ∈ xs.take j, x.ev.isOpen = false := fun x hx => hxs_noOpen x (List.mem_of_mem_take hx)
    rw [awaitsAt_append_nonOpen nm nm (xs.take j) L hno_tk] at hp
    rw [subLog_append, subLog_map_conn] at hp
    simp only [↓reduceIte, List.length_append] at hp
    rw [hcs'nm, hlen] at hp
    rw [hcs, hlen]
    have hcur_new := current_tail_extendOwn c (suf.map Ev.entry) pre
      (total pre + c.own.length + (xs.take j).length) (by omega)
    have hcur_old := current_last c pre
    unfold stateOf at hp ⊢
    rw [hcur_new] at hp; rw [hcur_old]
    have hsub_idx : total pre + c.own.length + (xs.take j).length - total pre =
        c.own.length + (xs.take j).length := by omega
    rw [hsub_idx, List.take_append] at hp
    have htk1 : c.own.take (c.own.length + (xs.take j).length) = c.own :=
      List.take_of_length_le (by omega)
    have htk2 : c.own.length + (xs.take j).length - c.own.length = (xs.take j).length := by omega
    rw [htk1, htk2] at hp
    -- Now `c.carried ++ (c.own ++ (suf.map Ev.entry).take (xs.take j).length)`
    have hpro_eq : proj (entries (c.carried ++ (c.own ++ (suf.map Ev.entry).take (xs.take j).length))) =
        c.proto ++ proj (suf.take (xs.take j).length) := by
      rw [← List.append_assoc, entries_append, proj_append, ← List.map_take]
      have hent_map : ∀ es : List (Entry Message), entries (es.map Ev.entry) = es := by
        intro es; induction es with
        | nil => rfl
        | cons a tl ih => simp [entries, ih]
      rw [hent_map]; rfl
    dsimp only [extendOwn] at hp ⊢
    rw [hpro_eq] at hp
    have hlast_call_eq : ∀ {α : Type} (f : UserCall → Option α),
        lastCall (entries (c.carried ++ (c.own ++ (suf.map Ev.entry).take (xs.take j).length))) f =
        lastCall (entries (c.carried ++ c.own)) f := by
      intro α f
      have hent_map : ∀ es : List (Entry Message), entries (es.map Ev.entry) = es := by
        intro es; induction es with
        | nil => rfl
        | cons a tl ih => simp [entries, ih]
      rw [← List.append_assoc, entries_append, ← List.map_take, hent_map]
      unfold lastCall
      rw [List.reverse_append, List.filterMap_append]
      rw [List.filterMap_eq_nil_iff.mpr, List.nil_append]
      intro e he
      have he' : e ∈ suf := List.mem_of_mem_take (List.mem_reverse.mp he)
      rcases (hvf e he').2.2.2.2.2 with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
    have hlis_eq : listens (c.carried ++ (c.own ++ (suf.map Ev.entry).take (xs.take j).length)) =
        listens (c.carried ++ c.own) := by
      unfold listens; rw [hlast_call_eq]
    have hact_eq : activeOpen (c.carried ++ (c.own ++ (suf.map Ev.entry).take (xs.take j).length)) =
        activeOpen (c.carried ++ c.own) := by
      unfold activeOpen; rw [hlast_call_eq]
    rw [hlis_eq, hact_eq] at hp
    have hcp : proj (entries (c.carried ++ c.own)) = c.proto := rfl
    rw [hcp]
    have hend_app : ∀ p₁ p₂ : List Event, ended p₁ = true → ended (p₁ ++ p₂) = true := by
      intro p₁ p₂ h
      induction p₂ using List.reverseRecOn with
      | nil => simpa using h
      | append_singleton pre e ih =>
        rw [← List.append_assoc, ResetProgress.ended_append, ih]; rfl
    cases hend0 : ended c.proto with
    | true =>
      have : ended (c.proto ++ proj (suf.take (xs.take j).length)) = true := hend_app _ _ hend0
      simp only [this, ↓reduceIte] at hp; cases hp
    | false =>
      simp only [hend0, Bool.false_eq_true, ↓reduceIte]
      cases hph0 : (phase c.agreed c.proto == .start) with
      | true =>
        simp only [↓reduceIte]
        have hph_eq : phase c.agreed c.proto = .start := by simpa using hph0
        have hkeep : ended (c.proto ++ proj (suf.take (xs.take j).length)) = true ∨
            phase c.agreed (c.proto ++ proj (suf.take (xs.take j).length)) = .start := by
          have hsub_s : ∀ e ∈ suf.take (xs.take j).length, ValidFinishEntry net c.pair t e :=
            fun e he => hvf e (List.mem_of_mem_take he)
          have hrst_s : ∀ tx m, .sent tx m ∈ suf.take (xs.take j).length →
              tx.seg.header.flags.rst = true ∧ tx.seg.isSyn = false :=
            fun tx m hm => hrst_only tx m (List.mem_of_mem_take hm)
          generalize suf.take (xs.take j).length = sub at hsub_s hrst_s ⊢
          induction sub using List.reverseRecOn with
          | nil => right; simpa [proj] using hph_eq
          | append_singleton init e ih =>
            rw [proj_append, ← List.append_assoc]
            rcases ih (fun x hx => hsub_s x (List.mem_append_left _ hx))
                (fun tx m hm => hrst_s tx m (List.mem_append_left _ hm)) with he | hp'
            · left; exact hend_app _ _ he
            · rcases (hsub_s e (List.mem_append_right _ List.mem_cons_self)).2.2.2.2.2 with
                ⟨t0, rfl⟩ | ⟨tx, m, rfl⟩ | ⟨t0, cl, rfl⟩ | ⟨t0, r, rfl⟩
              · right
                have h0 : proj ([Entry.reclaimed t0] : List (Entry Message)) = [] := rfl
                rw [h0, List.append_nil]; exact hp'
              · obtain ⟨hrst, hsyn⟩ := hrst_s tx m (List.mem_append_right _ List.mem_cons_self)
                right
                have hp_ev : proj ([Entry.sent tx m] : List (Entry Message)) = [Event.sent tx] := rfl
                rw [hp_ev]
                have hrxs : rxs (c.proto ++ proj init ++ [.sent tx]) = rxs (c.proto ++ proj init) := by
                  simp [rxs, List.filterMap_append, Event.rx?]
                have htxs : txs (c.proto ++ proj init ++ [.sent tx]) = txs (c.proto ++ proj init) ++ [tx] := by
                  simp [txs, List.filterMap_append, Event.tx?]
                have hsyns : ourSyns (c.proto ++ proj init ++ [.sent tx]) = ourSyns (c.proto ++ proj init) := by
                  unfold ourSyns; rw [htxs, List.map_append, List.filter_append]; simp [hsyn]
                have hpsyn : peerSyn (c.proto ++ proj init ++ [.sent tx]) = peerSyn (c.proto ++ proj init) := by
                  unfold peerSyn; rw [hrxs]
                have hfin : ourFinSeq (c.proto ++ proj init ++ [.sent tx]) = ourFinSeq (c.proto ++ proj init) := by
                  unfold ourFinSeq; rw [htxs, List.find?_append]; simp [hrst]
                unfold phase established at hp' ⊢
                rw [hpsyn, hsyns, hfin, sndState_snoc_rst _ _ _ hrst]; exact hp'
              · left
                have h1 : proj ([Entry.wire (Event.closed t0 cl)] : List (Entry Message)) = [Event.closed t0 cl] := rfl
                rw [h1, ResetProgress.ended_append]; simp
              · right
                have h0 : proj ([Entry.report t0 r] : List (Entry Message)) = [] := rfl
                rw [h0, List.append_nil]; exact hp'
        rcases hkeep with he | hp'
        · simp only [he, ↓reduceIte] at hp; cases hp
        · simp only [hp', beq_self_eq_true, ↓reduceIte] at hp
          by_cases he : ended (c.proto ++ proj (suf.take (xs.take j).length)) = true
          · simp only [he, ↓reduceIte] at hp; cases hp
          · simp only [he, Bool.false_eq_true, ↓reduceIte] at hp
            by_cases hlis : listens (c.carried ++ c.own) = true
            · simp only [hlis, ↓reduceIte] at hp; split at hp <;> cases hp
            · simp only [hlis, Bool.false_eq_true, ↓reduceIte] at hp ⊢
              exact hp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases he : ended (c.proto ++ proj (suf.take (xs.take j).length)) = true
        · simp only [he, ↓reduceIte] at hp; cases hp
        · simp only [he, Bool.false_eq_true, ↓reduceIte] at hp
          by_cases hph' : (phase c.agreed (c.proto ++ proj (suf.take (xs.take j).length)) == .start) = true
          · simp only [hph', ↓reduceIte] at hp
            by_cases hlis : listens (c.carried ++ c.own) = true
            · simp only [hlis, ↓reduceIte] at hp; split at hp <;> cases hp
            · simp only [hlis, Bool.false_eq_true, ↓reduceIte] at hp
              by_cases hact : activeOpen (c.carried ++ c.own) = true
              · simp only [hact, ↓reduceIte] at hp; exact hp
              · simp only [hact, Bool.false_eq_true, ↓reduceIte] at hp; cases hp
          · simp only [hph', Bool.false_eq_true, ↓reduceIte] at hp
            exact hp
  have hlistening_sub : ∀ j p,
      p ∈ (recordAt cs' (L ++ (xs.take j).map (HostEv.conn nm)) nm).listening →
      p ∈ (recordAt cs L nm).listening := by
    intro j p hp
    unfold recordAt at hp ⊢
    have hno_tk : ∀ x ∈ xs.take j, x.ev.isOpen = false := fun x hx => hxs_noOpen x (List.mem_of_mem_take hx)
    rw [awaitsAt_append_nonOpen nm nm (xs.take j) L hno_tk] at hp
    rw [subLog_append, subLog_map_conn] at hp
    simp only [↓reduceIte, List.length_append] at hp
    rw [hcs'nm, hlen] at hp
    rw [hcs, hlen]
    have hcur_new := current_tail_extendOwn c (suf.map Ev.entry) pre
      (total pre + c.own.length + (xs.take j).length) (by omega)
    have hcur_old := current_last c pre
    unfold stateOf at hp ⊢
    rw [hcur_new] at hp; rw [hcur_old]
    have hsub_idx : total pre + c.own.length + (xs.take j).length - total pre =
        c.own.length + (xs.take j).length := by omega
    rw [hsub_idx, List.take_append] at hp
    have htk1 : c.own.take (c.own.length + (xs.take j).length) = c.own :=
      List.take_of_length_le (by omega)
    have htk2 : c.own.length + (xs.take j).length - c.own.length = (xs.take j).length := by omega
    rw [htk1, htk2] at hp
    -- Now `c.carried ++ (c.own ++ (suf.map Ev.entry).take (xs.take j).length)`
    have hpro_eq : proj (entries (c.carried ++ (c.own ++ (suf.map Ev.entry).take (xs.take j).length))) =
        c.proto ++ proj (suf.take (xs.take j).length) := by
      rw [← List.append_assoc, entries_append, proj_append, ← List.map_take]
      have hent_map : ∀ es : List (Entry Message), entries (es.map Ev.entry) = es := by
        intro es; induction es with
        | nil => rfl
        | cons a tl ih => simp [entries, ih]
      rw [hent_map]; rfl
    dsimp only [extendOwn] at hp ⊢
    rw [hpro_eq] at hp
    have hlast_call_eq : ∀ {α : Type} (f : UserCall → Option α),
        lastCall (entries (c.carried ++ (c.own ++ (suf.map Ev.entry).take (xs.take j).length))) f =
        lastCall (entries (c.carried ++ c.own)) f := by
      intro α f
      have hent_map : ∀ es : List (Entry Message), entries (es.map Ev.entry) = es := by
        intro es; induction es with
        | nil => rfl
        | cons a tl ih => simp [entries, ih]
      rw [← List.append_assoc, entries_append, ← List.map_take, hent_map]
      unfold lastCall
      rw [List.reverse_append, List.filterMap_append]
      rw [List.filterMap_eq_nil_iff.mpr, List.nil_append]
      intro e he
      have he' : e ∈ suf := List.mem_of_mem_take (List.mem_reverse.mp he)
      rcases (hvf e he').2.2.2.2.2 with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
    have hlis_eq : listens (c.carried ++ (c.own ++ (suf.map Ev.entry).take (xs.take j).length)) =
        listens (c.carried ++ c.own) := by
      unfold listens; rw [hlast_call_eq]
    have hact_eq : activeOpen (c.carried ++ (c.own ++ (suf.map Ev.entry).take (xs.take j).length)) =
        activeOpen (c.carried ++ c.own) := by
      unfold activeOpen; rw [hlast_call_eq]
    rw [hlis_eq, hact_eq] at hp
    have hcp : proj (entries (c.carried ++ c.own)) = c.proto := rfl
    rw [hcp]
    have hphase : phase c.agreed (c.proto ++ proj (suf.take (xs.take j).length)) =
        phase c.agreed c.proto :=
      phase_append_finish c.agreed c.proto
        (fun e he => hvf e (List.mem_of_mem_take he))
        (fun tx m hm => hrst_only tx m (List.mem_of_mem_take hm))
    rw [hphase] at hp
    cases hend0 : ended c.proto with
    | true =>
      have hend_app : ended (c.proto ++ proj (suf.take (xs.take j).length)) = true := by
        induction proj (suf.take (xs.take j).length) using List.reverseRecOn with
        | nil => simpa using hend0
        | append_singleton pre e ih => rw [← List.append_assoc, ResetProgress.ended_append, ih]; rfl
      simp only [hend_app, ↓reduceIte] at hp
      cases hp
    | false =>
      simp only [hend0, Bool.false_eq_true, ↓reduceIte]
      split at hp
      · cases hp
      · exact hp
  refine ⟨?_, ?_⟩
  · -- 1. RecReads for every record
    intro n hn
    rw [names_append, names_map_conn, List.mem_append] at hn
    by_cases hnn : n = nm
    · subst hnn
      rw [subLog_append, subLog_map_conn, hcs'nm]
      simp only [↓reduceIte]
      refine ⟨?_, ?_, ?_, hre, ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨c0, rest, heq, hst, hca⟩ := hR1
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, -⟩ := heq; exact ⟨c', [], rfl, hst, hca⟩
        | cons a pre' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, -⟩ := heq; exact ⟨a, pre' ++ [c'], rfl, hst, hca⟩
      · rw [List.map_append] at hR2 ⊢
        exact linked_congr_last c.toConn c'.toConn rfl rfl rfl none _ hR2
      · exact pairsLinked_congr_last c c' rfl rfl (by simp [c', extendOwn, hne]) pre hR3
      · intro d hd _
        rw [List.getLast?_append] at hd
        simp only [List.getLast?_singleton, Option.some_or] at hd
        cases hd; exact Or.inl hnext
      · rw [List.map_append, hR6, hxs_ev, List.map_append, List.map_append,
          List.flatten_append, List.flatten_append]
        simp [c', extendOwn]
      · rw [List.map_append, List.pairwise_append]
        refine ⟨hR7, ?_, ?_⟩
        · have hall_t : ∀ a ∈ xs.map Tagged.ev, a.time = some t := by
            intro a ha; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; exact hxs_time x hx
          clear hR7
          generalize xs.map Tagged.ev = ys at hall_t ⊢
          induction ys with
          | nil => exact List.Pairwise.nil
          | cons a tl ih =>
            refine List.Pairwise.cons ?_ (ih (fun y hy => hall_t y (List.mem_cons_of_mem _ hy)))
            intro b hb ta tb hta htb
            rw [hall_t a List.mem_cons_self] at hta; rw [hall_t b (List.mem_cons_of_mem _ hb)] at htb
            cases hta; cases htb; exact Nat.le_refl _
        · intro a ha b hb ta tb hta htb
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
          rw [hxs_time y hy] at htb; cases htb
          exact ht (.conn n x) (mem_subLog hx) ta hta
      · intro k y hk
        by_cases hkl : k < (subLog n L).length
        · rw [List.getElem?_append_left hkl] at hk
          obtain ⟨d, hd, htag⟩ := hR8 k y hk
          have hmap := incAt_pair_extendOwn pre c (suf.map Ev.entry) k (by omega)
          rw [hd] at hmap
          rcases hd' : incAt (pre ++ [c']) k with _ | d'
          · rw [hd'] at hmap; cases hmap
          · rw [hd'] at hmap
            simp only [Option.map_some, Option.some.injEq] at hmap
            exact ⟨d', rfl, by rw [hmap]; exact htag⟩
        · rw [List.getElem?_append_right (by omega)] at hk
          have hk_lt : k - (subLog n L).length < xs.length := (List.getElem?_eq_some_iff.mp hk).1
          have hy_mem : y ∈ xs := List.mem_of_getElem? hk
          refine ⟨c', ?_, hxs_tag y hy_mem⟩
          exact incAt_new_extendOwn pre c (suf.map Ev.entry) k (by omega) (by simp [hxs_len] at hk_lt ⊢; omega)
      · intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · exact hR9 d (List.mem_append_left _ hd)
        · simp only [List.mem_singleton] at hd; subst hd; exact hok
    · have hnL : n ∈ names L := by
        rcases hn with hn | hn
        · exact hn
        · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hn; exact absurd hEq.symm hnn
      rw [subLog_append, subLog_map_conn, hcs'ne n hnn]
      have hne' : nm ≠ n := Ne.symm hnn
      simp only [hne', ↓reduceIte, List.append_nil]
      exact hrec n hnL
  · -- 2. HostRules
    obtain ⟨hev, hopen, huniq, hact, hlistUniq, htoListen, htime⟩ := hrules
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · -- EvOk
      intro i e he
      by_cases hi : i < L.length
      · rw [List.getElem?_append_left hi] at he
        rw [List.take_append_of_le_length (Nat.le_of_lt hi), evOk_congr (hrecAt i) (htsAt i) (hcurr i) e]
        exact hev i e he
      · rw [List.getElem?_append_right (by omega)] at he
        have he_mem : e ∈ xs.map (HostEv.conn nm) := List.mem_of_getElem? he
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he_mem
        exact hxs_evOk x hx cs' _
    · -- IncHostOpenOk (1): passive OPEN
      intro i n y he hop j hj y'
      by_cases hi : i < L.length
      · rw [List.getElem?_append_left hi] at he
        rw [List.getElem?_append_left (by omega)]
        exact hopen.1 i n y he hop j hj y'
      · rw [List.getElem?_append_right (by omega)] at he
        have he_mem : HostEv.conn n y ∈ xs.map (HostEv.conn nm) := List.mem_of_getElem? he
        obtain ⟨x, hx, heq⟩ := List.mem_map.mp he_mem
        cases heq
        obtain ⟨t0, la, hla⟩ := hop
        have hnc := hxs_noCall y hx
        rw [hla] at hnc; simp [Ev.openCall] at hnc
    · -- IncHostOpenOk (2): portInUse refusal
      intro i t0 l la he
      by_cases hi : i < L.length
      · rw [List.getElem?_append_left hi] at he
        rw [List.take_append_of_le_length (Nat.le_of_lt hi)]
        obtain ⟨n, hn, d, evs, hcur, hrest⟩ := hopen.2 i t0 l la he
        have hk := hcurr i n; rw [hcur] at hk
        rcases hd' : current (cs' n) (subLog n (L.take i)).length with _ | ⟨d', evs'⟩
        · rw [hd'] at hk; cases hk
        · rw [hd'] at hk
          simp only [Option.map_some, TcpLayerTopRecoverable.key, Option.some.injEq, Prod.mk.injEq] at hk
          obtain ⟨ha, hp, hl⟩ := hk; subst hl
          exact ⟨n, hn, d', evs', hd', by rw [ha, hp]; exact hrest⟩
      · rw [List.getElem?_append_right (by omega)] at he
        have he_mem := List.mem_of_getElem? he
        obtain ⟨_, _, heq⟩ := List.mem_map.mp he_mem
        cases heq
    · -- 4-tuple uniqueness
      intro i n₁ n₂ p hne hp₁ hp₂
      by_cases hi : i ≤ L.length
      · rw [List.take_append_of_le_length hi, hrecAt] at hp₁ hp₂
        exact huniq i n₁ n₂ p hne hp₁ hp₂
      · have htk : (L ++ xs.map (HostEv.conn nm)).take i = L ++ (xs.take (i - L.length)).map (HostEv.conn nm) := by
          rw [List.take_append, List.take_of_length_le (by omega), List.map_take]
        rw [htk] at hp₁ hp₂
        have hold : ∀ n q, q ∈ (recordAt cs' (L ++ (xs.take (i - L.length)).map (HostEv.conn nm)) n).tcbs →
            q ∈ (recordAt cs L n).tcbs := by
          intro n q hq
          by_cases hn : n = nm
          · subst hn; exact htcbs_sub (i - L.length) q hq
          · unfold recordAt at hq ⊢
            have hno_tk : ∀ x ∈ xs.take (i - L.length), x.ev.isOpen = false :=
              fun x hx => hxs_noOpen x (List.mem_of_mem_take hx)
            rw [hcs'ne n hn, subLog_append, subLog_map_conn,
              awaitsAt_append_nonOpen n nm (xs.take (i - L.length)) L hno_tk] at hq
            have hne' : nm ≠ n := Ne.symm hn
            simpa [hne'] using hq
        have hu := huniq L.length n₁ n₂ p hne
        rw [List.take_length] at hu
        exact hu (hold n₁ p hp₁) (hold n₂ p hp₂)
    · -- Active OPEN collision check
      intro i n y t0 l b r p he hcall hp n' hn'
      by_cases hi : i < L.length
      · rw [List.getElem?_append_left hi] at he
        rw [List.take_append_of_le_length (Nat.le_of_lt hi)] at hp ⊢
        rw [hrecAt]
        refine hact i n y t0 l b r p he hcall ?_ n' hn'
        rcases hp with hp | ⟨d, hd, hdp⟩
        · exact Or.inl hp
        · refine Or.inr ?_
          by_cases hn : n = nm
          · subst hn
            rw [hcs'nm] at hd; rw [hcs]
            have hlt_sub : (subLog n (L.take i)).length < total pre + c.own.length := by
              have hsplit : subLog n L = subLog n (L.take i) ++ subLog n (L.drop i) := by
                rw [← subLog_append, List.take_append_drop]
              have hdrop : (L.drop i)[0]? = L[i]? := by simp
              rw [he] at hdrop
              have hmem : HostEv.conn n y ∈ L.drop i := List.mem_of_getElem? hdrop
              have hne_d : subLog n (L.drop i) ≠ [] := fun h0 => by
                have := subLog_of_mem hmem; rw [h0] at this; cases this
              have hpos : 0 < (subLog n (L.drop i)).length := List.length_pos_of_ne_nil hne_d
              rw [hsplit, List.length_append] at hlen; omega
            have hmap := incAt_pair_extendOwn pre c (suf.map Ev.entry) _ hlt_sub
            rw [hd] at hmap
            rcases hd0 : incAt (pre ++ [c]) (subLog n (L.take i)).length with _ | d0
            · rw [hd0] at hmap; cases hmap
            · rw [hd0] at hmap
              simp only [Option.map_some, Option.some.injEq] at hmap
              exact ⟨d0, rfl, by rw [← hmap]; exact hdp⟩
          · rw [hcs'ne n hn] at hd; exact ⟨d, hd, hdp⟩
      · rw [List.getElem?_append_right (by omega)] at he
        have he_mem := List.mem_of_getElem? he
        obtain ⟨x, hx, heq⟩ := List.mem_map.mp he_mem
        cases heq
        have hnc := hxs_noCall y hx
        rw [hcall] at hnc; simp [Ev.openCall] at hnc
    · -- Listener uniqueness
      intro i n₁ n₂ aw₁ aw₂ hne hp₁ hp₂
      by_cases hi : i ≤ L.length
      · rw [List.take_append_of_le_length hi, hrecAt] at hp₁ hp₂
        exact hlistUniq i n₁ n₂ aw₁ aw₂ hne hp₁ hp₂
      · have htk : (L ++ xs.map (HostEv.conn nm)).take i = L ++ (xs.take (i - L.length)).map (HostEv.conn nm) := by
          rw [List.take_append, List.take_of_length_le (by omega), List.map_take]
        rw [htk] at hp₁ hp₂
        have hold : ∀ n q, q ∈ (recordAt cs' (L ++ (xs.take (i - L.length)).map (HostEv.conn nm)) n).listening →
            q ∈ (recordAt cs L n).listening := by
          intro n q hq
          by_cases hn : n = nm
          · subst hn; exact hlistening_sub (i - L.length) q hq
          · unfold recordAt at hq ⊢
            have hno_tk : ∀ x ∈ xs.take (i - L.length), x.ev.isOpen = false :=
              fun x hx => hxs_noOpen x (List.mem_of_mem_take hx)
            rw [hcs'ne n hn, subLog_append, subLog_map_conn,
              awaitsAt_append_nonOpen n nm (xs.take (i - L.length)) L hno_tk] at hq
            have hne' : nm ≠ n := Ne.symm hn
            simpa [hne'] using hq
        have hu := hlistUniq L.length n₁ n₂ aw₁ aw₂ hne
        rw [List.take_length] at hu
        exact hu (hold n₁ aw₁ hp₁) (hold n₂ aw₂ hp₂)
    · intro n hn idx d hget hend hns
      have hn_log : n ∈ names L := by
        rw [names_append, names_map_conn, List.mem_append] at hn
        rcases hn with h | h
        · exact h
        · obtain ⟨_, _, hnm_eq⟩ := List.mem_map.mp h
          exact hnm_eq ▸ hnm
      have hrec_n := hrec n hn_log
      have hblocked_eq : ∀ (k : Nat), 1 ≤ k → k ≤ (subLog n L).length →
          ((∃ aw, awaitsAt n (hostPrefixAt n (L ++ (xs.map (HostEv.conn nm))) k) = some aw ∧
            otherListenerAt cs' (hostPrefixAt n (L ++ (xs.map (HostEv.conn nm))) k) n aw) ↔
          (∃ aw, awaitsAt n (hostPrefixAt n L k) = some aw ∧
            otherListenerAt cs (hostPrefixAt n L k) n aw)) := by
        intro k hk1 hkle
        rw [hostPrefixAt_append_left n L (xs.map (HostEv.conn nm)) k hk1 hkle]
        obtain ⟨m, hm, htk⟩ := hostPrefixAt_eq_take n L k
        have hrec_m : ∀ n', recordAt cs' (L.take m) n' = recordAt cs (L.take m) n' := fun n' => by
          exact hrecAt m n'
        rw [htk]
        constructor
        · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
          exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [← hrec_m nm'], hov⟩
        · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
          exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [hrec_m nm'], hov⟩
      by_cases heqn : n = nm
      · subst heqn
        rw [hcs'nm] at hget ⊢
        by_cases hidx : idx < pre.length
        · have hget_old : (cs n)[idx]? = some d := by
            rw [hcs, List.getElem?_append_left hidx]
            rwa [List.getElem?_append_left hidx] at hget
          have htake_eq : (pre ++ [c']).take (idx + 1) =
              (cs n).take (idx + 1) := by
            rw [hcs, List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
          have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 :=
            foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget_old hend
          have hkle : ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 ≤ (subLog n L).length := by
            rw [foldl_own_length_eq, Nat.zero_add, hlen, hcs,
              List.take_append_of_le_length (by omega)]
            have : ((pre.take (idx + 1)).map fun x => x.own).flatten.length ≤
                (pre.map fun x => x.own).flatten.length := by
              conv_rhs => rw [← List.take_append_drop (idx + 1) pre]
              simp only [List.map_append, List.flatten_append, List.length_append]
              omega
            simp only [total]
            omega
          have h0 := htoListen n hn_log idx d hget_old hend hns
          have hbe := hblocked_eq _ hk1 hkle
          rw [htake_eq]
          by_cases hnext_lt : idx + 1 < pre.length
          · have h1 : (pre ++ [c'])[idx + 1]? = (cs n)[idx + 1]? := by
              rw [hcs, List.getElem?_append_left hnext_lt, List.getElem?_append_left hnext_lt]
            rw [h1]
            cases h2 : (cs n)[idx + 1]? with
            | none => rw [h2] at h0; exact hbe.mpr h0
            | some d =>
              rw [h2] at h0
              exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
          · have hidx_eq : idx + 1 = pre.length := by omega
            have h1 : (pre ++ [c'])[idx + 1]? =
                some c' := by
              rw [hidx_eq, List.getElem?_append_right (le_refl _)]; simp
            have h2 : (cs n)[idx + 1]? = some c := by
              rw [hcs, hidx_eq, List.getElem?_append_right (le_refl _)]; simp
            rw [h1]; rw [h2] at h0
            exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
        · have hidx_eq : idx = pre.length := by
            have hlt := (List.getElem?_eq_some_iff.mp hget).1
            simp only [List.length_append, List.length_singleton] at hlt
            omega
          subst hidx_eq
          rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hget
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          exact False.elim (by rw [hnext] at hns; cases hns)
      · rw [hcs'ne n heqn] at hget ⊢
        have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 :=
          foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget hend
        have hkle : ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 ≤ (subLog n L).length := by
          rw [foldl_own_length_eq, Nat.zero_add]
          have hm := congrArg List.length hrec_n.2.2.2.2.2.1
          simp only [List.length_map] at hm
          rw [hm]
          conv_rhs => rw [← List.take_append_drop (idx + 1) (cs n)]
          simp only [List.map_append, List.flatten_append, List.length_append]
          omega
        have h0 := htoListen n hn_log idx d hget hend hns
        have hbe := hblocked_eq _ hk1 hkle
        cases h2 : (cs n)[idx + 1]? with
        | none => rw [h2] at h0; exact hbe.mpr h0
        | some d =>
          rw [h2] at h0
          exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
    · -- Host-wide timestamp monotonicity
      rw [List.pairwise_append]
      refine ⟨htime, ?_, ?_⟩
      · have hall_t : ∀ e ∈ xs.map (HostEv.conn nm), e.time = some t := by
          intro e he; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he; exact hxs_time x hx
        generalize xs.map (HostEv.conn nm) = ys at hall_t ⊢
        induction ys with
        | nil => exact List.Pairwise.nil
        | cons a tl ih =>
          refine List.Pairwise.cons ?_ (ih (fun y hy => hall_t y (List.mem_cons_of_mem _ hy)))
          intro b hb ta tb hta htb
          rw [hall_t a List.mem_cons_self] at hta; rw [hall_t b (List.mem_cons_of_mem _ hb)] at htb
          cases hta; cases htb; exact Nat.le_refl _
      · intro a ha b hb ta tb hta htb
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
        change x.ev.time = some tb at htb
        rw [hxs_time x hx] at htb; cases htb
        exact ht a ha ta hta

/-! ## `IncReopens` preservation under a `ValidFinishEntry` suffix -/

private theorem sndState_append_finish {net : Network} {p : Pair Address} {t : Nat}
    {a : Agreed} {pre : List Event} {suf : List (Entry Message)}
    (hvf : ∀ e ∈ suf, ValidFinishEntry net p t e)
    (hrst_only : ∀ tx m, .sent tx m ∈ suf → tx.seg.header.flags.rst = true ∧ tx.seg.isSyn = false) :
    sndState a (pre ++ proj suf) = sndState a pre := by
  induction suf using List.reverseRecOn with
  | nil => simp [proj]
  | append_singleton init e ih =>
    rw [proj_append, ← List.append_assoc]
    have hpre := ih (fun x hx => hvf x (List.mem_append_left _ hx))
      (fun tx m hm => hrst_only tx m (List.mem_append_left _ hm))
    rcases (hvf e (List.mem_append_right _ List.mem_cons_self)).2.2.2.2.2 with
      ⟨t0, rfl⟩ | ⟨tx, m, rfl⟩ | ⟨t0, cl, rfl⟩ | ⟨t0, r, rfl⟩
    · have h0 : proj ([Entry.reclaimed t0] : List (Entry Message)) = [] := rfl
      rw [h0, List.append_nil]; exact hpre
    · obtain ⟨hrst, _⟩ := hrst_only tx m (List.mem_append_right _ List.mem_cons_self)
      have h1 : proj ([Entry.sent tx m] : List (Entry Message)) = [Event.sent tx] := rfl
      rw [h1, sndState_snoc_rst _ _ _ hrst]; exact hpre
    · have h1 : proj ([Entry.wire (Event.closed t0 cl)] : List (Entry Message)) = [Event.closed t0 cl] := rfl
      rw [h1]
      unfold sndState
      rw [withPrefix_append, List.foldl_append]
      simp only [withPrefixAux, List.foldl_cons, List.foldl_nil, sndStep]
      exact hpre
    · have h0 : proj ([Entry.report t0 r] : List (Entry Message)) = [] := rfl
      rw [h0, List.append_nil]; exact hpre

private theorem entries_map_entry (es : List (Entry Message)) :
    entries (es.map Ev.entry) = es := by
  induction es with
  | nil => rfl
  | cons a tl ih => simp [entries, ih]

theorem incReopens_append_finish {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {net : Network} {pre : List (Inc Message)} {c : Inc Message}
    {t : Nat} {cause : CloseCause} {suf : List (Entry Message)}
    (hlink : Linked none ((pre ++ [c]).map Inc.toConn))
    (hpairs : PairsLinked (pre ++ [c]))
    (hre : IncReopens cfgOf secret tolPpm (pre ++ [c]))
    (hnet : network c.pair = some net)
    (hvf : ∀ e ∈ suf, ValidFinishEntry net c.pair t e)
    (hrst_only : ∀ tx m, .sent tx m ∈ suf → tx.seg.header.flags.rst = true ∧ tx.seg.isSyn = false)
    (hvalid : ValidTraceUntimed cfgOf secret net tolPpm c.agreed (proj (entries c.log ++ suf)))
    (hlast : (proj (entries c.log ++ suf)).getLast? = some (.closed t cause))
    (hcause_ne : cause ≠ .toListenTimeout)
    (ht_ge : ∀ b ∈ pre, ∀ ev ∈ b.proto, ev.time ≤ t) :
    IncReopens cfgOf secret tolPpm (pre ++ [extendOwn c (suf.map Ev.entry)]) := by
  set c' := extendOwn c (suf.map Ev.entry) with hc'
  have hc'_proto : c'.proto = c.proto ++ proj suf := by
    unfold Conn.proto Conn.log
    simp only [c', extendOwn, ← List.append_assoc, entries_append, entries_map_entry, proj_append]
  have hlog_eq : entries c.log ++ suf = entries c'.log := by
    unfold Conn.log; simp only [c', extendOwn, ← List.append_assoc, entries_append, entries_map_entry]
  rw [hlog_eq] at hvalid hlast
  have hpair_reop : ∀ (xs : List (Inc Message)) (b : Option (Conn Message)),
      Linked b ((xs ++ [c]).map Inc.toConn) →
      PairsLinked (xs ++ [c]) →
      IncReopens cfgOf secret tolPpm (xs ++ [c]) →
      (∀ d ∈ xs, ∀ ev ∈ d.proto, ev.time ≤ t) →
      IncReopens cfgOf secret tolPpm (xs ++ [c']) := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _ _; trivial
    | cons a rest ih =>
      intro b hlk hpr hro htg
      cases rest with
      | nil =>
        simp only [List.cons_append, List.nil_append, IncReopens, PairsLinked] at hpr hro ⊢
        refine ⟨fun hst net0 hnet0 => ?_, trivial⟩
        have hst_c : c.start = .reopened := hst
        have ha_pair : c.pair = a.pair := by
          rcases hpr.1 with h | ⟨h, _⟩
          · exact h
          · rcases h with h | h <;> rw [hst_c] at h <;> cases h
        have hnet_eq : net0 = net := by rw [← ha_pair, hnet] at hnet0; exact (Option.some.inj hnet0).symm
        subst hnet_eq
        have hro0 := hro.1 hst_c net0 hnet0
        obtain ⟨hv_a, _, ⟨x, y, tail, hgl_a, hreop_x, hc_eq, ht_xy, hb_xy, ha_xy⟩, hisn, _, hTie⟩ := hro0
        refine ⟨hv_a, hvalid, ⟨x, y, tail ++ proj suf, hgl_a, hreop_x, ?_, ht_xy, hb_xy, ha_xy⟩, ?_, ?_, hTie⟩
        · rw [hc'_proto, hc_eq, List.cons_append]
        · intro iss hiss
          rw [hc'_proto, sndState_append_finish hvf hrst_only] at hiss
          exact hisn iss hiss
        · rintro (⟨z, hgl_z, _⟩ | ⟨t0, hgl_c⟩)
          · change c'.proto.getLast? = some (.closed t cause) at hlast
            rw [hlast] at hgl_z; cases hgl_z
          · change c'.proto.getLast? = some (.closed t cause) at hlast
            rw [hlast] at hgl_c
            simp only [Option.some.injEq, Event.closed.injEq] at hgl_c
            exact False.elim (hcause_ne hgl_c.2)
      | cons d rest' =>
        cases rest' with
        | nil =>
          simp only [List.cons_append, List.nil_append, IncReopens, PairsLinked, List.map_cons, List.map_nil] at hpr hro ⊢
          rcases hlk with ⟨hfol_ad, hlk_tail⟩
          refine ⟨fun hst net0 hnet0 => ?_, ?_⟩
          · have hro0 := hro.1 hst net0 hnet0
            by_cases hres : c.start.isResumed = true
            · obtain ⟨r_flag, hr_eq⟩ : ∃ r, c.start = .resumed r := by
                cases hs0 : c.start <;> simp [Start.isResumed, hs0] at hres ⊢
              have hd_pair : d.pair = a.pair := by
                rcases hpr.1 with h | ⟨h, _⟩
                · exact h
                · rcases h with h | h <;> rw [hst] at h <;> cases h
              have hc_pair : c.pair = d.pair := by
                rcases hpr.2.1 with h | ⟨h, _⟩
                · exact h
                · rcases h with h | h <;> rw [hr_eq] at h <;> cases h
              have hnet_eq : net0 = net := by
                rw [← hd_pair, ← hc_pair, hnet] at hnet0; exact (Option.some.inj hnet0).symm
              subst hnet_eq
              obtain ⟨hv_a, hv_d, hxy, hisn, hres_old, hTie⟩ := hro0
              refine ⟨hv_a, hv_d, hxy, hisn, fun htl => ?_, hTie⟩
              have hfol_dc := hlk_tail.1.2.2
              rw [show c.toConn.start = .resumed r_flag from hr_eq] at hfol_dc
              obtain ⟨bc, hbc, hcar_c, hag_c, -⟩ := hfol_dc
              simp only [Option.some.injEq] at hbc; subst hbc
              have hfol_ad' := hfol_ad.2.2
              rw [hst] at hfol_ad'
              obtain ⟨x0, _, m0, hgl_a, _⟩ := hfol_ad'
              have hdrop_proj : proj (entries a.log.dropLast) = a.proto.dropLast := by
                have hne_a : a.log ≠ [] := fun h => by rw [h] at hgl_a; cases hgl_a
                have hsp : a.log = a.log.dropLast ++ [.entry (.received x0 m0)] := by
                  have h1 := List.dropLast_append_getLast hne_a
                  have h2 : a.log.getLast hne_a = .entry (.received x0 m0) := by
                    rw [List.getLast?_eq_some_getLast hne_a] at hgl_a; exact Option.some.inj hgl_a
                  rw [h2] at h1; exact h1.symm
                have hp : a.proto = proj (entries a.log.dropLast) ++ [.received x0] := by
                  unfold Conn.proto; conv_lhs => rw [hsp, entries_append, proj_append]
                  simp [entries, proj, Entry.event?]
                rw [hp]; simp
              have hproto_eq : a.proto.dropLast ++ proj (entries (resumedOwn [c'.toConn])) = c'.proto := by
                simp only [resumedOwn, c', extendOwn, hres, ↓reduceIte]
                have savedProjection : proj (entries c.carried) = a.proto.dropLast := by
                  rw [hcar_c, resumeCarried_proj, hdrop_proj]
                change a.proto.dropLast ++ proj (entries (c.own ++ List.map Ev.entry suf)) =
                  proj (entries (c.carried ++ (c.own ++ List.map Ev.entry suf)))
                rw [entries_append c.carried, proj_append (entries c.carried), savedProjection]
              refine ⟨?_, ?_⟩
              · rw [hproto_eq, ← hag_c]
                exact hvalid
              · intro last hlast_d e he
                simp only [resumedOwn, c', extendOwn, hres, ↓reduceIte,
                  entries_append, entries_map_entry, proj_append, List.mem_append] at he
                rcases he with he_old | he_suf
                · exact (hres_old htl).2 last hlast_d e (by simpa [resumedOwn, hres] using he_old)
                · obtain ⟨ent, hent, hev⟩ := List.mem_filterMap.mp he_suf
                  have ht_ent : ent.time = t := (hvf ent hent).2.2.1
                  have ht_ev : e.time = t := by
                    cases ent with
                    | user t0 uc =>
                      cases uc <;> simp [Entry.event?] at hev
                      subst hev; exact ht_ent
                    | wire _ | sent _ _ | received _ _ =>
                      simp [Entry.event?] at hev; subst hev; simpa [Entry.time, Event.time] using ht_ent
                    | _ => simp [Entry.event?] at hev
                  rw [ht_ev]
                  exact htg d (List.mem_cons_of_mem _ List.mem_cons_self) last (List.mem_of_getLast? hlast_d)
            · have hro_eq : resumedOwn [c'.toConn] = resumedOwn [c.toConn] := by
                simp [resumedOwn, c', extendOwn, hres]
              rw [hro_eq]; exact hro0
          · exact ih (some a.toConn) hlk_tail hpr.2 hro.2
              (fun x hx => htg x (List.mem_cons_of_mem _ hx))
        | cons e rest'' =>
          simp only [List.cons_append, IncReopens, PairsLinked, List.map_cons] at hpr hro ⊢
          rcases hlk with ⟨_, hlk_tail⟩
          refine ⟨?_, ?_⟩
          · have hro_eq : resumedOwn (e.toConn :: (rest'' ++ [c']).map Inc.toConn) =
                resumedOwn (e.toConn :: (rest'' ++ [c]).map Inc.toConn) := by
              simp [resumedOwn]
            rw [hro_eq]; exact hro.1
          · exact ih (some a.toConn) hlk_tail hpr.2 hro.2
              (fun x hx => htg x (List.mem_cons_of_mem _ hx))
  exact hpair_reop pre none hlink hpairs hre ht_ge

/-! ## Master `host_finish_live_records`: finishing all live records + `drainAll` -/

/-- A live last incarnation ready to be finished at time `t` by a `ValidFinishEntry` suffix. -/
def ReadyToFinish {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (tolPpm : Nat) (cfg : EndpointConfig) (l : List (CallsEv Message)) (nm : Nat)
    (t : Nat) (pre : List (Inc Message)) (c : Inc Message) : Prop :=
  ∃ net suf cause,
    network c.pair = some net ∧
    suf ≠ [] ∧
    (∀ e ∈ suf, ValidFinishEntry net c.pair t e) ∧
    (∀ time passive, Entry.wire (.closed time (.hardIcmp passive)) ∉ suf) ∧
    (∀ tx m, .sent tx m ∈ suf → tx.seg.header.flags.rst = true ∧ tx.seg.isSyn = false) ∧
    EndpointTraceUntimed cfgOf secret net tolPpm cfg c.agreed (entries c.log ++ suf) c.start.isReopened ∧
    AckDeadlinesOkCalls l nm c.agreed (proj (entries c.log ++ suf)) ∧
    owedReplies c.agreed (proj (entries c.log ++ suf)) = [] ∧
    pendingAbort c.agreed (proj (entries c.log ++ suf)) = false ∧
    FinishedAckOkCalls l nm c.agreed (proj (entries c.log ++ suf)) ∧
    NoPendingEndpointObligations cfg c.agreed (entries c.log ++ suf) c.start.isReopened ∧
    ended (proj (entries c.log ++ suf)) = true ∧
    (proj (entries c.log ++ suf)).getLast? = some (.closed t cause) ∧
    cause ≠ .toListenTimeout ∧ (∀ passive, cause ≠ .hardIcmp passive) ∧
    (∀ b ∈ pre, ∀ ev ∈ b.proto, ev.time ≤ t)

private theorem incFinishedCalls_of_finish {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {l : List (CallsEv Message)} {nm : Nat} {c : Inc Message}
    {net : Network} {suf : List (Entry Message)}
    (hnet : network c.pair = some net)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg c.agreed (entries c.log ++ suf) c.start.isReopened)
    (hdead : AckDeadlinesOkCalls l nm c.agreed (proj (entries c.log ++ suf)))
    (how : owedReplies c.agreed (proj (entries c.log ++ suf)) = [])
    (hpa : pendingAbort c.agreed (proj (entries c.log ++ suf)) = false)
    (hfinAck : FinishedAckOkCalls l nm c.agreed (proj (entries c.log ++ suf)))
    (hnp : NoPendingEndpointObligations cfg c.agreed (entries c.log ++ suf) c.start.isReopened)
    (hend : ended (proj (entries c.log ++ suf)) = true) :
    let c' := extendOwn c (suf.map Ev.entry)
    AckDeadlinesOkCalls l nm c'.agreed c'.proto ∧
    IncFinishedCalls cfgOf secret tolPpm cfg l nm c' := by
  intro c'
  have hlog_eq : entries c'.log = entries c.log ++ suf := by
    unfold Conn.log; simp [c', extendOwn, ← List.append_assoc, entries_append, entries_map_entry]
  have hpro_eq : c'.proto = proj (entries c.log ++ suf) := by
    unfold Conn.proto; rw [hlog_eq]
  unfold IncFinishedCalls
  rw [hpro_eq, hlog_eq]
  refine ⟨hdead, net, hnet, htr, hdead, how, hpa, hfinAck,
    fun _ => hend, hnp, fun _ => Or.inr hend, fun _ => hend,
    fun _ _ _ _ _ => Or.inr (Or.inr hend), fun _ _ _ _ _ _ _ => Or.inr hend⟩

/-- Finish a list of distinct live records `todo` at time `t`, then drain all owed resets
and pending reports at time `t`, proving `(HostCalls.form ...).Recoverable l t`. -/
theorem host_finish_live_records {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {st : OwedState} {prs : List (Nat × Report)} {t : Nat}
    (todo : List Nat) (hnodup : todo.Nodup)
    (hR : HostReads cfgOf secret tolPpm cfg (toHostLog l) cs)
    (hst : owedState l = some st)
    (hprs : pendingReports l = some prs)
    (hnd : NonDecreasing l)
    (unmatched : UnmatchedIcmpOk cfgOf secret tolPpm cfg l)
    (hostLimit : (cfgOf secret).hostChallengeLimit = none)
    (hle : (HostCalls.form Msg cfgOf secret tolPpm cfg).latest l ≤ t)
    (hhost_le : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t)
    (hdone : ∀ nm ∈ names (toHostLog l), nm ∉ todo →
      (∀ c ∈ cs nm, AckDeadlinesOkCalls l nm c.agreed c.proto) ∧
      IncLive (IncFinishedCalls cfgOf secret tolPpm cfg l nm) (cs nm))
    (htodo : ∀ nm ∈ todo, nm ∈ names (toHostLog l) ∧
      ∃ pre c, cs nm = pre ++ [c] ∧
        (∀ d ∈ pre, AckDeadlinesOkCalls l nm d.agreed d.proto ∧
          IncFinishedCalls cfgOf secret tolPpm cfg l nm d) ∧
        ReadyToFinish cfgOf secret tolPpm cfg l nm t pre c) :
    (HostCalls.form Msg cfgOf secret tolPpm cfg).Recoverable l t := by
  induction todo generalizing l cs st prs with
  | nil =>
    let dr := drainAll (Message := Msg) t st prs
    refine ⟨dr, drainAll_own t st prs, ?_, ?_⟩
    · intro e he ta hta
      have hte := drainAll_time t st prs e he
      change e.time = some ta at hta
      rw [hte] at hta; cases hta; exact Nat.le_refl _
    · have hsub : ∀ e ∈ l, e ∈ l ++ dr := fun e he => List.mem_append_left _ he
      have hto : toHostLog (l ++ dr) = toHostLog l := by
        rw [toHostLog_append, drainAll_toHostLog, List.append_nil]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hto]
        refine ⟨cs, hR,
          fun nm hnm c hc => ackDeadlinesOkCalls_mono hsub ((hdone nm hnm (by simp)).1 c hc),
          fun nm hnm => TcpLayerTopRecoverable.incLive_mono (fun _ => incFinishedCalls_mono hsub) (hdone nm hnm (by simp)).2⟩
      · unfold owedState at hst ⊢
        rw [owedFrom_append, hst, Option.bind_some]
        unfold dr drainAll
        rw [owedFrom_append, owedFrom_append, drainReplies_owedFrom, Option.bind_some,
          drainAborts_owedFrom, Option.bind_some, drainReports_owedFrom]
      · unfold pendingReports at hprs ⊢
        rw [pendingReportsFrom_append, hprs, Option.bind_some]
        unfold dr drainAll
        rw [pendingReportsFrom_append, pendingReportsFrom_append, drainReplies_pendingReports,
          Option.bind_some, drainAborts_pendingReports, Option.bind_some, drainReports_pendingReports]
      · refine ⟨nonDecreasing_append_const (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm)
          (cfg := cfg) hnd hle (drainAll_time t st prs), ?_,
          hostChallengeThrottleOk_without_host_limit (tolPpm := tolPpm) (cfg := cfg) (l := l ++ dr) hostLimit⟩
        apply unmatchedIcmpOk_append unmatched
        intro e member ti imp equal
        have owned := drainAll_own (Message := Msg) (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm)
          (cfg := cfg) t st prs e member
        rw [equal] at owned
        simpa [HostCalls.form, CallsEv.below] using owned.1
  | cons nm rest ih =>
    obtain ⟨hnm_not_in, hnd_rest⟩ := List.nodup_cons.mp hnodup
    obtain ⟨hnm_mem, pre, c, hcs_nm, hpre_fin,
      net, suf, cause, hnet, hne, hvf, noHardIcmp, hrst_only, htr', hdead', how', hpa', hfinAck', hnp', hend', hlast', hcause_ne, causeNotIcmp, ht_pre⟩ :=
      htodo nm List.mem_cons_self
    let step : List (CallsEv Msg) := suf.map (finishEntryToCalls nm c.pair)
    let c' : Inc Msg := extendOwn c (suf.map Ev.entry)
    let cs' : Nat → List (Inc Msg) := fun n => if n = nm then pre ++ [c'] else cs n
    have hstep_own : ∀ e ∈ step, (HostCalls.form Msg cfgOf secret tolPpm cfg).Own e := by
      intro e he; obtain ⟨ent, hent, rfl⟩ := List.mem_map.mp he
      exact finishEntryToCalls_own (hvf ent hent)
    have unmatched' : UnmatchedIcmpOk cfgOf secret tolPpm cfg (l ++ step) := by
      apply unmatchedIcmpOk_append unmatched
      intro e member ti imp equal
      have owned := hstep_own e member
      rw [equal] at owned
      simpa [HostCalls.form, CallsEv.below] using owned.1
    have hstep_time : ∀ e ∈ step, e.time = some t := by
      intro e he; obtain ⟨ent, hent, rfl⟩ := List.mem_map.mp he
      exact finishEntryToCalls_time (hvf ent hent)
    have hsub_l : ∀ e ∈ l, e ∈ l ++ step := fun e he => List.mem_append_left _ he
    have hto_step : toHostLog (l ++ step) = toHostLog l ++ (suf.map (finishEntryToTag c.pair)).map (HostEv.conn nm) := by
      rw [toHostLog_append, finishEntryToCalls_toHostLog, List.map_map]; rfl
    have hrec_nm := hR.1 nm hnm_mem
    rw [hcs_nm] at hrec_nm
    have hok_c' : c'.Ok cfgOf secret tolPpm cfg := by
      obtain ⟨net0, hnet0, hown_ok, _⟩ := hrec_nm.2.2.2.2.2.2.2.2 c (by simp)
      have hnet_eq : net0 = net := by rw [hnet] at hnet0; exact (Option.some.inj hnet0).symm
      subst hnet_eq
      refine ⟨net0, hnet, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with ho | hs
        · exact hown_ok e ho
        · obtain ⟨ent, hent, rfl⟩ := List.mem_map.mp hs; exact (hvf ent hent).2.2.2.1
      · have hlog_eq : entries c'.log = entries c.log ++ suf := by
          unfold Conn.log; simp [c', extendOwn, ← List.append_assoc, entries_append, entries_map_entry]
        rw [hlog_eq]; exact htr'
    have hre_c' : IncReopens cfgOf secret tolPpm (pre ++ [c']) :=
      incReopens_append_finish hrec_nm.2.1 hrec_nm.2.2.1 hrec_nm.2.2.2.1 hnet hvf hrst_only
        htr'.2.2.2.2.1 hlast' hcause_ne ht_pre
    have hnext_c' : nextStart c'.toConn = .fresh := by
      unfold nextStart
      have hpro_eq : c'.toConn.proto = proj (entries c.log ++ suf) := by
        unfold Conn.proto Conn.log
        simp [c', extendOwn, ← List.append_assoc, entries_append, entries_map_entry]
      rw [hpro_eq, hlast']
      cases cause <;> first | rfl | exact absurd rfl hcause_ne | exact absurd rfl (causeNotIcmp _)
    have hR' : HostReads cfgOf secret tolPpm cfg (toHostLog (l ++ step)) cs' := by
      rw [hto_step]
      exact hostReads_append_finish hR hnm_mem hcs_nm hne hvf noHardIcmp hrst_only hhost_le hnext_c' hok_c' hre_c'
    have hst' : owedState (l ++ step) = some st := by
      unfold owedState at hst ⊢
      rw [owedFrom_append, hst, Option.bind_some]
      exact finishEntryToCalls_owedFrom hvf st
    obtain ⟨prs', hprs'_step⟩ := finishEntryToCalls_pendingReportsFrom hvf prs
    have hprs' : pendingReports (l ++ step) = some prs' := by
      unfold pendingReports at hprs ⊢
      rw [pendingReportsFrom_append, hprs, Option.bind_some, hprs'_step]
    have hnd' : NonDecreasing (l ++ step) :=
      nonDecreasing_append_const (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm)
        (cfg := cfg) hnd hle hstep_time
    have hle' : (HostCalls.form Msg cfgOf secret tolPpm cfg).latest (l ++ step) ≤ t := by
      rw [latest_append_eq]
      have hls : (HostCalls.form Msg cfgOf secret tolPpm cfg).latest step ≤ t := by
        clear hR hR' hst hst' hprs hprs' hnd hnd' hdone htodo
        generalize step = ys at hstep_own hstep_time ⊢
        induction ys with
        | nil => exact Nat.zero_le _
        | cons a tl ihs =>
          have ha := hstep_time a List.mem_cons_self
          have htl := ihs (fun e he => hstep_own e (List.mem_cons_of_mem _ he))
            (fun e he => hstep_time e (List.mem_cons_of_mem _ he))
          have hcons : (HostCalls.form Msg cfgOf secret tolPpm cfg).latest (a :: tl) =
              max (a.time.getD 0) ((HostCalls.form Msg cfgOf secret tolPpm cfg).latest tl) := rfl
          rw [hcons, ha]; dsimp only [Option.getD]; omega
      omega
    have hhost_le' : ∀ e ∈ toHostLog (l ++ step), ∀ ta, e.time = some ta → ta ≤ t := by
      rw [hto_step]; intro e he ta hta
      rcases List.mem_append.mp he with hl0 | hs0
      · exact hhost_le e hl0 ta hta
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs0
        obtain ⟨ent, hent, rfl⟩ := List.mem_map.mp hx
        change (finishEntryToTag c.pair ent).ev.time = some ta at hta
        rw [finishEntryToTag_ev] at hta
        simp only [Ev.time, (hvf ent hent).2.2.1, Option.some.injEq] at hta
        omega
    have hinc_all_live : ∀ xs : List (Inc Msg),
        (∀ d ∈ xs, IncFinishedCalls cfgOf secret tolPpm cfg (l ++ step) nm d) →
        IncLive (IncFinishedCalls cfgOf secret tolPpm cfg (l ++ step) nm) xs := by
      intro xs hall
      induction xs with
      | nil => trivial
      | cons a tl ihx => exact ⟨fun _ => hall a List.mem_cons_self, ihx (fun d hd => hall d (List.mem_cons_of_mem _ hd))⟩
    obtain ⟨hdead_c', hfin_c'⟩ := incFinishedCalls_of_finish hnet htr'
      (ackDeadlinesOkCalls_mono hsub_l hdead') how' hpa'
      (finishedAckOkCalls_mono hsub_l hfinAck') hnp' hend'
    have hdone' : ∀ n ∈ names (toHostLog (l ++ step)), n ∉ rest →
        (∀ d ∈ cs' n, AckDeadlinesOkCalls (l ++ step) n d.agreed d.proto) ∧
        IncLive (IncFinishedCalls cfgOf secret tolPpm cfg (l ++ step) n) (cs' n) := by
      intro n hn hnr
      by_cases hnn : n = nm
      · subst hnn
        simp only [cs', ↓reduceIte]
        refine ⟨?_, hinc_all_live _ ?_⟩
        · intro d hd
          rcases List.mem_append.mp hd with hp | hc0
          · exact ackDeadlinesOkCalls_mono hsub_l (hpre_fin d hp).1
          · simp only [List.mem_singleton] at hc0; subst hc0; exact hdead_c'
        · intro d hd
          rcases List.mem_append.mp hd with hp | hc0
          · exact incFinishedCalls_mono hsub_l (hpre_fin d hp).2
          · simp only [List.mem_singleton] at hc0; subst hc0; exact hfin_c'
      · have hn_l : n ∈ names (toHostLog l) := by
          rw [hto_step, names_append, names_map_conn, List.mem_append] at hn
          rcases hn with hl0 | hs0
          · exact hl0
          · obtain ⟨_, _, heq⟩ := List.mem_map.mp hs0; exact absurd heq.symm hnn
        have hn_not : n ∉ nm :: rest := by simp [hnn, hnr]
        simp only [cs', hnn, ↓reduceIte]
        exact ⟨fun d hd => ackDeadlinesOkCalls_mono hsub_l ((hdone n hn_l hn_not).1 d hd),
          TcpLayerTopRecoverable.incLive_mono (fun _ => incFinishedCalls_mono hsub_l) (hdone n hn_l hn_not).2⟩
    have htodo' : ∀ n ∈ rest, n ∈ names (toHostLog (l ++ step)) ∧
        ∃ pre0 c0, cs' n = pre0 ++ [c0] ∧
          (∀ d ∈ pre0, AckDeadlinesOkCalls (l ++ step) n d.agreed d.proto ∧
            IncFinishedCalls cfgOf secret tolPpm cfg (l ++ step) n d) ∧
          ReadyToFinish cfgOf secret tolPpm cfg (l ++ step) n t pre0 c0 := by
      intro n hn
      have hne_nm : n ≠ nm := fun h => by subst h; exact hnm_not_in hn
      obtain ⟨hn_l, pre0, c0, hcs0, hpre0,
        net0, suf0, cause0, hnet0, hne0, hvf0, noHard0, hrst0, htr0, hdead0, how0, hpa0, hfin0, hnp0, hend0, hlast0, hcause_ne0, causeNotIcmp0, htp0⟩ :=
        htodo n (List.mem_cons_of_mem _ hn)
      refine ⟨by rw [hto_step, names_append]; exact List.mem_append_left _ hn_l,
        pre0, c0, by simp only [cs', hne_nm, ↓reduceIte]; exact hcs0,
        fun d hd => ⟨ackDeadlinesOkCalls_mono hsub_l (hpre0 d hd).1,
          incFinishedCalls_mono hsub_l (hpre0 d hd).2⟩,
        net0, suf0, cause0, hnet0, hne0, hvf0, noHard0, hrst0, htr0,
        ackDeadlinesOkCalls_mono hsub_l hdead0, how0, hpa0,
        finishedAckOkCalls_mono hsub_l hfin0, hnp0, hend0, hlast0, hcause_ne0, causeNotIcmp0, htp0⟩
    obtain ⟨ext_rest, hown_r, hfrom_r, hfin_r⟩ :=
      ih hnd_rest hR' hst' hprs' hnd' unmatched' hle' hhost_le' hdone' htodo'
    refine ⟨step ++ ext_rest, ?_, ?_, by simpa [List.append_assoc] using hfin_r⟩
    · intro e he
      rcases List.mem_append.mp he with hs | hr
      · exact hstep_own e hs
      · exact hown_r e hr
    · intro e he ta hta
      rcases List.mem_append.mp he with hs | hr
      · change e.time = some ta at hta
        rw [hstep_time e hs] at hta; cases hta; exact Nat.le_refl _
      · exact hfrom_r e hr ta hta

#print axioms finishEntryToCalls_own
#print axioms finishEntryToCalls_time
#print axioms finishEntryToCalls_owedFrom
#print axioms finishEntryToCalls_pendingReportsFrom
#print axioms hostReads_append_finish
#print axioms incReopens_append_finish
#print axioms host_finish_live_records

end TcpLayerTopDataOnTime
