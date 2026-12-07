import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.EndpointFinish.ValidFinishEntry
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.OnTime.ExtendOwn
import TcpLayer.Lemmas.Data.OnTime.ReadyToFinish
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Frame.ToListen

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv (Msg)
open TcpLayerTopRecoverable
open TcpLayerTopDataEndpointFinish TcpLayerTopDataKept

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataOnTime

variable {Message : Type}

/-! # Finishing a live record keeps `HostReads` (`TcpLayerTopDataOnTime`)

`hostReads_append_finish`: extending a live record's last incarnation by a
`ValidFinishEntry` suffix preserves `HostReads`. The incarnation-ordering half
(`IncReopens`) and the host-wide finish are in `HostFinishLiveRecords`.
-/

theorem proj_append (xs ys : List (Entry Message)) :
    proj (xs ++ ys) = proj xs ++ proj ys :=
  List.filterMap_append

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

theorem names_map_conn (nm : Nat) (xs : List (Tagged Message)) :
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
  have hxs_evOk : ∀ x ∈ xs, ∀ (cs₀ : Nat → List (Inc Message)) P,
      EvOk cs₀ P (.conn nm x) (cfgOf secret).dropListenSynFin := by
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
    obtain ⟨hev, hopen, huniq, hact, htoListen, htime⟩ := hrules
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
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
    · -- the finished log starts the record afresh; every other record keeps its logs
      refine TcpLayerTopFrameToListen.toListenOk_append_conns htoListen xs hcs'ne ?_
      rw [hcs'nm]
      exact TcpLayerTopFrameToListen.listenNext_snoc
        (TcpLayerTopFrameToListen.listenNext_of_last htoListen hnm hcs) rfl
        (fun _ hl => by rw [hnext] at hl; cases hl)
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

end TcpLayerTopDataOnTime
