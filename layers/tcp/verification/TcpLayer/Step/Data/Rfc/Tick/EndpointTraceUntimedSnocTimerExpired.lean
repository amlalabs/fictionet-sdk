import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Tick.CongestionNowSnocTimerOrAdvice
import TcpLayer.Lemmas.Data.Rfc.Tick.EndpointTraceUntimedSnocTimerOrAdvice
import TcpLayer.Lemmas.Data.Rfc.Tick.RecReadsSnocLastTimerOrAdvice
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerUser (prefixes_snoc forall_snoc)
open TcpLayerTopDataRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfcTick

variable {Message : Type}

theorem endpointTraceUntimed_snoc_timerExpired {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {t : Nat}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hnp : NoPendingEndpointObligations cfg a tr reopened)
    (htime : ∀ x ∈ tr, x.time ≤ t)
    (hEce_new :
      ∀ i x m, i < tr.length → tr[i]? = some (.received x m) → x.d.action = .process →
        x.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
        ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
        (∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
          e'.ecnHoldExpiry? = none) →
        (x.t : Rat) + rtoAtReaction cfg.rto a tr i ≤ (t : Rat)) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.timerExpired t]) reopened :=
  endpointTraceUntimed_snoc_timerOrAdvice (Or.inl ⟨t, rfl⟩) htr hnp htime (fun t0 ht0 => by
    simp only [Entry.ecnHoldExpiry?, Option.some.injEq] at ht0
    subst t0
    intro i x m lt received processed ece mayMark _ c recorded oneSmss noExpiry
    exact hEce_new i x m lt received processed ece mayMark c recorded oneSmss noExpiry)

theorem endpointTraceUntimed_snoc_negativeAdvice {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {t : Nat}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hnp : NoPendingEndpointObligations cfg a tr reopened)
    (htime : ∀ x ∈ tr, x.time ≤ t) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.negativeAdvice t]) reopened :=
  endpointTraceUntimed_snoc_timerOrAdvice (Or.inr (Or.inl ⟨t, rfl⟩)) htr hnp htime
    (fun _ h => by simp [Entry.ecnHoldExpiry?] at h)

theorem hostReads_snoc_conn_timerOrAdvice {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {nm : Nat} {init : List (Inc Message)} {last : Inc Message}
    {e : Entry Message} (he : IsTimerOrAdvice e)
    (hhr : HostReads cfgOf secret tolPpm cfg log cs)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (htime : ∀ e0 ∈ log, ∀ te, e0.time = some te → te ≤ e.time)
    (hnot_tl : ended last.proto = true → nextStart last.toConn ≠ .listen)
    (hlast_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg last.agreed
        (entries (last.carried ++ last.own) ++ [e]) last.start.isReopened) :
    let tagPair : Option (Lookup.Pair Address) :=
      if (Ev.entry e).addressed then some last.pair else none
    let ev : HostEv Message := .conn nm ⟨tagPair, none, .entry e⟩
    let cs' : Nat → List (Inc Message) := fun n =>
      if n = nm then init ++ [{ last with own := last.own ++ [.entry e] }]
      else cs n
    HostReads cfgOf secret tolPpm cfg (log ++ [ev]) cs' := by
  intro tagPair ev cs'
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
      exact stateOf_append_last_snoc_le init last (.entry e)
        (subLog n (log.take i)).length (awaitsAt n (log.take i)) (by have := hsub_le i hi; omega)
    · simp only [cs', hn, ↓reduceIte]
  have hisOpen_false : Ev.isOpen (.entry e) = false := by
    rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have hrecAt_end : ∀ n, recordAt cs' (log ++ [ev]) n = recordAt cs log n := by
    intro n
    unfold recordAt
    rw [awaitsAt_snoc_nonOpen n nm log ⟨tagPair, none, .entry e⟩ hisOpen_false]
    by_cases hn : n = nm
    · subst hn
      simp only [cs', ↓reduceIte]
      rw [hcs_nm, subLog_append]
      simp only [ev, subLog, ↓reduceIte, List.length_append, List.length_singleton, hsub_len]
      exact stateOf_append_last_snoc_ta_end init last e he (awaitsAt n log)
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
      refine recReads_snoc_last_timerOrAdvice he hrec_nm ?_ hlast_ok
      intro x hx tx htx
      exact htime (.conn n x) (mem_of_mem_subLog_tk hx) tx htx
    · have hn' : n ∈ names log := by rcases hn with h | h; exact h; exact absurd h heq
      simp only [cs', heq, ↓reduceIte]
      rw [subLog_append]
      have hne : nm ≠ n := Ne.symm heq
      simp only [ev, subLog, hne, ↓reduceIte, List.append_nil]
      exact hrecs n hn'
  · intro i e0 hi
    by_cases hlt : i < log.length
    · rw [getElem?_snoc_lt hlt] at hi
      have samePrefix := take_snoc_of_le (x := ev) (Nat.le_of_lt hlt)
      rw [samePrefix]
      have hrec n : recordAt cs' (log.take i) n = recordAt cs (log.take i) n := by
        simpa only [samePrefix] using hrecAt_le i n (Nat.le_of_lt hlt)
      have hkey n : (current (cs' n) (subLog n (log.take i)).length).map TcpLayerTopRecoverable.key =
          (current (cs n) (subLog n (log.take i)).length).map TcpLayerTopRecoverable.key := by
        by_cases hn : n = nm
        · subst hn
          simp only [cs', ↓reduceIte]
          rw [hcs_nm]
          apply TcpLayerTopRecoverable.current_key_extend
          have bound := hsub_le i (Nat.le_of_lt hlt)
          simpa [TcpLayerTopRecoverable.total, hsub_len] using bound
        · simp only [cs', hn, ↓reduceIte]
      have hts n : tsForNewAt cs' (log.take i) n = tsForNewAt cs (log.take i) n := by
        have reading (rows : Nat → List (Inc Message)) :
            tsForNewAt rows (log.take i) n =
              (((current (rows n) (subLog n (log.take i)).length).map TcpLayerTopRecoverable.key).map
                (fun k => timestampOfferNow k.1 (entries k.2.2))).getD false := by
          unfold tsForNewAt
          generalize current (rows n) (subLog n (log.take i)).length = cur
          cases cur <;> rfl
        rw [reading cs', reading cs, hkey n]
      exact (TcpLayerTopRecoverable.evOk_congr hrec hts hkey e0).mpr (hevok i e0 hi)
    · by_cases heq : i = log.length
      · subst heq; simp at hi; subst hi
        dsimp only [ev, EvOk]
        rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial
      · have : (log ++ [ev]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
  · intro i n x hi hpass j hji x' hj
    by_cases hlt : i < log.length
    · rw [getElem?_snoc_lt hlt] at hi
      rw [getElem?_snoc_lt (by omega)] at hj
      exact hopen1 i n x hi hpass j hji x' hj
    · by_cases heq : i = log.length
      · subst heq; simp at hi; dsimp only [ev] at hi; cases hi
        obtain ⟨t0, la, h0⟩ := hpass
        rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases h0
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
      have hcur_eq := current_append_last_snoc_le init last (.entry e)
        (subLog n (log.take i)).length (by have := hsub_le i (Nat.le_of_lt hlt); omega)
      dsimp only at hcur_eq
      rw [hcs_nm] at hcur; rw [hcur] at hcur_eq
      cases hcur' : current (init ++ [{ last with own := last.own ++ [.entry e] }])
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
          have hinc_eq := incAt_append_last_snoc init last (.entry e)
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
                have := incAt_append_last_tail_tk init last (subLog n (log.take i)).length hlt_i (by omega)
                rw [this] at hinc0; exact (Option.some.inj hinc0).symm
              rw [hc0_eq]; rw [hinc_eq] at hcp; exact hcp
        · simp only [cs', heqn, ↓reduceIte] at hinc
          exact Or.inr ⟨c, hinc, hcp⟩
    · by_cases heq : i = log.length
      · subst heq; simp at hi; dsimp only [ev] at hi; cases hi
        rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hx
      · have : (log ++ [ev]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
  -- Listener uniqueness: no record's listening set changes.
  · intro i n1 n2 aw1 aw2 hne h1 h2
    by_cases hi : i ≤ log.length
    · rw [hrecAt_le i n1 hi] at h1
      rw [hrecAt_le i n2 hi] at h2
      exact hlistUniq i n1 n2 aw1 aw2 hne h1 h2
    · have hge : (log ++ [ev]).length ≤ i := by simp; omega
      rw [List.take_of_length_le hge, hrecAt_end n1] at h1
      rw [List.take_of_length_le hge, hrecAt_end n2] at h2
      have h1' : aw1 ∈ (recordAt cs (log.take log.length) n1).listening := by simpa [List.take_length] using h1
      have h2' : aw2 ∈ (recordAt cs (log.take log.length) n2).listening := by simpa [List.take_length] using h2
      exact hlistUniq log.length n1 n2 aw1 aw2 hne h1' h2'
  -- `ToListenOk`: every ended log's prefix lies inside `log`, where the records are unchanged.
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
        have htake_eq : (init ++ [{ last with own := last.own ++ [Ev.entry e] }]).take (idx + 1) =
            (cs n).take (idx + 1) := by
          rw [hcs_nm, List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
        have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 :=
          foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget_old hend
        have hkle : ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 ≤
            (subLog n log).length := by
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
        · have h1 : (init ++ [{ last with own := last.own ++ [Ev.entry e] }])[idx + 1]? =
              (cs n)[idx + 1]? := by
            rw [hcs_nm, List.getElem?_append_left hnext_lt, List.getElem?_append_left hnext_lt]
          rw [h1]
          cases h2 : (cs n)[idx + 1]? with
          | none => rw [h2] at h0; exact hbe.mpr h0
          | some d =>
            rw [h2] at h0
            exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
        · have hidx_eq : idx + 1 = init.length := by omega
          have h1 : (init ++ [{ last with own := last.own ++ [Ev.entry e] }])[idx + 1]? =
              some { last with own := last.own ++ [Ev.entry e] } := by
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
        have hproto_eq : ({ last with own := last.own ++ [Ev.entry e] } : Inc Message).toConn.proto =
            last.proto := by
          show proj (entries (last.carried ++ (last.own ++ [.entry e]))) =
            proj (entries (last.carried ++ last.own))
          rw [← List.append_assoc, entries_snoc_entry]
          exact proj_snoc_none _ _ (isTimerOrAdvice_event?_none he)
        have hns_eq : nextStart ({ last with own := last.own ++ [Ev.entry e] } : Inc Message).toConn =
            nextStart last.toConn := by
          unfold nextStart
          rw [hproto_eq]
        have hend' : ended last.proto = true := by
          rw [← hproto_eq]; exact hend
        rw [hns_eq] at hns
        exact absurd hns (hnot_tl hend')
    · simp only [cs', heqn, ↓reduceIte] at hget ⊢
      have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 :=
        foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget hend
      have hkle : ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 ≤
          (subLog n log).length := by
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
    dsimp only [ev] at htb
    simp only [HostEv.time, Ev.time, Option.some.injEq] at htb; subst htb
    exact htime a ha ta hta

theorem hostReads_snoc_conn_timerExpired {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {nm : Nat} {init : List (Inc Message)} {last : Inc Message} {t : Nat}
    (hhr : HostReads cfgOf secret tolPpm cfg log cs)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (htime : ∀ e0 ∈ log, ∀ te, e0.time = some te → te ≤ t)
    (hnot_tl : ended last.proto = true → nextStart last.toConn ≠ .listen)
    (hlast_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg last.agreed
        (entries (last.carried ++ last.own) ++ [.timerExpired t]) last.start.isReopened) :
    let ev : HostEv Message := .conn nm ⟨none, none, .entry (.timerExpired t)⟩
    let cs' : Nat → List (Inc Message) := fun n =>
      if n = nm then init ++ [{ last with own := last.own ++ [.entry (.timerExpired t)] }]
      else cs n
    HostReads cfgOf secret tolPpm cfg (log ++ [ev]) cs' :=
  hostReads_snoc_conn_timerOrAdvice (Or.inl ⟨t, rfl⟩) hhr hmem hcs_nm htime hnot_tl hlast_ok

theorem hostReads_snoc_conn_negativeAdvice {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {nm : Nat} {init : List (Inc Message)} {last : Inc Message} {t : Nat}
    (hhr : HostReads cfgOf secret tolPpm cfg log cs)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (htime : ∀ e0 ∈ log, ∀ te, e0.time = some te → te ≤ t)
    (hnot_tl : ended last.proto = true → nextStart last.toConn ≠ .listen)
    (hlast_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg last.agreed
        (entries (last.carried ++ last.own) ++ [.negativeAdvice t]) last.start.isReopened) :
    let ev : HostEv Message := .conn nm ⟨some last.pair, none, .entry (.negativeAdvice t)⟩
    let cs' : Nat → List (Inc Message) := fun n =>
      if n = nm then init ++ [{ last with own := last.own ++ [.entry (.negativeAdvice t)] }]
      else cs n
    HostReads cfgOf secret tolPpm cfg (log ++ [ev]) cs' :=
  hostReads_snoc_conn_timerOrAdvice (Or.inr (Or.inl ⟨t, rfl⟩)) hhr hmem hcs_nm htime hnot_tl hlast_ok

#print axioms endpointTraceUntimed_snoc_timerExpired
#print axioms endpointTraceUntimed_snoc_negativeAdvice
#print axioms hostReads_snoc_conn_timerExpired
#print axioms hostReads_snoc_conn_negativeAdvice
end TcpLayerTopDataRfcTick
