import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Step
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.Tick.Shared.HostReadsSnocReincarnate

/-!
# Phase 4 (`TcpLayerTopTimersTickListen`): an R2 timeout in SYN-RECEIVED while another record listens

A passive SYN-RECEIVED log whose R2 timer runs out ends with `.wire (.closed t .toListenTimeout)`.
When another record already listens on an overlapping bound of what the record awaits, the record
does not return to LISTEN (`ToListenOk`, v2.2 listener uniqueness): it has no next log.

* `hostReads_snoc_toListen_blocked`: appending that ending to the record's last log, with no log
  after it, keeps the host reading.
-/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRecoverable (extendLast total csSnoc names_append subLog_append
  subLog_take_length_le awaitsAt_snoc mem_subLog subLog_of_mem incAt_pair_extend incAt_new
  current_key_extend current_last stateOf_congr linked_congr_last pairsLinked_congr_last
  evOk_congr ended_extend)
open TcpLayerTopTimersTickShared (hostPrefixAt_snoc_self nextStart_toListenTimeout_listen)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickListen

/-- `HostReads` step for `.wire (.closed t .toListenTimeout)` ending a passive (not reopened)
SYN-RECEIVED log `c` when another record listens on an overlapping bound of what the record
awaits (`hblocked`): the record has no log after `c`. -/
theorem hostReads_snoc_toListen_blocked {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs)
    {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Msg)} {c : Inc Msg} (hcs : cs nm = pre ++ [c])
    {t : Nat}
    (ht : ∀ ev ∈ L, ∀ ta, ev.time = some ta → ta ≤ t)
    (hreop : c.start ≠ .reopened)
    (hblocked : ∃ aw, awaitsAt nm L = some aw ∧ otherListenerAt cs L nm aw)
    (hok' : (extendLast c (.entry (.wire (.closed t .toListenTimeout)))).Ok cfgOf secret tolPpm cfg)
    (hre' : IncReopens cfgOf secret tolPpm
      (pre ++ [extendLast c (.entry (.wire (.closed t .toListenTimeout)))])) :
    HostReads cfgOf secret tolPpm cfg
      (L ++ [HostEv.conn nm ⟨some c.pair, none, .entry (.wire (.closed t .toListenTimeout))⟩])
      (csSnoc cs nm pre c (.entry (.wire (.closed t .toListenTimeout)))) := by
  have hns : nextStart (extendLast c (.entry (.wire (.closed t .toListenTimeout)))).toConn =
      .listen := nextStart_toListenTimeout_listen hreop
  let x : Tagged Msg := ⟨some c.pair, none, .entry (.wire (.closed t .toListenTimeout))⟩
  set c' := extendLast c x.ev with hc'
  set cs' := csSnoc cs nm pre c x.ev with hcs'
  obtain ⟨hrec, hrules⟩ := hR
  have hcs'nm : cs' nm = pre ++ [c'] := by rw [hcs']; unfold csSnoc; simp [hc']
  have hcs'ne : ∀ n, n ≠ nm → cs' n = cs n := fun n h => by simp [cs', csSnoc, h]
  have hnames : names (L ++ [HostEv.conn nm x]) = names L ++ [nm] := by rw [names_append]; rfl
  have hsub : ∀ n, subLog n (L ++ [HostEv.conn nm x]) =
      subLog n L ++ (if nm = n then [x] else []) := fun n => by
    rw [subLog_append, TcpLayerTopRecoverable.subLog_conn]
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
      apply stateOf_congr; apply current_key_extend
      have := subLog_take_length_le n L i; omega
    · rw [hcs'ne n hn]
  have hcurr : ∀ i n, (TcpProtoSpec.HostForm.current (cs' n) (subLog n (L.take i)).length).map
      TcpLayerTopRecoverable.key =
      (TcpProtoSpec.HostForm.current (cs n) (subLog n (L.take i)).length).map
      TcpLayerTopRecoverable.key := by
    intro i n
    by_cases hn : n = nm
    · subst hn; rw [hcs'nm, hcs]
      apply current_key_extend
      have := subLog_take_length_le n L i; omega
    · rw [hcs'ne n hn]
  have htsAt : ∀ i n, tsForNewAt cs' (L.take i) n = tsForNewAt cs (L.take i) n := by
    intro i n
    have read (rows : Nat → List (Inc Msg)) :
        tsForNewAt rows (L.take i) n =
          (((TcpProtoSpec.HostForm.current (rows n) (subLog n (L.take i)).length).map
            TcpLayerTopRecoverable.key).map
            (fun k => timestampOfferNow k.1 (entries k.2.2))).getD false := by
      unfold tsForNewAt
      cases TcpProtoSpec.HostForm.current (rows n) (subLog n (L.take i)).length <;> rfl
    rw [read cs', read cs, hcurr i n]
  have hrecL : ∀ n', recordAt cs' L n' = recordAt cs L n' := by
    intro n'; have := hrecAt L.length n'; rwa [List.take_length] at this
  have htakeL : ∀ i, i ≤ L.length → (L ++ [HostEv.conn nm x]).take i = L.take i :=
    fun i hi => List.take_append_of_le_length hi
  have hgetL : ∀ i, i < L.length → (L ++ [HostEv.conn nm x])[i]? = L[i]? :=
    fun i hi => List.getElem?_append_left hi
  have hgetNew : ∀ i e, (L ++ [HostEv.conn nm x])[i]? = some e → ¬ i < L.length →
      i = L.length ∧ e = HostEv.conn nm x := by
    intro i e he hi
    rw [List.getElem?_append_right (by omega)] at he
    have : i - L.length < 1 := by have := (List.getElem?_eq_some_iff.1 he).1; simpa using this
    have hi' : i = L.length := by omega
    subst hi'; simp at he; exact ⟨rfl, he.symm⟩
  -- after its log ends the record holds nothing
  have hnm_final : recordAt cs' (L ++ [HostEv.conn nm x]) nm = ⟨[], []⟩ := by
    unfold recordAt
    rw [hcs'nm, hsub, awaitsAt_snoc nm nm x L rfl]
    simp only [↓reduceIte, List.length_append, List.length_singleton]
    rw [hlen]
    unfold stateOf
    have hk : total pre + c.own.length + 1 = total pre + c'.own.length := by
      simp [c', extendLast]
      try omega
    rw [hk, current_last c' pre]
    have hend : ended (proj (entries (c'.carried ++ c'.own))) = true :=
      ended_extend c t .toListenTimeout
    simp only [hend, ↓reduceIte]
  have hsame : ∀ n, n ≠ nm → recordAt cs' (L ++ [HostEv.conn nm x]) n = recordAt cs L n := by
    intro n hn; unfold recordAt
    rw [hcs'ne n hn, hsub, awaitsAt_snoc n nm x L rfl]
    have hne' : ¬ nm = n := fun h => hn h.symm
    simp [hne']
  refine ⟨?_, ?_⟩
  · intro n hn
    rw [hnames, List.mem_append] at hn
    by_cases hnn : n = nm
    · subst hnn
      rw [hsub, hcs'nm]; simp only [↓reduceIte]
      refine ⟨?_, ?_, ?_, hre', ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨c0, rest, heq, hst, hca⟩ := hR1
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, -⟩ := heq
          exact ⟨c', [], rfl, hst, hca⟩
        | cons a pre' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, -⟩ := heq
          exact ⟨a, pre' ++ [c'], rfl, hst, hca⟩
      · rw [List.map_append] at hR2 ⊢
        exact linked_congr_last c.toConn c'.toConn rfl rfl rfl none _ hR2
      · exact pairsLinked_congr_last c c' rfl rfl (by simp [c', extendLast]) pre hR3
      · intro d hd _
        rw [List.getLast?_append] at hd
        simp only [List.getLast?_singleton, Option.some_or] at hd
        cases hd
        exact Or.inr hns
      · rw [List.map_append, hR6, List.map_append, List.map_append, List.flatten_append,
          List.flatten_append]
        simp [c', extendLast]
      · rw [List.map_append, List.pairwise_append]
        refine ⟨hR7, by simp, ?_⟩
        intro a ha b hb ta tb hta htb
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
        subst hb
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
        have hyL := mem_subLog hy
        have htb' : tb = t := by simp [x, Ev.time, Entry.time] at htb; exact htb.symm
        subst htb'
        exact ht _ hyL ta hta
      · intro k y hk
        by_cases hkl : k < (subLog n L).length
        · rw [List.getElem?_append_left hkl] at hk
          obtain ⟨d, hd, htag⟩ := hR8 k y hk
          have hmap := incAt_pair_extend pre c x.ev k (by omega)
          rw [hd] at hmap
          rcases hd' : TcpProtoSpec.HostForm.incAt (pre ++ [c']) k with _ | d'
          · rw [hd'] at hmap; cases hmap
          · rw [hd'] at hmap
            simp only [Option.map_some, Option.some.injEq] at hmap
            exact ⟨d', rfl, by rw [hmap]; exact htag⟩
        · rw [List.getElem?_append_right (by omega)] at hk
          have hk1 : k - (subLog n L).length < 1 := by
            have := (List.getElem?_eq_some_iff.1 hk).1; simpa using this
          have hkk : k = (subLog n L).length := by omega
          subst hkk; simp at hk; subst hk
          refine ⟨c', by rw [hlen]; exact incAt_new pre c x.ev, ?_⟩
          exact ⟨(fun q hq => Option.some.inj hq.symm), (fun h => by simp [x, Ev.addressed] at h),
            (fun _ _ _ h => by simp [x, Ev.ends] at h), (by simp [x, Ev.openCall, OpensOk])⟩
      · intro d hd
        rw [List.mem_append] at hd
        rcases hd with hd | hd
        · exact hR9 d (List.mem_append_left _ hd)
        · simp only [List.mem_singleton] at hd
          subst hd
          exact hok'
    · have hnL : n ∈ names L := by
        rcases hn with hn | hn
        · exact hn
        · simp at hn; exact absurd hn hnn
      rw [hsub, hcs'ne n hnn]
      have hne : ¬ nm = n := fun h => hnn h.symm
      simp only [hne, ↓reduceIte, List.append_nil]
      exact hrec n hnL
  · obtain ⟨hev, hopen, huniq, hact, hlistUniq, htoListen, htime⟩ := hrules
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro i e he
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he; rw [htakeL i (by omega), evOk_congr (hrecAt i) (htsAt i) (hcurr i) e]; exact hev i e he
      · obtain ⟨rfl, rfl⟩ := hgetNew i e he hi; trivial
    · intro i n y he hop j hj y'
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he; rw [hgetL j (by omega)]; exact hopen.1 i n y he hop j hj y'
      · obtain ⟨-, he'⟩ := hgetNew i _ he hi
        simp only [HostEv.conn.injEq] at he'
        obtain ⟨-, rfl⟩ := he'
        obtain ⟨t0, la, hla⟩ := hop
        cases hla
    · intro i t0 l la he
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he; rw [htakeL i (by omega)]
        obtain ⟨n, hn, d, evs, hcur, hrest⟩ := hopen.2 i t0 l la he
        have hk := hcurr i n; rw [hcur] at hk
        rcases hd' : TcpProtoSpec.HostForm.current (cs' n) (subLog n (L.take i)).length with
          _ | ⟨d', evs'⟩
        · rw [hd'] at hk; cases hk
        · rw [hd'] at hk
          simp only [Option.map_some, TcpLayerTopRecoverable.key, Option.some.injEq,
            Prod.mk.injEq] at hk
          obtain ⟨ha, hp, hl⟩ := hk; subst hl
          refine ⟨n, hn, d', evs', hd', ?_⟩; rw [ha, hp]; exact hrest
      · obtain ⟨-, he'⟩ := hgetNew i _ he hi; cases he'
    · -- distinct records hold distinct TCBs; the record holds none after its log ends
      intro i n₁ n₂ p hne hp₁
      by_cases hi : i ≤ L.length
      · rw [htakeL i hi] at hp₁ ⊢; rw [hrecAt] at hp₁ ⊢; exact huniq i n₁ n₂ p hne hp₁
      · have htk : (L ++ [HostEv.conn nm x]).take i = L ++ [HostEv.conn nm x] :=
          List.take_of_length_le (by simp; omega)
        rw [htk] at hp₁ ⊢
        intro hp₂
        by_cases h₁ : n₁ = nm
        · rw [h₁, hnm_final] at hp₁; simp at hp₁
        · by_cases h₂ : n₂ = nm
          · rw [h₂, hnm_final] at hp₂; simp at hp₂
          · rw [hsame n₁ h₁] at hp₁
            rw [hsame n₂ h₂] at hp₂
            have hu := huniq L.length n₁ n₂ p hne
            rw [List.take_length] at hu
            exact hu hp₁ hp₂
    · intro i n y t0 l b r p he hcall hp n' hn'
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he; rw [htakeL i (by omega)] at hp ⊢; rw [hrecAt]
        refine hact i n y t0 l b r p he hcall ?_ n' hn'
        rcases hp with hp | ⟨d, hd, hdp⟩
        · exact Or.inl hp
        · refine Or.inr ?_
          by_cases hn : n = nm
          · subst hn; rw [hcs'nm] at hd; rw [hcs]
            have hk : (subLog n (L.take i)).length < total pre + c.own.length := by
              have hsplit : subLog n L = subLog n (L.take i) ++ subLog n (L.drop i) := by
                rw [← subLog_append, List.take_append_drop]
              have hdrop : (L.drop i)[0]? = L[i]? := by simp
              rw [he] at hdrop
              have hne_d : subLog n (L.drop i) ≠ [] := by
                intro h0; have := subLog_of_mem (List.mem_of_getElem? hdrop); rw [h0] at this
                cases this
              have := List.length_pos_of_ne_nil hne_d
              rw [hsplit, List.length_append] at hlen; omega
            have hmap := incAt_pair_extend pre c x.ev _ hk
            rw [hd] at hmap
            rcases hd0 : TcpProtoSpec.HostForm.incAt (pre ++ [c]) (subLog n (L.take i)).length with
              _ | d0
            · rw [hd0] at hmap; cases hmap
            · rw [hd0] at hmap
              simp only [Option.map_some, Option.some.injEq] at hmap
              exact ⟨d0, rfl, by rw [← hmap]; exact hdp⟩
          · rw [hcs'ne n hn] at hd; exact ⟨d, hd, hdp⟩
      · obtain ⟨-, he'⟩ := hgetNew i _ he hi
        simp only [HostEv.conn.injEq] at he'
        obtain ⟨-, rfl⟩ := he'
        cases hcall
    · -- listener uniqueness; the record listens on nothing after its log ends
      intro i n₁ n₂ aw₁ aw₂ hne haw₁ haw₂
      by_cases hi : i ≤ L.length
      · rw [htakeL i hi] at haw₁ haw₂
        rw [hrecAt] at haw₁ haw₂
        exact hlistUniq i n₁ n₂ aw₁ aw₂ hne haw₁ haw₂
      · have htk : (L ++ [HostEv.conn nm x]).take i = L ++ [HostEv.conn nm x] :=
          List.take_of_length_le (by simp; omega)
        rw [htk] at haw₁ haw₂
        by_cases h₁ : n₁ = nm
        · rw [h₁, hnm_final] at haw₁; simp at haw₁
        · by_cases h₂ : n₂ = nm
          · rw [h₂, hnm_final] at haw₂; simp at haw₂
          · rw [hsame n₁ h₁] at haw₁
            rw [hsame n₂ h₂] at haw₂
            have hu := hlistUniq L.length n₁ n₂ aw₁ aw₂ hne
            rw [List.take_length] at hu
            exact hu haw₁ haw₂
    · -- `ToListenOk`
      intro n hn idx d hget hend hns0
      have hnL : n ∈ names L := by
        rw [hnames, List.mem_append, List.mem_singleton] at hn
        rcases hn with h | rfl
        · exact h
        · exact hnm
      have hrec_n := hrec n hnL
      have hblocked_eq : ∀ (k : Nat), 1 ≤ k → k ≤ (subLog n L).length →
          ((∃ aw, awaitsAt n (hostPrefixAt n (L ++ [HostEv.conn nm x]) k) = some aw ∧
            otherListenerAt cs' (hostPrefixAt n (L ++ [HostEv.conn nm x]) k) n aw) ↔
          (∃ aw, awaitsAt n (hostPrefixAt n L k) = some aw ∧
            otherListenerAt cs (hostPrefixAt n L k) n aw)) := by
        intro k hk1 hkle
        rw [hostPrefixAt_append_left n L [HostEv.conn nm x] k hk1 hkle]
        obtain ⟨m, hm, htk⟩ := hostPrefixAt_eq_take n L k
        rw [htk]
        constructor
        · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
          exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [← hrecAt m nm'], hov⟩
        · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
          exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [hrecAt m nm'], hov⟩
      by_cases heqn : n = nm
      · subst heqn
        rw [hcs'nm] at hget ⊢
        by_cases hidx : idx < pre.length
        · have hget_old : (cs n)[idx]? = some d := by
            rw [hcs, List.getElem?_append_left hidx]
            rwa [List.getElem?_append_left hidx] at hget
          have htake_eq : (pre ++ [c']).take (idx + 1) = (cs n).take (idx + 1) := by
            rw [hcs, List.take_append_of_le_length (by omega),
              List.take_append_of_le_length (by omega)]
          have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 :=
            foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget_old hend
          have hkle : ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 ≤
              (subLog n L).length := by
            rw [foldl_own_length_eq, Nat.zero_add, hlen, hcs,
              List.take_append_of_le_length (by omega)]
            have : ((pre.take (idx + 1)).map fun y => y.own).flatten.length ≤
                (pre.map fun y => y.own).flatten.length := by
              conv_rhs => rw [← List.take_append_drop (idx + 1) pre]
              simp only [List.map_append, List.flatten_append, List.length_append]
              omega
            have htot : (pre.map fun y => y.own).flatten.length = total pre := by simp [total]
            omega
          have h0 := htoListen n hnL idx d hget_old hend hns0
          have hbe := hblocked_eq _ hk1 hkle
          rw [htake_eq]
          by_cases hnext_lt : idx + 1 < pre.length
          · have h1 : (pre ++ [c'])[idx + 1]? = (cs n)[idx + 1]? := by
              rw [hcs, List.getElem?_append_left hnext_lt, List.getElem?_append_left hnext_lt]
            rw [h1]
            cases h2 : (cs n)[idx + 1]? with
            | none => rw [h2] at h0; exact hbe.mpr h0
            | some e0 =>
              rw [h2] at h0; exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
          · have hidx_eq : idx + 1 = pre.length := by omega
            have h1 : (pre ++ [c'])[idx + 1]? = some c' := by
              rw [hidx_eq, List.getElem?_append_right (le_refl _)]; simp
            have h2 : (cs n)[idx + 1]? = some c := by
              rw [hcs, hidx_eq, List.getElem?_append_right (le_refl _)]; simp
            rw [h1]; rw [h2] at h0
            exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
        · -- the ending log: no log after it, and the record was blocked at `L`
          have hidx_eq : idx = pre.length := by
            have hlt := (List.getElem?_eq_some_iff.mp hget).1
            simp only [List.length_append, List.length_singleton] at hlt
            omega
          subst hidx_eq
          have htk2 : (pre ++ [c']).take (pre.length + 1) = pre ++ [c'] :=
            List.take_of_length_le (by simp)
          have hk : (pre ++ [c']).foldl (fun acc y => acc + y.own.length) 0 =
              (subLog n L).length + 1 := by
            rw [foldl_own_length_eq, hlen]
            simp [total, c', extendLast]
            try omega
          have hget2 : (pre ++ [c'])[pre.length + 1]? = none := by simp
          dsimp only
          rw [htk2, hk, hget2, hostPrefixAt_snoc_self]
          obtain ⟨aw, haw, n', hn', hne', aw', hmem', hov⟩ := hblocked
          exact ⟨aw, haw, n', hn', hne', aw', by rwa [hrecL n'], hov⟩
      · rw [hcs'ne n heqn] at hget ⊢
        have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 :=
          foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget hend
        have hkle : ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 ≤
            (subLog n L).length := by
          rw [foldl_own_length_eq, Nat.zero_add]
          have hm := congrArg List.length hrec_n.2.2.2.2.2.1
          simp only [List.length_map] at hm
          rw [hm]
          conv_rhs => rw [← List.take_append_drop (idx + 1) (cs n)]
          simp only [List.map_append, List.flatten_append, List.length_append]
          omega
        have h0 := htoListen n hnL idx d hget hend hns0
        have hbe := hblocked_eq _ hk1 hkle
        cases h2 : (cs n)[idx + 1]? with
        | none => rw [h2] at h0; exact hbe.mpr h0
        | some e0 => rw [h2] at h0; exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
    · rw [List.pairwise_append]
      refine ⟨htime, by simp, ?_⟩
      intro a ha b hb ta tb hta htb
      simp only [List.mem_singleton] at hb; subst hb
      have htb' : tb = t := by simp [HostEv.time, x, Ev.time, Entry.time] at htb; exact htb.symm
      subst htb'; exact ht a ha ta hta

#print axioms hostReads_snoc_toListen_blocked

end TcpLayerTopTimersTickListen
