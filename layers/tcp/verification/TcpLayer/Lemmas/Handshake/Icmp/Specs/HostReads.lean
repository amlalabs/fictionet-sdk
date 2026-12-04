import TcpLayer.Lemmas.Congestion
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch
import TcpLayer.Lemmas.Handshake.Icmp.Trace
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Timers.Rto.Specs
import CodecMeaning
import TcpProtoSpec.Progress

/-! # TcpLayerTopHandshakeIcmpSpecs: the two-event HostReads extension for a live incarnation -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeSynSentSpecs
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeIcmpTrace
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeIcmpSpecs

/-! ## 2-event `HostReads` extension for a live incarnation (`[.icmp, .report]` / `[.icmp, .closed .abort]`) -/

theorem hostReads_append2_existing_conn {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hreads : HostReads cfgOf secret tolPpm cfg log cs)
    (nm : Nat) (x1 x2 : Tagged M) (init : List (Inc M)) (inc : Inc M)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [inc])
    (hend_ns : ended (({ inc with own := inc.own ++ [x1.ev, x2.ev] } : Inc M).proto) = true →
      nextStart ({ inc with own := inc.own ++ [x1.ev, x2.ev] } : Inc M).toConn = .fresh)
    (hreop : IncReopens cfgOf secret tolPpm (init ++ [{ inc with own := inc.own ++ [x1.ev, x2.ev] }]))
    (htag1 : TagOk inc.pair x1) (htag2 : TagOk inc.pair x2)
    (hok : ({ inc with own := inc.own ++ [x1.ev, x2.ev] } : Inc M).Ok cfgOf secret tolPpm cfg)
    (hev1 : EvOk cs log (.conn nm x1))
    (hev2_triv : ∀ cs' pre', EvOk cs' pre' (.conn nm x2))
    (hno1 : x1.ev.isOpen = false) (hno2 : x2.ev.isOpen = false)
    (htime1 : ∀ a ∈ log, ∀ ta tb, a.time = some ta → x1.ev.time = some tb → ta ≤ tb)
    (htime2 : ∀ a ∈ log, ∀ ta tb, a.time = some ta → x2.ev.time = some tb → ta ≤ tb)
    (htime12 : ∀ t1 t2, x1.ev.time = some t1 → x2.ev.time = some t2 → t1 ≤ t2)
    (huniq_tcb1 : ∀ nm' p, nm' ≠ nm →
      p ∈ (stateOf (init ++ [{ inc with own := inc.own ++ [x1.ev, x2.ev] }])
        ((subLog nm log).length + 1) (awaitsAt nm log)).tcbs →
      p ∉ (recordAt cs log nm').tcbs)
    (huniq_tcb2 : ∀ nm' p, nm' ≠ nm →
      p ∈ (stateOf (init ++ [{ inc with own := inc.own ++ [x1.ev, x2.ev] }])
        ((subLog nm log).length + 2) (awaitsAt nm log)).tcbs →
      p ∉ (recordAt cs log nm').tcbs) :
    HostReads cfgOf secret tolPpm cfg (log ++ [.conn nm x1, .conn nm x2])
      (fun n => if n = nm then init ++ [{ inc with own := inc.own ++ [x1.ev, x2.ev] }] else cs n) := by
  obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, hlis_all, hto_listen, hpw⟩ := hreads
  set inc' : Inc M := { inc with own := inc.own ++ [x1.ev, x2.ev] }
  set cs' : Nat → List (Inc M) := fun n => if n = nm then init ++ [inc'] else cs n
  have hrec_nm := hrecs nm hmem
  rw [hcs_nm] at hrec_nm
  obtain ⟨hfirst, hlink, hplink, _, _, hflat, hpw_sub, htag_sub, hok_sub⟩ := hrec_nm
  have htot : (subLog nm log).length = totalOwn (init ++ [inc]) := by
    have hlen := congrArg List.length hflat
    simpa [totalOwn] using hlen
  have hstate_le : ∀ k, k ≤ totalOwn (init ++ [inc]) → ∀ aw,
      stateOf (init ++ [inc']) k aw = stateOf (init ++ [inc]) k aw := by
    intro k hk aw
    unfold stateOf
    by_cases hlt : k < totalOwn init
    · rw [current_append_left init [inc'] hlt, current_append_left init [inc] hlt]
    · have hge : totalOwn init ≤ k := by omega
      rw [current_append_right init [inc'] (by simp) hge,
          current_append_right init [inc] (by simp) hge]
      simp only [current]
      have hkle : k - totalOwn init ≤ inc.own.length := by
        rw [totalOwn_append, totalOwn_cons, totalOwn_nil] at hk; omega
      simp [inc', List.take_append_of_le_length hkle]
  have hrec_pre : ∀ k, k ≤ log.length → ∀ n,
      recordAt cs' (log.take k) n = recordAt cs (log.take k) n := by
    intro k _ n
    unfold recordAt
    by_cases hn : n = nm
    · subst n
      simp only [cs', ↓reduceIte, hcs_nm]
      have hle : (subLog nm (log.take k)).length ≤ totalOwn (init ++ [inc]) := by
        rw [← htot]; exact subLog_length_take_le nm log k
      exact hstate_le _ hle (awaitsAt nm (log.take k))
    · simp [cs', hn]
  have hheld_pre : ∀ k, k ≤ log.length → held cs' (log.take k) = held cs (log.take k) := by
    intro k hk
    unfold held
    congr 1
    · apply List.flatMap_congr; intro n _; rw [hrec_pre k hk n]
    · apply List.flatMap_congr; intro n _; rw [hrec_pre k hk n]
  have hkey_pre (pre : List (HostEv M)) (n : Nat)
      (hn : n = nm → (subLog n pre).length ≤ totalOwn (init ++ [inc])) :
      (current (cs' n) (subLog n pre).length).map TcpLayerTopHandshakeHostLog.hardIcmpKey =
        (current (cs n) (subLog n pre).length).map TcpLayerTopHandshakeHostLog.hardIcmpKey := by
    by_cases heq : n = nm
    · subst n
      simp only [cs', ↓reduceIte, hcs_nm, inc']
      let mid : Inc M := { inc with own := inc.own ++ [x1.ev] }
      have hb := hn rfl
      have hm : (subLog nm pre).length ≤ totalOwn (init ++ [mid]) := by
        simp only [totalOwn_append, totalOwn_cons, totalOwn_nil, mid, List.length_append,
          List.length_singleton] at hb ⊢
        omega
      have h1 := TcpLayerTopHandshakeHostLog.hardIcmpKey_current_snoc_own_extend_le
        init inc x1.ev hb
      have h2 := TcpLayerTopHandshakeHostLog.hardIcmpKey_current_snoc_own_extend_le
        init mid x2.ev hm
      simpa only [mid, List.append_assoc, List.singleton_append] using h2.trans h1
    · simp [cs', heq]
  have hts_pre (pre : List (HostEv M)) (n : Nat)
      (hn : n = nm → (subLog n pre).length ≤ totalOwn (init ++ [inc])) :
      tsForNewAt cs' pre n = tsForNewAt cs pre n := by
    have read (c : Nat → List (Inc M)) :
        tsForNewAt c pre n =
          (((current (c n) (subLog n pre).length).map TcpLayerTopHandshakeHostLog.hardIcmpKey).map
            (fun k => timestampOfferNow k.1 (entries k.2.2))).getD false := by
      unfold tsForNewAt
      cases current (c n) (subLog n pre).length <;> rfl
    rw [read cs', read cs, hkey_pre pre n hn]
  have hsub2 : subLog nm (log ++ [HostEv.conn nm x1, HostEv.conn nm x2]) = subLog nm log ++ [x1, x2] := by
    rw [TcpLayerTopHandshakeHostLog.subLog_append]; simp [subLog]
  have haw1 : awaitsAt nm (log ++ [HostEv.conn nm x1]) = awaitsAt nm log :=
    awaitsAt_snoc_non_open nm log x1 hno1
  have haw2 : awaitsAt nm (log ++ [HostEv.conn nm x1, HostEv.conn nm x2]) = awaitsAt nm log := by
    have hsp : log ++ [HostEv.conn nm x1, HostEv.conn nm x2] = (log ++ [HostEv.conn nm x1]) ++ [HostEv.conn nm x2] := by simp
    rw [hsp, awaitsAt_snoc_non_open nm _ x2 hno2, haw1]
  have blocked_old : ∀ n k, 1 ≤ k → k ≤ (subLog n log).length →
      ((∃ aw, awaitsAt n (hostPrefixAt n (log ++ [HostEv.conn nm x1, HostEv.conn nm x2]) k) = some aw ∧
        otherListenerAt cs' (hostPrefixAt n (log ++ [HostEv.conn nm x1, HostEv.conn nm x2]) k) n aw) ↔
       (∃ aw, awaitsAt n (hostPrefixAt n log k) = some aw ∧
        otherListenerAt cs (hostPrefixAt n log k) n aw)) := by
    intro n k positive bounded
    rw [hostPrefixAt_append_left n log [HostEv.conn nm x1, HostEv.conn nm x2] k positive bounded]
    obtain ⟨m, hm, historyPrefix⟩ := hostPrefixAt_eq_take n log k
    rw [historyPrefix]
    constructor
    · rintro ⟨aw, awaited, other, named, different, otherAw, member, overlap⟩
      exact ⟨aw, awaited, other, named, different, otherAw,
        by rwa [← hrec_pre m hm other], overlap⟩
    · rintro ⟨aw, awaited, other, named, different, otherAw, member, overlap⟩
      exact ⟨aw, awaited, other, named, different, otherAw,
        by rwa [hrec_pre m hm other], overlap⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. RecReads
  · intro n hn
    rw [TcpLayerTopHandshakeHostLog.names_append] at hn
    by_cases hne : n = nm
    · subst n
      simp only [cs', ↓reduceIte, hsub2]
      refine ⟨?_, ?_, ?_, hreop, ?_, ?_, ?_, ?_, ?_⟩
      · cases init with
        | nil =>
          rcases hfirst with ⟨c, rest, heq, hst, hcr⟩
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact ⟨inc', [], rfl, hst, hcr⟩
        | cons a ds =>
          rcases hfirst with ⟨c, rest, heq, hst, hcr⟩
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact ⟨a, ds ++ [inc'], rfl, hst, hcr⟩
      · rw [List.map_append] at hlink ⊢
        have hstep : ∀ before (xs : List (Conn M)) (c : Conn M) (es : List (Ev M)),
            Linked before (xs ++ [c]) → Linked before (xs ++ [{ c with own := c.own ++ es }]) := by
          intro before xs
          induction xs generalizing before with
          | nil => intro _ _ _; simp [Linked]
          | cons a rest ih =>
            intro c es hl
            cases rest with
            | nil =>
              simp only [List.cons_append, List.nil_append, Linked] at hl ⊢
              exact ⟨⟨hl.1.1, hl.1.2.1, hl.1.2.2⟩, trivial⟩
            | cons b ds =>
              simp only [List.cons_append, Linked] at hl ⊢
              exact ⟨hl.1, ih (some a) c es hl.2⟩
        exact hstep none (init.map Inc.toConn) inc.toConn [x1.ev, x2.ev] hlink
      · have hpl : ∀ (xs : List (Inc M)) (c : Inc M) (es : List (Ev M)),
            PairsLinked (xs ++ [c]) → PairsLinked (xs ++ [{ c with own := c.own ++ es }]) := by
          intro xs
          induction xs with
          | nil => intro _ _ _; simp [PairsLinked]
          | cons a rest ih =>
            intro c es hl
            cases rest with
            | nil =>
              simp only [List.cons_append, List.nil_append, PairsLinked] at hl ⊢
              refine ⟨?_, trivial⟩
              rcases hl.1 with hp | ⟨hst, hne_own⟩
              · exact Or.inl hp
              · exact Or.inr ⟨hst, fun hnil => hne_own (List.append_eq_nil_iff.mp hnil).1⟩
            | cons b ds =>
              simp only [List.cons_append, PairsLinked] at hl ⊢
              exact ⟨hl.1, ih c es hl.2⟩
        exact hpl init inc [x1.ev, x2.ev] hplink
      · intro c hlast hend
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
          Option.some.injEq] at hlast
        subst hlast; exact Or.inl (hend_ns hend)
      · simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
          List.flatten_cons, List.flatten_nil, List.append_nil, inc'] at hflat ⊢
        rw [hflat, List.append_assoc]
      · simp only [List.map_append, List.map_cons, List.map_nil]
        rw [List.pairwise_append]
        refine ⟨hpw_sub, List.pairwise_cons.mpr ⟨fun y hy => ?_, List.pairwise_singleton _ _⟩,
          fun a ha b hb ta tb hta htb => ?_⟩
        · rw [List.mem_singleton] at hy; subst hy; exact htime12
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
          have hxlog := mem_conn_of_mem_subLog hx
          rw [List.mem_cons, List.mem_singleton] at hb
          rcases hb with rfl | rfl
          · exact htime1 (HostEv.conn nm x) hxlog ta tb hta htb
          · exact htime2 (HostEv.conn nm x) hxlog ta tb hta htb
      · intro k y hk
        by_cases hklt : k < (subLog nm log).length
        · rw [List.getElem?_append_left hklt] at hk
          obtain ⟨c, hc, ht⟩ := htag_sub k y hk
          by_cases hki : k < totalOwn init
          · rw [incAt_append_left init [inc] hki] at hc
            exact ⟨c, by rw [incAt_append_left init [inc'] hki]; exact hc, ht⟩
          · have hge : totalOwn init ≤ k := by omega
            rw [incAt_append_right init [inc] hge] at hc
            have hlt_own : k - totalOwn init < inc.own.length := by
              rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil] at hklt; omega
            simp only [incAt, hlt_own, ↓reduceIte, Option.some.injEq] at hc
            subst hc
            refine ⟨inc', ?_, ht⟩
            rw [incAt_append_right init [inc'] hge]
            have hlt_own' : k - totalOwn init < inc'.own.length := by simp [inc']; omega
            simp [incAt, hlt_own']
        · have hlen : k < (subLog nm log).length + 2 := by
            have := (List.getElem?_eq_some_iff.mp hk).1; simp at this; omega
          have hge : totalOwn init ≤ k := by rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil] at hklt; omega
          have hlt' : k - totalOwn init < inc'.own.length := by
            rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil] at hlen; simp [inc']; omega
          have hinc' : incAt (init ++ [inc']) k = some inc' := by
            rw [incAt_append_right init [inc'] hge]; simp [incAt, hlt']
          by_cases hk1 : k = (subLog nm log).length
          · subst hk1; simp at hk; subst hk; exact ⟨inc', hinc', htag1⟩
          · have hk2 : k = (subLog nm log).length + 1 := by omega
            subst hk2
            rw [List.getElem?_append_right (by omega)] at hk
            simp [show (subLog nm log).length + 1 - (subLog nm log).length = 1 by omega] at hk
            subst hk; exact ⟨inc', hinc', htag2⟩
      · intro c hc
        rw [List.mem_append, List.mem_singleton] at hc
        rcases hc with hi | rfl
        · exact hok_sub c (List.mem_append_left _ hi)
        · exact hok
    · simp only [cs', hne, ↓reduceIte]
      have hne_sub : subLog n (log ++ [HostEv.conn nm x1, HostEv.conn nm x2]) = subLog n log := by
        rw [TcpLayerTopHandshakeHostLog.subLog_append]; simp [subLog, Ne.symm hne]
      rw [hne_sub]
      have hmem_n : n ∈ names log := by
        rw [List.mem_append] at hn
        rcases hn with h | h
        · exact h
        · simp [names] at h; exact absurd h hne
      exact hrecs n hmem_n
  -- 2. EvOk
  · intro i e hi
    by_cases hilt : i < log.length
    · rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)]
      have bounded (n : Nat) (eq : n = nm) :
          (subLog n (log.take i)).length ≤ totalOwn (init ++ [inc]) := by
        subst n
        rw [← htot]
        exact subLog_length_take_le nm log i
      exact TcpLayerTopHandshakeHostLog.evOk_congr (hheld_pre i (by omega)).symm
        (fun n _ => (hrec_pre i (by omega) n).symm)
        (fun n _ _ => (hrec_pre i (by omega) n).symm)
        (fun n _ => (hts_pre _ n (bounded n)).symm)
        (fun n _ _ => (hts_pre _ n (bounded n)).symm)
        (fun n _ _ => (hkey_pre _ n (bounded n)).symm)
        (hev_all i e hi)
    · have hlen : i < log.length + 2 := by
        have := (List.getElem?_eq_some_iff.mp hi).1; simp at this; omega
      by_cases hi1 : i = log.length
      · subst hi1
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          Option.some.injEq] at hi
        subst hi
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        have hheld_full : held cs' log = held cs log := by
          simpa [List.take_length] using hheld_pre log.length (Nat.le_refl _)
        have hrec_full : ∀ n, recordAt cs' log n = recordAt cs log n := fun n => by
          simpa [List.take_length] using hrec_pre log.length (Nat.le_refl _) n
        have bounded (n : Nat) (eq : n = nm) :
            (subLog n log).length ≤ totalOwn (init ++ [inc]) := by
          subst n
          rw [htot]
        exact TcpLayerTopHandshakeHostLog.evOk_congr hheld_full.symm
          (fun n _ => (hrec_full n).symm) (fun n _ _ => (hrec_full n).symm)
          (fun n _ => (hts_pre _ n (bounded n)).symm)
          (fun n _ _ => (hts_pre _ n (bounded n)).symm)
          (fun n _ _ => (hkey_pre _ n (bounded n)).symm) hev1
      · have hi2 : i = log.length + 1 := by omega
        subst hi2
        rw [List.getElem?_append_right (by omega)] at hi
        simp [show log.length + 1 - log.length = 1 by omega] at hi
        subst hi
        exact hev2_triv _ _
  -- 3. IncHostOpenOk
  · refine ⟨?_, ?_⟩
    · intro i n y hi hpass j hji y' hj
      by_cases hilt : i < log.length
      · rw [List.getElem?_append_left hilt] at hi
        rw [List.getElem?_append_left (by omega)] at hj
        exact hopen_ok.1 i n y hi hpass j hji y' hj
      · exfalso
        have hlen : i < log.length + 2 := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simp at this; omega
        rcases hpass with ⟨t0, la, hy⟩
        by_cases hi1 : i = log.length
        · subst hi1; simp at hi; obtain ⟨rfl, rfl⟩ := hi; rw [hy] at hno1; simp [Ev.isOpen] at hno1
        · have hi2 : i = log.length + 1 := by omega
          subst hi2; rw [List.getElem?_append_right (by omega)] at hi
          simp [show log.length + 1 - log.length = 1 by omega] at hi
          obtain ⟨rfl, rfl⟩ := hi; rw [hy] at hno2; simp [Ev.isOpen] at hno2
    · intro i t0 l la hi
      have hilt : i < log.length := by
        by_contra hge
        have hlen : i < log.length + 2 := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simp at this; omega
        by_cases hi1 : i = log.length
        · subst hi1; simp at hi
        · have hi2 : i = log.length + 1 := by omega
          subst hi2; rw [List.getElem?_append_right (by omega)] at hi
          simp [show log.length + 1 - log.length = 1 by omega] at hi
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hilt)]
      obtain ⟨n, hn, c, evs, hcur, hend, hns, hnr, hdisj⟩ := hopen_ok.2 i t0 l la hi
      by_cases hne : n = nm
      · subst n
        simp only [cs', ↓reduceIte]
        have hle : (subLog nm (log.take i)).length ≤ totalOwn (init ++ [inc]) := by
          rw [← htot]; exact subLog_length_take_le nm log i
        rw [hcs_nm] at hcur
        by_cases hlt_init : (subLog nm (log.take i)).length < totalOwn init
        · rw [current_append_left init [inc] hlt_init] at hcur
          exact ⟨nm, hn, c, evs, by simp only [↓reduceIte]; rw [current_append_left init [inc'] hlt_init]; exact hcur, hend, hns, hnr, hdisj⟩
        · have hge_init : totalOwn init ≤ (subLog nm (log.take i)).length := by omega
          rw [current_append_right init [inc] (by simp) hge_init] at hcur
          simp only [current, Option.some.injEq, Prod.mk.injEq] at hcur
          obtain ⟨rfl, rfl⟩ := hcur
          have hkle : (subLog nm (log.take i)).length - totalOwn init ≤ inc.own.length := by
            rw [totalOwn_append, totalOwn_cons, totalOwn_nil] at hle; omega
          refine ⟨nm, hn, inc', _, ?_, hend, hns, hnr, hdisj⟩
          simp only [↓reduceIte]
          rw [current_append_right init [inc'] (by simp) hge_init]
          simp [current, inc', List.take_append_of_le_length hkle]
      · exact ⟨n, hn, c, evs, by simpa [cs', hne] using hcur, hend, hns, hnr, hdisj⟩
  -- 4. TcbUnique (for all k ≤ log.length + 2)
  · intro k n1 n2 p hne h1 h2
    by_cases hk : k ≤ log.length
    · rw [List.take_append_of_le_length hk] at h1 h2
      rw [hrec_pre k hk n1] at h1
      rw [hrec_pre k hk n2] at h2
      exact huniq_all k n1 n2 p hne h1 h2
    · have hk_cases : k = log.length + 1 ∨ log.length + 2 ≤ k := by omega
      have hrec_other : ∀ n, n ≠ nm →
          recordAt cs' ((log ++ [HostEv.conn nm x1, HostEv.conn nm x2]).take k) n = recordAt cs log n := by
        intro n hnn
        unfold recordAt; simp only [cs', hnn, ↓reduceIte]
        rcases hk_cases with rfl | hge2
        · have htk : (log ++ [HostEv.conn nm x1, HostEv.conn nm x2]).take (log.length + 1) = log ++ [HostEv.conn nm x1] := by
            rw [List.take_append]; simp
          rw [htk, subLog_snoc_ne (Ne.symm hnn), awaitsAt_snoc_ne (Ne.symm hnn)]
        · have htk : (log ++ [HostEv.conn nm x1, HostEv.conn nm x2]).take k = log ++ [HostEv.conn nm x1, HostEv.conn nm x2] :=
            List.take_of_length_le (by simp; omega)
          rw [htk, TcpLayerTopHandshakeHostLog.subLog_append]; simp only [subLog, Ne.symm hnn, ↓reduceIte, List.append_nil]
          have hsp : log ++ [HostEv.conn nm x1, HostEv.conn nm x2] = (log ++ [HostEv.conn nm x1]) ++ [HostEv.conn nm x2] := by simp
          rw [hsp, awaitsAt_snoc_ne (Ne.symm hnn), awaitsAt_snoc_ne (Ne.symm hnn)]
      have hrec_self :
          recordAt cs' ((log ++ [HostEv.conn nm x1, HostEv.conn nm x2]).take k) nm =
            stateOf (init ++ [inc'])
              ((subLog nm log).length + if k = log.length + 1 then 1 else 2) (awaitsAt nm log) := by
        unfold recordAt; simp only [cs', ↓reduceIte]
        rcases hk_cases with rfl | hge2
        · have htk : (log ++ [HostEv.conn nm x1, HostEv.conn nm x2]).take (log.length + 1) = log ++ [HostEv.conn nm x1] := by
            rw [List.take_append]; simp
          rw [htk, subLog_snoc_eq, haw1]; simp
        · have htk : (log ++ [HostEv.conn nm x1, HostEv.conn nm x2]).take k = log ++ [HostEv.conn nm x1, HostEv.conn nm x2] :=
            List.take_of_length_le (by simp; omega)
          have hne1 : k ≠ log.length + 1 := by omega
          rw [htk, hsub2, haw2]; simp [hne1]
      by_cases hn1 : n1 = nm
      · subst hn1
        rw [hrec_self] at h1
        rw [hrec_other n2 (Ne.symm hne)] at h2
        rcases hk_cases with rfl | hge2
        · simp only [↓reduceIte] at h1; exact huniq_tcb1 n2 p (Ne.symm hne) h1 h2
        · have hne1 : k ≠ log.length + 1 := by omega
          simp only [hne1, ↓reduceIte] at h1; exact huniq_tcb2 n2 p (Ne.symm hne) h1 h2
      · by_cases hn2 : n2 = nm
        · subst hn2
          rw [hrec_other n1 hn1] at h1
          rw [hrec_self] at h2
          rcases hk_cases with rfl | hge2
          · simp only [↓reduceIte] at h2; exact huniq_tcb1 n1 p hn1 h2 h1
          · have hne1 : k ≠ log.length + 1 := by omega
            simp only [hne1, ↓reduceIte] at h2; exact huniq_tcb2 n1 p hn1 h2 h1
        · rw [hrec_other n1 hn1] at h1
          rw [hrec_other n2 hn2] at h2
          have := huniq_all log.length n1 n2 p hne
          rw [List.take_length] at this
          exact this h1 h2
  -- 5. ActiveOpenUnique
  · intro i n x t l b r p hi hx hp n' hne'
    by_cases hilt : i < log.length
    · rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega), hrec_pre i (by omega) n']
      rw [List.take_append_of_le_length (by omega)] at hp
      have hp' : x.pair = some p ∨ ∃ c, incAt (cs n) (subLog n (log.take i)).length = some c ∧ c.pair = p := by
        rcases hp with h | ⟨c, hc, hcp⟩
        · exact Or.inl h
        · right
          by_cases hnn : n = nm
          · subst hnn
            simp only [cs', ↓reduceIte] at hc
            rw [hcs_nm]
            have hlt_tot : (subLog n (log.take i)).length < totalOwn (init ++ [inc]) := by
              rw [← htot]
              have hsplit : log = log.take i ++ HostEv.conn n x :: log.drop (i + 1) := by
                have hget : log[i] = HostEv.conn n x := Option.some.inj (by rwa [List.getElem?_eq_getElem hilt] at hi)
                conv_lhs => rw [← List.take_append_drop i log, List.drop_eq_getElem_cons hilt, hget]
              conv_rhs => rw [hsplit, TcpLayerTopHandshakeHostLog.subLog_append]
              simp [subLog]
            by_cases hki : (subLog n (log.take i)).length < totalOwn init
            · rw [incAt_append_left init [inc'] hki] at hc
              exact ⟨c, by rw [incAt_append_left init [inc] hki]; exact hc, hcp⟩
            · have hge : totalOwn init ≤ (subLog n (log.take i)).length := by omega
              rw [incAt_append_right init [inc'] hge] at hc
              have hlt_own : (subLog n (log.take i)).length - totalOwn init < inc.own.length := by
                rw [totalOwn_append, totalOwn_cons, totalOwn_nil] at hlt_tot; omega
              have hlt_own' : (subLog n (log.take i)).length - totalOwn init < inc'.own.length := by
                simp [inc']; omega
              simp only [incAt, hlt_own', ↓reduceIte, Option.some.injEq] at hc
              subst hc
              exact ⟨inc, by rw [incAt_append_right init [inc] hge]; simp [incAt, hlt_own], hcp⟩
          · simp only [cs', hnn, ↓reduceIte] at hc
            exact ⟨c, hc, hcp⟩
      exact hact_all i n x t l b r p hi hx hp' n' hne'
    · exfalso
      have hlen : i < log.length + 2 := by
        have := (List.getElem?_eq_some_iff.mp hi).1; simp at this; omega
      by_cases hi1 : i = log.length
      · subst hi1; simp at hi; obtain ⟨rfl, rfl⟩ := hi; rw [hx] at hno1; simp [Ev.isOpen] at hno1
      · have hi2 : i = log.length + 1 := by omega
        subst hi2; rw [List.getElem?_append_right (by omega)] at hi
        simp [show log.length + 1 - log.length = 1 by omega] at hi
        obtain ⟨rfl, rfl⟩ := hi; rw [hx] at hno2; simp [Ev.isOpen] at hno2
  · intro k n1 n2 aw1 aw2 different member1 member2
    by_cases before : k ≤ log.length
    · rw [List.take_append_of_le_length before, hrec_pre k before n1] at member1
      rw [List.take_append_of_le_length before, hrec_pre k before n2] at member2
      exact hlis_all k n1 n2 aw1 aw2 different member1 member2
    · let middle : Inc M := { inc with own := inc.own ++ [x1.ev] }
      have middleTotal : totalOwn (init ++ [middle]) = totalOwn (init ++ [inc]) + 1 := by
        simp [middle, totalOwn_append, totalOwn_cons, totalOwn_nil, Nat.add_assoc]
      have middleState : ∀ aw,
          stateOf (init ++ [inc']) (totalOwn (init ++ [inc]) + 1) aw =
          stateOf (init ++ [middle]) (totalOwn (init ++ [middle])) aw := by
        intro aw
        rw [← middleTotal]
        have extended : inc' = { middle with own := middle.own ++ [x2.ev] } := by
          simp [inc', middle, List.append_assoc]
        rw [extended]
        unfold stateOf
        rw [current_end, current_append_right init [_] (by simp)
          (by rw [totalOwn_append]; omega)]
        simp [current, totalOwn_append, totalOwn_cons, totalOwn_nil]
      have noPassive1 : ∀ t la, x1.ev ≠ .entry (.user t (.openPassive la)) := by
        intro t la same
        rw [same] at hno1
        cases hno1
      have noPassive2 : ∀ t la, x2.ev ≠ .entry (.user t (.openPassive la)) := by
        intro t la same
        rw [same] at hno2
        cases hno2
      have oldMember : ∀ n w,
          w ∈ (recordAt cs' ((log ++ [HostEv.conn nm x1, HostEv.conn nm x2]).take k) n).listening →
          w ∈ (recordAt cs (log.take log.length) n).listening := by
        intro n w member
        rw [List.take_length]
        by_cases same : n = nm
        · subst n
          have oldRecord : recordAt cs log nm =
              stateOf (init ++ [inc]) (totalOwn (init ++ [inc])) (awaitsAt nm log) := by
            simp only [recordAt, hcs_nm, htot]
          rw [oldRecord]
          by_cases firstOnly : k = log.length + 1
          · have historyPrefix : (log ++ [HostEv.conn nm x1, HostEv.conn nm x2]).take k = log ++ [HostEv.conn nm x1] := by
              rw [firstOnly, List.take_append]; simp
            rw [historyPrefix] at member
            simp only [recordAt, cs', ↓reduceIte] at member
            rw [subLog_snoc_eq, List.length_append, List.length_singleton, htot, middleState] at member
            rw [middleTotal, haw1] at member
            exact listening_snoc_extend_sub init inc x1.ev (awaitsAt nm log) (awaitsAt nm log)
              noPassive1 (fun _ => rfl) w member
          · have past : (log ++ [HostEv.conn nm x1, HostEv.conn nm x2]).length ≤ k := by simp; omega
            rw [List.take_of_length_le past] at member
            simp only [recordAt, cs', ↓reduceIte] at member
            rw [hsub2, List.length_append, htot] at member
            have extended : inc' = { middle with own := middle.own ++ [x2.ev] } := by
              simp [inc', middle, List.append_assoc]
            have counts : totalOwn (init ++ [inc]) + [x1, x2].length =
                totalOwn (init ++ [middle]) + 1 := by rw [middleTotal]; simp [Nat.add_assoc]
            rw [counts, extended] at member
            have intermediate := listening_snoc_extend_sub init middle x2.ev _ _ noPassive2
              (fun _ => by simpa [haw1] using haw2) w member
            rw [middleTotal] at intermediate
            exact listening_snoc_extend_sub init inc x1.ev (awaitsAt nm log) (awaitsAt nm log)
              noPassive1 (fun _ => rfl) w intermediate
        · have otherRecord : recordAt cs' ((log ++ [HostEv.conn nm x1, HostEv.conn nm x2]).take k) n =
              recordAt cs log n := by
            unfold recordAt
            simp only [cs', same, ↓reduceIte]
            by_cases firstOnly : k = log.length + 1
            · have historyPrefix : (log ++ [HostEv.conn nm x1, HostEv.conn nm x2]).take k = log ++ [HostEv.conn nm x1] := by
                rw [firstOnly, List.take_append]; simp
              rw [historyPrefix, subLog_snoc_ne (Ne.symm same), awaitsAt_snoc_ne (Ne.symm same)]
            · have past : (log ++ [HostEv.conn nm x1, HostEv.conn nm x2]).length ≤ k := by simp; omega
              rw [List.take_of_length_le past, TcpLayerTopHandshakeHostLog.subLog_append]
              simp only [subLog, Ne.symm same, ↓reduceIte, List.append_nil]
              have splitLog : log ++ [HostEv.conn nm x1, HostEv.conn nm x2] =
                  (log ++ [HostEv.conn nm x1]) ++ [HostEv.conn nm x2] := by simp
              rw [splitLog, awaitsAt_snoc_ne (Ne.symm same), awaitsAt_snoc_ne (Ne.symm same)]
          rw [otherRecord] at member
          exact member
      exact hlis_all log.length n1 n2 aw1 aw2 different
        (oldMember n1 aw1 member1) (oldMember n2 aw2 member2)
  · intro n named idx current member ended next
    have oldNamed : n ∈ names log := by
      rw [TcpLayerTopHandshakeHostLog.names_append] at named
      rcases List.mem_append.mp named with named | named
      · exact named
      · simp only [names, List.mem_cons, List.not_mem_nil, or_false] at named
        rcases named with rfl | rfl <;> exact hmem
    have oldReads := hrecs n oldNamed
    by_cases same : n = nm
    · subst n
      simp only [cs', ↓reduceIte] at member ⊢
      by_cases previous : idx < init.length
      · have oldMember : (init ++ [inc])[idx]? = some current := by
          rw [List.getElem?_append_left previous]
          rwa [List.getElem?_append_left previous] at member
        have takeSame : (init ++ [inc']).take (idx + 1) = (init ++ [inc]).take (idx + 1) := by
          rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
        obtain ⟨positive, bounded⟩ := toListen_k_bounds (subLog nm log) (init ++ [inc])
          idx current hfirst hlink hflat oldMember ended
        have blocked := blocked_old nm _ positive bounded
        have original := hto_listen nm hmem idx current (by rw [hcs_nm]; exact oldMember) ended next
        rw [hcs_nm] at original
        rw [takeSame]
        dsimp only at original ⊢
        by_cases successor : idx + 1 < init.length
        · rw [List.getElem?_append_left successor] at original ⊢
          cases following : init[idx + 1]? with
          | none => rw [following] at original; exact blocked.mpr original
          | some followingInc =>
            rw [following] at original
            exact ⟨original.1.trans blocked.symm, original.2.trans (not_congr blocked.symm)⟩
        · have boundary : idx + 1 = init.length := by omega
          have oldLast : (init ++ [inc])[idx + 1]? = some inc := by
            rw [boundary, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
          have newLast : (init ++ [inc'])[idx + 1]? = some inc' := by
            rw [boundary, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
          rw [oldLast] at original
          rw [newLast]
          exact ⟨original.1.trans blocked.symm, original.2.trans (not_congr blocked.symm)⟩
      · have boundary : idx = init.length := by
          have shorter := (List.getElem?_eq_some_iff.mp member).1
          simp only [List.length_append, List.length_singleton] at shorter
          omega
        subst idx
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at member
        simp only [List.getElem?_cons_zero, Option.some.injEq] at member
        subst current
        cases (hend_ns ended).symm.trans next
    · have sameRows : cs' n = cs n := by simp [cs', same]
      rw [sameRows] at member ⊢
      obtain ⟨positive, bounded⟩ := toListen_k_bounds (subLog n log) (cs n) idx current
        oldReads.1 oldReads.2.1 oldReads.2.2.2.2.2.1 member ended
      have blocked := blocked_old n _ positive bounded
      have original := hto_listen n oldNamed idx current member ended next
      dsimp only at original ⊢
      cases following : (cs n)[idx + 1]? with
      | none => rw [following] at original; exact blocked.mpr original
      | some followingInc =>
        rw [following] at original
        exact ⟨original.1.trans blocked.symm, original.2.trans (not_congr blocked.symm)⟩
  -- Pairwise times
  · rw [List.pairwise_append]
    refine ⟨hpw, List.pairwise_cons.mpr ⟨fun y hy => ?_, List.pairwise_singleton _ _⟩,
      fun a ha b hb ta tb hta htb => ?_⟩
    · rw [List.mem_singleton] at hy; subst hy; exact htime12
    · rw [List.mem_cons, List.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact htime1 a ha ta tb hta htb
      · exact htime2 a ha ta tb hta htb

end TcpLayerTopHandshakeIcmpSpecs
