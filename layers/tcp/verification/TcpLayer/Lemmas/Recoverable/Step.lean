import RfcFormTcpHost
import RfcFormTcpUniq
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists

/-! # TcpLayerTopRecoverable: the delete step through HostReads -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRecoverable
variable {Message : Type}

/-! ## The delete step -/

section Step

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

/-- The record's logs with the last one extended. -/
def csSnoc (cs : Nat → List (Inc Message)) (nm : Nat) (pre : List (Inc Message)) (c : Inc Message)
    (e : Ev Message) : Nat → List (Inc Message) :=
  fun n => if n = nm then pre ++ [extendLast c e] else cs n

theorem tagOk_close (p : Pair Address) (t : Nat) (cause : CloseCause) :
    TagOk p (closeTag (Message := Message) t cause) := by
  unfold TagOk Fits
  refine ⟨fun q h => by simp [closeTag] at h, fun h => by simp [closeTag, closeEv, Ev.addressed] at h,
    ?_, ?_⟩
  · intro lp rp la h; simp [closeTag, closeEv, Ev.ends] at h
  · simp [closeTag, closeEv, Ev.openCall, OpensOk]

/-- **One own event of a record.** Record `nm`'s connection logs are
`pre ++ [c]`. Appending an event `x` of the record that is no OPEN, at a
time `t` no earlier than any event of `L`, to the last log `c` keeps the
host reading, given that the extended log meets the connection's rules
(`hok`, `hre`), that `x` fits the log's pair and meets the host's
arrival rules (`hpair`, `hevok`), and that the record holds no TCB after it
that it did not hold before (`htcb`). -/
theorem hostReads_snoc {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Message)} {c : Inc Message} (hcs : cs nm = pre ++ [c])
    {t : Nat} (x : Tagged Message)
    (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (hxt : x.ev.time = some t)
    (hpair : TagOk c.pair x) (hnopen : x.ev.isOpen = false) (hcall : x.ev.openCall = none)
    (hevok : ∀ (cs₀ : Nat → List (Inc Message)) P, EvOk cs₀ P (HostEv.conn nm x))
    (hnext : ended (extendLast c x.ev).toConn.proto = true →
      nextStart (extendLast c x.ev).toConn = .fresh)
    (htcb : ∀ p, p ∈ (stateOf (pre ++ [extendLast c x.ev]) (total pre + c.own.length + 1)
        (awaitsAt nm L)).tcbs →
      p ∈ (stateOf (pre ++ [c]) (total pre + c.own.length) (awaitsAt nm L)).tcbs)
    (hok : (extendLast c x.ev).Ok cfgOf secret tolPpm cfg)
    (hre : IncReopens cfgOf secret tolPpm (pre ++ [extendLast c x.ev])) :
    HostReads cfgOf secret tolPpm cfg (L ++ [HostEv.conn nm x])
      (csSnoc cs nm pre c x.ev) := by
  set c' := extendLast c x.ev with hc'
  set cs' := csSnoc cs nm pre c x.ev with hcs'
  obtain ⟨hrec, hrules⟩ := hR
  have hcs'nm : cs' nm = pre ++ [c'] := by rw [hcs']; unfold csSnoc; simp only [↓reduceIte, hc']
  have hcs'ne : ∀ n, n ≠ nm → cs' n = cs n := fun n h => by simp [cs', csSnoc, h]
  have hnames : names (L ++ [HostEv.conn nm x]) = names L ++ [nm] := by
    rw [names_append]; rfl
  have hsub : ∀ n, subLog n (L ++ [HostEv.conn nm x]) =
      subLog n L ++ (if nm = n then [x] else []) := fun n => by
    rw [subLog_append, subLog_conn]
  -- the record's events and its logs' own events
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9⟩ := hrec nm hnm
  rw [hcs] at hR1 hR2 hR3 hR4 hR5 hR6 hR8 hR9
  have hlen : (subLog nm L).length = total pre + c.own.length := by
    have := congrArg List.length hR6
    simp only [List.length_map] at this
    rw [this]
    simp [total]
  -- records held at prefixes of `L` are the same under `cs'`
  have hrecAt : ∀ i n, recordAt cs' (L.take i) n = recordAt cs (L.take i) n := by
    intro i n
    unfold recordAt
    by_cases hn : n = nm
    · subst hn
      rw [hcs'nm, hcs]
      apply stateOf_congr
      apply current_key_extend
      have := subLog_take_length_le n L i
      omega
    · rw [hcs'ne n hn]
  have hcurr : ∀ i n, (current (cs' n) (subLog n (L.take i)).length).map key =
      (current (cs n) (subLog n (L.take i)).length).map key := by
    intro i n
    by_cases hn : n = nm
    · subst hn
      rw [hcs'nm, hcs]
      apply current_key_extend
      have := subLog_take_length_le n L i
      omega
    · rw [hcs'ne n hn]
  have htsAt : ∀ i n, tsForNewAt cs' (L.take i) n = tsForNewAt cs (L.take i) n := by
    intro i n
    have read (cs₀ : Nat → List (Inc Message)) :
        tsForNewAt cs₀ (L.take i) n =
          (((current (cs₀ n) (subLog n (L.take i)).length).map key).map
            (fun k => timestampOfferNow k.1 (entries k.2.2))).getD false := by
      unfold tsForNewAt
      generalize current (cs₀ n) (subLog n (L.take i)).length = cur
      cases cur <;> rfl
    rw [read cs', read cs, hcurr i n]
  have htakeL : ∀ i, i ≤ L.length → (L ++ [HostEv.conn nm x]).take i = L.take i :=
    fun i hi => List.take_append_of_le_length hi
  have hgetL : ∀ i, i < L.length → (L ++ [HostEv.conn nm x])[i]? = L[i]? :=
    fun i hi => List.getElem?_append_left hi
  have hgetNew : ∀ i e, (L ++ [HostEv.conn nm x])[i]? = some e → ¬ i < L.length →
      i = L.length ∧ e = HostEv.conn nm x := by
    intro i e he hi
    rw [List.getElem?_append_right (by omega)] at he
    have : i - L.length < 1 := by
      have := (List.getElem?_eq_some_iff.1 he).1
      simpa using this
    have hi' : i = L.length := by omega
    subst hi'
    simp at he
    exact ⟨rfl, he.symm⟩
  refine ⟨?_, ?_⟩
  · -- every record's events are read by its logs
    intro n hn
    rw [hnames, List.mem_append] at hn
    by_cases hnn : n = nm
    · rw [hnn]
      rw [hsub, hcs'nm]
      simp only [↓reduceIte]
      refine ⟨?_, ?_, ?_, hre, ?_, ?_, ?_, ?_, ?_⟩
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
      · intro d hd hdend
        rw [List.getLast?_append] at hd
        simp only [List.getLast?_singleton, Option.some_or] at hd
        cases hd
        exact Or.inl (hnext hdend)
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
        have htb' : tb = t := by
          rw [hxt] at htb; exact (Option.some.inj htb).symm
        subst htb'
        exact ht _ hyL ta hta
      · intro k y hk
        by_cases hkl : k < (subLog nm L).length
        · rw [List.getElem?_append_left hkl] at hk
          obtain ⟨d, hd, htag⟩ := hR8 k y hk
          have hmap := incAt_pair_extend pre c x.ev k (by omega)
          rw [hd] at hmap
          rcases hd' : incAt (pre ++ [c']) k with _ | d'
          · rw [hd'] at hmap; cases hmap
          · rw [hd'] at hmap
            simp only [Option.map_some, Option.some.injEq] at hmap
            exact ⟨d', rfl, by rw [hmap]; exact htag⟩
        · rw [List.getElem?_append_right (by omega)] at hk
          have hk1 : k - (subLog nm L).length < 1 := by
            have := (List.getElem?_eq_some_iff.1 hk).1
            simpa using this
          have hkk : k = (subLog nm L).length := by omega
          subst hkk
          simp at hk
          subst hk
          refine ⟨c', ?_, hpair⟩
          rw [hlen]
          exact incAt_new pre c x.ev
      · intro d hd
        rw [List.mem_append] at hd
        rcases hd with hd | hd
        · exact hR9 d (List.mem_append_left _ hd)
        · simp only [List.mem_singleton] at hd
          subst hd
          exact hok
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
    · -- `EvOk` of every event after the events before it
      intro i e he
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [htakeL i (by omega), evOk_congr (hrecAt i) (htsAt i) (hcurr i) e]
        exact hev i e he
      · obtain ⟨rfl, rfl⟩ := hgetNew i e he hi
        exact hevok cs' _
    · -- MUST-41
      intro i n y he hop j hj y'
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [hgetL j (by omega)]
        exact hopen.1 i n y he hop j hj y'
      · obtain ⟨-, he'⟩ := hgetNew i _ he hi
        simp only [HostEv.conn.injEq] at he'
        obtain ⟨-, rfl⟩ := he'
        obtain ⟨t0, la, hla⟩ := hop
        rw [hla] at hcall
        simp [Ev.openCall] at hcall
    · -- MUST-42
      intro i t0 l la he
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [htakeL i (by omega)]
        obtain ⟨n, hn, d, evs, hcur, hrest⟩ := hopen.2 i t0 l la he
        have hk := hcurr i n
        rw [hcur] at hk
        rcases hd' : current (cs' n) (subLog n (L.take i)).length with _ | ⟨d', evs'⟩
        · rw [hd'] at hk; cases hk
        · rw [hd'] at hk
          simp only [Option.map_some, key, Option.some.injEq, Prod.mk.injEq] at hk
          obtain ⟨ha, hp, hl⟩ := hk
          subst hl
          refine ⟨n, hn, d', evs', hd', ?_⟩
          rw [ha, hp]
          exact hrest
      · obtain ⟨-, he'⟩ := hgetNew i _ he hi
        cases he'
    · -- distinct records hold distinct TCBs
      intro i n₁ n₂ p hne hp₁
      by_cases hi : i ≤ L.length
      · rw [htakeL i hi] at hp₁ ⊢
        rw [hrecAt] at hp₁ ⊢
        exact huniq i n₁ n₂ p hne hp₁
      · have htk : (L ++ [HostEv.conn nm x]).take i = L ++ [HostEv.conn nm x] :=
          List.take_of_length_le (by simp; omega)
        rw [htk] at hp₁ ⊢
        have hsub_nm : (recordAt cs' (L ++ [HostEv.conn nm x]) nm).tcbs ⊆ (recordAt cs L nm).tcbs := by
          intro p hp
          unfold recordAt at hp ⊢
          rw [hcs'nm, hsub, awaitsAt_snoc nm nm x L hnopen] at hp
          rw [hcs]
          simp only [↓reduceIte, List.length_append, List.length_singleton] at hp
          rw [hlen] at hp ⊢
          exact htcb p hp
        have hsame : ∀ n, n ≠ nm →
            recordAt cs' (L ++ [HostEv.conn nm x]) n = recordAt cs L n := by
          intro n hn
          unfold recordAt
          rw [hcs'ne n hn, hsub, awaitsAt_snoc n nm x L hnopen]
          have hne : ¬ nm = n := fun h => hn h.symm
          simp [hne]
        have hold : ∀ n, ∀ q, q ∈ (recordAt cs' (L ++ [HostEv.conn nm x]) n).tcbs →
            q ∈ (recordAt cs L n).tcbs := by
          intro n q hq
          by_cases hn : n = nm
          · rw [hn] at hq ⊢; exact hsub_nm hq
          · rw [hsame n hn] at hq; exact hq
        have hu := huniq L.length n₁ n₂ p hne
        rw [List.take_length] at hu
        intro hp₂
        by_cases h₂ : n₂ = nm
        · -- the record whose log grew holds no TCB it did not hold before
          exact hu (hold n₁ p hp₁) (hold n₂ p hp₂)
        · exact hu (hold n₁ p hp₁) (hold n₂ p hp₂)
    · -- an active OPEN takes no other record's TCB
      intro i n y t0 l b r p he hcall hp n' hn'
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [htakeL i (by omega)] at hp ⊢
        rw [hrecAt]
        refine hact i n y t0 l b r p he hcall ?_ n' hn'
        rcases hp with hp | ⟨d, hd, hdp⟩
        · exact Or.inl hp
        · refine Or.inr ?_
          by_cases hn : n = nm
          · subst hn
            rw [hcs'nm] at hd
            rw [hcs]
            have hk : (subLog n (L.take i)).length < total pre + c.own.length := by
              have hle := subLog_take_length_le n L i
              have hlt : (subLog n (L.take i)).length < (subLog n L).length := by
                have hsplit : subLog n L = subLog n (L.take i) ++ subLog n (L.drop i) := by
                  rw [← subLog_append, List.take_append_drop]
                have hdrop : (L.drop i)[0]? = L[i]? := by simp
                rw [he] at hdrop
                have hmem : HostEv.conn n y ∈ L.drop i := List.mem_of_getElem? hdrop
                have hne : subLog n (L.drop i) ≠ [] := by
                  intro h0
                  have := subLog_of_mem hmem
                  rw [h0] at this; cases this
                rw [hsplit, List.length_append]
                have : 0 < (subLog n (L.drop i)).length := List.length_pos_of_ne_nil hne
                omega
              omega
            have hmap := incAt_pair_extend pre c x.ev _ hk
            rw [hd] at hmap
            rcases hd0 : incAt (pre ++ [c]) (subLog n (L.take i)).length with _ | d0
            · rw [hd0] at hmap; cases hmap
            · rw [hd0] at hmap
              simp only [Option.map_some, Option.some.injEq] at hmap
              exact ⟨d0, rfl, by rw [← hmap]; exact hdp⟩
          · rw [hcs'ne n hn] at hd
            exact ⟨d, hd, hdp⟩
      · obtain ⟨-, he'⟩ := hgetNew i _ he hi
        simp only [HostEv.conn.injEq] at he'
        obtain ⟨-, rfl⟩ := he'
        rename_i hcall'
        rw [hcall'] at hcall
        simp [Ev.openCall] at hcall
    · -- listener uniqueness
      intro i n₁ n₂ aw₁ aw₂ hne haw₁ haw₂
      by_cases hi : i ≤ L.length
      · rw [htakeL i hi] at haw₁ haw₂
        rw [hrecAt] at haw₁ haw₂
        exact hlistUniq i n₁ n₂ aw₁ aw₂ hne haw₁ haw₂
      · have htk : (L ++ [HostEv.conn nm x]).take i = L ++ [HostEv.conn nm x] :=
          List.take_of_length_le (by simp; omega)
        rw [htk] at haw₁ haw₂
        have hlist_sub_nm : (recordAt cs' (L ++ [HostEv.conn nm x]) nm).listening ⊆
            (recordAt cs L nm).listening := by
          intro aw haw
          unfold recordAt at haw ⊢
          rw [hcs'nm, hsub, awaitsAt_snoc nm nm x L hnopen] at haw
          rw [hcs]
          simp only [↓reduceIte, List.length_append, List.length_singleton] at haw
          rw [hlen] at haw ⊢
          unfold stateOf at haw ⊢
          have hk' : total pre + c.own.length + 1 = total pre + c'.own.length := by
            simp [c', extendLast]; omega
          rw [hk', current_last c' pre] at haw
          rw [current_last c pre]
          simp only at haw ⊢
          rw [show c'.carried ++ c'.own = c'.log from rfl] at haw
          rw [show c.carried ++ c.own = c.log from rfl]
          have hlog_eq : c'.log = c.log ++ [x.ev] := by
            unfold Conn.log; simp [c', extendLast, List.append_assoc]
          have hpr_eq : proj (entries c'.log) = proj (entries c.log) ++ proj (entries [x.ev]) := by
            rw [hlog_eq, entries_append]; exact List.filterMap_append
          cases hend' : ended (proj (entries c'.log))
          · rw [hend'] at haw
            have hend : ended (proj (entries c.log)) = false := by
              cases h0 : ended (proj (entries c.log))
              · rfl
              · obtain ⟨_, -, -, htr'⟩ := hok
                have hv' : ValidTraceUntimed cfgOf secret _ tolPpm c'.agreed (proj (entries c'.log)) :=
                  htr'.2.2.2.2.1
                rw [hpr_eq] at hv'
                cases hq : proj (entries [x.ev]) with
                | nil => rw [hpr_eq, hq, List.append_nil, h0] at hend'; cases hend'
                | cons e0 tail0 =>
                  have htail0 : tail0 = [] := by
                    cases hxev : x.ev with
                    | entry en =>
                      rw [hxev] at hq
                      cases heq0 : en.event? with
                      | none => simp [entries, proj, heq0] at hq
                      | some ev0 => simp [entries, proj, heq0] at hq; exact hq.2
                    | dropped _ _ _ => rw [hxev] at hq; simp [entries, proj] at hq
                    | reset _ _ _ => rw [hxev] at hq; simp [entries, proj] at hq; cases hq
                  subst htail0
                  rw [hq] at hv'
                  have hev0 := hv'.2.2.2.2.2.2.2.2.2.2 (proj (entries c.log), e0)
                    (by rw [Uniq.withPrefix_snoc]; simp)
                  have he2 := hev0.2.1
                  rw [h0] at he2; cases he2
            rw [hend]
            cases hph' : phase c'.agreed (proj (entries c'.log)) == .start
            · rw [hph'] at haw; simp at haw
            · rw [hph'] at haw
              have hph : (phase c.agreed (proj (entries c.log)) == .start) = true := by
                have hst' : phase c.agreed (proj (entries c.log) ++ proj (entries [x.ev])) = .start := by
                  have := beq_iff_eq.mp hph'
                  rwa [hpr_eq] at this
                rw [beq_iff_eq]
                have hno_ps_all : (peerSyn (proj (entries c.log) ++ proj (entries [x.ev]))).isSome = false := by
                  unfold phase at hst'
                  cases hp1 : (peerSyn (proj (entries c.log) ++ proj (entries [x.ev]))).isSome
                  · rfl
                  · rw [hp1] at hst'
                    split at hst' <;> cases hst'
                have hno_os_all : (ourSyns (proj (entries c.log) ++ proj (entries [x.ev]))).isEmpty = true := by
                  unfold phase at hst'
                  cases ho1 : (ourSyns (proj (entries c.log) ++ proj (entries [x.ev]))).isEmpty
                  · simp [ho1, hno_ps_all] at hst'
                    split at hst' <;> cases hst'
                  · rfl
                have hno_ps : (peerSyn (proj (entries c.log))).isSome = false := by
                  cases hp0 : (peerSyn (proj (entries c.log))).isSome
                  · rfl
                  · unfold peerSyn rxs at hp0 hno_ps_all
                    rw [List.filterMap_append, List.find?_append] at hno_ps_all
                    cases hf0 : (List.filterMap Event.rx? (proj (entries c.log))).find?
                        (fun x => x.seg.isSyn && x.d.action == RxAction.process) with
                    | none => rw [hf0] at hp0; cases hp0
                    | some _ => rw [hf0] at hno_ps_all; cases hno_ps_all
                have hno_os : (ourSyns (proj (entries c.log))).isEmpty = true := by
                  cases ho0 : (ourSyns (proj (entries c.log))).isEmpty
                  · have hne0 : ourSyns (proj (entries c.log)) ≠ [] := by
                      intro hz; rw [hz] at ho0; cases ho0
                    obtain ⟨s0, _, hs0⟩ := List.exists_cons_of_ne_nil hne0
                    have hs0_mem : s0 ∈ ourSyns (proj (entries c.log)) := by rw [hs0]; exact List.mem_cons_self
                    have hs1_mem : s0 ∈ ourSyns (proj (entries c.log) ++ proj (entries [x.ev])) := by
                      unfold ourSyns txs at hs0_mem ⊢
                      simp only [List.mem_filter, List.mem_map, List.mem_filterMap] at hs0_mem ⊢
                      obtain ⟨⟨tx0, ⟨e0, he0, htx⟩, rfl⟩, hsyn⟩ := hs0_mem
                      exact ⟨⟨tx0, ⟨e0, List.mem_append_left _ he0, htx⟩, rfl⟩, hsyn⟩
                    cases h1 : ourSyns (proj (entries c.log) ++ proj (entries [x.ev])) with
                    | nil => rw [h1] at hs1_mem; cases hs1_mem
                    | cons _ _ => rw [h1] at hno_os_all; cases hno_os_all
                  · rfl
                have hno_est : established c.agreed (proj (entries c.log)) = false := by
                  unfold established
                  cases he0 : (peerSyn (proj (entries c.log)))
                  · simp
                  · rw [he0] at hno_ps; cases hno_ps
                unfold phase
                simp [hno_est, hno_ps, hno_os]
              rw [hph]
              cases hli' : listens c'.log
              · rw [hli'] at haw
                simp only [Bool.false_eq_true, ↓reduceIte] at haw
                by_cases hact' : activeOpen c'.log <;> simp [hact'] at haw
              · rw [hli'] at haw
                have hli : listens c.log = true := by
                  rw [hlog_eq] at hli'
                  have hli_eq : listens (c.log ++ [x.ev]) = listens c.log := by
                    unfold listens lastCall
                    congr 1
                    rw [entries_append, List.reverse_append, List.filterMap_append]
                    cases hxev : x.ev with
                    | entry en =>
                      cases en with
                      | user t0 uc =>
                        cases uc with
                        | openPassive _ => rw [hxev] at hnopen; cases hnopen
                        | openActive _ _ _ => rw [hxev] at hnopen; cases hnopen
                        | _ => simp [entries]
                      | _ => simp [entries]
                    | dropped _ _ _ | reset _ _ _ => simp [entries]
                  rwa [hli_eq] at hli'
                rw [hli]
                exact haw
          · rw [hend'] at haw; simp at haw
        have hsame : ∀ n, n ≠ nm →
            recordAt cs' (L ++ [HostEv.conn nm x]) n = recordAt cs L n := by
          intro n hn
          unfold recordAt
          rw [hcs'ne n hn, hsub, awaitsAt_snoc n nm x L hnopen]
          have hne : ¬ nm = n := fun h => hn h.symm
          simp [hne]
        have hold : ∀ n, ∀ aw, aw ∈ (recordAt cs' (L ++ [HostEv.conn nm x]) n).listening →
            aw ∈ (recordAt cs L n).listening := by
          intro n aw haw
          by_cases hn : n = nm
          · rw [hn] at haw ⊢; exact hlist_sub_nm haw
          · rw [hsame n hn] at haw; exact haw
        have hu := hlistUniq L.length n₁ n₂ aw₁ aw₂ hne
        rw [List.take_length] at hu
        exact hu (hold n₁ aw₁ haw₁) (hold n₂ aw₂ haw₂)
    · -- `ToListenOk`
      intro n hn idx d hget hend hns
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
            rw [hcs, List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
          have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 :=
            foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget_old hend
          have hkle : ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 ≤ (subLog n L).length := by
            rw [foldl_own_length_eq, Nat.zero_add, hlen, hcs, List.take_append_of_le_length (by omega)]
            have : ((pre.take (idx + 1)).map fun y => y.own).flatten.length ≤
                (pre.map fun y => y.own).flatten.length := by
              conv_rhs => rw [← List.take_append_drop (idx + 1) pre]
              simp only [List.map_append, List.flatten_append, List.length_append]
              omega
            have htot : (pre.map fun y => y.own).flatten.length = total pre := by simp [total]
            omega
          have h0 := htoListen n hnL idx d hget_old hend hns
          have hbe := hblocked_eq _ hk1 hkle
          rw [htake_eq]
          by_cases hnext_lt : idx + 1 < pre.length
          · have h1 : (pre ++ [c'])[idx + 1]? = (cs n)[idx + 1]? := by
              rw [hcs, List.getElem?_append_left hnext_lt, List.getElem?_append_left hnext_lt]
            rw [h1]
            cases h2 : (cs n)[idx + 1]? with
            | none => rw [h2] at h0; exact hbe.mpr h0
            | some e0 => rw [h2] at h0; exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
          · have hidx_eq : idx + 1 = pre.length := by omega
            have h1 : (pre ++ [c'])[idx + 1]? = some c' := by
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
          have hfr := hnext hend
          rw [hfr] at hns; cases hns
      · rw [hcs'ne n heqn] at hget ⊢
        have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 :=
          foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget hend
        have hkle : ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 ≤ (subLog n L).length := by
          rw [foldl_own_length_eq, Nat.zero_add]
          have hm := congrArg List.length hrec_n.2.2.2.2.2.1
          simp only [List.length_map] at hm
          rw [hm]
          conv_rhs => rw [← List.take_append_drop (idx + 1) (cs n)]
          simp only [List.map_append, List.flatten_append, List.length_append]
          omega
        have h0 := htoListen n hnL idx d hget hend hns
        have hbe := hblocked_eq _ hk1 hkle
        cases h2 : (cs n)[idx + 1]? with
        | none => rw [h2] at h0; exact hbe.mpr h0
        | some e0 => rw [h2] at h0; exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
    · -- host-wide times
      rw [List.pairwise_append]
      refine ⟨htime, by simp, ?_⟩
      intro a ha b hb ta tb hta htb
      simp only [List.mem_singleton] at hb
      subst hb
      have htb' : tb = t := by
        simp only [HostEv.time] at htb
        rw [hxt] at htb; exact (Option.some.inj htb).symm
      subst htb'
      exact ht a ha ta hta

/-- **The delete step.** Extending record `nm`'s last connection log `c` by
its deletion at `t` keeps the host reading, given that the extended log
meets the connection's rules. -/
theorem hostReads_close {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Message)} {c : Inc Message} (hcs : cs nm = pre ++ [c])
    {t : Nat} {cause : CloseCause} (hnt : cause ≠ .toListenTimeout)
    (hni : ∀ passive, cause ≠ .hardIcmp passive)
    (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (hok : (extendLast c (closeEv t cause)).Ok cfgOf secret tolPpm cfg)
    (hre : IncReopens cfgOf secret tolPpm (pre ++ [extendLast c (closeEv t cause)])) :
    HostReads cfgOf secret tolPpm cfg (L ++ [HostEv.conn nm (closeTag t cause)])
      (csSnoc cs nm pre c (closeEv t cause)) := by
  refine hostReads_snoc hR hnm hcs (closeTag t cause) ht rfl (tagOk_close _ t cause) rfl rfl
    (fun _ _ => by
      cases cause with
      | hardIcmp passive => exact False.elim (hni passive rfl)
      | _ => trivial) ?_ ?_ hok hre
  · intro _
    show nextStart (extendLast c (closeEv t cause)).toConn = .fresh
    unfold nextStart
    rw [proto_extend]
    cases cause with
    | hardIcmp passive => exact False.elim (hni passive rfl)
    | _ => simp_all
  · intro p hp
    have hk : total pre + c.own.length + 1 =
        total pre + (extendLast c (closeEv (Message := Message) t cause)).own.length := by
      simp [extendLast]; omega
    have hlast := current_last (extendLast c (closeEv (Message := Message) t cause)) pre
    rw [← hk] at hlast
    have hend := ended_extend (Message := Message) c t cause
    unfold stateOf at hp
    simp only [closeTag] at hp
    rw [hlast] at hp
    simp only [Conn.proto, Conn.log] at hend
    simp [hend] at hp

end Step

end TcpLayerTopRecoverable
