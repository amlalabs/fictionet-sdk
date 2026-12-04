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
import TcpLayer.Lemmas.Recoverable.Extend
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickRfc
open TcpLayerTopRecoverable (extendLast total total_cons total_append names_append subLog_append
  subLog_take_length_le awaitsAt_snoc mem_subLog subLog_of_mem incAt_append incAt_pair_extend
  incAt_new key current_cons_ne current_key_extend current_last stateOf_congr linked_congr_last
  pairsLinked_congr_last evOk_congr)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersTickShared

theorem linked_append_reincarnate (c c' c_new : Conn Msg) (hs : c'.start = c.start)
    (hc : c'.carried = c.carried) (ha : c'.agreed = c.agreed) :
    ∀ (b : Option (Conn Msg)) (l : List (Conn Msg)),
      Linked b (l ++ [c]) →
      Follows (match l.getLast? with | some x => some x | none => b) c' c_new →
      Linked b (l ++ [c', c_new])
  | b, [], _, hfol => by
    simpa [Linked] using hfol
  | b, [a], h, hfol => by
    simp only [List.cons_append, List.nil_append, Linked, and_true] at h ⊢
    refine ⟨?_, by simpa using hfol⟩
    unfold Follows at h ⊢
    rw [hs, hc, ha]
    exact h
  | b, a :: a2 :: l, h, hfol => by
    simp only [List.cons_append, Linked] at h ⊢
    refine ⟨h.1, ?_⟩
    have hfol' : Follows (match (a2 :: l).getLast? with | some x => some x | none => some a) c' c_new := by
      have hne : (a2 :: l).getLast?.isSome := by simp
      cases hgl : (a2 :: l).getLast? with
      | none => rw [hgl] at hne; cases hne
      | some last =>
        have hgl2 : (a :: a2 :: l).getLast? = some last := by
          rw [List.getLast?_cons_cons]; exact hgl
        rw [hgl2] at hfol; exact hfol
    exact linked_append_reincarnate c c' c_new hs hc ha (some a) (a2 :: l) h.2 hfol'

/-- Where the log after a `toListenTimeout` ending starts (`nextStart`). -/
theorem nextStart_toListenTimeout (c : Inc Msg) (t : Nat) (before : Option (Conn Msg)) :
    nextStart (extendLast c (.entry (.wire (.closed t .toListenTimeout)))).toConn before =
      if c.start = .reopened then
        .resumed (match before with | some b => b.start.isReopened | none => false)
      else .listen := by
  have hp : (extendLast c (.entry (.wire (.closed t .toListenTimeout)))).toConn.proto =
      c.toConn.proto ++ [.closed t .toListenTimeout] :=
    TcpLayerTopRecoverable.proto_extendLast_eq c _
  unfold nextStart
  rw [hp, List.getLast?_concat]
  by_cases h0 : c.start = .reopened
  · simp [h0, extendLast]
    cases before <;> rfl
  · simp [h0, extendLast]

theorem nextStart_toListenTimeout_reopened {c : Inc Msg} {t : Nat} {before : Option (Conn Msg)}
    (h : c.start = .reopened) :
    nextStart (extendLast c (.entry (.wire (.closed t .toListenTimeout)))).toConn before =
      .resumed (match before with | some b => b.start.isReopened | none => false) := by
  rw [nextStart_toListenTimeout]; simp [h]

theorem nextStart_toListenTimeout_listen {c : Inc Msg} {t : Nat} {before : Option (Conn Msg)}
    (h : c.start ≠ .reopened) :
    nextStart (extendLast c (.entry (.wire (.closed t .toListenTimeout)))).toConn before = .listen := by
  rw [nextStart_toListenTimeout]; simp [h]

/-- After a TIME-WAIT restore the record listens on nothing: the resumed log carries the
TIME-WAIT log before the reopening SYN, which is past `Phase.start`. -/
theorem listening_resumed_nil {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig}
    {pre : List (Inc Msg)} {c c_new : Inc Msg} {t : Nat} {r : Bool}
    (hlk : Linked none ((pre ++ [c]).map Inc.toConn))
    (hre : IncReopens cfgOf secret tolPpm (pre ++ [c]))
    (hok : ∀ d ∈ pre ++ [c], d.Ok cfgOf secret tolPpm cfg)
    (hfol : Follows (pre.getLast?.map Inc.toConn)
      (extendLast c (.entry (.wire (.closed t .toListenTimeout)))).toConn c_new.toConn)
    (hst : c_new.start = .resumed r) (aw : Option (Lookup.Awaits AddressesRoutes.Address)) :
    (stateOf (pre ++ [extendLast c (.entry (.wire (.closed t .toListenTimeout))), c_new])
      (total pre + c.own.length + 1) aw).listening = [] := by
  have hreop : c.start = .reopened := by
    by_contra h0
    have h21 := hfol.2.1
    rw [nextStart_toListenTimeout_listen h0] at h21
    rw [show c_new.toConn.start = c_new.start from rfl, hst] at h21
    rcases h21 with h | ⟨-, h⟩ <;> cases h
  have hcar := hfol.2.2
  rw [show c_new.toConn.start = c_new.start from rfl, hst] at hcar
  obtain ⟨b, hb, hcb, hab, -⟩ := hcar
  cases hgl : pre.getLast? with
  | none => rw [hgl] at hb; cases hb
  | some bI =>
    rw [hgl] at hb
    simp only [Option.map_some, Option.some.injEq] at hb
    subst hb
    obtain ⟨pre0, hpre⟩ := List.getLast?_eq_some_iff.mp hgl
    subst hpre
    have hlk' : Linked none (pre0.map Inc.toConn ++ [bI.toConn, c.toConn]) := by
      simpa [List.map_append] using hlk
    have hre' : IncReopens cfgOf secret tolPpm (pre0 ++ [bI, c]) := by
      simpa [List.append_assoc] using hre
    obtain ⟨bf, hfol_bc⟩ := linked_last_pair bI.toConn c.toConn none _ hlk'
    have hbc := hfol_bc.2.2
    rw [show c.toConn.start = c.start from rfl, hreop] at hbc
    obtain ⟨x0, -, m0, hb_last, -⟩ := hbc
    obtain ⟨net, hnet, -, -⟩ := hok bI (by simp)
    have hrop := incReopens_last_pair bI c pre0 hre' hreop net hnet
    obtain ⟨x', -, -, hx', hx'_reop, -⟩ := hrop.2.2.1
    obtain ⟨init, hsplit⟩ := List.getLast?_eq_some_iff.mp hx'
    have hev := hrop.1.2.2.2.2.2.2.2.2.2.2 (init, .received x')
      (by rw [hsplit, withPrefix_snoc_local]; simp)
    have hax := hev.received_action
    have hno_d : (discardsSyn x'.arrival || (x'.seg.header.flags.syn && net.localGroup)) = false := by
      cases hd : (discardsSyn x'.arrival || (x'.seg.header.flags.syn && net.localGroup)) with
      | false => rfl
      | true => simp only [hd, ↓reduceIte] at hax; rw [hx'_reop] at hax; cases hax
    simp only [hno_d, Bool.false_eq_true, ↓reduceIte] at hax
    have hph := phase_ne_start_of_reopen hax hx'_reop
    have hpd : proj (entries bI.log.dropLast) = init := by
      rw [proj_entries_dropLast_of_getLast_received hb_last]
      show bI.proto.dropLast = init
      rw [hsplit]; simp
    have hph' : (phase bI.agreed init == .start) = false := by simp [hph]
    unfold stateOf
    rw [current_reincarnate_new]
    dsimp only
    rw [hcb, resumeCarried_proj, hab, hpd, hph']
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> rfl

/-- `HostReads` step for `.wire (.closed t .toListenTimeout)` followed by reincarnated `c_new`
(`c_new.own = []`, `c_new.pair = c.pair`, `ended c_new.proto = false`): `c_new` returns to
LISTEN (`hunblocked`: no other record listens on an overlapping bound of what the record
awaits) or restores TIME-WAIT (`.resumed`); it does not close (`hnew_fresh`). -/
theorem hostReads_snoc_reincarnate_close {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs)
    {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Msg)} {c c_new : Inc Msg} (hcs : cs nm = pre ++ [c])
    {t : Nat} (cause : CloseCause)
    (ht : ∀ ev ∈ L, ∀ ta, ev.time = some ta → ta ≤ t)
    (hpair_new : c_new.pair = c.pair)
    (hown_new : c_new.own = [])
    (hnot_end_new : ended c_new.proto = false)
    (hfol : Follows (pre.getLast?.map Inc.toConn)
      (extendLast c (.entry (.wire (.closed t cause)))).toConn c_new.toConn)
    (hchoice : nextStart (extendLast c (.entry (.wire (.closed t cause)))).toConn = .listen →
      let blocked := ∃ aw, awaitsAt nm L = some aw ∧ otherListenerAt cs L nm aw
      (c_new.start = .fresh ↔ blocked) ∧ (c_new.start = .listen ↔ ¬ blocked))
    (hnew_listen : ∀ w ∈ (stateOf
      (pre ++ [extendLast c (.entry (.wire (.closed t cause))), c_new])
      (total pre + c.own.length + 1) (awaitsAt nm L)).listening,
      awaitsAt nm L = some w ∧ ¬ otherListenerAt cs L nm w)
    (hcloseEvent : EvOk
      (csReincarnate cs nm pre c (.entry (.wire (.closed t cause))) c_new) L
      (.conn nm ⟨some c.pair, none, .entry (.wire (.closed t cause))⟩))
    (htcb : ∀ p, p ∈ (stateOf (pre ++ [extendLast c (.entry (.wire (.closed t cause))), c_new])
        (total pre + c.own.length + 1) (awaitsAt nm L)).tcbs →
      p ∈ (stateOf (pre ++ [c]) (total pre + c.own.length) (awaitsAt nm L)).tcbs)
    (hok' : (extendLast c (.entry (.wire (.closed t cause)))).Ok cfgOf secret tolPpm cfg)
    (hok_new : c_new.Ok cfgOf secret tolPpm cfg)
    (hre' : IncReopens cfgOf secret tolPpm
      (pre ++ [extendLast c (.entry (.wire (.closed t cause))), c_new])) :
    HostReads cfgOf secret tolPpm cfg
      (L ++ [HostEv.conn nm ⟨some c.pair, none, .entry (.wire (.closed t cause))⟩])
      (csReincarnate cs nm pre c (.entry (.wire (.closed t cause))) c_new) := by
  let x : Tagged Msg := ⟨some c.pair, none, .entry (.wire (.closed t cause))⟩
  set c' := extendLast c x.ev with hc'
  set cs' := csReincarnate cs nm pre c x.ev c_new with hcs'
  obtain ⟨hrec, hrules⟩ := hR
  have hcs'nm : cs' nm = pre ++ [c', c_new] := by rw [hcs']; unfold csReincarnate; simp [hc']
  have hcs'ne : ∀ n, n ≠ nm → cs' n = cs n := fun n h => by simp [cs', csReincarnate, h]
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
      apply stateOf_congr; apply current_key_reincarnate
      have := subLog_take_length_le n L i; omega
    · rw [hcs'ne n hn]
  have hcurr : ∀ i n, (current (cs' n) (subLog n (L.take i)).length).map key =
      (current (cs n) (subLog n (L.take i)).length).map key := by
    intro i n
    by_cases hn : n = nm
    · subst hn; rw [hcs'nm, hcs]
      apply current_key_reincarnate
      have := subLog_take_length_le n L i; omega
    · rw [hcs'ne n hn]
  have htsAt : ∀ i n, tsForNewAt cs' (L.take i) n = tsForNewAt cs (L.take i) n := by
    intro i n
    have read (cs₀ : Nat → List (Inc Msg)) :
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
    have : i - L.length < 1 := by have := (List.getElem?_eq_some_iff.1 he).1; simpa using this
    have hi' : i = L.length := by omega
    subst hi'; simp at he; exact ⟨rfl, he.symm⟩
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
          exact ⟨c', [c_new], rfl, hst, hca⟩
        | cons a pre' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, -⟩ := heq
          exact ⟨a, pre' ++ [c', c_new], rfl, hst, hca⟩
      · rw [List.map_append] at hR2 ⊢
        simp only [List.map_cons, List.map_nil] at hR2 ⊢
        have hfol' : Follows (match (pre.map Inc.toConn).getLast? with | some z => some z | none => none)
            c'.toConn c_new.toConn := by
          rw [List.getLast?_map]
          cases hgl : pre.getLast?.map Inc.toConn <;> simpa [hgl] using hfol
        exact linked_append_reincarnate c.toConn c'.toConn c_new.toConn rfl rfl rfl none
          (pre.map Inc.toConn) hR2 hfol'
      · exact pairsLinked_append_reincarnate c c' c_new rfl rfl (by simp [c', extendLast])
          hpair_new pre hR3
      · intro d hd hdend
        rw [List.getLast?_append] at hd
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some_or] at hd
        cases hd
        exact absurd hdend (by rw [hnot_end_new]; decide)
      · rw [List.map_append, hR6, List.map_append, List.map_append, List.flatten_append,
          List.flatten_append]
        simp [c', extendLast, hown_new]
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
          have hmap := incAt_pair_reincarnate pre c c_new x.ev k (by omega)
          rw [hd] at hmap
          rcases hd' : incAt (pre ++ [c', c_new]) k with _ | d'
          · rw [hd'] at hmap; cases hmap
          · rw [hd'] at hmap
            simp only [Option.map_some, Option.some.injEq] at hmap
            exact ⟨d', rfl, by rw [hmap]; exact htag⟩
        · rw [List.getElem?_append_right (by omega)] at hk
          have hk1 : k - (subLog n L).length < 1 := by
            have := (List.getElem?_eq_some_iff.1 hk).1; simpa using this
          have hkk : k = (subLog n L).length := by omega
          subst hkk; simp at hk; subst hk
          refine ⟨c', by rw [hlen]; exact incAt_reincarnate_new pre c c_new x.ev, ?_⟩
          exact ⟨(fun q hq => Option.some.inj hq.symm), (fun h => by simp [x, Ev.addressed] at h),
            (fun _ _ _ h => by simp [x, Ev.ends] at h), (by simp [x, Ev.openCall, OpensOk])⟩
      · intro d hd
        rw [List.mem_append] at hd
        rcases hd with hd | hd
        · exact hR9 d (List.mem_append_left _ hd)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · exact hok'
          · exact hok_new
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
      · rw [hgetL i hi] at he
        rw [htakeL i (by omega), evOk_congr (hrecAt i) (htsAt i) (hcurr i) e]
        exact hev i e he
      · obtain ⟨rfl, rfl⟩ := hgetNew i e he hi
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        exact hcloseEvent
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
        rcases hd' : current (cs' n) (subLog n (L.take i)).length with _ | ⟨d', evs'⟩
        · rw [hd'] at hk; cases hk
        · rw [hd'] at hk
          simp only [Option.map_some, key, Option.some.injEq, Prod.mk.injEq] at hk
          obtain ⟨ha, hp, hl⟩ := hk; subst hl
          refine ⟨n, hn, d', evs', hd', ?_⟩; rw [ha, hp]; exact hrest
      · obtain ⟨-, he'⟩ := hgetNew i _ he hi; cases he'
    · intro i n₁ n₂ p hne hp₁
      by_cases hi : i ≤ L.length
      · rw [htakeL i hi] at hp₁ ⊢; rw [hrecAt] at hp₁ ⊢; exact huniq i n₁ n₂ p hne hp₁
      · have htk : (L ++ [HostEv.conn nm x]).take i = L ++ [HostEv.conn nm x] :=
          List.take_of_length_le (by simp; omega)
        rw [htk] at hp₁ ⊢
        have hsub_nm : (recordAt cs' (L ++ [HostEv.conn nm x]) nm).tcbs ⊆ (recordAt cs L nm).tcbs := by
          intro q hq; unfold recordAt at hq ⊢
          rw [hcs'nm, hsub, awaitsAt_snoc nm nm x L rfl] at hq
          rw [hcs]; simp only [↓reduceIte, List.length_append, List.length_singleton] at hq
          rw [hlen] at hq ⊢; exact htcb q hq
        have hsame : ∀ n, n ≠ nm → recordAt cs' (L ++ [HostEv.conn nm x]) n = recordAt cs L n := by
          intro n hn; unfold recordAt
          rw [hcs'ne n hn, hsub, awaitsAt_snoc n nm x L rfl]
          have hne' : ¬ nm = n := fun h => hn h.symm; simp [hne']
        have hold : ∀ n q, q ∈ (recordAt cs' (L ++ [HostEv.conn nm x]) n).tcbs →
            q ∈ (recordAt cs L n).tcbs := by
          intro n q hq
          by_cases hn : n = nm
          · rw [hn] at hq ⊢; exact hsub_nm hq
          · rw [hsame n hn] at hq; exact hq
        have hu := huniq L.length n₁ n₂ p hne
        rw [List.take_length] at hu
        intro hp₂; exact hu (hold n₁ p hp₁) (hold n₂ p hp₂)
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
                intro h0; have := subLog_of_mem (List.mem_of_getElem? hdrop); rw [h0] at this; cases this
              have := List.length_pos_of_ne_nil hne_d
              rw [hsplit, List.length_append] at hlen; omega
            have hmap := incAt_pair_reincarnate pre c c_new x.ev _ hk
            rw [hd] at hmap
            rcases hd0 : incAt (pre ++ [c]) (subLog n (L.take i)).length with _ | d0
            · rw [hd0] at hmap; cases hmap
            · rw [hd0] at hmap
              simp only [Option.map_some, Option.some.injEq] at hmap
              exact ⟨d0, rfl, by rw [← hmap]; exact hdp⟩
          · rw [hcs'ne n hn] at hd; exact ⟨d, hd, hdp⟩
      · obtain ⟨-, he'⟩ := hgetNew i _ he hi
        simp only [HostEv.conn.injEq] at he'
        obtain ⟨-, rfl⟩ := he'
        cases hcall
    · -- listener uniqueness
      intro i n₁ n₂ aw₁ aw₂ hne haw₁ haw₂
      by_cases hi : i ≤ L.length
      · rw [htakeL i hi] at haw₁ haw₂
        rw [hrecAt] at haw₁ haw₂
        exact hlistUniq i n₁ n₂ aw₁ aw₂ hne haw₁ haw₂
      · have htk : (L ++ [HostEv.conn nm x]).take i = L ++ [HostEv.conn nm x] :=
          List.take_of_length_le (by simp; omega)
        rw [htk] at haw₁ haw₂
        have hsame : ∀ n, n ≠ nm → recordAt cs' (L ++ [HostEv.conn nm x]) n = recordAt cs L n := by
          intro n hn; unfold recordAt
          rw [hcs'ne n hn, hsub, awaitsAt_snoc n nm x L rfl]
          have hne' : ¬ nm = n := fun h => hn h.symm; simp [hne']
        have hnm_l : ∀ w ∈ (recordAt cs' (L ++ [HostEv.conn nm x]) nm).listening,
            awaitsAt nm L = some w ∧ ¬ otherListenerAt cs L nm w := by
          intro w hw; unfold recordAt at hw
          rw [hcs'nm, hsub, awaitsAt_snoc nm nm x L rfl] at hw
          simp only [↓reduceIte, List.length_append, List.length_singleton] at hw
          rw [hlen] at hw; exact hnew_listen w hw
        have hfree : ∀ n aw, n ≠ nm → aw ∈ (recordAt cs' (L ++ [HostEv.conn nm x]) n).listening →
            ∀ w, ¬ otherListenerAt cs L nm w → awaitsOverlap aw w = false := by
          intro n aw hn haw w hnb
          rw [hsame n hn] at haw
          cases hov : awaitsOverlap aw w
          · rfl
          · exact absurd ⟨n, mem_names_of_listening haw, hn, aw, haw, hov⟩ hnb
        by_cases h₁ : n₁ = nm
        · rw [h₁] at haw₁
          rw [awaitsOverlap_comm]
          exact hfree n₂ aw₂ (fun h => hne (h₁.trans h.symm)) haw₂ aw₁ (hnm_l aw₁ haw₁).2
        · by_cases h₂ : n₂ = nm
          · rw [h₂] at haw₂
            exact hfree n₁ aw₁ h₁ haw₁ aw₂ (hnm_l aw₂ haw₂).2
          · rw [hsame n₁ h₁] at haw₁
            rw [hsame n₂ h₂] at haw₂
            have hu := hlistUniq L.length n₁ n₂ aw₁ aw₂ hne
            rw [List.take_length] at hu
            exact hu haw₁ haw₂
    · -- `ToListenOk`
      intro n hn idx d hget hend hns
      have hnL : n ∈ names L := by
        rw [hnames, List.mem_append, List.mem_singleton] at hn
        rcases hn with h | rfl
        · exact h
        · exact hnm
      have hrec_n := hrec n hnL
      have hrecL : ∀ n', recordAt cs' L n' = recordAt cs L n' := by
        intro n'; have := hrecAt L.length n'; rwa [List.take_length] at this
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
          have htake_eq : (pre ++ [c', c_new]).take (idx + 1) = (cs n).take (idx + 1) := by
            rw [hcs, List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
          have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 :=
            foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget_old hend
          have hkle : ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 ≤
              (subLog n L).length := by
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
          · have h1 : (pre ++ [c', c_new])[idx + 1]? = (cs n)[idx + 1]? := by
              rw [hcs, List.getElem?_append_left hnext_lt, List.getElem?_append_left hnext_lt]
            rw [h1]
            cases h2 : (cs n)[idx + 1]? with
            | none => rw [h2] at h0; exact hbe.mpr h0
            | some e0 => rw [h2] at h0; exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
          · have hidx_eq : idx + 1 = pre.length := by omega
            have h1 : (pre ++ [c', c_new])[idx + 1]? = some c' := by
              rw [hidx_eq, List.getElem?_append_right (le_refl _)]; simp
            have h2 : (cs n)[idx + 1]? = some c := by
              rw [hcs, hidx_eq, List.getElem?_append_right (le_refl _)]; simp
            rw [h1]; rw [h2] at h0
            exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
        · have hlt := (List.getElem?_eq_some_iff.mp hget).1
          simp only [List.length_append, List.length_cons, List.length_nil] at hlt
          by_cases hidx_eq : idx = pre.length
          · subst hidx_eq
            rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hget
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
            subst hget
            have blocked :
                (∃ aw, awaitsAt n L = some aw ∧ otherListenerAt cs' L n aw) ↔
                (∃ aw, awaitsAt n L = some aw ∧ otherListenerAt cs L n aw) := by
              constructor <;> rintro ⟨aw, haw, n', hn', hne', aw', hmem', hov⟩
              · exact ⟨aw, haw, n', hn', hne', aw', by rwa [← hrecL n'], hov⟩
              · exact ⟨aw, haw, n', hn', hne', aw', by rwa [hrecL n'], hov⟩
            have choice := hchoice hns
            have htk2 : (pre ++ [c', c_new]).take (pre.length + 1) = pre ++ [c'] := by
              rw [show pre ++ [c', c_new] = (pre ++ [c']) ++ [c_new] by simp,
                List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
            have hk : (pre ++ [c']).foldl (fun acc y => acc + y.own.length) 0 =
                (subLog n L).length + 1 := by
              rw [foldl_own_length_eq, hlen]
              simp [total, c', extendLast]
              try omega
            have hget2 : (pre ++ [c', c_new])[pre.length + 1]? = some c_new := by simp
            dsimp only
            rw [htk2, hk, hget2, hostPrefixAt_snoc_self]
            exact ⟨choice.1.trans blocked.symm, choice.2.trans (not_congr blocked.symm)⟩
          · have hidx1 : idx = pre.length + 1 := by omega
            subst hidx1
            rw [List.getElem?_append_right (by omega)] at hget
            simp at hget
            subst hget
            rw [hnot_end_new] at hend; cases hend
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
        have h0 := htoListen n hnL idx d hget hend hns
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

theorem hostReads_snoc_reincarnate {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs)
    {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Msg)} {c c_new : Inc Msg} (hcs : cs nm = pre ++ [c])
    {t : Nat}
    (ht : ∀ ev ∈ L, ∀ ta, ev.time = some ta → ta ≤ t)
    (hpair_new : c_new.pair = c.pair)
    (hown_new : c_new.own = [])
    (hnot_end_new : ended c_new.proto = false)
    (hfol : Follows (pre.getLast?.map Inc.toConn)
      (extendLast c (.entry (.wire (.closed t .toListenTimeout)))).toConn c_new.toConn)
    (hnew_fresh : c_new.start ≠ .fresh)
    (hunblocked : c_new.start = .listen →
      ∀ aw, awaitsAt nm L = some aw → ¬ otherListenerAt cs L nm aw)
    (htcb : ∀ p, p ∈ (stateOf (pre ++ [extendLast c (.entry (.wire (.closed t .toListenTimeout))), c_new])
        (total pre + c.own.length + 1) (awaitsAt nm L)).tcbs →
      p ∈ (stateOf (pre ++ [c]) (total pre + c.own.length) (awaitsAt nm L)).tcbs)
    (hok' : (extendLast c (.entry (.wire (.closed t .toListenTimeout)))).Ok cfgOf secret tolPpm cfg)
    (hok_new : c_new.Ok cfgOf secret tolPpm cfg)
    (hre' : IncReopens cfgOf secret tolPpm
      (pre ++ [extendLast c (.entry (.wire (.closed t .toListenTimeout))), c_new])) :
    HostReads cfgOf secret tolPpm cfg
      (L ++ [HostEv.conn nm ⟨some c.pair, none, .entry (.wire (.closed t .toListenTimeout))⟩])
      (csReincarnate cs nm pre c (.entry (.wire (.closed t .toListenTimeout))) c_new) := by
  -- `c_new` returns to LISTEN, or restores TIME-WAIT after a reopened log
  have hstart_new : c_new.start = .listen ∨ (c.start = .reopened ∧ ∃ r, c_new.start = .resumed r) := by
    have h21 := hfol.2.1
    by_cases h0 : c.start = .reopened
    · rw [nextStart_toListenTimeout_reopened h0] at h21
      rcases h21 with h | ⟨h, -⟩
      · exact Or.inr ⟨h0, _, h⟩
      · cases h
    · rw [nextStart_toListenTimeout_listen h0] at h21
      rcases h21 with h | ⟨-, h⟩
      · exact Or.inl h
      · exact absurd h hnew_fresh
  -- what the record listens on after the step: nothing another record listens on
  have hnew_listen : ∀ w ∈ (stateOf
      (pre ++ [extendLast c (.entry (.wire (.closed t .toListenTimeout))), c_new])
      (total pre + c.own.length + 1) (awaitsAt nm L)).listening,
      awaitsAt nm L = some w ∧ ¬ otherListenerAt cs L nm w := by
    intro w hw
    have haw := stateOf_listening_eq hw
    refine ⟨haw, ?_⟩
    rcases hstart_new with hl | ⟨-, r, hr⟩
    · exact hunblocked hl w haw
    · have hR' := hR.1 nm hnm
      rw [hcs] at hR'
      rw [listening_resumed_nil hR'.2.1 hR'.2.2.2.1 hR'.2.2.2.2.2.2.2.2 hfol hr] at hw
      cases hw
  refine hostReads_snoc_reincarnate_close hR hnm hcs .toListenTimeout ht hpair_new hown_new
    hnot_end_new hfol ?_ hnew_listen trivial htcb hok' hok_new hre'
  intro hns
  have hnreop : c.start ≠ .reopened := by
    intro h0
    rw [nextStart_toListenTimeout_reopened h0] at hns
    cases hns
  have hlisten : c_new.start = .listen := by
    rcases hstart_new with h | ⟨h, -⟩
    · exact h
    · exact absurd h hnreop
  have hnb : ¬ ∃ aw, awaitsAt nm L = some aw ∧ otherListenerAt cs L nm aw := by
    rintro ⟨aw, haw, hother⟩
    exact hunblocked hlisten aw haw hother
  exact ⟨⟨fun h => (by rw [hlisten] at h; cases h), fun h => absurd h hnb⟩,
    ⟨fun _ => hnb, fun _ => hlisten⟩⟩

#print axioms hostReads_snoc_reincarnate

end TcpLayerTopTimersTickShared
