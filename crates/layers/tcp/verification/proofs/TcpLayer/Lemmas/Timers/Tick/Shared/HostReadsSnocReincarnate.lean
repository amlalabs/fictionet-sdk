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
import TcpLayer.Lemmas.Frame.ToListen
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Cookie.NoRebuilt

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
    (hc : c'.carried = c.carried) (_agreed : c'.agreed = c.agreed)
    (b : Option (Conn Msg)) (l : List (Conn Msg)) (linked : Linked b (l ++ [c]))
    (follows : Follows (match l.getLast? with | some x => some x | none => b) c' c_new) :
    Linked b (l ++ [c', c_new]) :=
  TcpLayerTopRecoverable.linked_append_last c' c_new b l (linked_congr_last c c' hs hc b l linked) follows

/-- `HostReads` step for `.wire (.closed t .toListenTimeout)` followed by reincarnated `c_new`
(`c_new.own = []`, `c_new.pair = c.pair`, `ended c_new.proto = false`). The old and new
incarnations retain the completed host handoff readings. -/
theorem hostReads_snoc_reincarnate_close {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies)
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
      c_new.start = .listen)
    (hcloseEvent : EvOk
      (cfgOf secret).host.mmsSAtOpen (csReincarnate cs nm pre c (.entry (.wire (.closed t cause))) c_new) L
      (.conn nm ⟨some c.pair, none, .entry (.wire (.closed t cause))⟩)
      (cfgOf secret).host.dropListenSynFin)
    (htcb : ∀ p, p ∈ (stateOf (pre ++ [extendLast c (.entry (.wire (.closed t cause))), c_new])
        (total pre + c.own.length + 1) (awaitsAt nm L)).tcbs →
      p ∈ (stateOf (pre ++ [c]) (total pre + c.own.length) (awaitsAt nm L)).tcbs)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete L)
    (ordinary : cause ≠ .handOff)
    (hok' : (extendLast c (.entry (.wire (.closed t cause)))).Ok (ownConfig cfgOf nm) secret tolPpm cfg
      (hostStaleOffer L cs nm c) (hostHandedOff L cs nm c))
    (hok_new : c_new.Ok (ownConfig cfgOf nm) secret tolPpm cfg)
    (hre' : IncReopens (ownConfig cfgOf nm) secret tolPpm
      (pre ++ [extendLast c (.entry (.wire (.closed t cause))), c_new])) :
    HostReads cfgOf secret tolPpm cfg
      (L ++ [HostEv.conn nm ⟨some c.pair, none, .entry (.wire (.closed t cause))⟩])
      (csReincarnate cs nm pre c (.entry (.wire (.closed t cause))) c_new) cookies := by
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
  have hcurr : ∀ i n, (current (cs' n) (subLog n (L.take i)).length).map key =
      (current (cs n) (subLog n (L.take i)).length).map key := by
    intro i n
    by_cases hn : n = nm
    · subst hn; rw [hcs'nm, hcs]
      apply current_key_reincarnate
      have := subLog_take_length_le n L i; omega
    · rw [hcs'ne n hn]
  have hrecAt (i n : Nat) : recordAt cs' (L.take i) n = recordAt cs (L.take i) n :=
    stateOf_congr (awaitsAt n (L.take i)) (hcurr i n)
  have htsAt (i n : Nat) : tsForNewAt cs' (L.take i) n = tsForNewAt cs (L.take i) n :=
    TcpLayerTopRecoverable.tsForNewAt_eq_of_current_key (hcurr i n)
  have ordinarySuffix : ∀ n y u, HostEv.conn n y ∈ [HostEv.conn nm x] →
      y.ev ≠ .entry (.wire (.closed u .handOff)) := by
    intro n y u member
    obtain rfl := (HostEv.conn.inj (List.mem_singleton.mp member)).2
    intro same
    cases same
    exact ordinary rfl
  have donorFrame i n := TcpLayerTopRecoverable.handoffRead_eq_of_current_key (hcurr i n)
  have priorRead i n := congrArg (·.listening) (hrecAt i n)
  have issChange : TcpLayerTopRecoverable.HandoffIssChange L cs nm c c' :=
    TcpLayerTopRecoverable.HandoffIssChange.of_eq (by
      change (sndState c.agreed c'.proto).iss = _
      rw [hc', TcpLayerTopRecoverable.proto_extendLast_eq]
      change (sndState c.agreed (c.proto ++ [.closed t cause])).iss = _
      rw [TcpLayerTopHandshakeReclaim.sndState_snoc_closed])
  have cookieOpens := hrules.cookieOpensOk
  have handoffs := TcpLayerTopRecoverable.handOffsOk_append_extend_own hrules.handOffsOk complete
    ordinarySuffix hcs hcs'nm hcs'ne hlen (by simp [c', extendLast]) hcurr hrecAt issChange
  have nextOk := recReads_reincarnate_ok_sub (suf := [HostEv.conn nm x]) (tail := [x.ev])
    hcs hcs'nm hown_new (by rwa [hcs]) rfl rfl rfl rfl rfl (by rwa [hcs]) hok' hok_new
    complete ordinarySuffix (fun i n _ _ _ _ _ => donorFrame i n)
    (fun i _ n _ => ⟨priorRead i n, htsAt i n⟩)
    (fun i r more after read => by
      have appended : entries c'.log = entries c.log ++ [.wire (.closed t cause)] := by
        simp [c', extendLast, x, Conn.log_eq, ← List.append_assoc, Uniq.entries_append, entries]
      rw [appended, List.getElem?_append_right after] at read
      have member := List.mem_of_getElem? read
      simp at member)
  have htakeL i (hi : i ≤ L.length) : (L ++ [HostEv.conn nm x]).take i = L.take i :=
    List.take_append_of_le_length hi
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
        exact nextOk d (hcs'nm.symm ▸ hd)
    · have hnL : n ∈ names L := by
        rcases hn with hn | hn
        · exact hn
        · simp at hn; exact absurd hn hnn
      have sameLog : subLog n (L ++ [HostEv.conn nm x]) = subLog n L := by
        rw [hsub]
        simp [Ne.symm hnn]
      exact TcpLayerTopFrameToListen.recReads_append_same (hrec n hnL) sameLog (hcs'ne n hnn)
        (fun i m _ _ _ _ _ => donorFrame i m)
        (fun i _ m _ => ⟨priorRead i m, htsAt i m⟩)
  · obtain ⟨hev, hopen, huniq, hact, htoListen, htime, _⟩ := hrules
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ⟨?_, handoffs, TcpLayerCookie.cookieOpensOk_snoc cookieOpens (fun i _ n _ => hrecAt i n) (fun _ _ en same => by cases same; intro h; cases h)⟩⟩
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
    · refine TcpLayerTopFrameToListen.toListenOk_frame htoListen (nm := nm) ?_ hcs'ne ?_
      · intro n hn hne
        rw [hnames, List.mem_append, List.mem_singleton] at hn
        exact hn.resolve_right hne
      · rw [hcs'nm]
        have hold := htoListen nm hnm
        rw [hcs] at hold
        exact TcpLayerTopFrameToListen.listenNext_snoc_pair hold rfl (fun _ h => hchoice h)
          (fun h => by rw [hnot_end_new] at h; cases h)
    · rw [List.pairwise_append]
      refine ⟨htime, by simp, ?_⟩
      intro a ha b hb ta tb hta htb
      simp only [List.mem_singleton] at hb; subst hb
      have htb' : tb = t := by simp [HostEv.time, x, Ev.time, Entry.time] at htb; exact htb.symm
      subst htb'; exact ht a ha ta hta

theorem hostReads_snoc_reincarnate {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies)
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
    (htcb : ∀ p, p ∈ (stateOf (pre ++ [extendLast c (.entry (.wire (.closed t .toListenTimeout))), c_new])
        (total pre + c.own.length + 1) (awaitsAt nm L)).tcbs →
      p ∈ (stateOf (pre ++ [c]) (total pre + c.own.length) (awaitsAt nm L)).tcbs)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete L)
    (hok' : (extendLast c (.entry (.wire (.closed t .toListenTimeout)))).Ok (ownConfig cfgOf nm) secret tolPpm cfg
      (hostStaleOffer L cs nm c) (hostHandedOff L cs nm c))
    (hok_new : c_new.Ok (ownConfig cfgOf nm) secret tolPpm cfg)
    (hre' : IncReopens (ownConfig cfgOf nm) secret tolPpm
      (pre ++ [extendLast c (.entry (.wire (.closed t .toListenTimeout))), c_new])) :
    HostReads cfgOf secret tolPpm cfg
      (L ++ [HostEv.conn nm ⟨some c.pair, none, .entry (.wire (.closed t .toListenTimeout))⟩])
      (csReincarnate cs nm pre c (.entry (.wire (.closed t .toListenTimeout))) c_new) cookies := by
  refine hostReads_snoc_reincarnate_close hR hnm hcs .toListenTimeout ht hpair_new hown_new
    hnot_end_new hfol ?_ trivial htcb complete (by decide) hok' hok_new hre'
  intro starts
  have choice := hfol.2.1
  change c_new.start = nextStart (extendLast c (.entry (.wire (.closed t .toListenTimeout)))).toConn ∨
    nextStart (extendLast c (.entry (.wire (.closed t .toListenTimeout)))).toConn = .listen ∧
      c_new.start = .fresh at choice
  rw [starts] at choice
  exact choice.resolve_right (fun wrong => hnew_fresh wrong.2)

#print axioms hostReads_snoc_reincarnate

end TcpLayerTopTimersTickShared
