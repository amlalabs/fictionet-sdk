import TcpLayer.Top.DeviceMtu.Host
import RfcFormTcpHost.Facts3

/-! Passive SYN accept extension of `MtuHostReads`: binds the accepted
listener incarnation's opening MTU to `acceptMtu` while preserving every
earlier incarnation, every other record's `incMtu`, and every prior host
event's `evMtu`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeListenSynTrace
  (ListenEntryOk stateOf_snoc_listen_le listen_proto_take_nil)

set_option autoImplicit false

namespace TcpDeviceMtu

private theorem entries_append_local {M : Type} (l₁ l₂ : List (Ev M)) :
    entries (l₁ ++ l₂) = entries l₁ ++ entries l₂ := by
  induction l₁ with
  | nil => rfl
  | cons e rest ih =>
    cases e <;> simp [entries, ih]

private theorem linked_init_ended {M : Type} (prev : Option (Conn M))
    (init : List (Conn M)) (last : Conn M)
    (hlink : TcpProtoSpec.Linked prev (init ++ [last])) :
    ∀ d ∈ init, ended d.proto = true := by
  induction init generalizing prev with
  | nil => intro _ hm; cases hm
  | cons hd tl ih =>
    intro d hm
    cases tl with
    | nil =>
      rcases List.mem_cons.mp hm with rfl | htl
      · have hf : Follows prev d last := hlink.1
        cases hs : last.start <;> unfold Follows at hf <;> rw [hs] at hf <;> exact hf.1
      · cases htl
    | cons hd2 tl2 =>
      rcases List.mem_cons.mp hm with rfl | htl
      · have hf : Follows prev d hd2 := hlink.1
        cases hs : hd2.start <;> unfold Follows at hf <;> rw [hs] at hf <;> exact hf.1
      · exact ih (some hd) hlink.2 d htl

private theorem evIdxOfEntry_lt_local {M : Type} (evs : List (Ev M)) (k idx : Nat)
    (h : evIdxOfEntry evs k = some idx) : idx < evs.length := by
  induction evs generalizing k idx with
  | nil => simp [evIdxOfEntry] at h
  | cons e rest ih =>
    cases e <;> cases k <;> simp only [evIdxOfEntry, Option.map_eq_some_iff, Option.some.injEq] at h
    all_goals first
      | (subst h; exact Nat.zero_lt_succ _)
      | (obtain ⟨j, hj, rfl⟩ := h; exact Nat.succ_lt_succ (ih _ j hj))
      | cases h

private theorem incPriorLens_go_append_singleton {M : Type} (L : List (Inc M)) (a d : Inc M) (acc : Nat) :
    incPriorLens.go d acc (L ++ [a]) =
      incPriorLens.go d acc L ++
        (haveI := Classical.propDecidable; if d = a then [L.foldl (fun s c => s + c.own.length) acc] else []) := by
  induction L generalizing acc with
  | nil => simp [incPriorLens.go]
  | cons hd tl ih =>
    simp only [List.cons_append, List.foldl_cons, incPriorLens.go]
    split <;> simp [ih]

private theorem incPriorLens_append_singleton_local {M : Type} (L : List (Inc M)) (a d : Inc M) :
    incPriorLens (L ++ [a]) d =
      incPriorLens L d ++
        (haveI := Classical.propDecidable; if d = a then [L.foldl (fun s c => s + c.own.length) 0] else []) :=
  incPriorLens_go_append_singleton L a d 0

private theorem incPriorLens_go_ne_nil_of_mem {M : Type} {L : List (Inc M)} {d : Inc M} (acc : Nat)
    (h : d ∈ L) : incPriorLens.go d acc L ≠ [] := by
  induction L generalizing acc with
  | nil => cases h
  | cons hd tl ih =>
    simp only [incPriorLens.go]
    rcases List.mem_cons.mp h with rfl | htl
    · simp
    · split
      · simp
      · exact ih _ htl

private theorem incPriorLens_ne_nil_of_mem_local {M : Type} {L : List (Inc M)} {d : Inc M}
    (h : d ∈ L) : incPriorLens L d ≠ [] :=
  incPriorLens_go_ne_nil_of_mem 0 h

/-- Extend `MtuHostReads` across a passive SYN accept on listener record `nm`
(`cs nm = init ++ [inc]`), binding the accepted incarnation's opening MTU
`incMtu' nm init.length := acceptMtu` while preserving every earlier incarnation,
every other record's `incMtu`, and every prior host event's `evMtu`. -/
theorem mtuHostReads_snoc_listen_syn {receiveBytes : Nat → Usize} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {incMtu : Nat → Nat → U32} {evMtu evMtu' : Nat → U32}
    {log : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hreads : MtuHostReads receiveBytes key cookieKey incMtu evMtu log cs)
    (nm : Nat) (bound : conn.Bound)
    (pair' : Lookup.Pair AddressesRoutes.Address) (agreed' : Agreed)
    (rx : Rx) (more : RecvMore) (init : List (Inc Msg)) (inc : Inc Msg) (acceptMtu : U32)
    (hevSame : ∀ i < log.length, evMtu' i = evMtu i)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [inc])
    (hfl : inc.start = .fresh ∨ inc.start = .listen)
    (hproto : inc.proto = [])
    (hno_addr : ∀ e ∈ inc.own, e.addressed = false ∧ e.ends = none)
    (hent_ok : ∀ e ∈ entries inc.log, ListenEntryOk bound e)
    (hpair_none : ∀ y ∈ (subLog nm log).drop ((subLog nm log).length - inc.own.length), y.pair = none)
    (hnot_ended' : ended (({ inc with
      pair := pair', agreed := agreed', own := inc.own ++ [.entry (.received rx more)] } : Inc Msg).proto) = false)
    (hphase' : phase agreed' [.received rx] ≠ .start)
    (htag : TagOk pair' (⟨some pair', none, .entry (.received rx more)⟩ : Tagged Msg))
    (hok : Inc.Ok (tcpLocalConfigOf (receiveBytes nm) acceptMtu) key 0 tcpEndpointConfig
      { inc with pair := pair', agreed := agreed', own := inc.own ++ [.entry (.received rx more)] })
    (handoffs : let inc' : Inc Msg := { inc with
      pair := pair', agreed := agreed', own := inc.own ++ [.entry (.received rx more)] }
      let records := fun n => if n = nm then init ++ [inc'] else cs n
      HandOffsOk log records →
        HandOffsOk (log ++ [.conn nm ⟨some pair', none, .entry (.received rx more)⟩]) records)
    (hev : EvOk (tcpNamedConfigOf receiveBytes (evMtu' log.length) key).host.mmsSAtOpen cs log
      (.conn nm ⟨some pair', none, .entry (.received rx more)⟩)
      (tcpNamedConfigOf receiveBytes (evMtu' log.length) key).host.dropListenSynFin
      ((tcpCookieTags cookieKey).map fun tag =>
        ⟨tag, (tcpNamedConfigOf receiveBytes (evMtu' log.length) key).host.mmsR⟩))
    (htime : ∀ a ∈ log, ∀ ta, a.time = some ta → ta ≤ rx.t)
    (huniq_tcb : ∀ nm', nm' ≠ nm → pair' ∉ (recordAt cs log nm').tcbs) :
    let inc' : Inc Msg := { inc with
      pair := pair', agreed := agreed', own := inc.own ++ [.entry (.received rx more)] }
    let incMtu' : Nat → Nat → U32 := fun n idx =>
      if n = nm ∧ idx = init.length then acceptMtu else incMtu n idx
    MtuHostReads receiveBytes key cookieKey incMtu' evMtu'
      (log ++ [.conn nm ⟨some pair', none, .entry (.received rx more)⟩])
      (fun n => if n = nm then init ++ [inc'] else cs n) := by
  intro inc' incMtu'
  obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, hto_listen, hpw, oldHandoffs, oldCookies⟩ := hreads
  let x : Tagged Msg := ⟨some pair', none, .entry (.received rx more)⟩
  set cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc'] else cs n
  have records : cs' nm = init ++ [inc'] := ite_eq_left rfl
  have otherRec : ∀ n, n ≠ nm → cs' n = cs n := fun _ h => ite_eq_right h
  have hrec_nm := hrecs nm hmem
  rw [hcs_nm] at hrec_nm
  obtain ⟨hfirst, hlink, hplink, hreop, _, hflat, hpw_sub, htag_sub, hok_sub⟩ := hrec_nm
  have htot : (subLog nm log).length = totalOwn (init ++ [inc]) := by
    simpa [totalOwn] using congrArg List.length hflat
  have hle_pre (k : Nat) : (subLog nm (log.take k)).length ≤ totalOwn (init ++ [inc]) := by
    rw [← htot]; exact subLog_length_take_le nm log k
  have hrec_pre : ∀ k n, recordAt cs' (log.take k) n = recordAt cs (log.take k) n := fun k n => by
    unfold recordAt
    by_cases hn : n = nm
    · subst n; rw [records, hcs_nm]
      exact stateOf_snoc_listen_le init inc pair' agreed' x.ev hproto hent_ok (hle_pre k) (awaitsAt nm (log.take k))
    · rw [otherRec n hn]
  have hts_pre (k n : Nat) : tsForNewAt cs (log.take k) n = tsForNewAt cs' (log.take k) n := by
    unfold tsForNewAt
    by_cases hn : n = nm
    · subst n; rw [records, hcs_nm]
      let j := (subLog nm (log.take k)).length
      by_cases early : j < totalOwn init
      · rw [current_append_left init [inc] early, current_append_left init [inc'] early]
      · have later : totalOwn init ≤ j := by omega
        have enough : j - totalOwn init ≤ inc.own.length := by
          have bound := hle_pre k; rw [totalOwn_append, totalOwn_cons, totalOwn_nil] at bound
          dsimp only [j]; omega
        rw [current_append_right init [inc] (by simp) later,
          current_append_right init [inc'] (by simp) later]
        simp [current, inc', List.take_append_of_le_length enough, timestampOfferNow]
    · rw [otherRec n hn]
  have hhard_pre (k n t : Nat) (passive : Bool)
      (old : HardIcmpCloseOk cs (log.take k) n t passive) :
      HardIcmpCloseOk cs' (log.take k) n t passive := by
    obtain ⟨tag, error, c, es, last, tagEq, readCurrent, tcp, quote, hard, code, inflight, opened, close⟩ := old
    refine ⟨tag, error, c, es, last, tagEq, ?_, tcp, quote, hard, code, inflight, opened, close⟩
    by_cases hn : n = nm
    · subst n; rw [records]; rw [hcs_nm] at readCurrent
      let j := (subLog nm (log.take k)).length
      by_cases early : j < totalOwn init
      · rw [current_append_left init [inc'] early]; rwa [current_append_left init [inc] early] at readCurrent
      · have later : totalOwn init ≤ j := by omega
        rw [current_append_right init [inc] (by simp) later] at readCurrent
        simp only [current, Option.some.injEq, Prod.mk.injEq] at readCurrent
        obtain ⟨rfl, rfl⟩ := readCurrent
        rw [listen_proto_take_nil inc hproto] at inflight
        simp [IcmpError.seqInFlight, sndState, withPrefix, withPrefixAux, SndState.init] at inflight
    · rw [otherRec n hn]; exact readCurrent
  have hkept_pre (k : Nat) : kept cs (log.take k) = kept cs' (log.take k) := by
    unfold kept; apply List.flatMap_congr; intro n _; unfold keptAt
    by_cases hn : n = nm
    · subst n; rw [records, hcs_nm]
      by_cases early : (subLog nm (log.take k)).length < totalOwn init
      · rw [current_append_left init [inc] early, current_append_left init [inc'] early]
      · have later : totalOwn init ≤ (subLog nm (log.take k)).length := by omega
        have enough : (subLog nm (log.take k)).length - totalOwn init ≤ inc.own.length := by
          have bound := hle_pre k; rw [totalOwn_append, totalOwn_cons, totalOwn_nil] at bound; omega
        rw [current_append_right init [inc] (by simp) later,
          current_append_right init [inc'] (by simp) later]
        have sameLog : inc'.carried ++ inc'.own.take ((subLog nm (log.take k)).length - totalOwn init) =
            inc.carried ++ inc.own.take ((subLog nm (log.take k)).length - totalOwn init) := by
          simp [inc', List.take_append_of_le_length enough]
        simp only [current, sameLog]
        have e0 := listen_proto_take_nil inc hproto ((subLog nm (log.take k)).length - totalOwn init)
        cases awaitsAt nm (log.take k) with
        | none => rfl
        | some w => dsimp only; rw [e0]; have start (a : Agreed) : phase a [] = .start := rfl; simp [start]
    · rw [otherRec n hn]
  have donorFrame : ∀ i n tag t, log[i]? = some (.conn n tag) →
      tag.ev = .entry (.wire (.closed t .handOff)) →
      (current (cs' n) (subLog n (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)) =
      (current (cs n) (subLog n (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)) := by
    intro i n tag t atTag closes
    by_cases same : n = nm
    · subst n
      have before := TcpLayerTopHandshakeListenSynTrace.entry_before_last_listen hflat hent_ok atTag closes id
      rw [records, hcs_nm, current_append_left init [inc'] before, current_append_left init [inc] before]
    · rw [otherRec n same]
  have prefixFrame : ∀ i < log.length, ∀ n ∈ names (log.take i),
      (recordAt cs' (log.take i) n).listening = (recordAt cs (log.take i) n).listening ∧
      tsForNewAt cs' (log.take i) n = tsForNewAt cs (log.take i) n :=
    fun i _ n _ => ⟨congrArg (·.listening) (hrec_pre i n), (hts_pre i n).symm⟩
  have frameHandoffs : HandOffsOk log cs' := by
    apply (show HandOffsOk (log ++ []) cs' → HandOffsOk log cs' by rw [List.append_nil]; exact id)
    refine TcpLayerTopFrameToListen.handOffsOk_append_non_handoff (M := []) oldHandoffs
      (fun _ _ _ _ _ _ next => by simpa only [List.append_nil] using next)
      (fun _ _ _ gone => nomatch gone) ?_ (fun i _ => held_eq_of_recordAt (fun n _ => hrec_pre i n)) ?_
    · intro i n tag t previous history _ atTag closes oldCurrent
      have same := donorFrame i n tag t atTag closes
      rw [oldCurrent] at same
      cases now : current (cs' n) (subLog n (log.take i)).length with
      | none => simp [now] at same
      | some reading =>
        obtain ⟨previous', history'⟩ := reading
        simp only [now, Option.map_some, Option.some.injEq, Prod.mk.injEq] at same
        exact ⟨previous', history', rfl, same.1, same.2.1, same.2.2⟩
    · intro i n tag t recipient received r m previous history hasNext atTag closes oldCurrent atRx receives c readIss iss issued
      obtain ⟨earlier, earlierLog, reading, _, rest⟩ := oldHandoffs i n tag t atTag closes
      rw [oldCurrent] at reading; obtain ⟨rfl, rfl⟩ := Option.some.inj reading
      obtain ⟨other, otherTag, _, _, _, otherRead, _, _, _, _, floor⟩ := rest hasNext
      obtain ⟨rfl, rfl⟩ := HostEv.conn.inj (Option.some.inj (atRx.symm.trans otherRead))
      apply floor c _ iss issued
      by_cases equal : recipient = nm
      · subst recipient
        have before := TcpLayerTopHandshakeListenSynTrace.entry_before_last_listen hflat hent_ok atRx receives id
        rw [records, incAt_append_left init [inc'] before] at readIss
        rwa [hcs_nm, incAt_append_left init [inc] before]
      · rw [otherRec recipient equal] at readIss; exact readIss
  have hEv_pre (k : Nat) {m : U32} {e : HostEv Msg} {d : Bool} {ck : Option Cookie.Keyed} :
      EvOk (tcpNamedConfigOf receiveBytes m key).host.mmsSAtOpen cs (log.take k) e d ck →
      EvOk (tcpNamedConfigOf receiveBytes m key).host.mmsSAtOpen cs' (log.take k) e d ck :=
    TcpLayerTopHandshakeListenSynTrace.evOk_congr_listen (fun n => (hrec_pre k n).symm)
      (hts_pre k) (hhard_pre k) (hkept_pre k)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, handoffs frameHandoffs,
    TcpLayerCookie.cookieOpensOk_snoc oldCookies (fun i _ n _ => hrec_pre i n)
      (fun _ _ _ same h => by cases same; cases h)⟩
  · intro n hn
    rw [TcpLayerTopHandshakeHostSpecs.names_append] at hn
    by_cases hne : n = nm
    · subst n; rw [records, subLog_snoc_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · cases init with
        | nil =>
          rcases hfirst with ⟨c, rest, heq, hst, hcr⟩
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq; exact ⟨inc', [], rfl, hst, hcr⟩
        | cons a ds =>
          rcases hfirst with ⟨c, rest, heq, hst, hcr⟩
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq; exact ⟨a, ds ++ [inc'], rfl, hst, hcr⟩
      · rw [List.map_append] at hlink ⊢
        exact TcpLayerTopHandshakeListenSynTrace.linked_congr_last_listen none
          (init.map Inc.toConn) inc.toConn inc'.toConn rfl rfl hfl hlink
      · exact TcpLayerTopHandshakeListenSynTrace.pairsLinked_congr_last_listen init inc inc'
          hfl.symm (by simp [inc']) hplink
      · intro idx b c hb hc hreop_st net hnet
        have hlt_c : idx + 1 < init.length := by
          by_contra hge
          have hlen := (List.getElem?_eq_some_iff.mp hc).1
          simp only [List.length_append, List.length_singleton] at hlen
          have heq : idx + 1 = init.length := by omega
          rw [heq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq] at hc
          subst hc; rcases hfl with h | h <;> simp [inc', h] at hreop_st
        have hlt_b : idx < init.length := by omega
        rw [List.getElem?_append_left hlt_b] at hb
        rw [List.getElem?_append_left hlt_c] at hc
        have hb0 : (init ++ [inc])[idx]? = some b := by rwa [List.getElem?_append_left hlt_b]
        have hc0 : (init ++ [inc])[idx + 1]? = some c := by rwa [List.getElem?_append_left hlt_c]
        have hne_b : idx ≠ init.length := by omega
        have hne_c : idx + 1 ≠ init.length := by omega
        have hdrop : resumedOwn (((init ++ [inc']).drop (idx + 2)).map Inc.toConn) =
            resumedOwn (((init ++ [inc]).drop (idx + 2)).map Inc.toConn) := by
          have hle2 : idx + 2 ≤ init.length := by omega
          rw [List.drop_append_of_le_length hle2, List.drop_append_of_le_length hle2,
            List.map_append, List.map_append]
          generalize (init.drop (idx + 2)).map Inc.toConn = L
          cases L with
          | nil =>
            simp only [List.nil_append, List.map_singleton, resumedOwn]
            rcases hfl with h | h <;> simp [inc', Start.isResumed, h]
          | cons hd tl => rfl
        have hm1 : incMtu' nm idx = incMtu nm idx := by simp [incMtu', hne_b]
        have hm2 : incMtu' nm (idx + 1) = incMtu nm (idx + 1) := by simp [incMtu', hne_c]
        change ValidTraceUntimed (tcpLocalConfigOf (receiveBytes nm) (incMtu' nm idx)) _ _ _ _ _ ∧
          ValidTraceUntimed (tcpLocalConfigOf (receiveBytes nm) (incMtu' nm (idx + 1))) _ _ _ _ _ ∧ _
        rw [hm1, hm2, hdrop]
        exact hreop idx b c hb0 hc0 hreop_st net hnet
      · intro c hc
        rw [List.getLast?_append_of_ne_nil _ (by simp)] at hc
        simp only [List.getLast?_singleton, Option.some.injEq] at hc; subst hc
        intro he; rw [hnot_ended'] at he; cases he
      · simp only [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
          inc', ← List.append_assoc]
        rw [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton] at hflat
        rw [hflat]
      · simp only [List.map_append, List.map_singleton]
        rw [List.pairwise_append]
        refine ⟨hpw_sub, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩
        rw [List.mem_singleton] at hb; subst hb
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
        have htb' : tb = rx.t := by simpa [x, Ev.time, Entry.time, Event.time] using htb.symm
        subst htb'
        exact htime (.conn nm y) (mem_conn_of_mem_subLog hy) ta (by simpa [HostEv.time] using hta)
      · intro k y hk
        by_cases hlt : k < (subLog nm log).length
        · rw [List.getElem?_append_left hlt] at hk
          obtain ⟨c, hc, ht⟩ := htag_sub k y hk
          by_cases hki : k < totalOwn init
          · rw [incAt_append_left init [inc'] hki]; rw [incAt_append_left init [inc] hki] at hc
            exact ⟨c, hc, ht⟩
          · have hge : totalOwn init ≤ k := by omega
            rw [incAt_append_right init [inc'] hge]; rw [incAt_append_right init [inc] hge] at hc
            have hlt_own : k - totalOwn init < inc.own.length := by
              rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil] at hlt; omega
            simp only [incAt, hlt_own, ↓reduceIte, Option.some.injEq] at hc; subst hc
            have hlt_own' : k - totalOwn init < inc'.own.length := by simp [inc']; omega
            refine ⟨inc', by simp [incAt, hlt_own'], ?_⟩
            have hsub_tot : (subLog nm log).length - inc.own.length = totalOwn init := by
              rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
            have hy_drop : y ∈ (subLog nm log).drop ((subLog nm log).length - inc.own.length) := by
              rw [hsub_tot]
              exact List.mem_of_getElem? (by rw [List.getElem?_drop, Nat.add_sub_of_le hge]; exact hk)
            have hyp : y.pair = none := hpair_none y hy_drop
            have hy_ev_mem : y.ev ∈ inc.own := by
              have appended : (subLog nm log).map Tagged.ev = (init.map fun d => d.own).flatten ++ inc.own := by
                simpa [List.map_append, List.flatten_append] using hflat
              have atEv : ((subLog nm log).map Tagged.ev)[k]? = some y.ev := by rw [List.getElem?_map, hk]; rfl
              rw [appended, List.getElem?_append_right (by simpa [totalOwn] using hge)] at atEv
              exact List.mem_of_getElem? atEv
            have hy_log : y.ev ∈ inc.log := List.mem_append_right _ hy_ev_mem
            obtain ⟨haddr_f, hends_n⟩ := hno_addr y.ev hy_ev_mem
            refine ⟨(fun q hq => by rw [hyp] at hq; cases hq),
              (fun ha => by rw [haddr_f] at ha; cases ha),
              (fun lp rp la he => by rw [hends_n] at he; cases he), ?_⟩
            have hop := ht.2.2.2
            cases hye : y.ev with
            | entry ent =>
              have hok_e := hent_ok ent (TcpLayerTopTimersTickReads.entry_mem_entries (by rwa [hye] at hy_log))
              cases ent with
              | user t0 uc =>
                cases uc <;> simp [ListenEntryOk, UserCall.isSetting] at hok_e
                all_goals (cases hyo : y.opens with
                  | none => simp [hyo, hye, Ev.openCall, OpensOk] at hop ⊢
                  | some op => cases op <;> (simp [hyo, hye, Ev.openCall, OpensOk] at hop ⊢; try exact hop))
              | refused t0 uc ec =>
                cases uc <;> simp [ListenEntryOk] at hok_e
                all_goals (cases hyo : y.opens with
                  | none => simp [hyo, hye, Ev.openCall, OpensOk] at hop ⊢
                  | some op => cases op <;> (simp [hyo, hye, Ev.openCall, OpensOk] at hop ⊢; try exact hop))
              | _ => simp [ListenEntryOk] at hok_e
            | _ =>
              cases hyo : y.opens with
              | none => simp [hyo, hye, Ev.openCall, OpensOk] at hop ⊢
              | some op => cases op <;> simp [hyo, hye, Ev.openCall, OpensOk] at hop ⊢
        · have heq : k = (subLog nm log).length := by
            have hlen := (List.getElem?_eq_some_iff.mp hk).1
            simp only [List.length_append, List.length_singleton] at hlen; omega
          subst heq
          rw [List.getElem?_append_right (Nat.le_refl _)] at hk
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
          have hge : totalOwn init ≤ (subLog nm log).length := by rw [htot, totalOwn_append]; omega
          rw [incAt_append_right init [inc'] hge]
          have hsub_eq : (subLog nm log).length - totalOwn init = inc.own.length := by
            rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
          refine ⟨inc', by simp [incAt, inc', hsub_eq], htag⟩
      · intro idx c hget
        by_cases hlt : idx < init.length
        · rw [List.getElem?_append_left hlt] at hget
          have hne_i : idx ≠ init.length := Nat.ne_of_lt hlt
          have hm_i : incMtu' nm idx = incMtu nm idx := by simp [incMtu', hne_i]
          change Inc.Ok (tcpLocalConfigOf (receiveBytes nm) (incMtu' nm idx)) _ _ _ _ _ _
          rw [hm_i]
          have hget0 : (init ++ [inc])[idx]? = some c := by rwa [List.getElem?_append_left hlt]
          have hold := hok_sub idx c hget0
          have hc_init : c ∈ init := List.mem_of_getElem? hget
          have hne_inc' : c ≠ inc' := by
            intro hci; subst hci
            have hend := linked_init_ended none (init.map Inc.toConn) inc.toConn
              (by simpa [List.map_append] using hlink) inc'.toConn (List.mem_map_of_mem hc_init)
            exact absurd hend (by rw [hnot_ended']; decide)
          have hprevRec : ∀ i donor close t received,
              (log ++ [HostEv.conn nm x])[i]? = some (HostEv.conn donor close) →
              close.ev = .entry (.wire (.closed t .handOff)) →
              (log ++ [HostEv.conn nm x])[i + 1]? = some (HostEv.conn nm received) →
              (subLog nm ((log ++ [HostEv.conn nm x]).take (i + 1))).length <
                init.foldl (fun a d => a + d.own.length) 0 → i + 1 < log.length := by
            intro i _ _ _ _ _ _ next earlier
            by_contra outside
            have bound := (List.getElem?_eq_some_iff.mp next).1
            simp only [List.length_append, List.length_singleton] at bound
            have boundary : i + 1 = log.length := by omega
            rw [boundary, List.take_left, htot, totalOwn_append, foldl_own_length_eq, Nat.zero_add] at earlier
            change totalOwn init + totalOwn [inc] < totalOwn init at earlier; omega
          obtain ⟨net, hnet, hevC, htr⟩ := hold
          have hts_new : TimestampOfferOkWith (hostStaleOffer (log ++ [.conn nm x]) cs' nm c)
              c.agreed (entries c.log) c.start.isReopened := by
            have hts_old := htr.timestampOfferOk
            refine ⟨hts_old.1, fun i rx0 m0 hget0' hcond => ?_⟩
            have h2 := hts_old.2 i rx0 m0 hget0' hcond
            by_cases hdrop : isTwSynDrop c.agreed (proj ((entries c.log).take i)) rx0 = true
            · simp only [hdrop, ↓reduceIte] at h2 ⊢
              have hpr_ne : incPriorLens init c ≠ [] := incPriorLens_ne_nil_of_mem_local hc_init
              have hst_new : hostStaleOffer (log ++ [.conn nm x]) cs' nm c i ≠ [] := by
                unfold hostStaleOffer; rw [records, incPriorLens_append_singleton_local]
                simp only [hne_inc', ↓reduceIte, List.append_nil]
                intro hemp
                obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _ hpr_ne
                exact absurd (List.mem_map_of_mem (f := fun p => hostOfferAtOffset (log ++ [.conn nm x]) cs' nm p c i) hp0)
                  (by rw [hemp]; simp)
              cases hst' : hostStaleOffer (log ++ [.conn nm x]) cs' nm c i with
              | nil => exact absurd hst' hst_new
              | cons o₀ os₀ =>
                intro o ho
                have ho' : o ∈ hostStaleOffer (log ++ [.conn nm x]) cs' nm c i := by rw [hst']; exact ho
                unfold hostStaleOffer at ho'; rw [records, incPriorLens_append_singleton_local] at ho'
                simp only [hne_inc', ↓reduceIte, List.append_nil, List.mem_map] at ho'
                obtain ⟨prior, hpr, rfl⟩ := ho'
                have hlen_sub : (subLog nm log).length = (init ++ [inc]).foldl (fun a d => a + d.own.length) 0 := by
                  rw [foldl_own_length_eq, Nat.zero_add]; simpa using congrArg List.length hflat
                have hsum : (init ++ [inc]).foldl (fun a d => a + d.own.length) 0 =
                    init.foldl (fun a d => a + d.own.length) 0 + inc.own.length := by
                  rw [List.foldl_append]; simp
                have ho_eq : hostOfferAtOffset (log ++ [.conn nm x]) cs' nm prior c i =
                    hostOfferAtOffset log cs nm prior c i := by
                  refine hostOfferAtOffset_append_congr (fun ownEvIdx _ hev0 => ?_) prefixFrame
                  have hown_lt := evIdxOfEntry_lt_local c.own _ ownEvIdx hev0
                  have hlt_init := incPriorLens_mem_lt_total hpr hown_lt
                  rw [hlen_sub, hsum]; omega
                rw [ho_eq]
                have hpr_old : prior ∈ incPriorLens (cs nm) c := by
                  rw [hcs_nm, incPriorLens_append_singleton_local]; exact List.mem_append_left _ hpr
                have hst_old_ne : hostStaleOffer log cs nm c i ≠ [] := by
                  unfold hostStaleOffer; intro hemp
                  exact absurd (List.mem_map_of_mem (f := fun p => hostOfferAtOffset log cs nm p c i) hpr_old)
                    (by rw [hemp]; simp)
                cases hst_old : hostStaleOffer log cs nm c i with
                | nil => exact absurd hst_old hst_old_ne
                | cons _ _ => rw [hst_old] at h2; exact h2 _ (hst_old ▸ List.mem_map_of_mem hpr_old)
            · simpa [hdrop] using h2
          have hisn_new : IsnClockDrivenOkWith (hostHandedOff (log ++ [.conn nm x]) cs' nm c)
              (c.own.any Ev.isRebuilt) net (tcpLocalConfigOf (receiveBytes nm) (incMtu nm idx) key)
              c.agreed (entries c.log) c.start.isReopened := by
            intro hf
            have hold_false : hostHandedOff log cs nm c = false := by
              cases hh : hostHandedOff log cs nm c
              · rfl
              · exfalso
                obtain ⟨_, hall⟩ := hostHandedOff_eq_true_iff.mp hh
                have hpr_ne : incPriorLens (cs' nm) c ≠ [] := by
                  rw [records, incPriorLens_append_singleton_local]; simp only [hne_inc', ↓reduceIte, List.append_nil]
                  exact incPriorLens_ne_nil_of_mem_local hc_init
                have hf' : ¬ (incPriorLens (cs' nm) c ≠ [] ∧
                    ∀ prior ∈ incPriorLens (cs' nm) c, hostHandedOffAtOffset (log ++ [.conn nm x]) cs' nm prior c = true) :=
                  fun h => by rw [hostHandedOff_eq_true_iff.mpr h] at hf; cases hf
                have hex : ∃ prior ∈ incPriorLens (cs' nm) c,
                    hostHandedOffAtOffset (log ++ [.conn nm x]) cs' nm prior c = false := by
                  by_contra hno; push Not at hno
                  exact hf' ⟨hpr_ne, fun p hp => Bool.eq_true_of_not_eq_false (hno p hp)⟩
                obtain ⟨prior, hpr, hp_f⟩ := hex
                rw [records, incPriorLens_append_singleton_local] at hpr
                simp only [hne_inc', ↓reduceIte, List.append_nil] at hpr
                have h_eq := hostHandedOffAtOffset_init_congr (tail₁ := [inc]) (tail₂ := [inc'])
                  hcs_nm records hpr hprevRec (fun i n tag t _ => donorFrame i n tag t)
                  (fun hIdx hlt0 m hm => (prefixFrame hIdx hlt0 m hm).1)
                rw [h_eq] at hp_f
                have hpr_old : prior ∈ incPriorLens (cs nm) c := by
                  rw [hcs_nm, incPriorLens_append_singleton_local]; exact List.mem_append_left _ hpr
                exact absurd (hall prior hpr_old) (by rw [hp_f]; simp)
            exact htr.isnClockDrivenOk hold_false
          exact ⟨net, hnet, hevC, (htr.replace_timestampOfferOk hts_new).replace_isnClockDrivenOk hisn_new⟩
        · have heq : idx = init.length := by
            have hlen := (List.getElem?_eq_some_iff.mp hget).1
            simp only [List.length_append, List.length_singleton] at hlen; omega
          subst heq
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
          simp only [incMtu', and_self, ↓reduceIte]
          have appended : entries inc'.log = entries inc.log ++ [.received rx more] := by
            change entries (inc.carried ++ (inc.own ++ [x.ev])) = _
            rw [← List.append_assoc, entries_append_local]; rfl
          obtain ⟨net, pair, events, trace⟩ := hok
          refine ⟨net, pair, events, (trace.replace_timestampOfferOk ?_).replace_isnClockDrivenOk
            (fun _ ck => trace.isnClockDrivenOk rfl ck)⟩
          apply (timestampOfferOkWith_congr (s₁ := fun _ => []) fun i r more' atRx stale => ?_).mp
            trace.timestampOfferOk
          rw [appended] at atRx
          by_cases early : i < (entries inc.log).length
          · rw [List.getElem?_append_left early] at atRx
            exact (hent_ok _ (List.mem_of_getElem? atRx)).elim
          · have bound := (List.getElem?_eq_some_iff.mp atRx).1
            simp only [List.length_append, List.length_singleton] at bound
            have boundary : i = (entries inc.log).length := by omega
            change proj (entries inc.log) = [] at hproto
            rw [appended, boundary, List.take_left, hproto] at stale; cases stale
    · rcases List.mem_append.mp hn with hn_old | hn_new
      · have hfn : (fun idx => incMtu' n idx) = incMtu n := funext fun idx => by simp [incMtu', hne]
        change MtuRecReads (receiveBytes n) key (fun idx => incMtu' n idx) _ _ _ _
        rw [hfn]
        exact mtuRecReads_append_same (hrecs n hn_old) (subLog_snoc_ne (Ne.symm hne) log x)
          (otherRec n hne) (fun i donor y t _ hy hc => donorFrame i donor y t hy hc) prefixFrame
      · simp [names] at hn_new; exact absurd hn_new hne
  · intro i e hi
    by_cases hlt : i < log.length
    · rw [List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt), hevSame i hlt]
      exact hEv_pre i (hev_all i e hi)
    · have heq : i = log.length := by
        have hlen := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at hlen; omega
      subst heq
      rw [List.getElem?_append_right (Nat.le_refl _)] at hi
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      have hev' : EvOk (tcpNamedConfigOf receiveBytes (evMtu' log.length) key).host.mmsSAtOpen cs
          (log.take log.length) (.conn nm x)
          (tcpNamedConfigOf receiveBytes (evMtu' log.length) key).host.dropListenSynFin
          ((tcpCookieTags cookieKey).map fun tag =>
            ⟨tag, (tcpNamedConfigOf receiveBytes (evMtu' log.length) key).host.mmsR⟩) := by
        rwa [List.take_length]
      simpa only [List.take_length] using hEv_pre log.length hev'
  · refine ⟨?_, ?_⟩
    · intro i n y hi hpass j hji y' hj
      by_cases hilt : i < log.length
      · rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left (by omega)] at hj
        exact hopen_ok.1 i n y hi hpass j hji y' hj
      · have heq : i = log.length := by
          have hlen := (List.getElem?_eq_some_iff.mp hi).1
          simp only [List.length_append, List.length_singleton] at hlen; omega
        subst heq; rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, HostEv.conn.injEq] at hi
        obtain ⟨_, rfl⟩ := hi; obtain ⟨_, _, hcon⟩ := hpass; cases hcon
    · intro i t0 l la hi
      have hilt : i < log.length := by
        by_contra hge
        have hlen := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at hlen
        have heq : i = log.length := by omega
        subst heq; rw [List.getElem?_append_right (Nat.le_refl _)] at hi; simp at hi
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hilt)]
      obtain ⟨n, hn, c, evs, hcur, hend, hns, hnr, hdisj⟩ := hopen_ok.2 i t0 l la hi
      by_cases hnn : n = nm
      · subst n; rw [hcs_nm] at hcur
        let j := (subLog nm (log.take i)).length
        by_cases early : j < totalOwn init
        · rw [current_append_left init [inc] early] at hcur
          exact ⟨nm, hn, c, evs, by rw [records, current_append_left init [inc'] early]; exact hcur, hend, hns, hnr, hdisj⟩
        · have later : totalOwn init ≤ j := by omega
          have enough : j - totalOwn init ≤ inc.own.length := by
            have bound := hle_pre i; rw [totalOwn_append, totalOwn_cons, totalOwn_nil] at bound
            dsimp only [j]; omega
          rw [current_append_right init [inc] (by simp) later] at hcur
          simp only [current, Option.some.injEq, Prod.mk.injEq] at hcur
          obtain ⟨rfl, rfl⟩ := hcur
          have hevs : inc'.carried ++ inc'.own.take (j - totalOwn init) =
              inc.carried ++ inc.own.take (j - totalOwn init) := by
            simp [inc', List.take_append_of_le_length enough]
          have hp0 := listen_proto_take_nil inc hproto (j - totalOwn init)
          refine ⟨nm, hn, inc', inc.carried ++ inc.own.take (j - totalOwn init), ?_, ?_, ?_, ?_, ?_⟩
          · rw [records, current_append_right init [inc'] (by simp) later]; simp [current, hevs]
          · rw [hp0]; rfl
          · rw [hp0]; intro hc; cases hc
          · rw [hp0]; intro hc; cases hc
          · rcases hdisj with ⟨_, hlis, haw⟩ | ⟨hp, _⟩
            · exact Or.inl ⟨by rw [hp0]; rfl, hlis, haw⟩
            · rw [hp0] at hp; exact absurd rfl hp
      · exact ⟨n, hn, c, evs, by rw [otherRec n hnn]; exact hcur, hend, hns, hnr, hdisj⟩
  · intro i nm₁ nm₂ p hne hp1
    by_cases hle : i ≤ log.length
    · rw [List.take_append_of_le_length hle] at hp1 ⊢
      rw [hrec_pre i nm₁] at hp1; rw [hrec_pre i nm₂]
      exact huniq_all i nm₁ nm₂ p hne hp1
    · have hge : (log ++ [HostEv.conn nm x]).length ≤ i := by simp; omega
      rw [List.take_of_length_le hge] at hp1 ⊢
      have hr_nm : recordAt cs' (log ++ [.conn nm x]) nm = ⟨[pair'], []⟩ := by
        unfold recordAt stateOf
        rw [records, subLog_snoc_eq, List.length_append, List.length_singleton, htot]
        have hge' : totalOwn init ≤ totalOwn (init ++ [inc]) + 1 := by rw [totalOwn_append]; omega
        rw [current_append_right init [inc'] (by simp) hge']
        have hsub : totalOwn (init ++ [inc]) + 1 - totalOwn init = inc'.own.length := by
          rw [totalOwn_append, totalOwn_cons, totalOwn_nil]; simp [inc']; omega
        simp only [current, hsub, List.take_length]
        have hne_end : ended (proj (entries (inc'.carried ++ inc'.own))) = false := hnot_ended'
        have hp_ne : phase inc'.agreed (proj (entries (inc'.carried ++ inc'.own))) ≠ .start := by
          have hp' : proj (entries (inc'.carried ++ inc'.own)) = [.received rx] := by
            change proj (entries (inc.carried ++ (inc.own ++ [x.ev]))) = [.received rx]
            rw [← List.append_assoc, entries_append_local, TcpProtoSpec.SendStream.proj_append]
            change inc.proto ++ proj (entries [x.ev]) = [.received rx]
            rw [hproto]; rfl
          rw [hp']; exact hphase'
        simp [hne_end, hp_ne, inc']
      have hr_ne : ∀ n, n ≠ nm → recordAt cs' (log ++ [.conn nm x]) n = recordAt cs log n := fun n hnn => by
        simp [recordAt, otherRec n hnn, subLog_snoc_ne (Ne.symm hnn), awaitsAt_snoc_ne (Ne.symm hnn)]
      by_cases h1 : nm₁ = nm
      · subst nm₁; rw [hr_nm, List.mem_singleton] at hp1; subst hp1
        rw [hr_ne nm₂ (Ne.symm hne)]; exact huniq_tcb nm₂ (Ne.symm hne)
      · by_cases h2 : nm₂ = nm
        · subst nm₂; rw [hr_ne nm₁ h1] at hp1; rw [hr_nm]; intro hp2
          rw [List.mem_singleton] at hp2; subst hp2; exact huniq_tcb nm₁ h1 hp1
        · rw [hr_ne nm₁ h1] at hp1; rw [hr_ne nm₂ h2]
          simpa using huniq_all log.length nm₁ nm₂ p hne (by simpa using hp1)
  · intro i n y t0 l b r p hi hy hp nm' hne
    have hlt : i < log.length := by
      by_contra hge
      have hlen := (List.getElem?_eq_some_iff.mp hi).1
      simp only [List.length_append, List.length_singleton] at hlen
      have heq : i = log.length := by omega
      subst heq; rw [List.getElem?_append_right (Nat.le_refl _)] at hi
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, HostEv.conn.injEq] at hi
      obtain ⟨_, rfl⟩ := hi; cases hy
    rw [List.getElem?_append_left hlt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hp ⊢
    rw [hrec_pre i nm']
    have hp' : y.pair = some p ∨ ∃ c, incAt (cs n) (subLog n (log.take i)).length = some c ∧ c.pair = p := by
      rcases hp with h | ⟨c, hc, hcp⟩
      · exact Or.inl h
      · by_cases hnn : n = nm
        · subst n
          have before := TcpLayerTopHandshakeListenSynTrace.entry_before_last_listen hflat hent_ok hi hy
            (by simp [ListenEntryOk, UserCall.isSetting])
          rw [records, incAt_append_left init [inc'] before] at hc
          exact Or.inr ⟨c, by rwa [hcs_nm, incAt_append_left init [inc] before], hcp⟩
        · exact Or.inr ⟨c, by rw [otherRec n hnn] at hc; exact hc, hcp⟩
    exact hact_all i n y t0 l b r p hi hy hp' nm' hne
  · intro n hn idx c hget hend hns
    rw [TcpLayerTopHandshakeHostSpecs.names_append] at hn
    by_cases hnn : n = nm
    · subst n; rw [records] at hget ⊢
      have hlt : idx < init.length := by
        by_contra hge
        have hlen := (List.getElem?_eq_some_iff.mp hget).1
        simp only [List.length_append, List.length_singleton] at hlen
        have heq : idx = init.length := by omega
        subst heq; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        rw [hnot_ended'] at hend; cases hend
      rw [List.getElem?_append_left hlt] at hget
      obtain ⟨d, hd, hds⟩ := hto_listen nm hmem idx c (by rwa [hcs_nm, List.getElem?_append_left hlt]) hend hns
      by_cases hlt1 : idx + 1 < init.length
      · rw [hcs_nm, List.getElem?_append_left hlt1] at hd
        exact ⟨d, by rwa [List.getElem?_append_left hlt1], hds⟩
      · have heq : idx + 1 = init.length := by
          have hlen := (List.getElem?_eq_some_iff.mp hd).1
          rw [hcs_nm, List.length_append, List.length_singleton] at hlen; omega
        rw [hcs_nm, heq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at hd; subst hd
        exact ⟨inc', by rw [heq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl, hds⟩
    · have hn0 : n ∈ names log := by
        rcases List.mem_append.mp hn with h | h
        · exact h
        · simp [names] at h; exact absurd h hnn
      rw [otherRec n hnn] at hget ⊢
      exact hto_listen n hn0 idx c hget hend hns
  · rw [List.pairwise_append]
    exact ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => by
      rw [List.mem_singleton] at hb; subst hb
      have htb' : tb = rx.t := by simpa [HostEv.time, Ev.time, Entry.time, Event.time] using htb.symm
      subst htb'; exact htime a ha ta hta⟩

end TcpDeviceMtu
