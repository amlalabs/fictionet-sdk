import TcpSegment
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynShiftOn
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.EndpointTraceUntimedAndNoPendingSnocListenSyn
import TcpLayer.Lemmas.Frame.ToListen
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Cookie.NoRebuilt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeTrace
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeListenSynTrace

open TcpLayerScoreboard (ok_inj bind_ok_inv)
open TcpLayerTopFrameToListen (handOffsOk_append_non_handoff)
open TcpLayerTopRecoverable (subLog_getElem_of_conn)
open TcpLayerTopTimersTickReads (entry_mem_entries)

/-- Changing the listener's pair at SYN acceptance preserves every prior host read. -/
theorem stateOf_snoc_listen_le {M : Type} {bound : conn.Bound} (init : List (Inc M)) (inc : Inc M)
    (pair' : Lookup.Pair AddressesRoutes.Address) (agreed' : Agreed) (ev : Ev M)
    (hproto : inc.proto = [])
    (hent_ok : ∀ e ∈ entries inc.log, ListenEntryOk bound e)
    {k : Nat} (hk : k ≤ totalOwn (init ++ [inc]))
    (aw : Option (Lookup.Awaits AddressesRoutes.Address)) :
    stateOf (init ++ [{ inc with pair := pair', agreed := agreed', own := inc.own ++ [ev] }]) k aw =
      stateOf (init ++ [inc]) k aw := by
  let inc' : Inc M := { inc with pair := pair', agreed := agreed', own := inc.own ++ [ev] }
  by_cases hlt : k < totalOwn init
  · unfold stateOf
    rw [current_append_left init [inc'] hlt, current_append_left init [inc] hlt]
  · have hge : totalOwn init ≤ k := by omega
    have hkle : k - totalOwn init ≤ inc.own.length := by
      rw [totalOwn_append, totalOwn_cons, totalOwn_nil] at hk; omega
    unfold stateOf
    rw [current_append_right init [inc'] (by simp) hge, current_append_right init [inc] (by simp) hge]
    simp only [current, inc', List.take_append_of_le_length hkle]
    have hp0 := listen_proto_take_nil inc hproto (k - totalOwn init)
    have hno_act : activeOpen (inc.carried ++ inc.own.take (k - totalOwn init)) = false := by
      apply openedActively_false_of_listenClean (bound := bound)
      intro e he
      apply hent_ok e
      have hsub : entries (inc.carried ++ inc.own.take (k - totalOwn init)) ⊆ entries inc.log := by
        intro x hx
        unfold Conn.log
        rw [entries_append_ev, List.mem_append] at hx ⊢
        rcases hx with h1 | h2
        · exact Or.inl h1
        · right
          have hsp : inc.own = inc.own.take (k - totalOwn init) ++ inc.own.drop (k - totalOwn init) :=
            (List.take_append_drop _ _).symm
          rw [hsp, entries_append_ev]; exact List.mem_append_left _ h2
      exact hsub he
    rw [hp0]
    simp [ended, phase, withPrefix, withPrefixAux, established, peerSyn, ourSyns, ourFinSeq, rxs, txs, hno_act]

/-- A tag at or beyond the last incarnation's offset reads its own events. -/
private theorem lastOwnEvent_of_subLog {M : Type} {log : List (HostEv M)} {nm k : Nat}
    {init : List (Inc M)} {inc : Inc M} {tag : Tagged M}
    (events : (subLog nm log).map Tagged.ev = ((init ++ [inc]).map fun c => c.own).flatten)
    (atTag : (subLog nm log)[k]? = some tag) (after : totalOwn init ≤ k) :
    tag.ev ∈ inc.own := by
  have appended : (subLog nm log).map Tagged.ev = (init.map fun c => c.own).flatten ++ inc.own := by
    simpa [List.map_append, List.flatten_append] using events
  have atEvent : ((subLog nm log).map Tagged.ev)[k]? = some tag.ev := by
    rw [List.getElem?_map, atTag]
    rfl
  rw [appended, List.getElem?_append_right (by simpa [totalOwn] using after)] at atEvent
  exact List.mem_of_getElem? atEvent

/-- A host event disallowed on the last listener incarnation belongs to an
earlier incarnation of the same record. -/
theorem entry_before_last_listen {M : Type} {log : List (HostEv M)} {nm i : Nat}
    {init : List (Inc M)} {inc : Inc M} {tag : Tagged M} {entry : Entry M} {bound : conn.Bound}
    (events : (subLog nm log).map Tagged.ev = ((init ++ [inc]).map fun c => c.own).flatten)
    (listen : ∀ e ∈ entries inc.log, ListenEntryOk bound e)
    (atTag : log[i]? = some (.conn nm tag)) (tagged : tag.ev = .entry entry)
    (disallowed : ¬ ListenEntryOk bound entry) :
    (subLog nm (log.take i)).length < totalOwn init := by
  by_contra late
  have own := lastOwnEvent_of_subLog events (subLog_getElem_of_conn atTag) (Nat.le_of_not_lt late)
  exact disallowed (listen entry (entry_mem_entries (List.mem_append_right inc.carried (tagged ▸ own))))

theorem hostReads_snoc_listen_syn {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hreads : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (nm : Nat) (bound : conn.Bound)
    (pair' : Lookup.Pair AddressesRoutes.Address) (agreed' : Agreed)
    (rx : Rx) (more : RecvMore) (init : List (Inc Msg)) (inc : Inc Msg)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [inc])
    (hproto : inc.proto = [])
    (hno_addr : ∀ e ∈ inc.own, e.addressed = false ∧ e.ends = none)
    (hent_ok : ∀ e ∈ entries inc.log, ListenEntryOk bound e)
    (hpair_none : ∀ y ∈ (subLog nm log).drop ((subLog nm log).length - inc.own.length), y.pair = none)
    (hnot_ended' : ended (({ inc with
      pair := pair', agreed := agreed', own := inc.own ++ [.entry (.received rx more)] } : Inc Msg).proto) = false)
    (htag : TagOk pair' (⟨some pair', none, .entry (.received rx more)⟩ : Tagged Msg))
    (hok : ({ inc with
      pair := pair', agreed := agreed', own := inc.own ++ [.entry (.received rx more)] } : Inc Msg).Ok
        (ownConfig cfgOf nm) secret tolPpm cfg)
    (handoffs : let inc' : Inc Msg := { inc with
      pair := pair', agreed := agreed', own := inc.own ++ [.entry (.received rx more)] }
      let records := fun n => if n = nm then init ++ [inc'] else cs n
      HandOffsOk log records →
        HandOffsOk (log ++ [.conn nm ⟨some pair', none, .entry (.received rx more)⟩]) records)
    (hev : EvOk (cfgOf secret).host.mmsSAtOpen cs log (.conn nm ⟨some pair', none, .entry (.received rx more)⟩) (cfgOf secret).host.dropListenSynFin)
    (htime : ∀ a ∈ log, ∀ ta, a.time = some ta → ta ≤ rx.t)
    (huniq_tcb : ∀ nm', nm' ≠ nm → pair' ∉ (recordAt cs log nm').tcbs) :
    HostReads cfgOf secret tolPpm cfg (log ++ [.conn nm ⟨some pair', none, .entry (.received rx more)⟩])
      (fun n => if n = nm then init ++ [{ inc with
        pair := pair', agreed := agreed', own := inc.own ++ [.entry (.received rx more)] }] else cs n) cookies := by
  obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, hto_listen, hpw, oldHandoffs, oldCookies⟩ := hreads
  let x : Tagged Msg := ⟨some pair', none, .entry (.received rx more)⟩
  let inc' : Inc Msg := { inc with pair := pair', agreed := agreed', own := inc.own ++ [x.ev] }
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc'] else cs n
  have hrec_nm := hrecs nm hmem
  rw [hcs_nm] at hrec_nm
  have hfl : inc.start = .fresh ∨ inc.start = .listen := inc_start_fresh_or_listen hrec_nm hproto
  obtain ⟨hfirst, hlink, hplink, hreop, _, hflat, hpw_sub, htag_sub, hok_sub⟩ := hrec_nm
  have htot : (subLog nm log).length = totalOwn (init ++ [inc]) := by
    have hlen := congrArg List.length hflat
    simpa [totalOwn] using hlen
  have hrec_pre : ∀ k n, recordAt cs' (log.take k) n = recordAt cs (log.take k) n := by
    intro k n
    unfold recordAt
    by_cases hn : n = nm
    · subst n
      simp only [cs', ↓reduceIte, hcs_nm]
      have hle : (subLog nm (log.take k)).length ≤ totalOwn (init ++ [inc]) := by
        rw [← htot]; exact subLog_length_take_le nm log k
      exact stateOf_snoc_listen_le init inc pair' agreed' x.ev hproto hent_ok hle (awaitsAt nm (log.take k))
    · simp [cs', hn]
  have hle_pre (k : Nat) : (subLog nm (log.take k)).length ≤ totalOwn (init ++ [inc]) := by
    rw [← htot]
    exact subLog_length_take_le nm log k
  have hts_pre (k n : Nat) : tsForNewAt cs (log.take k) n = tsForNewAt cs' (log.take k) n := by
    unfold tsForNewAt
    by_cases hn : n = nm
    · subst n
      simp only [cs', ↓reduceIte, hcs_nm]
      let j := (subLog nm (log.take k)).length
      by_cases early : j < totalOwn init
      · rw [current_append_left init [inc] early, current_append_left init [inc'] early]
      · have later : totalOwn init ≤ j := by omega
        have enough : j - totalOwn init ≤ inc.own.length := by
          have bound := hle_pre k
          rw [totalOwn_append, totalOwn_cons, totalOwn_nil] at bound
          dsimp only [j]
          omega
        rw [current_append_right init [inc] (by simp) later,
          current_append_right init [inc'] (by simp) later]
        simp [current, inc', List.take_append_of_le_length enough, timestampOfferNow]
    · simp [cs', hn]
  have hhard_pre (k n t : Nat) (passive : Bool)
      (old : HardIcmpCloseOk cs (log.take k) n t passive) :
      HardIcmpCloseOk cs' (log.take k) n t passive := by
    obtain ⟨tag, error, c, es, last, tagEq, readCurrent, tcp, quote, hard, code, inflight, opened, close⟩ := old
    refine ⟨tag, error, c, es, last, tagEq, ?_, tcp, quote, hard, code, inflight, opened, close⟩
    by_cases hn : n = nm
    · subst n
      simp only [cs', ↓reduceIte]
      rw [hcs_nm] at readCurrent
      let j := (subLog nm (log.take k)).length
      by_cases early : j < totalOwn init
      · rw [current_append_left init [inc'] early]
        rwa [current_append_left init [inc] early] at readCurrent
      · have later : totalOwn init ≤ j := by omega
        rw [current_append_right init [inc] (by simp) later] at readCurrent
        simp only [current, Option.some.injEq, Prod.mk.injEq] at readCurrent
        obtain ⟨rfl, rfl⟩ := readCurrent
        rw [listen_proto_take_nil inc hproto] at inflight
        simp [IcmpError.seqInFlight, sndState, withPrefix, withPrefixAux, SndState.init] at inflight
    · simpa [cs', hn] using readCurrent
  have hkept_pre (k : Nat) : kept cs (log.take k) = kept cs' (log.take k) := by
    unfold kept
    apply List.flatMap_congr
    intro n _
    unfold keptAt
    by_cases hn : n = nm
    · subst n
      simp only [cs', ↓reduceIte, hcs_nm]
      by_cases early : (subLog nm (log.take k)).length < totalOwn init
      · rw [current_append_left init [inc] early, current_append_left init [inc'] early]
      · have later : totalOwn init ≤ (subLog nm (log.take k)).length := by omega
        have enough : (subLog nm (log.take k)).length - totalOwn init ≤ inc.own.length := by
          have bound := hle_pre k
          rw [totalOwn_append, totalOwn_cons, totalOwn_nil] at bound
          omega
        rw [current_append_right init [inc] (by simp) later,
          current_append_right init [inc'] (by simp) later]
        have sameLog : inc'.carried ++ inc'.own.take ((subLog nm (log.take k)).length - totalOwn init) =
            inc.carried ++ inc.own.take ((subLog nm (log.take k)).length - totalOwn init) := by
          simp [inc', List.take_append_of_le_length enough]
        simp only [current, sameLog]
        have e0 := listen_proto_take_nil inc hproto ((subLog nm (log.take k)).length - totalOwn init)
        cases awaitsAt nm (log.take k) with
        | none => rfl
        | some w =>
          dsimp only
          rw [e0]
          have start (a : Agreed) : phase a [] = .start := rfl
          simp [start]
    · simp [cs', hn]
  have hEv_pre (k : Nat) {e : HostEv Msg} {d : Bool} {ck : Option Cookie.Keyed} :
      EvOk (cfgOf secret).host.mmsSAtOpen cs (log.take k) e d ck → EvOk (cfgOf secret).host.mmsSAtOpen cs' (log.take k) e d ck :=
    evOk_congr_listen (fun n => (hrec_pre k n).symm) (hts_pre k) (hhard_pre k) (hkept_pre k)
  have donorFrame : ∀ i n tag t, log[i]? = some (.conn n tag) →
      tag.ev = .entry (.wire (.closed t .handOff)) →
      (current (cs' n) (subLog n (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)) =
      (current (cs n) (subLog n (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)) := by
    intro i n tag t atTag closes
    by_cases same : n = nm
    · subst n
      have before := entry_before_last_listen hflat hent_ok atTag closes id
      simp only [cs', ↓reduceIte, hcs_nm,
        current_append_left init [inc'] before, current_append_left init [inc] before]
    · simp [cs', same]
  have prefixFrame : ∀ i < log.length, ∀ n ∈ names (log.take i),
      (recordAt cs' (log.take i) n).listening = (recordAt cs (log.take i) n).listening ∧
      tsForNewAt cs' (log.take i) n = tsForNewAt cs (log.take i) n :=
    fun i _ n _ => ⟨congrArg (·.listening) (hrec_pre i n), (hts_pre i n).symm⟩
  have records : cs' nm = init ++ [inc'] := ite_eq_left rfl
  have contextual : inc'.Ok (ownConfig cfgOf nm) secret tolPpm cfg
      (hostStaleOffer (log ++ [.conn nm x]) cs' nm inc')
      (hostHandedOff (log ++ [.conn nm x]) cs' nm inc') := by
    have appended : entries inc'.log = entries inc.log ++ [.received rx more] := by
      change entries (inc.carried ++ (inc.own ++ [x.ev])) = _
      rw [← List.append_assoc, entries_append_ev]
      rfl
    obtain ⟨net, pair, events, trace⟩ := hok
    refine ⟨net, pair, events, (trace.replace_timestampOfferOk ?_).replace_isnClockDrivenOk
      (fun _ ck => trace.isnClockDrivenOk rfl ck)⟩
    apply (timestampOfferOkWith_congr (s₁ := fun _ => []) (fun i r more' atRx stale => ?_)).mp
      trace.timestampOfferOk
    rw [appended] at atRx
    by_cases early : i < (entries inc.log).length
    · rw [List.getElem?_append_left early] at atRx
      exact (hent_ok _ (List.mem_of_getElem? atRx)).elim
    · have bound := (List.getElem?_eq_some_iff.mp atRx).1
      simp only [List.length_append, List.length_singleton] at bound
      have boundary : i = (entries inc.log).length := by omega
      change proj (entries inc.log) = [] at hproto
      rw [appended, boundary, List.take_left, hproto] at stale
      cases stale
  have nextOk := recReads_extendLast_preserve_init (suf := [HostEv.conn nm x]) hcs_nm records
    (by rwa [hcs_nm]) (by rwa [hcs_nm]) contextual
    (fun i _ _ _ _ _ _ next earlier => by
      by_contra outside
      have bound := (List.getElem?_eq_some_iff.mp next).1
      simp only [List.length_append, List.length_singleton] at bound
      have boundary : i + 1 = log.length := by omega
      rw [boundary, List.take_left, htot, totalOwn_append, foldl_own_length_eq, Nat.zero_add] at earlier
      change totalOwn init + totalOwn [inc] < totalOwn init at earlier
      omega)
    (fun i n tag t _ => donorFrame i n tag t) prefixFrame
  rw [records] at nextOk
  have frameHandoffs : HandOffsOk log cs' := by
    apply (show HandOffsOk (log ++ []) cs' → HandOffsOk log cs' by
      rw [List.append_nil]
      exact id)
    refine handOffsOk_append_non_handoff (M := []) oldHandoffs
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
      rw [oldCurrent] at reading
      obtain ⟨rfl, rfl⟩ := Option.some.inj reading
      obtain ⟨other, otherTag, _, _, _, otherRead, _, _, _, _, floor⟩ := rest hasNext
      obtain ⟨rfl, rfl⟩ := HostEv.conn.inj (Option.some.inj (atRx.symm.trans otherRead))
      apply floor c _ iss issued
      by_cases equal : recipient = nm
      · subst recipient
        have before := entry_before_last_listen hflat hent_ok atRx receives id
        rw [records, incAt_append_left init [inc'] before] at readIss
        rwa [hcs_nm, incAt_append_left init [inc] before]
      · simpa [cs', equal] using readIss
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, handoffs frameHandoffs,
    TcpLayerCookie.cookieOpensOk_snoc oldCookies (fun i _ n _ => hrec_pre i n) (fun _ _ _ same h => by cases same; cases h)⟩
  -- 1. RecReads
  · intro n hn
    rw [TcpLayerTopHandshakeHostSpecs.names_append] at hn
    by_cases hne : n = nm
    · subst n
      simp only [cs', ↓reduceIte]
      rw [subLog_snoc_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
        exact linked_congr_last_listen none (init.map Inc.toConn) inc.toConn inc'.toConn rfl rfl hfl hlink
      · exact pairsLinked_congr_last_listen init inc inc' (hfl.symm) (by simp [inc']) hplink
      · exact incReopens_congr_last_listen init inc inc' hfl rfl hreop
      · intro c hc
        rw [List.getLast?_append_of_ne_nil _ (by simp)] at hc
        simp only [List.getLast?_singleton, Option.some.injEq] at hc
        subst hc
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
          · rw [incAt_append_left init [inc'] hki]
            rw [incAt_append_left init [inc] hki] at hc
            exact ⟨c, hc, ht⟩
          · have hge : totalOwn init ≤ k := by omega
            rw [incAt_append_right init [inc'] hge]
            rw [incAt_append_right init [inc] hge] at hc
            have hlt_own : k - totalOwn init < inc.own.length := by
              rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil] at hlt; omega
            simp only [incAt, hlt_own, ↓reduceIte, Option.some.injEq] at hc
            subst hc
            have hlt_own' : k - totalOwn init < inc'.own.length := by simp [inc']; omega
            refine ⟨inc', by simp [incAt, hlt_own'], ?_⟩
            -- `y` belongs to `inc.own`, so `y.pair = none`, `y.ev.addressed = false`, `y.ev.ends = none`,
            -- and `y.ev.openCall` is either `none` or `some (.openPassive _)` (independent of `pair`)!
            have hsub_tot : (subLog nm log).length - inc.own.length = totalOwn init := by
              rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
            have hy_drop : y ∈ (subLog nm log).drop ((subLog nm log).length - inc.own.length) := by
              rw [hsub_tot]
              have hk' : k - totalOwn init < ((subLog nm log).drop (totalOwn init)).length := by
                simp; omega
              have hget : ((subLog nm log).drop (totalOwn init))[k - totalOwn init]? = some y := by
                rw [List.getElem?_drop, Nat.add_sub_of_le hge]; exact hk
              exact List.mem_of_getElem? hget
            have hyp : y.pair = none := hpair_none y hy_drop
            have hy_ev_mem := lastOwnEvent_of_subLog hflat hk hge
            have hy_log : y.ev ∈ inc.log := List.mem_append_right _ hy_ev_mem
            obtain ⟨haddr_f, hends_n⟩ := hno_addr y.ev hy_ev_mem
            refine ⟨(fun q hq => by rw [hyp] at hq; cases hq),
              (fun ha => by rw [haddr_f] at ha; cases ha),
              (fun lp rp la he => by rw [hends_n] at he; cases he), ?_⟩
            have hop := ht.2.2.2
            cases hye : y.ev with
            | entry ent =>
              have hent_m : ent ∈ entries inc.log :=
                entry_mem_entries (by rwa [hye] at hy_log)
              have hok_e := hent_ok ent hent_m
              cases ent with
              | user t0 uc =>
                cases uc <;> simp [ListenEntryOk, UserCall.isSetting] at hok_e
                all_goals (cases hyo : y.opens with
                  | none => simp [hyo, hye, Ev.openCall, OpensOk] at hop ⊢
                  | some op => cases op <;> (simp [hyo, hye, Ev.openCall, OpensOk] at hop ⊢; try exact hop))
              | refused t0 uc ec =>
                cases uc <;> simp [ListenEntryOk, UserCall.isSetting] at hok_e
                all_goals (cases hyo : y.opens with
                  | none => simp [hyo, hye, Ev.openCall, OpensOk] at hop ⊢
                  | some op => cases op <;> (simp [hyo, hye, Ev.openCall, OpensOk] at hop ⊢; try exact hop))
              | _ => simp [ListenEntryOk, UserCall.isSetting] at hok_e
            | _ =>
              cases hyo : y.opens with
              | none => simp [hyo, hye, Ev.openCall, OpensOk] at hop ⊢
              | some op => cases op <;> simp [hyo, hye, Ev.openCall, OpensOk] at hop ⊢
        · have heq : k = (subLog nm log).length := by
            have hlen := (List.getElem?_eq_some_iff.mp hk).1
            simp only [List.length_append, List.length_singleton] at hlen; omega
          subst heq
          rw [List.getElem?_append_right (Nat.le_refl _)] at hk
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          have hge : totalOwn init ≤ (subLog nm log).length := by
            rw [htot, totalOwn_append]; omega
          rw [incAt_append_right init [inc'] hge]
          have hsub_eq : (subLog nm log).length - totalOwn init = inc.own.length := by
            rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
          have hlt_own' : (subLog nm log).length - totalOwn init < inc'.own.length := by
            simp [inc', hsub_eq]
          exact ⟨inc', by simp [incAt, hlt_own'], htag⟩
      · exact nextOk
    · have named : n ∈ names log := by
        rcases List.mem_append.mp hn with old | added
        · exact old
        · simp only [names, List.mem_singleton] at added
          exact (hne added).elim
      exact TcpLayerTopFrameToListen.recReads_append_same (hrecs n named)
        (subLog_snoc_ne (Ne.symm hne) log x) (ite_eq_right hne)
        (fun i n tag t _ => donorFrame i n tag t) prefixFrame
  -- 2. EvOk
  · intro i e hi
    by_cases hlt : i < log.length
    · rw [List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      exact hEv_pre i (hev_all i e hi)
    · have heq : i = log.length := by
        have hlen := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at hlen; omega
      subst heq
      rw [List.getElem?_append_right (Nat.le_refl _)] at hi
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      have old : EvOk (cfgOf secret).host.mmsSAtOpen cs (log.take log.length) (.conn nm x) (cfgOf secret).host.dropListenSynFin := by
        simpa only [List.take_length, x] using hev
      have this := hEv_pre log.length old
      simp only [List.take_length] at this ⊢
      exact this
  -- 3. IncHostOpenOk
  · refine ⟨?_, ?_⟩
    · intro i n y hi hpass j hji y' hj
      by_cases hilt : i < log.length
      · rw [List.getElem?_append_left hilt] at hi
        rw [List.getElem?_append_left (by omega)] at hj
        exact hopen_ok.1 i n y hi hpass j hji y' hj
      · have heq : i = log.length := by
          have hlen := (List.getElem?_eq_some_iff.mp hi).1
          simp only [List.length_append, List.length_singleton] at hlen; omega
        subst heq
        rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq,
          HostEv.conn.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        rcases hpass with ⟨_, _, heq⟩; cases heq
    · intro i t0 l la hi
      have hilt : i < log.length := by
        by_contra hge
        have hlen := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at hlen
        have heq : i = log.length := by omega
        subst heq
        rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp at hi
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
          exact ⟨nm, hn, c, evs,
            by simp only [cs', ↓reduceIte]; rw [current_append_left init [inc'] hlt_init]; exact hcur,
            hend, hns, hnr, hdisj⟩
        · have hge_init : totalOwn init ≤ (subLog nm (log.take i)).length := by omega
          have hkle : (subLog nm (log.take i)).length - totalOwn init ≤ inc.own.length := by
            rw [totalOwn_append, totalOwn_cons, totalOwn_nil] at hle; omega
          rw [current_append_right init [inc] (by simp) hge_init] at hcur
          simp only [current, Option.some.injEq, Prod.mk.injEq] at hcur
          obtain ⟨rfl, rfl⟩ := hcur
          have hcur' : current (init ++ [inc']) (subLog nm (log.take i)).length =
              some (inc', inc.carried ++ inc.own.take ((subLog nm (log.take i)).length - totalOwn init)) := by
            rw [current_append_right init [inc'] (by simp) hge_init]
            simp [current, inc', List.take_append_of_le_length hkle]
          have hp0 : proj (entries (inc.carried ++ inc.own.take ((subLog nm (log.take i)).length - totalOwn init))) = [] := by
            have h1 : proj (entries inc.carried) = [] ∧ proj (entries inc.own) = [] := by
              unfold Conn.proto Conn.log at hproto
              rw [entries_append_ev, proj_append_entry, List.append_eq_nil_iff] at hproto
              exact hproto
            rw [entries_append_ev, proj_append_entry, h1.1, proj_entries_take_nil h1.2]
            rfl
          have hph0 : phase agreed' [] = .start := rfl
          have hph_old : phase inc.agreed [] = .start := rfl
          refine ⟨nm, hn, inc', _, by simp only [cs', ↓reduceIte]; exact hcur',
            hend, by rw [hp0, hph0]; decide, by rw [hp0, hph0]; decide, ?_⟩
          rw [hp0, hph_old] at hdisj
          rcases hdisj with h1 | h2
          · exact Or.inl (by rw [hp0, hph0]; exact h1)
          · exact absurd rfl h2.1
      · exact ⟨n, hn, c, evs, by simpa [cs', hne] using hcur, hend, hns, hnr, hdisj⟩
  -- 4. unique_tcb
  · intro i nm₁ nm₂ p hne hp1
    by_cases hle : i ≤ log.length
    · rw [List.take_append_of_le_length hle] at hp1 ⊢
      rw [hrec_pre i nm₁] at hp1
      rw [hrec_pre i nm₂]
      exact huniq_all i nm₁ nm₂ p hne hp1
    · have hge : (log ++ [HostEv.conn nm x]).length ≤ i := by simp; omega
      rw [List.take_of_length_le hge] at hp1 ⊢
      have hrec_nm_new : (recordAt cs' (log ++ [.conn nm x]) nm).tcbs ⊆ [pair'] := by
        intro q hq
        unfold recordAt stateOf at hq
        simp only [cs', ↓reduceIte, subLog_snoc_eq, List.length_append, List.length_singleton] at hq
        have hlen' : (subLog nm log).length + 1 = totalOwn (init ++ [inc']) := by
          rw [htot, totalOwn_append, totalOwn_append, totalOwn_cons, totalOwn_cons, totalOwn_nil]
          simp [inc']; omega
        have hcur_end : current (init ++ [inc']) (totalOwn (init ++ [inc'])) = some (inc', inc'.log) := by
          rw [totalOwn_append, current_append_right init [inc'] (by simp) (Nat.le_add_right _ _)]
          simp [totalOwn, current, List.take_length, Conn.log]
        rw [hlen', hcur_end] at hq
        dsimp only at hq
        split at hq
        · cases hq
        · split at hq
          · split at hq
            · cases haw : awaitsAt nm (log ++ [.conn nm x]) <;> simp [haw] at hq
            · split at hq
              · simpa [inc'] using hq
              · simp at hq
          · simpa [inc'] using hq
      by_cases h1 : nm₁ = nm
      · subst nm₁
        have hne2 : nm₂ ≠ nm := Ne.symm hne
        have hp_eq : p = pair' := List.mem_singleton.mp (hrec_nm_new hp1)
        subst hp_eq
        have hr2 : recordAt cs' (log ++ [.conn nm x]) nm₂ = recordAt cs log nm₂ := by
          simp [recordAt, cs', hne2, subLog_snoc_ne (Ne.symm hne2), awaitsAt_snoc_ne (Ne.symm hne2)]
        rw [hr2]
        exact huniq_tcb nm₂ hne2
      · by_cases h2 : nm₂ = nm
        · subst nm₂
          have hr1 : recordAt cs' (log ++ [.conn nm x]) nm₁ = recordAt cs log nm₁ := by
            simp [recordAt, cs', h1, subLog_snoc_ne (Ne.symm h1), awaitsAt_snoc_ne (Ne.symm h1)]
          rw [hr1] at hp1
          intro hp2
          have hp_eq : p = pair' := List.mem_singleton.mp (hrec_nm_new hp2)
          subst hp_eq
          exact huniq_tcb nm₁ h1 hp1
        · have hr1 : recordAt cs' (log ++ [.conn nm x]) nm₁ = recordAt cs log nm₁ := by
            simp [recordAt, cs', h1, subLog_snoc_ne (Ne.symm h1), awaitsAt_snoc_ne (Ne.symm h1)]
          have hr2 : recordAt cs' (log ++ [.conn nm x]) nm₂ = recordAt cs log nm₂ := by
            simp [recordAt, cs', h2, subLog_snoc_ne (Ne.symm h2), awaitsAt_snoc_ne (Ne.symm h2)]
          rw [hr1] at hp1; rw [hr2]
          have := huniq_all log.length nm₁ nm₂ p hne
          simpa using this (by simpa using hp1)
  -- 5. active open collision freedom
  · intro i n y t0 l b r p hi hy hp nm' hne
    by_cases hlt : i < log.length
    · rw [List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hp ⊢
      rw [hrec_pre i nm']
      have hp' : y.pair = some p ∨ ∃ c, incAt (cs n) (subLog n (log.take i)).length = some c ∧ c.pair = p := by
        rcases hp with hx | ⟨c, hc, hcp⟩
        · exact Or.inl hx
        · right
          by_cases hn : n = nm
          · subst n
            simp only [cs', ↓reduceIte] at hc
            rw [hcs_nm]
            by_cases hki : (subLog nm (log.take i)).length < totalOwn init
            · rw [incAt_append_left init [inc'] hki] at hc
              rw [incAt_append_left init [inc] hki]
              exact ⟨c, hc, hcp⟩
            · exact (hki (entry_before_last_listen hflat hent_ok hi hy
                (by simp [ListenEntryOk, UserCall.isSetting]))).elim
          · simp only [cs', hn, ↓reduceIte] at hc
            exact ⟨c, hc, hcp⟩
      exact hact_all i n y t0 l b r p hi hy hp' nm' hne
    · have heq : i = log.length := by
        have hlen := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at hlen; omega
      subst heq
      rw [List.getElem?_append_right (Nat.le_refl _)] at hi
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, HostEv.conn.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      simp [x] at hy
  -- The extended log has not ended; every other record keeps its logs.
  · refine TcpLayerTopFrameToListen.toListenOk_snoc_conn hto_listen x
      (fun n hn => by simp only [hn, ↓reduceIte]) ?_
    simp only [↓reduceIte]
    exact TcpLayerTopFrameToListen.listenNext_snoc
      (TcpLayerTopFrameToListen.listenNext_of_last hto_listen hmem hcs_nm) rfl
      (fun ended => absurd (hnot_ended'.symm.trans ended) Bool.false_ne_true)
  -- Pairwise timestamps
  · rw [List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩
    rw [List.mem_singleton] at hb; subst hb
    have htb' : tb = rx.t := by simpa [HostEv.time, x, Ev.time, Entry.time, Event.time] using htb.symm
    subst htb'
    exact htime a ha ta hta

end TcpLayerTopHandshakeListenSynTrace
