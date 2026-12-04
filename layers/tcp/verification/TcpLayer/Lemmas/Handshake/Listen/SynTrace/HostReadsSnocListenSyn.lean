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

def ListenClean (l : List (CallsEv Msg)) (nm : Nat) (bound : conn.Bound) (inc : Inc Msg) : Prop :=
  inc.proto = [] ∧
  (∀ e ∈ inc.own, e.addressed = false ∧ e.ends = none) ∧
  (∀ e ∈ entries inc.log, ListenEntryOk bound e) ∧
  (∀ x ∈ (subLog nm (toHostLog l)).drop ((subLog nm (toHostLog l)).length - inc.own.length),
    x.pair = none)

private theorem stateOf_snoc_listen_le {M : Type} {bound : conn.Bound} (init : List (Inc M)) (inc : Inc M)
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

theorem hostReads_snoc_listen_syn {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hreads : HostReads cfgOf secret tolPpm cfg log cs)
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
      pair := pair', agreed := agreed', own := inc.own ++ [.entry (.received rx more)] } : Inc Msg).Ok cfgOf secret tolPpm cfg)
    (hev : EvOk cs log (.conn nm ⟨some pair', none, .entry (.received rx more)⟩))
    (htime : ∀ a ∈ log, ∀ ta, a.time = some ta → ta ≤ rx.t)
    (huniq_tcb : ∀ nm', nm' ≠ nm → pair' ∉ (recordAt cs log nm').tcbs) :
    HostReads cfgOf secret tolPpm cfg (log ++ [.conn nm ⟨some pair', none, .entry (.received rx more)⟩])
      (fun n => if n = nm then init ++ [{ inc with
        pair := pair', agreed := agreed', own := inc.own ++ [.entry (.received rx more)] }] else cs n) := by
  obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, hlisten_all, hto_listen, hpw⟩ := hreads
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
  have hEv_pre (k : Nat) {e : HostEv Msg} :
      EvOk cs (log.take k) e → EvOk cs' (log.take k) e :=
    evOk_congr_listen (fun n => (hrec_pre k n).symm) (hts_pre k) (hhard_pre k)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
            have hy_ev_mem : y.ev ∈ inc.own := by
              have h1 : (subLog nm log).map Tagged.ev = (init.map fun c => c.own).flatten ++ inc.own := by
                simpa [List.map_append, List.flatten_append] using hflat
              have h2 : ((subLog nm log).map Tagged.ev)[k]? = some y.ev := by
                rw [List.getElem?_map, hk]; rfl
              rw [h1, List.getElem?_append_right (by simpa [totalOwn] using hge)] at h2
              exact List.mem_of_getElem? h2
            have hy_log : y.ev ∈ inc.log := List.mem_append_right _ hy_ev_mem
            obtain ⟨haddr_f, hends_n⟩ := hno_addr y.ev hy_ev_mem
            refine ⟨(fun q hq => by rw [hyp] at hq; cases hq),
              (fun ha => by rw [haddr_f] at ha; cases ha),
              (fun lp rp la he => by rw [hends_n] at he; cases he), ?_⟩
            have hop := ht.2.2.2
            cases hye : y.ev with
            | entry ent =>
              have hent_m : ent ∈ entries inc.log := by
                have hmem_lg : Ev.entry ent ∈ inc.log := by rwa [hye] at hy_log
                generalize hlg : inc.log = lg at hmem_lg
                clear *- hmem_lg
                induction lg with
                | nil => cases hmem_lg
                | cons a rest ih =>
                  rcases List.mem_cons.mp hmem_lg with rfl | hr
                  · simp [entries]
                  · cases a <;> simp [entries]
                    · exact Or.inr (ih hr)
                    · exact ih hr
                    · exact Or.inr (ih hr)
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
      · intro c hc
        rcases List.mem_append.mp hc with hci | hcl
        · exact hok_sub c (List.mem_append_left _ hci)
        · rw [List.mem_singleton] at hcl; subst hcl; exact hok
    · simp only [cs', hne, ↓reduceIte]
      rw [subLog_snoc_ne (Ne.symm hne)]
      rcases List.mem_append.mp hn with hn_old | hn_new
      · exact hrecs n hn_old
      · simp only [names, List.mem_singleton] at hn_new
        exact False.elim (hne hn_new)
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
      have old : EvOk cs (log.take log.length) (.conn nm x) := by
        simpa only [List.take_length, x] using hev
      simpa only [List.take_length, x] using hEv_pre log.length old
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
            have hlt_sub : (subLog nm (log.take i)).length < (subLog nm log).length := by
              have hsp : log = log.take i ++ log.drop i := (List.take_append_drop i log).symm
              have hy_in_drop : HostEv.conn nm y ∈ log.drop i := by
                have hget : (log.drop i)[0]? = some (.conn nm y) := by rw [List.getElem?_drop, Nat.add_zero]; exact hi
                exact List.mem_of_getElem? hget
              have hpos : 0 < (subLog nm (log.drop i)).length :=
                List.length_pos_of_mem (mem_subLog_of_mem_conn hy_in_drop)
              have heql : (subLog nm log).length = (subLog nm (log.take i)).length + (subLog nm (log.drop i)).length := by
                conv_lhs => rw [hsp, TcpLayerTopHandshakeHostSpecs.subLog_append, List.length_append]
              omega
            by_cases hki : (subLog nm (log.take i)).length < totalOwn init
            · rw [incAt_append_left init [inc'] hki] at hc
              rw [incAt_append_left init [inc] hki]
              exact ⟨c, hc, hcp⟩
            · -- Impossible: `y.ev = .entry (.user t0 (.openActive l b r))` cannot lie in `inc.own`!
              exfalso
              have hge : totalOwn init ≤ (subLog nm (log.take i)).length := by omega
              have hy_get : (subLog nm log)[(subLog nm (log.take i)).length]? = some y := by
                have hsp : log = log.take i ++ (.conn nm y :: log.drop (i + 1)) := by
                  have h1 : log = log.take i ++ log.drop i := (List.take_append_drop i log).symm
                  have h2 : log.drop i = .conn nm y :: log.drop (i + 1) := by
                    have hdi := List.getElem?_eq_some_iff.mp hi
                    rw [List.drop_eq_getElem_cons hdi.1]
                    congr 1
                    exact Option.some.inj (by rw [← List.getElem?_eq_getElem hdi.1]; exact hi)
                  rwa [h2] at h1
                conv_lhs => arg 1; rw [hsp, TcpLayerTopHandshakeHostSpecs.subLog_append]
                simp [subLog]
              have hy_ev_mem : y.ev ∈ inc.own := by
                have h1 : (subLog nm log).map Tagged.ev = (init.map fun c => c.own).flatten ++ inc.own := by
                  simpa [List.map_append, List.flatten_append] using hflat
                have h2 : ((subLog nm log).map Tagged.ev)[(subLog nm (log.take i)).length]? = some y.ev := by
                  rw [List.getElem?_map, hy_get]; rfl
                rw [h1, List.getElem?_append_right (by simpa [totalOwn] using hge)] at h2
                exact List.mem_of_getElem? h2
              have hy_log : y.ev ∈ inc.log := List.mem_append_right _ hy_ev_mem
              have hent_m : Entry.user t0 (.openActive l b r) ∈ entries inc.log := by
                have hmem_lg : Ev.entry (Entry.user t0 (.openActive l b r)) ∈ inc.log := by rwa [hy] at hy_log
                generalize hlg : inc.log = lg at hmem_lg
                clear *- hmem_lg
                induction lg with
                | nil => cases hmem_lg
                | cons a rest ih =>
                  rcases List.mem_cons.mp hmem_lg with rfl | hr
                  · simp [entries]
                  · cases a <;> simp [entries]
                    · exact Or.inr (ih hr)
                    · exact ih hr
                    · exact ih hr
              have hbad := hent_ok _ hent_m
              simp [ListenEntryOk, UserCall.isSetting] at hbad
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
  -- A received segment cannot introduce a new listening bound.
  · intro i n₁ n₂ aw₁ aw₂ different first second
    by_cases oldPrefix : i ≤ log.length
    · rw [List.take_append_of_le_length oldPrefix, hrec_pre i n₁] at first
      rw [List.take_append_of_le_length oldPrefix, hrec_pre i n₂] at second
      exact hlisten_all i n₁ n₂ aw₁ aw₂ different first second
    · have after : (log ++ [HostEv.conn nm x]).length ≤ i := by simp; omega
      rw [List.take_of_length_le after] at first second
      have existing : ∀ n aw, aw ∈ (recordAt cs' (log ++ [.conn nm x]) n).listening →
          aw ∈ (recordAt cs log n).listening := by
        intro n aw member
        by_cases sameName : n = nm
        · subst n
          have awaits : awaitsAt nm (log ++ [.conn nm x]) = awaitsAt nm log :=
            awaitsAt_snoc_non_open nm log x rfl
          have length' : (subLog nm log).length + 1 = totalOwn (init ++ [inc']) := by
            rw [htot, totalOwn_append, totalOwn_append, totalOwn_cons, totalOwn_cons, totalOwn_nil]
            simp [inc']; omega
          have atEnd (last : Inc Msg) :
              current (init ++ [last]) (totalOwn (init ++ [last])) = some (last, last.log) := by
            rw [totalOwn_append, current_append_right init [last] (by simp) (Nat.le_add_right _ _)]
            simp [totalOwn, current, List.take_length, Conn.log]
          have passive : listens inc'.log = listens inc.log := by
            have logs : inc'.log = inc.log ++ [x.ev] := by
              simp [inc', Conn.log, List.append_assoc]
            rw [logs, listens, listens, entries_append_ev]
            change (lastCall (entries inc.log ++ [.received rx more]) _ == _) = _
            unfold lastCall
            rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
              List.filterMap_cons]
          have suffixSize : (subLog nm (log ++ [.conn nm x])).length =
              totalOwn (init ++ [inc']) := by
            simpa only [subLog_snoc_eq, List.length_append, List.length_singleton] using length'
          simp only [recordAt, cs', ite_eq_left rfl] at member
          change aw ∈ (stateOf (cs nm) (subLog nm log).length (awaitsAt nm log)).listening
          rw [suffixSize, awaits] at member
          rw [hcs_nm, htot]
          unfold stateOf at member ⊢
          rw [atEnd] at member ⊢
          have protocol : proj (entries inc.log) = [] := hproto
          simp only [protocol, show ended [] = false from rfl,
            show phase inc.agreed [] = .start from rfl, BEq.rfl, ↓reduceIte]
          have notEnded : ended (proj (entries inc'.log)) = false := hnot_ended'
          simp only [notEnded, Bool.false_eq_true, ↓reduceIte, passive] at member
          split at member
          · by_cases listening : listens inc.log = true
            · simpa only [listening, Bool.false_eq_true, ↓reduceIte] using member
            · cases active : activeOpen inc'.log <;> simp [listening, active] at member
          · cases member
        · simpa [recordAt, cs', sameName, subLog_snoc_ne (Ne.symm sameName),
            awaitsAt_snoc_ne (Ne.symm sameName)] using member
      apply hlisten_all log.length n₁ n₂ aw₁ aw₂ different
      · simpa using existing n₁ aw₁ first
      · simpa using existing n₂ aw₂ second
  -- Deterministic return to listen
  · have blocked_old : ∀ n k, 1 ≤ k → k ≤ (subLog n log).length →
        ((∃ aw, awaitsAt n (hostPrefixAt n (log ++ [HostEv.conn nm x]) k) = some aw ∧
          otherListenerAt cs' (hostPrefixAt n (log ++ [HostEv.conn nm x]) k) n aw) ↔
         (∃ aw, awaitsAt n (hostPrefixAt n log k) = some aw ∧
          otherListenerAt cs (hostPrefixAt n log k) n aw)) := by
      intro n k positive bounded
      rw [hostPrefixAt_append_left n log [HostEv.conn nm x] k positive bounded]
      obtain ⟨m, _, historyPrefix⟩ := hostPrefixAt_eq_take n log k
      rw [historyPrefix]
      constructor
      · rintro ⟨aw, awaited, other, named, different, otherAw, member, overlap⟩
        exact ⟨aw, awaited, other, named, different, otherAw,
          by rwa [← hrec_pre m other], overlap⟩
      · rintro ⟨aw, awaited, other, named, different, otherAw, member, overlap⟩
        exact ⟨aw, awaited, other, named, different, otherAw,
          by rwa [hrec_pre m other], overlap⟩
    change ToListenOk (log ++ [HostEv.conn nm x]) cs'
    intro n named idx current member ended next
    change (cs' n)[idx]? = some current at member
    have oldNamed : n ∈ names log := by
      rw [TcpLayerTopHandshakeHostSpecs.names_append] at named
      rcases List.mem_append.mp named with original | appended
      · exact original
      · have same : n = nm := by simpa [names] using appended
        exact same.symm ▸ hmem
    have oldReads := hrecs n oldNamed
    by_cases same : n = nm
    · subst n
      simp only [cs', ↓reduceIte] at member ⊢
      by_cases previous : idx < init.length
      · have oldMember : (init ++ [inc])[idx]? = some current := by
          rw [List.getElem?_append_left previous]
          rwa [List.getElem?_append_left previous] at member
        have takeSame : (init ++ [inc']).take (idx + 1) =
            (init ++ [inc]).take (idx + 1) := by
          rw [List.take_append_of_le_length (by omega),
            List.take_append_of_le_length (by omega)]
        obtain ⟨positive, bounded⟩ := toListen_k_bounds (subLog nm log) (init ++ [inc])
          idx current hfirst hlink hflat oldMember ended
        have blocked := blocked_old nm _ positive bounded
        have original := hto_listen nm hmem idx current
          (by rw [hcs_nm]; exact oldMember) ended next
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
        exact Bool.noConfusion (hnot_ended'.symm.trans ended)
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
  -- Pairwise timestamps
  · rw [List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩
    rw [List.mem_singleton] at hb; subst hb
    have htb' : tb = rx.t := by simpa [HostEv.time, x, Ev.time, Entry.time, Event.time] using htb.symm
    subst htb'
    exact htime a ha ta hta

end TcpLayerTopHandshakeListenSynTrace
