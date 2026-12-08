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
import TcpLayer.Lemmas.Close.Reopen.EvEndsOfMemOwn
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Ports

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseReopen

/-! # `RecReads` pair/address consistency and `IncReopens` preservation across close/abort (Phase 3)

Pure `TcpProtoSpec` + `HostForm` lemmas (zero Aeneas/Rust dependence):

* `hostReads_ends_match_pair`: in `HostReads`, for every `c ∈ cs nm`,
  1. every `.sent` / `.received` in `c.log` (including `c.carried`!) matches
     `c.pair`'s ports and `c.pair.localSocket.address`, and
  2. any prefix `c.log.take n` with `phase = .start` contains no event with
     `e.ends ≠ none`.
* `incReopens_extendLast_closeAbort`: extending the last incarnation `c` of
  `pre ++ [c]` with a non-received, non-SYN event `e` (e.g. `.user t .close`,
  `.user t .abort`, `.sent abortRstTx more`, `.wire (.closed t cause)`,
  `.report t .closing`) preserves `IncReopens` (via `ReopenOkUntimed`).
-/

private theorem entries_append {M : Type} (xs ys : List (Ev M)) :
    entries (xs ++ ys) = entries xs ++ entries ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih => cases x <;> simp [entries, ih]

private theorem proj_append {M : Type} (xs ys : List (Entry M)) :
    proj (xs ++ ys) = proj xs ++ proj ys := by
  simp [proj, List.filterMap_append]

/-! ## `hostReads_proto_ports_match_pair` -/

private def portOfEvent : Event → Option (UInt16 × UInt16)
  | .sent x => some (x.seg.header.srcPort, x.seg.header.dstPort)
  | .received x => some (x.seg.header.dstPort, x.seg.header.srcPort)
  | _ => none

private theorem proj_entries_listenCarried {M : Type} (a : Agreed) (l : List (Ev M)) :
    proj (entries (listenCarried a l)) = proj (entries (startPrefix a l)) := by
  unfold listenCarried
  rw [entries_append, proj_append]
  have hnil : proj (entries ((l.drop (startPrefix a l).length).filter fun
      | .entry (.user _ c) => isListenerSetting c
      | _ => false)) = [] := by
    suffices ∀ xs : List (Ev M),
        (∀ e ∈ xs, ∃ t c, e = .entry (.user t c) ∧ isListenerSetting c = true) →
        proj (entries xs) = [] by
      apply this
      intro e he
      have hf := (List.mem_filter.mp he).2
      cases e with
      | entry en =>
        cases en with
        | user t c => exact ⟨t, c, rfl, hf⟩
        | _ => simp at hf
      | _ => simp at hf
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      obtain ⟨t, c, rfl, hc⟩ := hxs x (List.mem_cons_self ..)
      have hne : c ≠ .close := by intro h; subst h; simp [isListenerSetting, UserCall.isSetting] at hc
      have hev : (Entry.user t c : Entry M).event? = none := by
        cases c <;> simp_all [Entry.event?]
      show (Entry.user t c :: entries rest).filterMap Entry.event? = []
      simp only [List.filterMap_cons, hev]
      exact ih (fun e he => hxs e (List.mem_cons_of_mem _ he))
  exact (congrArg (proj (entries (startPrefix a l)) ++ ·) hnil).trans (List.append_nil _)

/-- In `HostReads`, if a record `nm` has `c ∈ cs nm` and `phase c.agreed c.proto ≠ .start`,
then every `.sent` or `.received` event in `c.proto` carries `c.pair`'s `(localPort, remotePort)`. -/
theorem hostReads_proto_ports_match_pair {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs)
    {nm : Nat} (hnm : nm ∈ names L) :
    ∀ c ∈ cs nm,
      phase c.agreed c.proto ≠ .start →
      ∀ y ∈ c.proto.filterMap (fun ev => match ev with
        | .sent x => some (x.seg.header.srcPort, x.seg.header.dstPort)
        | .received x => some (x.seg.header.dstPort, x.seg.header.srcPort)
        | _ => none),
        y = (c.pair.localSocket.port, c.pair.remoteSocket.port) := by
  have hrec := hR.1 nm hnm
  have hown := ev_ends_of_mem_own hrec
  obtain ⟨⟨c0, rest0, hcs0, hc0_start, hc0_car⟩, hlink, hpairs, hreop, -, -, -, -, hok⟩ := hrec
  have hports_own : ∀ c ∈ cs nm, ∀ ev ∈ proj (entries c.own), ∀ y, portOfEvent ev = some y →
      y = (c.pair.localSocket.port, c.pair.remoteSocket.port) := by
    intro c hc ev hev y hy
    obtain ⟨net_c, -, -, htr_c⟩ := hok c hc
    obtain ⟨en0, hen0, hpr⟩ := mem_proj_entries hev
    cases en0 with
    | sent x m =>
      simp only [Entry.event?, Option.some.injEq] at hpr; subst hpr
      simp only [portOfEvent, Option.some.injEq] at hy; subst hy
      have h1 := hown c hc (.entry (.sent x m)) hen0
        x.seg.header.srcPort x.seg.header.dstPort m.localAddress rfl
      exact Prod.ext h1.1 h1.2.1
    | received r m =>
      simp only [Entry.event?, Option.some.injEq] at hpr; subst hpr
      simp only [portOfEvent, Option.some.injEq] at hy; subst hy
      have h1 := hown c hc (.entry (.received r m)) hen0
        r.seg.header.dstPort r.seg.header.srcPort m.localAddress rfl
      exact Prod.ext h1.1 h1.2.1
    | wire w =>
      simp only [Entry.event?, Option.some.injEq] at hpr; subst hpr
      have hmem_log : Ev.entry (Entry.wire w) ∈ c.log := List.mem_append_right _ hen0
      have hsh := htr_c.1 (.wire w) (mem_entries_of_entry hmem_log)
      cases w <;> simp [ShapeOk, portOfEvent] at hsh hy
    | user t uc =>
      cases uc <;> simp [Entry.event?] at hpr
      subst hpr; simp [portOfEvent] at hy
    | _ => simp [Entry.event?] at hpr
  suffices ∀ (idx : Nat) (c : Inc M), (cs nm)[idx]? = some c →
      phase c.agreed c.proto ≠ .start →
      ∀ y ∈ c.proto.filterMap portOfEvent,
        y = (c.pair.localSocket.port, c.pair.remoteSocket.port) by
    intro c hc hph y hy
    obtain ⟨idx, hci⟩ := List.mem_iff_getElem?.mp hc
    exact this idx c hci hph y hy
  intro idx
  induction idx using Nat.strong_induction_on with
  | h idx ih =>
    intro c hci hph y hy
    have hc_mem : c ∈ cs nm := List.mem_of_getElem? hci
    obtain ⟨net_c, -, -, htr_c⟩ := hok c hc_mem
    have hconn_ports := htr_c.2.2.2.2.1.1
    have hproto_eq : c.proto = proj (entries c.carried) ++ proj (entries c.own) := by
      show proj (entries (c.carried ++ c.own)) = _
      rw [entries_append, proj_append]
    by_cases hown_has : ∃ ev0 ∈ proj (entries c.own), ∃ y0, portOfEvent ev0 = some y0
    · obtain ⟨ev0, hev0, y0, hy0⟩ := hown_has
      have hy0_eq : y0 = (c.pair.localSocket.port, c.pair.remoteSocket.port) :=
        hports_own c hc_mem ev0 hev0 y0 hy0
      have hy0_mem : y0 ∈ c.proto.filterMap portOfEvent :=
        List.mem_filterMap.mpr ⟨ev0, by rw [hproto_eq]; exact List.mem_append_right _ hev0, hy0⟩
      rw [← hy0_eq]
      exact hconn_ports y hy y0 hy0_mem
    · have hown_none : ∀ ev ∈ proj (entries c.own), portOfEvent ev = none := by
        intro ev hev
        cases hpe : portOfEvent ev with
        | none => rfl
        | some y0 => exact False.elim (hown_has ⟨ev, hev, y0, hpe⟩)
      have hown_flt : (proj (entries c.own)).filterMap portOfEvent = [] := by
        rw [List.filterMap_eq_nil_iff]
        exact hown_none
      have hy_car : y ∈ (proj (entries c.carried)).filterMap portOfEvent := by
        rw [hproto_eq, List.filterMap_append, hown_flt, List.append_nil] at hy
        exact hy
      cases idx with
      | zero =>
        rw [hcs0] at hci; cases hci
        rw [hc0_car] at hy_car; simp [entries, proj] at hy_car
      | succ m =>
        have hm_lt : m < (cs nm).length := by
          have := (List.getElem?_eq_some_iff.mp hci).1; omega
        obtain ⟨b, hbm⟩ : ∃ b, (cs nm)[m]? = some b :=
          ⟨(cs nm)[m]'hm_lt, List.getElem?_eq_getElem hm_lt⟩
        obtain ⟨before, ⟨_, hnext_st, hcar_match⟩, hz, hs⟩ :=
          linked_walk none (cs nm) m b c hlink hbm hci
        have hplink := pairsLinked_walk (cs nm) m b c hpairs hbm hci
        cases hst : c.start with
        | fresh =>
          simp only [hst] at hcar_match
          rw [hcar_match] at hy_car; simp [entries, proj] at hy_car
        | listen =>
          exfalso
          simp only [hst] at hcar_match
          have hcar_st : phase b.agreed (proj (entries c.carried)) = .start := by
            rw [hcar_match, proj_entries_listenCarried]
            exact phase_startPrefix_start b.agreed b.log
          have ⟨hps_car, hos_car⟩ := peerSyn_none_of_phase_start hcar_st
          have htxs_own : txs (proj (entries c.own)) = [] := by
            unfold txs; rw [List.filterMap_eq_nil_iff]
            intro ev hev
            have hpn := hown_none ev hev
            cases ev <;> simp [Event.tx?, portOfEvent] at hpn ⊢
          have hrxs_own : rxs (proj (entries c.own)) = [] := by
            unfold rxs; rw [List.filterMap_eq_nil_iff]
            intro ev hev
            have hpn := hown_none ev hev
            cases ev <;> simp [Event.rx?, portOfEvent] at hpn ⊢
          have hps_c : peerSyn c.proto = none := by
            unfold peerSyn rxs at hps_car ⊢
            rw [hproto_eq, List.filterMap_append]
            change List.find? _ (rxs (proj (entries c.carried)) ++ rxs (proj (entries c.own))) = none
            rw [hrxs_own, List.append_nil]; exact hps_car
          have hos_c : ourSyns c.proto = [] := by
            unfold ourSyns txs at hos_car ⊢
            rw [hproto_eq, List.filterMap_append]
            change ((txs (proj (entries c.carried)) ++ txs (proj (entries c.own))).map _).filter _ = []
            rw [htxs_own, List.append_nil]; exact hos_car
          exact hph (phase_start_of_peerSyn_none_ourSyns_nil c.agreed c.proto hps_c hos_c)
        | reopened =>
          simp only [hst] at hcar_match
          obtain ⟨x, y_rx, m0, hblast, ⟨_, hcy⟩⟩ := hcar_match
          have hpair_eq : c.pair = b.pair := by
            rcases hplink with h | ⟨h, _⟩
            · exact h
            · rw [hst] at h; rcases h with h | h <;> cases h
          obtain ⟨net_b, hnet_b, -, htr_b⟩ := hok b (List.mem_of_getElem? hbm)
          have hro := incReopens_walk (cs nm) m b c hreop hbm hci hst net_b hnet_b
          obtain ⟨x', y', _, hx'last, hx'reop, hopen_eq, _, _, hy'arr⟩ := hro.2.2.1
          have hy_rx_eq : y_rx = y' := by
            have hcp : c.proto = .received y_rx :: proj (entries c.own) := by
              rw [hproto_eq, hcy, reopenCarried_proj]; rfl
            rw [hcp] at hopen_eq
            exact Event.received.inj (List.cons.inj hopen_eq).1
          have hph_b : phase b.agreed b.proto ≠ .start :=
            phase_ne_start_of_reopen_last htr_b.2.2.2.2.1 hx'last hx'reop
          have hy_eq_yrx : y = (y_rx.seg.header.dstPort, y_rx.seg.header.srcPort) := by
            rw [hcy, reopenCarried_proj] at hy_car
            simp [portOfEvent] at hy_car
            exact hy_car
          have hx_mem : (x'.seg.header.dstPort, x'.seg.header.srcPort) ∈ b.proto.filterMap portOfEvent :=
            List.mem_filterMap.mpr ⟨.received x', List.mem_of_getLast? hx'last, rfl⟩
          have hseg_eq : y_rx.seg = x'.seg := by
            unfold Rx.seg; rw [hy_rx_eq, hy'arr]
          rw [hy_eq_yrx, hseg_eq, hpair_eq]
          exact ih m (by omega) b hbm hph_b _ hx_mem
        | resumed r0 =>
          simp only [hst] at hcar_match
          obtain ⟨bf, hbf_eq, hcar_eq, _, _⟩ := hcar_match
          have hpair_cb : c.pair = b.pair := by
            rcases hplink with h | ⟨h, _⟩
            · exact h
            · rw [hst] at h; rcases h with h | h <;> cases h
          cases m with
          | zero => rw [hz rfl] at hbf_eq; cases hbf_eq
          | succ k =>
            obtain ⟨b0, hb0_at, hbf_b0⟩ := hs k rfl
            rw [hbf_b0] at hbf_eq; cases hbf_eq
            have hb_reop : b.start = .reopened := by
              have hns : nextStart b.toConn before = .resumed r0 := by
                rcases hnext_st with h | ⟨_, h⟩
                · exact h.symm.trans hst
                · rw [hst] at h; cases h
              unfold nextStart at hns
              cases hgl : b.proto.getLast? with
              | none => rw [hgl] at hns; cases hns
              | some ev =>
                rw [hgl] at hns
                cases ev with
                | received z =>
                  dsimp only at hns
                  split at hns
                  · split at hns
                    · assumption
                    · cases hns
                  · split at hns <;> cases hns
                | closed _ cause =>
                  cases cause with
                  | toListenTimeout =>
                    dsimp only at hns
                    split at hns
                    · assumption
                    · cases hns
                  | hardIcmp passive =>
                    cases passive <;> simp at hns
                  | _ => cases hns
                | _ => cases hns
            have hpair_bb0 : b.pair = b0.pair := by
              rcases pairsLinked_walk (cs nm) k b0 b hpairs hb0_at hbm with h | ⟨h, _⟩
              · exact h
              · rw [hb_reop] at h; rcases h with h | h <;> cases h
            obtain ⟨net_b0, hnet_b0, -, htr_b0⟩ := hok b0 (List.mem_of_getElem? hb0_at)
            have hro := incReopens_walk (cs nm) k b0 b hreop hb0_at hbm hb_reop net_b0 hnet_b0
            obtain ⟨x', _, _, hx'last, hx'reop, _⟩ := hro.2.2.1
            have hph_b0 : phase b0.agreed b0.proto ≠ .start :=
              phase_ne_start_of_reopen_last htr_b0.2.2.2.2.1 hx'last hx'reop
            have hy_b0 : y ∈ b0.proto.filterMap portOfEvent := by
              rw [hcar_eq, resumeCarried_proj] at hy_car
              obtain ⟨ev, hev, hpe⟩ := List.mem_filterMap.mp hy_car
              refine List.mem_filterMap.mpr ⟨ev, ?_, hpe⟩
              obtain ⟨en0, hen0, hpr⟩ := mem_proj_entries hev
              have hdl_sub : Ev.entry en0 ∈ b0.log := List.mem_of_mem_dropLast hen0
              exact List.mem_filterMap.mpr ⟨en0, mem_entries_of_entry hdl_sub, hpr⟩
            rw [hpair_cb, hpair_bb0]
            exact ih k (by omega) b0 hb0_at hph_b0 y hy_b0

/-- In `HostReads`, every `.sent` or `.received` entry in `entries c.log`
(including `c.carried`!) carries `c.pair`'s `(localPort, remotePort, localAddress)`. -/
theorem hostReads_entries_ends_match_pair {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs)
    {nm : Nat} (hnm : nm ∈ names L) :
    ∀ c ∈ cs nm, ∀ en ∈ entries c.log,
      (∀ x m, en = .sent x m →
        x.seg.header.srcPort = c.pair.localSocket.port ∧
        x.seg.header.dstPort = c.pair.remoteSocket.port ∧
        m.localAddress = c.pair.localSocket.address) ∧
      (∀ x m, en = .received x m →
        x.seg.header.dstPort = c.pair.localSocket.port ∧
        x.seg.header.srcPort = c.pair.remoteSocket.port ∧
        m.localAddress = c.pair.localSocket.address) := by
  intro c hc en hen
  have h := TcpLayerTopRecoverable.hostReads_entries_ports_localAddr hR hnm c hc
  exact ⟨fun x m heq => h.1 x m (heq ▸ hen), fun x m heq => h.2 x m (heq ▸ hen)⟩

/-! ## `IncReopens` preservation when extending the last incarnation with non-received events -/

private theorem proto_extend_eq {M : Type} (c : Inc M) (e : Ev M) :
    (TcpLayerTopRecoverable.extendLast c e).proto =
      c.proto ++ proj (entries [e]) := by
  show proj (entries (c.carried ++ (c.own ++ [e]))) = _
  rw [← List.append_assoc, entries_append, proj_append]; rfl

private theorem proj_entries_dropLast_reopen {M : Type} (b : Inc M) (x : Rx) (m : RecvMore)
    (hlast : b.log.getLast? = some (.entry (.received x m))) :
    proj (entries b.log.dropLast) = b.proto.dropLast := by
  obtain ⟨pre, hpre⟩ := List.getLast?_eq_some_iff.mp hlast
  have h1 : b.log.dropLast = pre := by rw [hpre]; simp
  have h2 : b.proto = proj (entries pre) ++ [.received x] := by
    show proj (entries b.log) = _
    rw [hpre, entries_append, proj_append]
    simp [entries, proj, Entry.event?]
  rw [h1, h2]; simp

/-- Extending the last incarnation `c` of `pre ++ [c]` with any event `e` whose
protocol projection does not end in a `.toListen` reception (e.g., `.user`,
`.sent`, `.wire .closed`, `.report`, or any `.received` with `action ≠ .toListen`)
preserves `IncReopens` (via `ReopenOkUntimed`). -/
theorem incReopens_extendLast_nonToListen {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc M)} {c : Inc M} (hcs : cs nm = pre ++ [c])
    {t : Nat} {e : Ev M}
    (ht : ∀ ev ∈ L, ∀ ta, ev.time = some ta → ta ≤ t)
    (het : e.time = some t)
    (hntl : ∀ r m, e = .entry (.received r m) → r.d.action ≠ .toListen)
    (hntlt : ∀ t0, e ≠ .entry (.wire (.closed t0 .toListenTimeout)))
    (hiss : (sndState c.agreed (TcpLayerTopRecoverable.extendLast c e).proto).iss =
            (sndState c.agreed c.proto).iss)
    (hok : (TcpLayerTopRecoverable.extendLast c e).Ok cfgOf secret tolPpm cfg) :
    IncReopens cfgOf secret tolPpm (pre ++ [TcpLayerTopRecoverable.extendLast c e]) := by
  set c' := TcpLayerTopRecoverable.extendLast c e with hc'
  have hrec := hR.1 nm hnm
  obtain ⟨hfirst, hlink, hpairs, hreop, -, hflat, -, -, hok0⟩ := hrec
  rw [hcs] at hlink hpairs hreop hflat
  obtain ⟨net_c, hnet_c, -, htr_c'⟩ := hok
  have hvu_c' : ValidTraceUntimed cfgOf secret net_c tolPpm c.agreed c'.proto :=
    htr_c'.2.2.2.2.1
  have hproto_c' : c'.proto = c.proto ++ proj (entries [e]) := proto_extend_eq c e
  have hnot_tl_last : ∀ ev ∈ proj (entries [e]), ∀ z, ev = Event.received z → z.d.action ≠ .toListen := by
    intro ev hev z hz
    obtain ⟨en0, hev0, hpr⟩ := mem_proj_entries hev
    rw [List.mem_singleton] at hev0
    cases en0 with
    | received r m =>
      simp only [Entry.event?, Option.some.injEq] at hpr; rw [← hpr] at hz
      obtain rfl := Event.received.inj hz
      exact hntl r m hev0.symm
    | sent _ _ => simp [Entry.event?] at hpr; rw [← hpr] at hz; cases hz
    | wire w =>
      simp only [Entry.event?, Option.some.injEq] at hpr; subst hpr; subst hz
      have hmem_c' : Ev.entry (Entry.wire (.received z)) ∈ c'.log := by
        show Ev.entry (Entry.wire (.received z)) ∈ c.carried ++ (c.own ++ [e])
        rw [hev0]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))
      exact False.elim (htr_c'.1 (.wire (.received z)) (mem_entries_of_entry hmem_c'))
    | user _ uc => cases uc <;> simp [Entry.event?] at hpr; subst hpr; cases hz
    | _ => simp [Entry.event?] at hpr
  have hnot_tlt_last : ∀ ev ∈ proj (entries [e]), ∀ t0, ev ≠ Event.closed t0 .toListenTimeout := by
    intro ev hev t0 ht0
    obtain ⟨en0, hev0, hpr⟩ := mem_proj_entries hev
    rw [List.mem_singleton] at hev0
    cases en0 with
    | wire w =>
      simp only [Entry.event?, Option.some.injEq] at hpr; subst hpr; subst ht0
      exact hntlt t0 hev0.symm
    | sent _ _ => simp [Entry.event?] at hpr; subst hpr; cases ht0
    | received _ _ => simp [Entry.event?] at hpr; subst hpr; cases ht0
    | user _ uc => cases uc <;> simp [Entry.event?] at hpr; subst hpr; cases ht0
    | _ => simp [Entry.event?] at hpr
  have htime_e_proto : ∀ ev ∈ proj (entries [e]), ev.time = t := by
    intro ev hev
    obtain ⟨en0, hev0, hpr⟩ := mem_proj_entries hev
    rw [List.mem_singleton] at hev0
    rw [← hev0] at het
    simp only [Ev.time, Option.some.injEq] at het
    cases en0 with
    | sent s _ => simp [Entry.event?] at hpr; subst hpr; exact het
    | received r _ => simp [Entry.event?] at hpr; subst hpr; exact het
    | wire w => simp [Entry.event?] at hpr; subst hpr; exact het
    | user t0 uc => cases uc <;> simp [Entry.event?] at hpr; subst hpr; exact het
    | _ => simp [Entry.event?] at hpr
  -- Every event in `b.proto` for any `b ∈ pre` has time ≤ `t`
  have hpre_time_le : ∀ b ∈ pre, ∀ last, b.proto.getLast? = some last → last.time ≤ t := by
    have hall_own : ∀ b ∈ cs nm, ∀ ev ∈ b.own, ∀ ta, ev.time = some ta → ta ≤ t := by
      intro b hb ev hev ta hta
      have hmem_flat : ev ∈ ((cs nm).map fun d => d.own).flatten :=
        List.mem_flatten.mpr ⟨b.own, List.mem_map.mpr ⟨b, hb, rfl⟩, hev⟩
      rw [hcs, ← hflat] at hmem_flat
      obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hmem_flat
      have hxL : HostEv.conn nm x ∈ L := TcpLayerTopRecoverable.mem_subLog hx
      exact ht (.conn nm x) hxL ta (by simpa [HostEv.time, hxe] using hta)
    have hall_log : ∀ (idx : Nat) (b : Inc M), (cs nm)[idx]? = some b →
        ∀ ev ∈ b.log, ∀ ta, ev.time = some ta → ta ≤ t := by
      intro idx
      induction idx using Nat.strong_induction_on with
      | h idx ih =>
        intro b hbi ev hev ta hta
        have hb_mem : b ∈ cs nm := List.mem_of_getElem? hbi
        rw [show b.log = b.carried ++ b.own from rfl, List.mem_append] at hev
        rcases hev with hcar | hown
        · cases idx with
          | zero =>
            obtain ⟨c0, rest0, hcs0, -, hc0_car⟩ := hfirst
            rw [hcs0] at hbi; cases hbi; rw [hc0_car] at hcar; cases hcar
          | succ m =>
            have hm_lt : m < (cs nm).length := by
              have := (List.getElem?_eq_some_iff.mp hbi).1; omega
            obtain ⟨p, hpm⟩ : ∃ p, (cs nm)[m]? = some p :=
              ⟨(cs nm)[m]'hm_lt, List.getElem?_eq_getElem hm_lt⟩
            obtain ⟨bf, ⟨_, _, hcm⟩, hz, hs⟩ :=
              linked_walk none (cs nm) m p b (by rw [hcs]; exact hlink) hpm hbi
            cases hst : b.start with
            | fresh => simp only [hst] at hcm; rw [hcm] at hcar; cases hcar
            | listen =>
              simp only [hst] at hcm; rw [hcm] at hcar
              exact ih m (by omega) p hpm ev (Uniq.mem_of_mem_listenCarried hcar) ta hta
            | reopened =>
              simp only [hst] at hcm
              obtain ⟨x, y, m0, hplast, ⟨_, hby⟩⟩ := hcm
              rw [hby, reopenCarried, List.mem_append, List.mem_singleton] at hcar
              rcases hcar with hsetting | rfl
              · exact ih m (by omega) p hpm ev (List.mem_filter.mp hsetting).1 ta hta
              · obtain ⟨net_p, hnet_p, -, -⟩ := hok0 p (List.mem_of_getElem? hpm)
                have hro := incReopens_walk (cs nm) m p b (by rw [hcs]; exact hreop) hpm hbi hst net_p hnet_p
                obtain ⟨x', y', _, hx'last, _, hopen_eq, hyt, -, -⟩ := hro.2.2.1
                have hy_eq : y = y' := by
                  have hbp : b.proto = .received y :: proj (entries b.own) := by
                    show proj (entries (b.carried ++ b.own)) = _
                    rw [hby, entries_append, proj_append, reopenCarried_proj]
                    rfl
                  rw [hbp] at hopen_eq
                  exact Event.received.inj (List.cons.inj hopen_eq).1
                have hx_eq : x = x' := by
                  have hpp : p.proto.getLast? = some (.received x) := by
                    obtain ⟨prep, hp_eq⟩ := List.getLast?_eq_some_iff.mp hplast
                    show (proj (entries p.log)).getLast? = _
                    rw [hp_eq, entries_append, proj_append]; simp [entries, proj, Entry.event?]
                  rw [hpp] at hx'last
                  exact Event.received.inj (Option.some.inj hx'last)
                have hta_eq : ta = y.t := by simpa [Ev.time, Entry.time] using hta.symm
                rw [hta_eq, hy_eq, hyt, ← hx_eq]
                exact ih m (by omega) p hpm (.entry (.received x m0)) (List.mem_of_getLast? hplast) x.t rfl
            | resumed _ =>
              simp only [hst] at hcm
              obtain ⟨bf0, hbf_eq, hcar_eq, -⟩ := hcm
              rw [hcar_eq] at hcar
              cases m with
              | zero => rw [hz rfl] at hbf_eq; cases hbf_eq
              | succ k =>
                obtain ⟨z, hz_at, hzb⟩ := hs k rfl
                rw [hzb] at hbf_eq; cases hbf_eq
                rw [resumeCarried, List.mem_append] at hcar
                rcases hcar with hsaved | hsetting
                · exact ih k (by omega) z hz_at ev (List.mem_of_mem_dropLast hsaved) ta hta
                · exact hall_own p (List.mem_of_getElem? hpm) ev (List.mem_filter.mp hsetting).1 ta hta
        · exact hall_own b hb_mem ev hown ta hta
    intro b hb last hlast
    have hb_mem : b ∈ cs nm := by rw [hcs]; exact List.mem_append_left _ hb
    obtain ⟨idx, hbi⟩ := List.mem_iff_getElem?.mp hb_mem
    have hmem_p : last ∈ b.proto := List.mem_of_getLast? hlast
    obtain ⟨en0, hev, hpr⟩ := mem_proj_entries hmem_p
    have hle := hall_log idx b hbi (.entry en0) hev en0.time rfl
    cases en0 with
    | sent s _ => simp [Entry.event?] at hpr; subst hpr; exact hle
    | received r _ => simp [Entry.event?] at hpr; subst hpr; exact hle
    | wire w => simp [Entry.event?] at hpr; subst hpr; exact hle
    | user t0 uc => cases uc <;> simp [Entry.event?] at hpr; subst hpr; exact hle
    | _ => simp [Entry.event?] at hpr
  -- Walk `pre` inductively to build `IncReopens (pre ++ [c'])`
  suffices ∀ (before : Option (Conn M)) (xs : List (Inc M)),
      (∀ b ∈ xs, b ∈ pre) →
      Linked before ((xs ++ [c]).map Inc.toConn) →
      PairsLinked (xs ++ [c]) →
      IncReopens cfgOf secret tolPpm (xs ++ [c]) →
      IncReopens cfgOf secret tolPpm (xs ++ [c']) by
    exact this none pre (fun _ h => h) hlink hpairs hreop
  intro before xs
  induction xs generalizing before with
  | nil => intro _ _ _ _; trivial
  | cons a rest ih =>
    intro hsub hlk hpl hrp
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, IncReopens] at hrp ⊢
      refine ⟨fun hreop_st net hnet_a => ?_, trivial⟩
      have hpair_eq : c.pair = a.pair := by
        simp only [List.cons_append, List.nil_append, PairsLinked] at hpl
        rcases hpl.1 with h | ⟨h, _⟩
        · exact h
        · rw [show c.start = .reopened from hreop_st] at h; rcases h with h | h <;> cases h
      have hnet_c0 : network c.pair = some net_c := hnet_c
      have hnet_eq : net = net_c := by
        rw [← hpair_eq, hnet_c0] at hnet_a; exact Option.some.inj hnet_a.symm
      subst hnet_eq
      obtain ⟨h1, _, ⟨x, y, tail, hxlast, hxreop, hopen, hyt, hyb, hyarr⟩, h4, h5⟩ :=
        hrp.1 hreop_st net hnet_a
      refine ⟨h1, hvu_c', ⟨x, y, tail ++ proj (entries [e]), hxlast, hxreop, ?_, hyt, hyb, hyarr⟩, ?_, ?_⟩
      · rw [hproto_c', hopen, List.cons_append]
      · intro iss hiss'
        change (sndState c.agreed c'.proto).iss = some iss at hiss'
        rw [hiss] at hiss'
        exact h4 iss hiss'
      · refine ⟨?_, h5.2⟩
        rintro (⟨z, hzlast, hzact⟩ | ⟨t0, ht0last⟩)
        · cases hpe : proj (entries [e]) with
          | nil =>
            have hpc_eq : c'.proto = c.proto := by rw [hproto_c', hpe, List.append_nil]
            rw [hpc_eq] at hzlast ⊢
            exact h5.1 (Or.inl ⟨z, hzlast, hzact⟩)
          | cons ev0 evs =>
            rw [hproto_c', hpe, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hzlast
            have hmem_z : Event.received z ∈ proj (entries [e]) := by
              rw [hpe]; exact List.mem_of_getLast? hzlast
            exact absurd hzact (hnot_tl_last (.received z) hmem_z z rfl)
        · cases hpe : proj (entries [e]) with
          | nil =>
            have hpc_eq : c'.proto = c.proto := by rw [hproto_c', hpe, List.append_nil]
            rw [hpc_eq] at ht0last ⊢
            exact h5.1 (Or.inr ⟨t0, ht0last⟩)
          | cons ev0 evs =>
            rw [hproto_c', hpe, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at ht0last
            have hmem_t : Event.closed t0 .toListenTimeout ∈ proj (entries [e]) := by
              rw [hpe]; exact List.mem_of_getLast? ht0last
            exact absurd rfl (hnot_tlt_last (.closed t0 .toListenTimeout) hmem_t t0)
    | cons d ds =>
      cases ds with
      | nil =>
        simp only [List.cons_append, List.nil_append, IncReopens] at hrp ⊢
        refine ⟨fun hd_reop net hnet_a => ?_, ih (some a.toConn)
          (fun b hb => hsub b (List.mem_cons_of_mem _ hb))
          (by simpa [Linked] using hlk.2) (by simpa [PairsLinked] using hpl.2) hrp.2⟩
        have hro0 := hrp.1 hd_reop net hnet_a
        cases hcr : c.start with
        | resumed r0 =>
          have hcr_is : c.start.isResumed = true := by simp [hcr, Start.isResumed]
          have hcr'_is : c'.start.isResumed = true := hcr_is
          simp only [List.map_cons, List.map_nil, resumedOwn, hcr'_is, ↓reduceIte]
          simp only [List.map_cons, List.map_nil, resumedOwn, hcr_is, ↓reduceIte] at hro0
          obtain ⟨h1, h2, h3, h4, h5, hTie⟩ := hro0
          refine ⟨h1, h2, h3, h4, ?_, hTie⟩
          intro htl
          obtain ⟨_, htim0⟩ := h5 htl
          have hfol_dc : Follows (some a.toConn) d.toConn c.toConn := by
            simp only [List.cons_append, List.nil_append, List.map_cons, Linked] at hlk
            exact hlk.2.1
          have hfol_ad : Follows before a.toConn d.toConn := by
            simp only [List.cons_append, List.nil_append, List.map_cons, Linked] at hlk
            exact hlk.1
          obtain ⟨_, _, hcar_c⟩ := hfol_dc
          simp only [hcr] at hcar_c
          obtain ⟨bf, hbf, hc_car, hc_ag, -⟩ := hcar_c
          cases hbf
          obtain ⟨_, _, hcar_d⟩ := hfol_ad
          simp only [hd_reop] at hcar_d
          obtain ⟨x0, _, m0, halast, -⟩ := hcar_d
          have hpair_cd : c.pair = d.pair := by
            simp only [List.cons_append, List.nil_append, PairsLinked] at hpl
            rcases hpl.2.1 with h | ⟨h, _⟩
            · exact h
            · rw [hcr] at h; rcases h with h | h <;> cases h
          have hpair_da : d.pair = a.pair := by
            simp only [List.cons_append, List.nil_append, PairsLinked] at hpl
            rcases hpl.1 with h | ⟨h, _⟩
            · exact h
            · rw [hd_reop] at h; rcases h with h | h <;> cases h
          have hnet_c0 : network c.pair = some net_c := hnet_c
          have hnet_eq : net = net_c := by
            rw [← hpair_da, ← hpair_cd, hnet_c0] at hnet_a; exact Option.some.inj hnet_a.symm
          subst hnet_eq
          have hproto_eq : a.proto.dropLast ++ proj (entries c'.own) = c'.proto := by
            rw [← proj_entries_dropLast_reopen a x0 m0 halast]
            show proj (entries a.log.dropLast) ++ proj (entries c'.own) =
              proj (entries (c'.carried ++ c'.own))
            rw [show c'.carried = c.carried from rfl, hc_car, entries_append, proj_append, resumeCarried_proj]
          refine ⟨?_, ?_⟩
          · rw [hproto_eq, ← hc_ag]; exact hvu_c'
          · intro last hlast ev hev
            rw [show c'.own = c.own ++ [e] from rfl, entries_append, proj_append, List.mem_append] at hev
            rcases hev with h_old | h_new
            · exact htim0 last hlast ev h_old
            · rw [htime_e_proto ev h_new]
              exact hpre_time_le d (hsub d (by simp)) last hlast
        | fresh | listen | reopened =>
          have hcr_is : c.start.isResumed = false := by simp [hcr, Start.isResumed]
          have hcr'_is : c'.start.isResumed = false := hcr_is
          simpa [resumedOwn, hcr_is, hcr'_is] using hro0
      | cons e0 es =>
        simp only [List.cons_append, IncReopens] at hrp ⊢
        refine ⟨?_, ih (some a.toConn)
          (fun b hb => hsub b (List.mem_cons_of_mem _ hb))
          (by simpa [Linked] using hlk.2) (by simpa [PairsLinked] using hpl.2) hrp.2⟩
        intro hd_reop net hnet_a
        have hro0 := hrp.1 hd_reop net hnet_a
        simpa [resumedOwn] using hro0

/-- Extending the last incarnation `c` of `pre ++ [c]` with a non-received, non-SYN
event `e` preserves `IncReopens`. -/
theorem incReopens_extendLast_closeAbort {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc M)} {c : Inc M} (hcs : cs nm = pre ++ [c])
    {t : Nat} {e : Ev M}
    (ht : ∀ ev ∈ L, ∀ ta, ev.time = some ta → ta ≤ t)
    (het : e.time = some t)
    (hnrx : ∀ r m, e ≠ .entry (.received r m))
    (hntlt : ∀ t0, e ≠ .entry (.wire (.closed t0 .toListenTimeout)))
    (hiss : (sndState c.agreed (TcpLayerTopRecoverable.extendLast c e).proto).iss =
            (sndState c.agreed c.proto).iss)
    (hok : (TcpLayerTopRecoverable.extendLast c e).Ok cfgOf secret tolPpm cfg) :
    IncReopens cfgOf secret tolPpm (pre ++ [TcpLayerTopRecoverable.extendLast c e]) :=
  incReopens_extendLast_nonToListen hR hnm hcs ht het (fun r m he => absurd he (hnrx r m)) hntlt hiss hok

#print axioms TcpLayerTopCloseReopen.hostReads_proto_ports_match_pair
#print axioms TcpLayerTopCloseReopen.incReopens_extendLast_nonToListen
#print axioms TcpLayerTopCloseReopen.incReopens_extendLast_closeAbort

end TcpLayerTopCloseReopen
