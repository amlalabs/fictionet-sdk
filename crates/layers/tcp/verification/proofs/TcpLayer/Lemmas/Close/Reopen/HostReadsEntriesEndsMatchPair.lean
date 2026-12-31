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
      | .entry (.user _ c) | .rebuilt (.user _ c) => isListenerSetting c
      | _ => false)) = [] := by
    suffices ∀ xs : List (Ev M),
        (∀ e ∈ xs, ∃ t c, (e = .entry (.user t c) ∨ e = .rebuilt (.user t c)) ∧
          isListenerSetting c = true) →
        proj (entries xs) = [] by
      apply this
      intro e he
      have hf := (List.mem_filter.mp he).2
      cases e with
      | entry en =>
        cases en with
        | user t c => exact ⟨t, c, Or.inl rfl, hf⟩
        | _ => simp at hf
      | rebuilt en =>
        cases en with
        | user t c => exact ⟨t, c, Or.inr rfl, hf⟩
        | _ => simp at hf
      | _ => simp at hf
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      obtain ⟨t, c, hx, hc⟩ := hxs x (List.mem_cons_self ..)
      have hent : entries (x :: rest) = Entry.user t c :: entries rest := by
        rcases hx with rfl | rfl <;> rfl
      rw [hent]
      have hne : c ≠ .close := by intro h; subst h; simp [isListenerSetting, UserCall.isSetting] at hc
      have hev : (Entry.user t c : Entry M).event? = none := by
        cases c <;> simp_all [Entry.event?]
      show (Entry.user t c :: entries rest).filterMap Entry.event? = []
      simp only [List.filterMap_cons, hev]
      exact ih (fun e he => hxs e (List.mem_cons_of_mem _ he))
  exact (congrArg (proj (entries (startPrefix a l)) ++ ·) hnil).trans (List.append_nil _)

/-- In `HostReads`, if a record `nm` has `c ∈ cs nm` and `phase c.agreed c.proto ≠ .start`,
then every `.sent` or `.received` event in `c.proto` carries `c.pair`'s `(localPort, remotePort)`. -/
theorem hostReads_proto_ports_match_pair {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret M : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies)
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
    obtain ⟨en0, x0, hx0, hshape, hpr⟩ := mem_proj_entries hev
    cases en0 with
    | sent x m =>
      simp only [Entry.event?, Option.some.injEq] at hpr; subst hpr
      simp only [portOfEvent, Option.some.injEq] at hy; subst hy
      have h1 := hown c hc x0 hx0
        x.seg.header.srcPort x.seg.header.dstPort m.localAddress
        (by rcases hshape with rfl | rfl <;> rfl)
      exact Prod.ext h1.1 h1.2.1
    | received r m =>
      simp only [Entry.event?, Option.some.injEq] at hpr; subst hpr
      simp only [portOfEvent, Option.some.injEq] at hy; subst hy
      have h1 := hown c hc x0 hx0
        r.seg.header.dstPort r.seg.header.srcPort m.localAddress
        (by rcases hshape with rfl | rfl <;> rfl)
      exact Prod.ext h1.1 h1.2.1
    | wire w =>
      simp only [Entry.event?, Option.some.injEq] at hpr; subst hpr
      have hmem_log : x0 ∈ c.log := List.mem_append_right _ hx0
      have hsh := htr_c.1 (.wire w) (by
        rcases hshape with rfl | rfl
        · exact mem_entries_of_entry hmem_log
        · exact mem_entries_of_rebuilt hmem_log)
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
        | resumed _ => simp only [hst] at hcar_match

/-- In `HostReads`, every `.sent` or `.received` entry in `entries c.log`
(including `c.carried`!) carries `c.pair`'s `(localPort, remotePort, localAddress)`. -/
theorem hostReads_entries_ends_match_pair {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret M : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies)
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

/-- Extending the last incarnation `c` of `pre ++ [c]` with any event `e` whose
protocol projection does not end in a `.toListen` reception (e.g., `.user`,
`.sent`, `.wire .closed`, `.report`, or any `.received` with `action ≠ .toListen`)
preserves `IncReopens` (via `ReopenOkUntimed`). -/
theorem incReopens_extendLast_nonToListen {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret M : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc M)} {c : Inc M} (hcs : cs nm = pre ++ [c])
    {t : Nat} {e : Ev M}
    (_ht : ∀ ev ∈ L, ∀ ta, ev.time = some ta → ta ≤ t)
    (_het : e.time = some t)
    (hntl : ∀ r m, e = .entry (.received r m) → r.d.action ≠ .toListen)
    (hntlt : ∀ t0, e ≠ .entry (.wire (.closed t0 .toListenTimeout)))
    (hiss : (sndState c.agreed (TcpLayerTopRecoverable.extendLast c e).proto).iss =
            (sndState c.agreed c.proto).iss)
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (hok : (TcpLayerTopRecoverable.extendLast c e).Ok (ownConfig cfgOf nm) secret tolPpm cfg staleOffer handedOff)
    (hrb : ∀ en, e ≠ .rebuilt en := by
      intro _ h; first | cases h | simp (config := { zetaDelta := true }) at h) :
    IncReopens (ownConfig cfgOf nm) secret tolPpm (pre ++ [TcpLayerTopRecoverable.extendLast c e]) := by
  set c' := TcpLayerTopRecoverable.extendLast c e with hc'
  have hrec := hR.1 nm hnm
  obtain ⟨_, hlink, hpairs, hreop, _, _, _, _, _⟩ := hrec
  rw [hcs] at hlink hpairs hreop
  obtain ⟨net_c, hnet_c, -, htr_c'⟩ := hok
  have hvu_c' : ValidTraceUntimed (ownConfig cfgOf nm) secret net_c tolPpm c.agreed c'.proto :=
    htr_c'.2.2.2.2.1
  have hproto_c' : c'.proto = c.proto ++ proj (entries [e]) := proto_extend_eq c e
  have hnot_tl_last : ∀ ev ∈ proj (entries [e]), ∀ z, ev = Event.received z → z.d.action ≠ .toListen := by
    intro ev hev z hz
    obtain ⟨en0, x0, hx0, hshape, hpr⟩ := mem_proj_entries hev
    rw [List.mem_singleton] at hx0
    subst x0
    rcases hshape with hev0 | hev0
    swap
    · exact False.elim (hrb en0 hev0)
    cases en0 with
    | received r m =>
      simp only [Entry.event?, Option.some.injEq] at hpr; rw [← hpr] at hz
      obtain rfl := Event.received.inj hz
      exact hntl r m hev0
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
    obtain ⟨en0, x0, hx0, hshape, hpr⟩ := mem_proj_entries hev
    rw [List.mem_singleton] at hx0
    subst x0
    rcases hshape with hev0 | hev0
    swap
    · exact False.elim (hrb en0 hev0)
    cases en0 with
    | wire w =>
      simp only [Entry.event?, Option.some.injEq] at hpr; subst hpr; subst ht0
      exact hntlt t0 hev0
    | sent _ _ => simp [Entry.event?] at hpr; subst hpr; cases ht0
    | received _ _ => simp [Entry.event?] at hpr; subst hpr; cases ht0
    | user _ uc => cases uc <;> simp [Entry.event?] at hpr; subst hpr; cases ht0
    | _ => simp [Entry.event?] at hpr
  -- Walk `pre` inductively to build `IncReopens (pre ++ [c'])`
  suffices ∀ (before : Option (Conn M)) (xs : List (Inc M)),
      Linked before ((xs ++ [c]).map Inc.toConn) →
      PairsLinked (xs ++ [c]) →
      IncReopens (ownConfig cfgOf nm) secret tolPpm (xs ++ [c]) →
      IncReopens (ownConfig cfgOf nm) secret tolPpm (xs ++ [c']) by
    exact this none pre hlink hpairs hreop
  intro before xs
  induction xs generalizing before with
  | nil => intro _ _ _; trivial
  | cons a rest ih =>
    intro hlk hpl hrp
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
          (by simpa [Linked] using hlk.2) (by simpa [PairsLinked] using hpl.2) hrp.2⟩
        have hro0 := hrp.1 hd_reop net hnet_a
        cases hcr : c.start with
        | resumed _ =>
          have follows : Follows (some a.toConn) d.toConn c.toConn := by
            simp only [List.cons_append, List.nil_append, List.map_cons, Linked] at hlk
            exact hlk.2.1
          obtain ⟨_, _, carried⟩ := follows
          simp only [hcr] at carried
        | fresh | listen | reopened =>
          have hcr_is : c.start.isResumed = false := by simp [hcr, Start.isResumed]
          have hcr'_is : c'.start.isResumed = false := hcr_is
          simpa [resumedOwn, hcr_is, hcr'_is] using hro0
      | cons e0 es =>
        simp only [List.cons_append, IncReopens] at hrp ⊢
        refine ⟨?_, ih (some a.toConn)
          (by simpa [Linked] using hlk.2) (by simpa [PairsLinked] using hpl.2) hrp.2⟩
        intro hd_reop net hnet_a
        have hro0 := hrp.1 hd_reop net hnet_a
        simpa [resumedOwn] using hro0

/-- Extending the last incarnation `c` of `pre ++ [c]` with a non-received, non-SYN
event `e` preserves `IncReopens`. -/
theorem incReopens_extendLast_closeAbort {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret M : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc M)} {c : Inc M} (hcs : cs nm = pre ++ [c])
    {t : Nat} {e : Ev M}
    (ht : ∀ ev ∈ L, ∀ ta, ev.time = some ta → ta ≤ t)
    (het : e.time = some t)
    (hnrx : ∀ r m, e ≠ .entry (.received r m))
    (hntlt : ∀ t0, e ≠ .entry (.wire (.closed t0 .toListenTimeout)))
    (hiss : (sndState c.agreed (TcpLayerTopRecoverable.extendLast c e).proto).iss =
            (sndState c.agreed c.proto).iss)
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (hok : (TcpLayerTopRecoverable.extendLast c e).Ok (ownConfig cfgOf nm) secret tolPpm cfg staleOffer handedOff)
    (hrb : ∀ en, e ≠ .rebuilt en := by
      intro _ h; first | cases h | simp (config := { zetaDelta := true }) at h) :
    IncReopens (ownConfig cfgOf nm) secret tolPpm (pre ++ [TcpLayerTopRecoverable.extendLast c e]) :=
  incReopens_extendLast_nonToListen hR hnm hcs ht het (fun r m he => absurd he (hnrx r m)) hntlt hiss hok
    hrb

#print axioms TcpLayerTopCloseReopen.hostReads_proto_ports_match_pair
#print axioms TcpLayerTopCloseReopen.incReopens_extendLast_nonToListen
#print axioms TcpLayerTopCloseReopen.incReopens_extendLast_closeAbort

end TcpLayerTopCloseReopen
