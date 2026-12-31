import RfcFormTcpCalls.LastRules
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Recoverable.FinishOne
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopRecoverable: the master Recoverable theorem from the relation -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRecoverable

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {Message : Type}

section FinishRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim

/-- Helper: `IncLive P (pre ++ [c])` when `P c` holds and every `d ∈ pre` satisfies `P d`. -/
theorem incLive_append_singleton {P : Inc Msg → Prop} {pre : List (Inc Msg)} {c : Inc Msg}
    (hpre : ∀ d ∈ pre, P d) (hc : P c) :
    IncLive P (pre ++ [c]) := by
  induction pre with
  | nil => exact ⟨fun _ => hc, trivial⟩
  | cons a rest ih =>
    exact ⟨fun _ => hpre a List.mem_cons_self, ih (fun d hd => hpre d (List.mem_cons_of_mem _ hd))⟩

theorem incLive_of_forall {P : Inc Msg → Prop} {xs : List (Inc Msg)} (h : ∀ c ∈ xs, P c) :
    IncLive P xs := by
  induction xs with
  | nil => trivial
  | cons a rest ih => exact ⟨fun _ => h a List.mem_cons_self, ih (fun c hc => h c (List.mem_cons_of_mem _ hc))⟩

theorem incLive_mono {P Q : Inc Msg → Prop} (himp : ∀ c, P c → Q c) {xs : List (Inc Msg)}
    (h : IncLive P xs) : IncLive Q xs := by
  induction xs with
  | nil => trivial
  | cons a rest ih => exact ⟨fun hns => himp a (h.1 hns), ih h.2⟩

theorem incFinishedCalls_append_right {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {l ext : List (CallsEv Msg)} {nm : Nat} {c : Inc Msg}
    {oldOffer newOffer : Nat → List (Option Bool)} {oldHandedOff newHandedOff : Bool}
    (h : IncFinishedCalls cfgOf secret tolPpm cfg l nm c oldOffer oldHandedOff)
    (ok : c.Ok cfgOf secret tolPpm cfg newOffer newHandedOff) :
    IncFinishedCalls cfgOf secret tolPpm cfg (l ++ ext) nm c newOffer newHandedOff := by
  obtain ⟨net, networkRead, _, ack, owed, pending, finishedAck, ended, obligations,
    close, abort, retransmit, probe, active⟩ := h
  obtain ⟨net', networkRead', _, trace⟩ := ok
  have same := Option.some.inj (networkRead'.symm.trans networkRead)
  subst net'
  exact ⟨net, networkRead, trace, ackDeadlinesOkCalls_append_right ack, owed, pending,
    finishedAckOkCalls_append_right finishedAck, ended, obligations, close, abort, retransmit, probe,
    active⟩

theorem hostChallengeThrottleOk_without_host_limit
    {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {l : List (CallsEv Msg)} {cookies : Option Cookie.Tag}
    (limit : (cfgOf secret).host.hostChallengeLimit = none) :
    HostChallengeThrottleOk cfgOf secret tolPpm cfg l cookies := by
  intro cs reads i nm tag r more atTag event throttled
  have member := List.mem_of_getElem? atTag
  have inNames : nm ∈ names (toHostLog l) := by
    obtain ⟨pre, post, eq⟩ := List.append_of_mem member
    rw [eq, names_append]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨-, -, -, -, -, own, -, -, correct⟩ := reads.1 nm inNames
  have inEvents : .entry (.received r more) ∈ (subLog nm (toHostLog l)).map Tagged.ev := by
    rw [← event]
    exact List.mem_map_of_mem (subLog_of_mem member)
  rw [own] at inEvents
  obtain ⟨events, inLogs, inEvents⟩ := List.mem_flatten.mp inEvents
  obtain ⟨c, inRecord, rfl⟩ := List.mem_map.mp inLogs
  obtain ⟨net, -, -, trace⟩ := correct c inRecord
  have inEntries : .received r more ∈ entries c.log := by
    obtain ⟨pre, post, ownEq⟩ := List.append_of_mem inEvents
    simp [Conn.log, ownEq, entries_append, entries]
  obtain ⟨k, get⟩ := List.mem_iff_getElem?.mp inEntries
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, challenge, -⟩ := trace
  have impossible := (challenge k r more get).1 throttled
  have limit : (ownConfig cfgOf nm secret).hostChallengeLimit = none := limit
  simp [limit] at impossible

variable {settled : Nat → Nat → Prop}

theorem unmatchedIcmpOk_of_recoverable
    {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {cookies : Option TcpProtoSpec.Cookie.Tag} {l : List (CallsEv Msg)} {t : Nat}
    (h : (HostCalls.form Msg cfgOf secret tolPpm cfg cookies settled).Recoverable l t) :
    UnmatchedIcmpOk cfgOf secret tolPpm cfg l cookies := by
  obtain ⟨ext, -, -, -, -, -, -, safe, -⟩ := h
  intro i t e atEvent protocol pair quote reading reads
  have before := (List.getElem?_eq_some_iff.mp atEvent).1
  have history : (l ++ ext).take i = l.take i :=
    List.take_append_of_le_length (Nat.le_of_lt before)
  have finding := safe i t e (by rwa [List.getElem?_append_left before]) protocol pair quote reading
  rw [history] at finding
  exact finding reads

theorem lastRulesOk_of_recoverable
    {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {cookies : Option TcpProtoSpec.Cookie.Tag} {l : List (CallsEv Msg)} {t : Nat}
    (h : (HostCalls.form Msg cfgOf secret tolPpm cfg cookies settled).Recoverable l t) :
    LastRulesOk cfgOf secret tolPpm cfg l cookies settled := by
  obtain ⟨ext, -, -, -, -, -, -, -, -, safe⟩ := h
  exact lastRulesOk_prefix safe

variable {M Bf Rn Rw Ow : Type}

/-- **Master Shared Finisher (`finished_of_rel_at`):**
Every `TcpTopRel` state with `s.clock.val ≤ t`, `AckDeadlinesOkCalls` on all incarnations,
`FinishedAckOkCalls` on all closed incarnations, `no_abort_call` on live incarnations,
and no missed `needsAck` deadline by `t` on any active row is finished by events at `t`, which end
every connection log (`Finishes`). -/
theorem finished_of_rel_at {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {t : Nat}
    (hClk : ClockInv mem laws config key cookieKey deviceMtu s l)
    (hQ : HostQueueInv mem laws s l)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (ht : s.clock.val ≤ t)
    (hack_all : ∀ nm ∈ names (toHostLog l), ∀ c ∈ cs nm,
      AckDeadlinesOkCalls l nm c.agreed c.proto)
    (hfin_closed : ∀ nm ∈ names (toHostLog l), ∀ c ∈ cs nm,
      ¬ ActiveRowOwns deviceMtu mem laws s l nm c → FinishedAckOkCalls l nm c.agreed c.proto)
    (hno_missed : ∀ i row inc, ActiveRowInc deviceMtu mem laws s cs l i row inc →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        (∃ k tx, idx < k ∧ inc.proto[k]? = some (.sent tx) ∧
          (tx.t < r.t + ackDelayMs ∨ AckDeferredBelow l (slotRecordId i row) r) ∧
          acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        t < r.t + ackDelayMs ∨ AckDeferredBelow l (slotRecordId i row) r)
    (icmp : UnmatchedIcmpOk (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l (tcpCookieTags cookieKey))
    (pathOk : LastRulesOk (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l (tcpCookieTags cookieKey)) :
    ∃ (ext : List (CallsEv Msg)) (cs' : Nat → List (Inc Msg)),
      (∀ e ∈ ext, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e ∧
        e.time = some t) ∧
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ ext)) cs' (tcpCookieTags cookieKey) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Finished (l ++ ext) ∧
      ∀ nm ∈ names (toHostLog (l ++ ext)), nm ∈ names (toHostLog l) ∧
        ∀ c' ∈ cs' nm, ∃ c ∈ cs nm, Finishes c c' := by
  classical
  -- Step 1: Drain all owed resets and pending reports via `drainAll t ost prs`.
  obtain ⟨ost, host, -⟩ := hQ.owed_match
  obtain ⟨prs, hprs, -⟩ := hQ.pending_reports_match
  let dr := drainAll (Message := Msg) t ost prs
  let l1 := l ++ dr
  have hlat_l : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ t := by
    rw [← hClk.clock_eq]; exact ht
  have hhost1 : toHostLog l1 = toHostLog l := by
    simp [l1, dr, toHostLog_append, drainAll_toHostLog]
  have how1 : owedState l1 = some OwedState.empty := by
    unfold owedState at host ⊢
    rw [owedFrom_append, host]
    simp only [Option.bind_some]
    unfold dr drainAll
    rw [owedFrom_append, owedFrom_append, drainReplies_owedFrom]
    simp only [Option.bind_some]
    rw [drainAborts_owedFrom]
    simp only [Option.bind_some]
    exact drainReports_owedFrom t _ prs
  have hpr1 : pendingReports l1 = some [] := by
    unfold pendingReports at hprs ⊢
    rw [pendingReportsFrom_append, hprs]
    simp only [Option.bind_some]
    unfold dr drainAll
    rw [pendingReportsFrom_append, pendingReportsFrom_append, drainReplies_pendingReports]
    simp only [Option.bind_some]
    rw [drainAborts_pendingReports]
    simp only [Option.bind_some]
    exact drainReports_pendingReports t prs
  have hnd1 : NonDecreasing l1 :=
    nonDecreasing_append_const (cfgOf := tcpNamedConfigOf config.receive_bytes deviceMtu) (secret := key)
      (tolPpm := 0) (cfg := tcpEndpointConfig) hClk.non_decreasing hlat_l (drainAll_time t ost prs)
  have hlat1 : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l1 ≤ t := by
    show Machines.Rfc.latest _ (l ++ dr) ≤ t
    rw [Machines.Calls.latest_append]
    refine Nat.max_le.mpr ⟨hlat_l, ?_⟩
    rcases Machines.Calls.latest_le_of_at (r := tcpHostForm config.receive_bytes deviceMtu key
        (tcpCookieTags cookieKey)) (t := t) (es := dr) (fun e he ta hta =>
          Option.some.inj (hta.symm.trans (drainAll_time t ost prs e he))) with le | none_
    · exact le
    · rw [none_]; exact Nat.zero_le _
  have hth1 : ∀ e ∈ toHostLog l1, ∀ ta, e.time = some ta → ta ≤ t := by
    rw [hhost1]
    intro e he ta hta
    exact Nat.le_trans (hClk.host_time_le e he ta hta) ht
  -- Step 2: Collect the finite Nodup list of active record IDs `liveNms` from slots `0 .. n-1`.
  obtain ⟨n, hcount, -⟩ := hRows.count_ok
  let liveNms : List Nat :=
    ((List.range n.val).filterMap fun k =>
      if hk : k < n.val then
        let i : Usize := UScalar.ofNatCore k (by scalar_tac)
        if h : ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) ∧
            row.state ≠ .Closed then
          some (slotRecordId i (Classical.choose h))
        else none
      else none).dedup
  have hlive_nodup : liveNms.Nodup := List.nodup_dedup _
  have hlive_iff : ∀ nm, nm ∈ liveNms ↔
      ∃ i row inc, ActiveRowInc deviceMtu mem laws s cs l i row inc ∧ slotRecordId i row = nm := by
    intro nm
    simp only [liveNms, List.mem_dedup, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨k, hk, hfm⟩
      simp only [hk, ↓reduceDIte] at hfm
      set i : Usize := UScalar.ofNatCore k (by scalar_tac)
      split at hfm
      · rename_i hex
        simp only [Option.some.injEq] at hfm
        set row := Classical.choose hex
        have ⟨hrow, hne_cl⟩ := Classical.choose_spec hex
        have hslot : SlotSome mem s i row := ⟨n, hcount, hk, hrow⟩
        have hwf := hRows.slot_wf i row hslot
        have hex_inc : ∃ inc, (cs (slotRecordId i row)).getLast? = some inc ∧
            RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc := by
          cases hst : row.state with
          | Closed => exact absurd hst hne_cl
          | Listen =>
            obtain ⟨inc, hgl, hm, -⟩ := (hwf.listener hst).2
            exact ⟨inc, hgl, hm⟩
          | _ =>
            have h4 : HasFourTuple row.state := by simp [HasFourTuple, hst]
            obtain ⟨inc, hgl, hm, -⟩ := (hRows.connected hslot h4).matched
            exact ⟨inc, hgl, hm⟩
        obtain ⟨inc, hgl, hm⟩ := hex_inc
        exact ⟨i, row, inc, ⟨hslot, hne_cl, hgl, hm⟩, hfm⟩
      · cases hfm
    · rintro ⟨i, row, inc, ⟨⟨n', hcount', hilt, hrow⟩, hne_cl, -, -⟩, rfl⟩
      have hneq : n' = n := TcpLayerScoreboard.ok_inj (hcount'.symm.trans hcount)
      subst n'
      refine ⟨i.val, hilt, ?_⟩
      simp only [hilt, ↓reduceDIte]
      have hieq : (UScalar.ofNatCore i.val (by scalar_tac) : Usize) = i := by
        cases i; rfl
      have hex : ∃ r0, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows
          (UScalar.ofNatCore i.val (by scalar_tac)) = ok (some r0) ∧ r0.state ≠ .Closed :=
        ⟨row, by rw [hieq]; exact hrow, hne_cl⟩
      simp only [hex, ↓reduceDIte]
      have hrow_eq : Classical.choose hex = row := by
        have h1 := (Classical.choose_spec hex).1
        have h2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows
            (UScalar.ofNatCore i.val (by scalar_tac)) = ok (some row) := by
          rw [hieq]; exact hrow
        exact Option.some.inj (TcpLayerScoreboard.ok_inj (h1.symm.trans h2))
      rw [hrow_eq, hieq]
  let finishedOn (l' : List (CallsEv Msg)) (cs' : Nat → List (Inc Msg)) (nm : Nat) (c : Inc Msg) :=
    IncFinishedCalls (tcpLocalConfigOf (config.receive_bytes nm) deviceMtu) key 0 tcpEndpointConfig l' nm c
      (hostStaleOffer (toHostLog l') cs' nm c) (hostHandedOff (toHostLog l') cs' nm c) ∧
      ∃ before ∈ cs nm, Finishes before c
  have hclosed_fin : ∀ (l' : List (CallsEv Msg)) (cs' : Nat → List (Inc Msg)) (nm : Nat),
      nm ∈ names (toHostLog l) → ∀ c ∈ cs nm, ¬ ActiveRowOwns deviceMtu mem laws s l nm c →
      (∀ c' ∈ cs nm, AckDeadlinesOkCalls l' nm c'.agreed c'.proto) →
      (∀ r, AckDeferredBelow l nm r → AckDeferredBelow l' nm r) →
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l') cs' (tcpCookieTags cookieKey) →
      nm ∈ names (toHostLog l') → c ∈ cs' nm → finishedOn l' cs' nm c := by
    intro l' cs' nm hnm c hc hna hack' hdef_mono reads named member
    have hcl := hRows.closed_inc_ended nm hnm c hc hna
    obtain ⟨net, hnet, how_c, hpab_c, htw_c, hno_c, hcl_c, hab_c, hret_c, hact_c⟩ := hcl.2.1
    obtain ⟨net', hnet', _, trace⟩ := (reads.1 nm named).incOk c member
    have same := Option.some.inj (hnet'.symm.trans hnet)
    subst net'
    have hfinAck : FinishedAckOkCalls l' nm c.agreed c.proto := by
      have h0 := hfin_closed nm hnm c hc hna
      intro i r hi hneeds
      rcases h0 i r hi hneeds with ⟨k, tx, hik, hk, htime, hacks⟩ | ⟨k, e, hik, hk, htime, hend⟩
      · exact Or.inl ⟨k, tx, hik, hk, htime.imp id (hdef_mono r), hacks⟩
      · exact Or.inr ⟨k, e, hik, hk, htime.imp id (hdef_mono r), hend⟩
    exact ⟨⟨net, hnet, trace, hack' c hc, how_c, hpab_c, hfinAck, htw_c, hno_c, hcl_c, hab_c,
      hret_c, fun _ _ _ => .inr (.inr hcl.1), hact_c⟩, c, hc, hcl.1, ⟨[], by simp, rfl⟩, .inl rfl⟩
  -- Step 3: Induct over `todo ⊆ liveNms` (with `todo.Nodup`), finishing each active record in turn!
  have hstep_all : ∀ (todo done : List Nat), todo.Nodup →
      (∀ nm ∈ todo, nm ∈ liveNms) →
      (∀ nm ∈ done, nm ∈ liveNms) →
      (∀ nm, nm ∈ todo → nm ∉ done) →
      ∀ (l_cur : List (CallsEv Msg)) (cs_cur : Nat → List (Inc Msg)),
        (∀ nm r, AckDeferredBelow l nm r → AckDeferredBelow l_cur nm r) →
        HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l_cur) cs_cur (tcpCookieTags cookieKey) →
        TimerRunsWhileKept cs_cur l_cur →
        TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l_cur) →
        owedState l_cur = some OwedState.empty →
        pendingReports l_cur = some [] →
        NonDecreasing l_cur →
        (∀ e ∈ toHostLog l_cur, ∀ ta, e.time = some ta → ta ≤ t) →
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l_cur ≤ t →
        (∀ n, n ∈ names (toHostLog l_cur) ↔ n ∈ names (toHostLog l)) →
        (∀ n, n ∉ done → cs_cur n = cs n) →
        (∀ n ∈ done, (∀ c ∈ cs_cur n, AckDeadlinesOkCalls l_cur n c.agreed c.proto) ∧
          ∀ c ∈ cs_cur n, finishedOn l_cur cs_cur n c) →
        ∃ (ext : List (CallsEv Msg)) (cs_fin : Nat → List (Inc Msg)),
          (∀ e ∈ ext, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e ∧ e.time = some t) ∧
          HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l_cur ++ ext)) cs_fin (tcpCookieTags cookieKey) ∧
          TimerRunsWhileKept cs_fin (l_cur ++ ext) ∧
          owedState (l_cur ++ ext) = some OwedState.empty ∧
          pendingReports (l_cur ++ ext) = some [] ∧
          NonDecreasing (l_cur ++ ext) ∧
          (∀ n, n ∈ names (toHostLog (l_cur ++ ext)) ↔ n ∈ names (toHostLog l)) ∧
          (∀ n, n ∉ (todo ++ done) → cs_fin n = cs n) ∧
          (∀ n ∈ (todo ++ done),
            (∀ c ∈ cs_fin n, AckDeadlinesOkCalls (l_cur ++ ext) n c.agreed c.proto) ∧
            ∀ c ∈ cs_fin n, finishedOn (l_cur ++ ext) cs_fin n c) ∧
          (∀ nm r, AckDeferredBelow l nm r → AckDeferredBelow (l_cur ++ ext) nm r) := by
    intro todo
    induction todo with
    | nil =>
      intro done _ _ _ _ l_cur cs_cur hdef hR_c runs complete how_c hpr_c hnd_c hth_c hlat_c hnames_c hsame_c hdone_c
      exact ⟨[], cs_cur, fun _ h => (by cases h), by simpa using hR_c, by simpa using runs, by simpa using how_c,
        by simpa using hpr_c, by simpa using hnd_c, by simpa using hnames_c, hsame_c,
        by simpa using hdone_c, fun nm r hr => by simpa using hdef nm r hr⟩
    | cons nm rest ih =>
      intro done hnd_td hsub_td hsub_dn hdisj l_cur cs_cur hdef hR_c runs complete how_c hpr_c hnd_c hth_c hlat_c
        hnames_c hsame_c hdone_c
      have hnm_live : nm ∈ liveNms := hsub_td nm List.mem_cons_self
      obtain ⟨i, row, inc, hact_i, hnm_eq⟩ := (hlive_iff nm).mp hnm_live
      have hnm_not_done : nm ∉ done := hdisj nm List.mem_cons_self
      have hcs_nm_eq : cs_cur nm = cs nm := hsame_c nm hnm_not_done
      have hgl : (cs nm).getLast? = some inc := by rw [← hnm_eq]; exact hact_i.2.2.1
      have hcs_ne : cs nm ≠ [] := by intro h0; rw [h0] at hgl; cases hgl
      obtain ⟨pre, last, hsplit⟩ := (List.eq_nil_or_concat (cs nm)).resolve_left hcs_ne
      rw [List.concat_eq_append] at hsplit
      have hlast_eq : last = inc := by
        have : (cs nm).getLast? = some last := by rw [hsplit]; simp
        rw [hgl] at this; exact Option.some.inj this.symm
      subst last
      have hcs_cur_split : cs_cur nm = pre ++ [inc] := hcs_nm_eq.trans hsplit
      have hm_i : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc := by
        rw [← hnm_eq]; exact hact_i.2.2.2
      have hnm_in_cur : nm ∈ names (toHostLog l_cur) := (hnames_c nm).mpr hm_i.in_names
      have hack_nm : AckDeadlinesOkCalls l_cur nm inc.agreed inc.proto := by
        have h0 := hack_all nm hm_i.in_names inc (by rw [hsplit]; simp)
        intro idx j r hij hi hna hge
        rcases h0 idx j r hij hi hna hge with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (hdef nm r h2)
      have hno_missed_nm : ∀ idx r, inc.proto[idx]? = some (.received r) →
          needsAck inc.agreed (inc.proto.take idx) r = true →
          (∃ k tx, idx < k ∧ inc.proto[k]? = some (.sent tx) ∧
            (tx.t < r.t + ackDelayMs ∨ AckDeferredBelow l_cur nm r) ∧
            acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
          t < r.t + ackDelayMs ∨ AckDeferredBelow l_cur nm r := by
        intro idx r hi hna
        have h0 := hno_missed i row inc hact_i idx r hi hna
        rw [hnm_eq] at h0
        rcases h0 with ⟨k, tx, hik, hk, htime, hacks⟩ | hlt | hdb
        · exact Or.inl ⟨k, tx, hik, hk, htime.imp id (hdef nm r), hacks⟩
        · exact Or.inr (Or.inl hlt)
        · exact Or.inr (Or.inr (hdef nm r hdb))
      obtain ⟨ext1, c', hext1_own, hR1, how1', hpr1', hnd1', hth1', hlat1', hnames1', hack_c', hfin_c', complete1, ends1⟩ :=
        finish_one_live_record hR_c complete how_c hpr_c hnd_c hlat_c hth_c hnm_in_cur hcs_cur_split
          hm_i.not_ended hm_i.not_awaiting_rst hm_i.not_pending_abort hm_i.no_owed_rst
          hm_i.no_pending_obl hm_i.no_abort_call hack_nm hno_missed_nm
      let cs_next : Nat → List (Inc Msg) := fun n => if n = nm then pre ++ [c'] else cs_cur n
      obtain ⟨more, goes_on, -⟩ := ends1.2.1
      have runs1 : TimerRunsWhileKept cs_next (l_cur ++ ext1) :=
        (runs.last (inc' := c') (more := more) hcs_cur_split (by simp [cs_next])
          (subLog_length_last hR_c hnm_in_cur hcs_cur_split) (by rw [goes_on]) (by rw [goes_on])
          (fun _ _ => by rw [goes_on]) fun n other _ => by simp [cs_next, other]).append
            (own_keeps_none fun e inside => (hext1_own e inside).1)
      have hdef1 : ∀ nm0 r, AckDeferredBelow l nm0 r → AckDeferredBelow (l_cur ++ ext1) nm0 r :=
        fun nm0 r hr => ackDeferredBelow_append_right (hdef nm0 r hr)
      have hpre_closed : ∀ d ∈ pre, ¬ ActiveRowOwns deviceMtu mem laws s l nm d := by
        intro d hd hown_d
        obtain ⟨_, _, _, _, _, hm'⟩ := hown_d
        have hRec_nm := hR.1 nm hm_i.in_names
        rw [hsplit] at hRec_nm
        have hd_ended : ended d.proto = true := by
          have hgo_end : ∀ (b? : Option (Conn Msg)) (xs : List (Conn Msg)) (z : Conn Msg),
              Linked b? (xs ++ [z]) → ∀ u ∈ xs, ended u.proto = true := by
            intro b? xs z
            induction xs generalizing b? with
            | nil => intro _ _ h; cases h
            | cons a r ih_e =>
              intro hLk u hu
              rcases List.mem_cons.mp hu with rfl | hur
              · cases r with
                | nil => exact hLk.1.1
                | cons _ _ => exact hLk.1.1
              · cases r with
                | nil => cases hur
                | cons _ _ => exact ih_e (some a) hLk.2 u hur
          have hLk := hRec_nm.2.1
          rw [List.map_append] at hLk
          exact hgo_end none (pre.map Inc.toConn) inc.toConn hLk d.toConn (List.mem_map.mpr ⟨d, hd, rfl⟩)
        rw [hm'.not_ended] at hd_ended; cases hd_ended
      have hdone_next : ∀ n ∈ (nm :: done),
          (∀ c0 ∈ cs_next n, AckDeadlinesOkCalls (l_cur ++ ext1) n c0.agreed c0.proto) ∧
          ∀ c ∈ cs_next n, finishedOn (l_cur ++ ext1) cs_next n c := by
        intro n hn
        rcases List.mem_cons.mp hn with hne_eq | hndn
        · subst n
          simp only [cs_next, ↓reduceIte]
          have hpre_ack : ∀ d ∈ pre, AckDeadlinesOkCalls (l_cur ++ ext1) nm d.agreed d.proto := by
            intro d hd
            have h0 := hack_all nm hm_i.in_names d (by rw [hsplit]; exact List.mem_append_left _ hd)
            intro idx j r hij hi hna hge
            rcases h0 idx j r hij hi hna hge with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (hdef1 nm r h2)
          refine ⟨fun c0 hc0 => ?_, fun d hd => ?_⟩
          · rcases List.mem_append.mp hc0 with h1 | h2
            · exact hpre_ack c0 h1
            · simp only [List.mem_singleton] at h2; subst h2; exact hack_c'
          · rcases List.mem_append.mp hd with prior | current
            · have hd_in : d ∈ cs nm := by rw [hsplit]; exact List.mem_append_left _ prior
              exact hclosed_fin (l_cur ++ ext1) cs_next nm hm_i.in_names d hd_in (hpre_closed d prior)
                (fun c0 hc0 => by
                  have h0 := hack_all nm hm_i.in_names c0 hc0
                  intro idx j r hij hi hna hge
                  rcases h0 idx j r hij hi hna hge with h1 | h2
                  · exact Or.inl h1
                  · exact Or.inr (hdef1 nm r h2))
                (hdef1 nm) hR1 ((hnames1' nm).mpr hnm_in_cur)
                (by simpa only [cs_next, ↓reduceIte] using hd)
            · obtain rfl := List.mem_singleton.mp current
              exact ⟨hfin_c', inc, by rw [hsplit]; simp, ends1⟩
        · have hne_nm : n ≠ nm := fun heq => by subst heq; exact hnm_not_done hndn
          simp only [cs_next, hne_nm, ↓reduceIte]
          obtain ⟨h1, h2⟩ := hdone_c n hndn
          refine ⟨fun c0 hc0 => ackDeadlinesOkCalls_append_right (h1 c0 hc0), ?_⟩
          intro c0 hc0
          obtain ⟨_, _, _, active, recordId⟩ := (hlive_iff n).mp (hsub_dn n hndn)
          have namedOriginal : n ∈ names (toHostLog l) := by
            simpa only [recordId] using active.in_names
          have named := (hnames1' n).mpr ((hnames_c n).mpr namedOriginal)
          exact ⟨incFinishedCalls_append_right (h2 c0 hc0).1
            ((hR1.1 n named).incOk c0 (by simp only [cs_next, hne_nm, ↓reduceIte]; exact hc0)), (h2 c0 hc0).2⟩
      have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd_td).2
      have hnm_not_rest : nm ∉ rest := (List.nodup_cons.mp hnd_td).1
      obtain ⟨ext2, cs_fin, hext2_own, hR2, runs2, how2, hpr2, hnd2, hnames2, hsame2, hdone2, hdef2⟩ :=
        ih (nm :: done) hnd_rest (fun x hx => hsub_td x (List.mem_cons_of_mem _ hx))
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | h; exact hnm_live; exact hsub_dn x h)
          (fun x hx hmem => by
            rcases List.mem_cons.mp hmem with rfl | h
            · exact hnm_not_rest hx
            · exact hdisj x (List.mem_cons_of_mem _ hx) h)
          (l_cur ++ ext1) cs_next hdef1 hR1 runs1 complete1 how1' hpr1' hnd1' hth1' hlat1'
          (fun n => (hnames1' n).trans (hnames_c n))
          (fun n hn => by
            have hne1 : n ≠ nm := fun h => hn (by subst h; exact List.mem_cons_self)
            have hnd1 : n ∉ done := fun h => hn (List.mem_cons_of_mem _ h)
            simp only [cs_next, hne1, ↓reduceIte]
            exact hsame_c n hnd1)
          hdone_next
      have heq_l : (l_cur ++ ext1) ++ ext2 = l_cur ++ (ext1 ++ ext2) := List.append_assoc _ _ _
      rw [heq_l] at hR2 runs2 how2 hpr2 hnd2 hnames2 hdone2 hdef2
      refine ⟨ext1 ++ ext2, cs_fin, fun e he => ?_, hR2, runs2, how2, hpr2, hnd2, hnames2, ?_, ?_, hdef2⟩
      · rcases List.mem_append.mp he with h1 | h2
        · exact hext1_own e h1
        · exact hext2_own e h2
      · intro n hn
        apply hsame2 n
        intro hm; apply hn
        simp only [List.mem_append, List.mem_cons] at hm ⊢
        rcases hm with h | rfl | h
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr h
      · intro n hn
        apply hdone2 n
        simp only [List.mem_append, List.mem_cons] at hn ⊢
        rcases hn with (rfl | h) | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
  -- Invoke `hstep_all` on `todo = liveNms, done = []`!
  obtain ⟨ext_live, cs_fin, hext_own, hR_fin, runs_fin, how_fin, hpr_fin, hnd_fin, hnames_fin, hsame_fin, hdone_fin, hdef_fin⟩ :=
    hstep_all liveNms [] hlive_nodup (fun _ h => h) (fun _ h => by cases h) (fun _ _ h => by cases h)
      l1 cs (fun nm r hr => ackDeferredBelow_append_right hr) (by rw [hhost1]; exact hR)
      (hRows.timers_kept.append (own_keeps_none (drainAll_own (cfgOf := tcpNamedConfigOf config.receive_bytes deviceMtu)
        (secret := key) (tolPpm := 0) (cfg := tcpEndpointConfig) t ost prs)))
      (by rw [hhost1]; exact hRows.handOffs_complete) how1 hpr1 hnd1 hth1 hlat1 (fun n => by rw [hhost1]) (fun _ _ => rfl) (fun _ h => by cases h)
  -- Combine `dr ++ ext_live`!
  have allFin : ∀ nm ∈ names (toHostLog (l1 ++ ext_live)), ∀ c ∈ cs_fin nm,
      finishedOn (l1 ++ ext_live) cs_fin nm c := by
    intro nm hnm
    by_cases hlv : nm ∈ liveNms
    · exact (hdone_fin nm (by simp [hlv])).2
    · have hsame : cs_fin nm = cs nm := hsame_fin nm (by simp [hlv])
      intro c member
      have hc : c ∈ cs nm := by rwa [← hsame]
      have hna : ¬ ActiveRowOwns deviceMtu mem laws s l nm c := by
        rintro ⟨i, row, hslot, hne, hnm_eq, hm⟩
        apply hlv
        rw [hlive_iff]
        have hwf := hRows.slot_wf i row hslot
        have hex_inc : ∃ inc, (cs (slotRecordId i row)).getLast? = some inc ∧
            RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc := by
          cases hst : row.state with
          | Closed => exact absurd hst hne
          | Listen =>
            obtain ⟨inc, hgl, hm', -⟩ := (hwf.listener hst).2
            exact ⟨inc, hgl, hm'⟩
          | _ =>
            have h4 : HasFourTuple row.state := by simp [HasFourTuple, hst]
            obtain ⟨inc, hgl, hm', -⟩ := (hRows.connected hslot h4).matched
            exact ⟨inc, hgl, hm'⟩
        obtain ⟨inc, hgl, hm'⟩ := hex_inc
        exact ⟨i, row, inc, ⟨hslot, hne, hgl, hm'⟩, hnm_eq⟩
      exact hclosed_fin (l1 ++ ext_live) cs_fin nm ((hnames_fin nm).mp hnm) c hc hna
        (fun c0 hc0 => by
          have h0 := hack_all nm ((hnames_fin nm).mp hnm) c0 hc0
          intro idx j r hij hi hna0 hge
          rcases h0 idx j r hij hi hna0 hge with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (hdef_fin nm r h2))
        (hdef_fin nm) hR_fin hnm member
  refine ⟨dr ++ ext_live, cs_fin, ?_, by rw [← List.append_assoc]; exact hR_fin, ?_,
    fun nm hnm => ?_⟩
  rotate_right
  · rw [← List.append_assoc] at hnm
    exact ⟨(hnames_fin nm).mp hnm, fun c hc => (allFin nm hnm c hc).2⟩
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact ⟨drainAll_own (cfgOf := tcpNamedConfigOf config.receive_bytes deviceMtu) (secret := key)
        (tolPpm := 0) (cfg := tcpEndpointConfig) t ost prs e h1, drainAll_time t ost prs e h1⟩
    · exact hext_own e h2
  · have hle_eq : l ++ (dr ++ ext_live) = l1 ++ ext_live := (List.append_assoc l dr ext_live).symm
    rw [hle_eq]
    have safe : UnmatchedIcmpOk (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (l ++ (dr ++ ext_live)) (tcpCookieTags cookieKey) := by
      apply unmatchedIcmpOk_append icmp
      intro e mem when feedback eq
      have owned : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e := by
        rcases List.mem_append.mp mem with drained | generated
        · exact drainAll_own (cfgOf := tcpNamedConfigOf config.receive_bytes deviceMtu) (secret := key) (tolPpm := 0)
            (cfg := tcpEndpointConfig) t ost prs e drained
        · exact (hext_own e generated).1
      subst e
      cases owned.1
    refine ⟨⟨cs_fin, hR_fin, runs_fin, ?_, ?_⟩, how_fin, hpr_fin, hnd_fin,
      by rwa [← hle_eq], hostChallengeThrottleOk_without_host_limit rfl,
      by
        rw [← hle_eq]
        have owned : ∀ e ∈ dr ++ ext_live,
            (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e := by
          intro e mem
          rcases List.mem_append.mp mem with drained | generated
          · exact drainAll_own (cfgOf := tcpNamedConfigOf config.receive_bytes deviceMtu) (secret := key) (tolPpm := 0)
              (cfg := tcpEndpointConfig) t ost prs e drained
          · exact (hext_own e generated).1
        exact lastRulesOk_append pathOk
          (fun e mem => CallsEv.sizeQuiet_of_below_nil (owned e mem).1)
          fun e mem => CallsEv.callQuiet_of_above_nil (owned e mem).2⟩
    · intro nm hnm c hc
      by_cases hlv : nm ∈ liveNms
      · exact (hdone_fin nm (by simp [hlv])).1 c hc
      · have hsame : cs_fin nm = cs nm := hsame_fin nm (by simp [hlv])
        rw [hsame] at hc
        have h0 := hack_all nm ((hnames_fin nm).mp hnm) c hc
        intro idx j r hij hi hna hge
        rcases h0 idx j r hij hi hna hge with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (hdef_fin nm r h2)
    · exact fun nm hnm => incLive_of_forall fun c hc => (allFin nm hnm c hc).1

/-- `finished_of_rel_at`, without what the finishing events are. -/
theorem recoverable_of_rel_at {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {t : Nat}
    (hClk : ClockInv mem laws config key cookieKey deviceMtu s l)
    (hQ : HostQueueInv mem laws s l)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (ht : s.clock.val ≤ t)
    (hack_all : ∀ nm ∈ names (toHostLog l), ∀ c ∈ cs nm,
      AckDeadlinesOkCalls l nm c.agreed c.proto)
    (hfin_closed : ∀ nm ∈ names (toHostLog l), ∀ c ∈ cs nm,
      ¬ ActiveRowOwns deviceMtu mem laws s l nm c → FinishedAckOkCalls l nm c.agreed c.proto)
    (hno_missed : ∀ i row inc, ActiveRowInc deviceMtu mem laws s cs l i row inc →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        (∃ k tx, idx < k ∧ inc.proto[k]? = some (.sent tx) ∧
          (tx.t < r.t + ackDelayMs ∨ AckDeferredBelow l (slotRecordId i row) r) ∧
          acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        t < r.t + ackDelayMs ∨ AckDeferredBelow l (slotRecordId i row) r)
    (icmp : UnmatchedIcmpOk (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l (tcpCookieTags cookieKey))
    (pathOk : LastRulesOk (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l (tcpCookieTags cookieKey)) :
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l t := by
  obtain ⟨ext, _, own, _, finished, _⟩ :=
    finished_of_rel_at hClk hQ hR hRows ht hack_all hfin_closed hno_missed icmp pathOk
  exact ⟨ext, fun e he => (own e he).1,
    fun e he ta hta => Nat.le_of_eq (Option.some.inj ((own e he).2.symm.trans hta)), finished⟩

end FinishRecords

/-! ## `RfcFormTcpUniq`-powered `OnTime` & `Recoverable` step lemmas for Phases 1–4 -/

section OnTimeHelpers

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open Machines Machines.Calls

open TcpProtoSpec.HostCalls

open TcpLayerTopInv

open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim

end OnTimeHelpers

end TcpLayerTopRecoverable
