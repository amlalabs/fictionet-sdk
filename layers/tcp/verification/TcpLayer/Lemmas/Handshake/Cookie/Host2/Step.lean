import RfcFormTcpCalls.PathAndReceive
import TcpLayer.Lemmas.Handshake.Cookie.Host2.Reads
import TcpLayer.Lemmas.Handshake.Cookie.Inv.Clock
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Recoverable.Host.Lists

/-!
# The host half of a seated cookie confirmation: `Kept`, `HostReads`, `At`, `OnTime`

RFC 4987 §3.6: one `take_general` on host `s` (relation `TcpTopRel s l h`,
record logs `cs`) seats a cookie connection on the LISTEN row `row` in slot
`at_` (record `nm`) and takes its confirming <ACK> `y`: the calls log grows
by the rebuilt <SYN> `r`, the rebuilt <SYN,ACK> `sx`, the <ACK>
(`openEvs`) and the <ACK>'s reactions `rest` (the urgent report when the
<ACK> carries URG, the first congestion record: `cookieEs`), all at the
call's clock; the layer log grows by the one arrival taken below (`.below
b`). The model is the listen-accept host lemma
(`TcpLayerTopHandshakeArriveListenSyn.arrive_listen_syn_host_and_ontime`).

`cookie_seat_host_and_ontime` concludes, for the record logs `cs'` with
`nm`'s last log opened (`openInc`):

* `Kept` of the new calls log and layer log: the arrival is the only event
  below, nothing goes above, up or down in the call (the rebuilt pair is no
  segment on the wire; the urgent report is queued, not delivered);
* `HostReads` of the new log (`hostReads_cookie_seat`);
* every event is at the call's clock (`At`);
* `OnTime`, given `RowsInv` of the host the take leaves: every event of the
  opened log is at the call's clock, so no ACK of it is due yet.

`ClockInv` and `HostQueueInv` of the new host and log are premises here
(part (c), `TcpLayerCookieInv.seated_groups`). The record logs after the step
are `seatedLogs` (the listen-accept step's: records the log does not name
read as empty).

Native check (probe/opus-pl-p5b2, `cookie_seat_fact.rs`, server 3): 210,698
seated confirmations; in each the call queues no reply in the owed ring,
leaves the host's advice and deferred flags and the other row as they were,
keeps the listener's generation, and the only new report is the urgent one,
on all 70,058 with URG and on none without; every seated row owes an ACK.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataKept TcpLayerTopDataHostBurst TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralGoReads (reactTag)
open TcpLayerCookieShape TcpLayerCookieHost

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerCookieHost2

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- Every event of a log whose events are all at `t` is at `t`; an ACK
deadline `ackDelayMs` after one of them is not reached in it. -/
theorem ackDeadlinesOkCalls_same_time {l : List (CallsEv Msg)} {nm : Nat} {a : Agreed}
    {p : List Event} {t : Nat} (ht : ∀ e ∈ p, e.time = t) :
    AckDeadlinesOkCalls l nm a p := by
  intro i j r0 _ hi _ ⟨e, hj, hle⟩
  have h1 := ht _ (List.mem_of_getElem? hi)
  have h2 := ht _ (List.mem_of_getElem? hj)
  simp only [Event.time] at h1
  rw [h1, h2] at hle
  simp [ackDelayMs] at hle

/-- **The host half of a seated cookie confirmation.** See the module
comment. -/
theorem cookie_seat_host_and_ontime {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s2 : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {now : U64} {b : Bl} {tag : Cookie.Tag}
    {srcA dstA : fictionet_core.addresses.Address} {net0 : fictionet_proto_tcp.segment.Network}
    {sp dp : U16} {p : Pair Address}
    {net : Network} {a : Agreed} {peerMss localMss : Nat}
    {r : Rx} {rm : RecvMore} {sx : Tx} {sm : SendMore} {y : Rx} {ym : RecvMore}
    {optUrg : Option Nat} {cv : CongestionVars} {rest : List (CallsEv Msg)}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (keyed : tcpCookieTags cookieKey = some tag)
    -- The row in LISTEN that takes the <ACK>, and the pair the lookup named.
    (hslot : SlotSome mem s at_ row) (hlis : row.state = .Listen)
    (hcs : cs (slotRecordId at_ row) = init ++ [inc])
    (hclean : TcpLayerTopHandshakeListenSynTrace.ListenClean l (slotRecordId at_ row) row.bound inc)
    (htakes : TcpLayerTopHandshakeSpecs.ListenerTakes mem s row net0 sp dp)
    (hnet_of : network_of srcA dstA = ok (some net0))
    (hp : p = ⟨⟨tcpToAddr dstA, UInt16.ofNat dp.val⟩, ⟨tcpToAddr srcA, UInt16.ofNat sp.val⟩⟩)
    (awaiting : listening (entries inc.log) = true)
    (pairNet : network p = some net)
    (fits : y.seg.header.dstPort = p.localSocket.port ∧ y.seg.header.srcPort = p.remoteSocket.port)
    (before : ∀ e ∈ entries inc.log, e.time ≤ y.t)
    -- The <ACK> confirms a cookie, at the call's clock; the rebuilt segments are the ones it determines.
    (hxt : y.t = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (confirms : Cookie.confirms tag net y.t y.seg = some peerMss)
    (synSeg : r.seg = Cookie.rebuiltSyn net y.seg peerMss)
    (synAckSeg : sx.seg = Cookie.rebuiltSynAck net y.seg localMss)
    (synAt : r.t = y.t) (synAckAt : sx.t = y.t)
    (valid : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 a
      [.received r, .sent sx, .received y])
    (localBound : ∀ address, TcpLayerTopInv.boundToAddr row.bound = some address →
      net.localAddress = address)
    (synTaken : r.d.action = .process) (ackTaken : y.d.action = .process)
    (opens : ListenOpens r.arrival)
    -- The rebuilt <SYN> arrives as the <ACK> did, with its RecvMore.
    (arrivalEq : r.arrival = { y.arrival with segment := r.seg }) (moreEq : rm = ym)
    (ackKept : discardsIngress y.arrival = false)
    (synPassive : r.d.activeOpen = false) (synFresh : r.d.reopen = false)
    (synRoute : r.arrival.returnRoute = none)
    (ackRoute : y.arrival.returnRoute.isSome = true → ym.ipOptions.any ipOptionUnderstood = true)
    (synAddr : rm.localAddress = net.localAddress) (synAckAddr : sm.localAddress = net.localAddress)
    (ackAddr : ym.localAddress = net.localAddress)
    (ttl : sm.ttl = ttlNow tcpEndpointConfig (entries inc.log))
    (synThrottle : r.d.hostThrottled = false ∧ r.d.throttled = false)
    (ackThrottle : y.d.hostThrottled = false ∧ y.d.throttled = false)
    -- The <ACK>'s reactions: the urgent report, if any, and the first congestion record.
    (urgent : UrgentOk a (entries inc.log ++ [.received r rm, .sent sx sm]) y optUrg)
    (record : CongestionRecordOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net a
      (entries inc.log ++ [.received r rm, .sent sx sm] ++ Entry.received y ym ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report y.t (.urgent n))) cv)
    (hrest_host : toHostLog rest =
      (cookieEs y.t optUrg cv).map fun e => HostEv.conn (slotRecordId at_ row) (reactTag e))
    (hrest : ∀ e ∈ rest, IsInternalConnEv (slotRecordId at_ row) y.t e)
    -- What the layer below handed: the <ACK> on the pair.
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment p.remoteSocket.address p.localSocket.address (y.input ym)))
    -- The host the take leaves (part (c)) and its slot `at_`.
    (hclk' : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s2
      (l ++ (openEvs (slotRecordId at_ row) p r rm sx sm y ym ++ rest)))
    (hq' : HostQueueInv mem laws s2 (l ++ (openEvs (slotRecordId at_ row) p r rm sx sm y ym ++ rest)))
    (hs2_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs2_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ = ok (some row'))
    (hs2_ne : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hr'_gen : row'.generation = row.generation)
    (hr'_ft : HasFourTuple row'.state) :
    let R := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := R.clock l now
    let nm := slotRecordId at_ row
    let evs := openEvs nm p r rm sx sm y ym ++ rest
    let cs' := seatedLogs cs (toHostLog l) nm (init ++ [openInc inc p a r rm sx sm y ym (cookieEs y.t optUrg cv)])
    Kept R tcpReading (l ++ evs) (h ++ [.below b]) ∧
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ evs)) cs'
      (tcpCookieTags cookieKey) ∧
    R.At t evs ∧
    (RowsInv mem laws config key cookieKey deviceMtu s2 cs' (l ++ evs) → OnTime R l evs t t) := by
  intro R t nm evs cs'
  set inc' := openInc inc p a r rm sx sm y ym (cookieEs y.t optUrg cv) with hinc'
  have hxt' : y.t = t := hxt
  have hle_l : R.latest l ≤ t := latest_le_clock l now
  have hclk_le_t : s.clock.val ≤ t := by rw [hRel.clock_inv.clock_eq]; exact hle_l
  have hostTimes : ∀ e ∈ toHostLog l, ∀ te, e.time = some te → te ≤ y.t := fun e he te hte =>
    (hRel.clock_inv.host_time_le e he te hte).trans (hxt' ▸ hclk_le_t)
  -- `HostReads`
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ evs)) cs' (tcpCookieTags cookieKey) := by
    have := hostReads_cookie_seat hreads hrows keyed hostTimes hslot hlis hcs hclean htakes hnet_of
      hp awaiting pairNet fits before confirms synSeg synAckSeg synAt synAckAt valid localBound
      synTaken ackTaken opens arrivalEq moreEq ackKept synPassive synFresh synRoute ackRoute synAddr
      synAckAddr
      ackAddr ttl synThrottle ackThrottle urgent record hrest_host
    simpa only [evs, List.append_assoc] using this
  -- `At`
  have hAt : R.At t evs := TcpLayerCookieInv.at_open hxt' synAt synAckAt hrest
  have hlat' : R.latest (l ++ evs) = t :=
    TcpLayerCookieInv.latest_append_at evs l hle_l
      (fun e he => (TcpLayerCookieInv.time_open synAt synAckAt hrest e he).trans (by rw [hxt']))
      (by simp [evs, openEvs])
  -- `Kept`
  have hif := iface_rest (receiveBytes := config.receive_bytes) (key := key) (cookieKey := cookieKey) (deviceMtu := deviceMtu) hrest
  have unmatched : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (l ++ evs) (tcpCookieTags cookieKey) := by
    refine unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1 ?_
    intro event member time error equal
    simp only [evs, openEvs, List.cons_append, List.nil_append, List.mem_cons] at member
    rcases member with rfl | rfl | rfl | member
    · cases equal
    · cases equal
    · cases equal
    · rcases hrest event member with ⟨_, rfl, _, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases equal
  have pathOk : PathAndReceiveOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (l ++ evs) (tcpCookieTags cookieKey) := by
    refine pathAndReceiveOk_append hRel.kept.allowed.2.2.2.2.2.2 ?_ ?_
    all_goals
      intro event member
      simp only [evs, openEvs, List.cons_append, List.nil_append, List.mem_cons] at member
      rcases member with rfl | rfl | rfl | member
      · rfl
      · rfl
      · rfl
      rcases hrest event member with ⟨_, rfl, _, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have hall : R.Allowed (l ++ evs) := by
    obtain ⟨ost, host, -⟩ := hq'.owed_match
    obtain ⟨prs, hprs, -⟩ := hq'.pending_reports_match
    exact ⟨⟨cs', hR'⟩, ⟨ost, host⟩, ⟨prs, hprs⟩, hclk'.non_decreasing, unmatched,
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
      pathOk⟩
  have hsplit : evs = [rebuiltRxEv nm p r rm, rebuiltTxEv nm p sx sm] ++
      (TcpLayerTopDataGeneralProcEvs.procEv nm p y ym :: rest) := rfl
  have hRS_below : List.flatMap R.below [rebuiltRxEv nm p r rm, rebuiltTxEv nm p sx sm] = [] := by
    simp [R, tcpHostForm, HostCalls.form, CallsEv.below, hostBelowToCalls, HostEv.below, Tagged.below,
      TcpProtoSpec.Ev.below, rebuiltRxEv, rebuiltTxEv]
  have hRS_above : List.flatMap R.above [rebuiltRxEv nm p r rm, rebuiltTxEv nm p sx sm] = [] := by
    simp [R, tcpHostForm, HostCalls.form, CallsEv.above, HostEv.above, Tagged.above,
      TcpProtoSpec.Ev.above, rebuiltRxEv, rebuiltTxEv]
  have hRS_up : List.flatMap R.up [rebuiltRxEv nm p r rm, rebuiltTxEv nm p sx sm] = [] := by
    simp [R, tcpHostForm, HostCalls.form, CallsEv.up, HostEv.up, Tagged.up,
      TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.isOpen, rebuiltRxEv, rebuiltTxEv]
  have hRS_down : List.flatMap R.down [rebuiltRxEv nm p r rm, rebuiltTxEv nm p sx sm] = [] := by
    simp [R, tcpHostForm, HostCalls.form, CallsEv.down, HostEv.down, Tagged.down,
      TcpProtoSpec.Ev.down, rebuiltRxEv, rebuiltTxEv]
  have hkept' : Kept R tcpReading (l ++ evs) (h ++ [.below b]) := by
    refine kept_step hRel.kept hall ?_ ?_ ?_ ?_
    · rw [hsplit, List.flatMap_append, hRS_below, List.nil_append, List.flatMap_cons, hif.1,
        List.append_nil]
      subst hp
      simp [R, tcpHostForm, HostCalls.form, CallsEv.below, hostBelowToCalls, HostEv.below, Tagged.below,
        TcpProtoSpec.Ev.below, tookBelow, hb, rebuiltRxEv, rebuiltTxEv,
        TcpLayerTopDataGeneralProcEvs.procEv]
    · rw [hsplit, List.flatMap_append, hRS_above, List.nil_append, List.flatMap_cons, hif.2.1,
        List.append_nil]
      simp [R, tcpHostForm, HostCalls.form, CallsEv.above, HostEv.above, Tagged.above,
        TcpProtoSpec.Ev.above, tookAbove, rebuiltRxEv, rebuiltTxEv, TcpLayerTopDataGeneralProcEvs.procEv]
    · rw [hsplit, List.flatMap_append, hRS_up, List.nil_append, List.flatMap_cons, hif.2.2.1,
        List.append_nil]
      simp only [ups, List.filterMap_cons, List.filterMap_nil, Calls.Ev.asUp,
        R, tcpHostForm, HostCalls.form, CallsEv.up, HostEv.up, Tagged.up, rebuiltRxEv, rebuiltTxEv,
        TcpLayerTopDataGeneralProcEvs.procEv, List.flatMap_cons, List.flatMap_nil,
        TcpProtoSpec.Ev.isOpen, TcpProtoSpec.Ev.up, Bool.false_eq_true, ↓reduceIte,
        List.map_nil, List.nil_append, List.append_nil]
      exact List.Forall₂.nil
    · rw [hsplit, List.flatMap_append, hRS_down, List.nil_append, List.flatMap_cons, hif.2.2.2,
        List.append_nil]
      simp only [downs, List.filterMap_cons, List.filterMap_nil, Calls.Ev.asDown,
        R, tcpHostForm, HostCalls.form, CallsEv.down, HostEv.down, Tagged.down, rebuiltRxEv, rebuiltTxEv,
        TcpLayerTopDataGeneralProcEvs.procEv, List.flatMap_cons, List.flatMap_nil,
        TcpProtoSpec.Ev.down, List.map_nil, List.nil_append, List.append_nil]
      exact List.Forall₂.nil
  refine ⟨hkept', hR', hAt, ?_⟩
  -- `OnTime`
  intro hrows' hrec_t
  have hrm_old : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc := by
    obtain ⟨-, inc0, hlast0, hrm0, -⟩ := (hrows.slot_wf at_ row hslot).listener hlis
    rw [hcs, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
      Option.some.injEq] at hlast0
    subst hlast0
    exact hrm0
  obtain ⟨n_s, hn_s, hlt_s, hrow_at⟩ := hslot
  have hslot2_cases : ∀ j rj, SlotSome mem s2 j rj →
      (j = at_ ∧ rj = row') ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
    intro j rj ⟨n1, hn1, hlt1, hr1⟩
    by_cases hja : j = at_
    · subst hja; rw [hs2_at] at hr1
      exact Or.inl ⟨rfl, (Option.some.inj (TcpLayerScoreboard.ok_inj hr1)).symm⟩
    · rw [hs2_ne j hja] at hr1
      exact Or.inr ⟨hja, n1, hs2_cnt.symm.trans hn1, hlt1, hr1⟩
  have hslot_to_s2 : ∀ j rj, SlotSome mem s j rj →
      (j = at_ ∧ rj = row) ∨ (j ≠ at_ ∧ SlotSome mem s2 j rj) := by
    intro j rj ⟨n1, hn1, hlt1, hr1⟩
    by_cases hja : j = at_
    · subst hja; rw [hrow_at] at hr1
      exact Or.inl ⟨rfl, (Option.some.inj (TcpLayerScoreboard.ok_inj hr1)).symm⟩
    · rw [← hs2_ne j hja] at hr1
      exact Or.inr ⟨hja, n1, hs2_cnt.trans hn1, hlt1, hr1⟩
  have hslot2_at : SlotSome mem s2 at_ row' := ⟨n_s, hs2_cnt.trans hn_s, hlt_s, hs2_at⟩
  have hslot_at : SlotSome mem s at_ row := ⟨n_s, hn_s, hlt_s, hrow_at⟩
  have hrid : slotRecordId at_ row' = nm := by simp [slotRecordId, nm, hr'_gen]
  have hother_ne : ∀ j (rj : conn.Conn Bf Rn), j ≠ at_ → slotRecordId j rj ≠ nm := by
    intro j rj hja heq
    exact hja (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  obtain ⟨hack_all, hfin_closed, hlive_t⟩ :=
    TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable hRel.clock_inv hreads hrows
      hclk_le_t hrec_t
  have hquiet := TcpLayerCookieInv.quiet_open (nm := nm) (p := p) (rm := rm) (sm := sm) (ym := ym)
    synAt synAckAt hrest
  have hnames' : ∀ n, n ∈ names (toHostLog (l ++ evs)) ↔ n ∈ names (toHostLog l) := by
    intro n
    rw [toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append]
    constructor
    · rintro (hn | hn)
      · exact hn
      · rw [names_of_quiet hquiet n hn]; exact hrm_old.in_names
    · exact Or.inl
  have hcs'_nm : cs' nm = init ++ [inc'] := by simp [cs', seatedLogs, hinc']
  have hcs'_other : ∀ n, n ≠ nm → n ∈ names (toHostLog l) → cs' n = cs n :=
    fun n hn hin => by simp [cs', seatedLogs, hn, hin]
  have hcs'_sub : ∀ n c, n ∈ names (toHostLog l) → c ∈ cs' n → (n = nm ∧ c = inc') ∨ c ∈ cs n := by
    intro n c hin hc
    by_cases hnn : n = nm
    · subst hnn
      rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc
      rcases hc with h1 | rfl
      · right; rw [hcs]; exact List.mem_append_left _ h1
      · left; exact ⟨rfl, rfl⟩
    · rw [hcs'_other n hnn hin] at hc; exact Or.inr hc
  have hproto' : inc'.proto = [.received r, .sent sx, .received y] := openInc_proto hclean.1
  have hproto_t : ∀ e ∈ inc'.proto, e.time = y.t := by
    rw [hproto']
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact synAt
    · exact synAckAt
    · rfl
  have hown_len : inc'.own.length ≠ inc.own.length := by
    simp only [hinc', openInc, List.length_append, List.length_cons, List.length_map, List.length_nil]
    omega
  -- the last log of a live record is its last
  have hlast_of_live : ∀ n c, n ∈ names (toHostLog l) → c ∈ cs n → ended c.proto = false →
      (cs n).getLast? = some c := by
    intro n c hn hc hne
    have hrec_n := hreads.1 n hn
    have hne_cs : cs n ≠ [] := by intro h0; rw [h0] at hc; cases hc
    have hsp : cs n = (cs n).dropLast ++ [(cs n).getLast hne_cs] :=
      (List.dropLast_append_getLast hne_cs).symm
    rw [hsp, List.mem_append, List.mem_singleton] at hc
    rcases hc with hdl | rfl
    · exfalso
      have hlk := hrec_n.2.1; rw [hsp] at hlk
      have := Uniq.ended_of_mem_init_linked (cs n).dropLast ((cs n).getLast hne_cs) hlk c hdl
      rw [hne] at this; cases this
    · exact List.getLast?_eq_some_getLast hne_cs
  apply TcpLayerTopRecoverable.recoverable_of_rel_at hclk' hq' hR' hrows'
    (by rw [hclk'.clock_eq, hlat'])
  · -- `AckDeadlinesOkCalls` for every log
    intro n hn c hc
    have hn_l := (hnames' n).mp hn
    rcases hcs'_sub n c hn_l hc with ⟨rfl, rfl⟩ | hc_old
    · exact ackDeadlinesOkCalls_same_time hproto_t
    · exact TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right (hack_all n hn_l c hc_old)
  · -- `FinishedAckOkCalls` for every closed log
    intro n hn c hc hna
    have hn_l := (hnames' n).mp hn
    rcases hcs'_sub n c hn_l hc with ⟨rfl, rfl⟩ | hc_old
    · exfalso
      obtain ⟨inc1, hlast1, hrm1, -⟩ := ((hrows'.slot_wf at_ row' hslot2_at).connected hr'_ft).matched
      rw [hrid, hcs'_nm, List.getLast?_append_of_ne_nil init (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq] at hlast1
      subst hlast1
      rw [hrid] at hrm1
      exact hna ⟨at_, row', hslot2_at, (by intro hc0; rw [hc0] at hr'_ft; exact hr'_ft), hrid, hrm1⟩
    · have hna_old : ¬ ActiveRowOwns deviceMtu mem laws s l n c := by
        rintro ⟨j, rj, hsj, hne_cl, hid, hrmj⟩
        rcases hslot_to_s2 j rj hsj with ⟨hja, hrjeq⟩ | ⟨hja, hs2j⟩
        · have hn_eq : n = nm := by rw [← hid, hja, hrjeq]
          subst hn_eq
          have hc_last := hlast_of_live _ c hn_l hc_old hrmj.not_ended
          rw [hcs, List.getLast?_append_of_ne_nil init (List.cons_ne_nil _ _),
            List.getLast?_singleton, Option.some.injEq] at hc_last
          subst hc_last
          rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc
          rcases hc with hin_init | heq_inc
          · have hlk := (hreads.1 _ hrm_old.in_names).2.1
            rw [hcs] at hlk
            have := Uniq.ended_of_mem_init_linked init inc hlk inc hin_init
            rw [hrmj.not_ended] at this; cases this
          · exact hown_len (congrArg (fun x : Inc Msg => x.own.length) heq_inc).symm
        · have hnm_ne : n ≠ nm := by rw [← hid]; exact hother_ne j rj hja
          have hc_last := hlast_of_live n c hn_l hc_old hrmj.not_ended
          have hwf2 := hrows'.slot_wf j rj hs2j
          have hcs'_eq : cs' n = cs n := hcs'_other n hnm_ne hn_l
          cases hstj : rj.state with
          | Closed => exact absurd hstj hne_cl
          | Listen =>
            obtain ⟨-, inc2, hlast2, hrm2, -⟩ := hwf2.listener hstj
            rw [hid, hcs'_eq, hc_last] at hlast2
            obtain rfl := Option.some.inj hlast2
            exact hna ⟨j, rj, hs2j, hne_cl, hid, by rwa [hid] at hrm2⟩
          | _ =>
            have hftj : HasFourTuple rj.state := by simp [HasFourTuple, hstj]
            obtain ⟨_, hlast2, hrm2, -⟩ := (hwf2.connected hftj).matched
            rw [hid, hcs'_eq, hc_last] at hlast2
            obtain rfl := Option.some.inj hlast2
            exact hna ⟨j, rj, hs2j, hne_cl, hid, by rwa [hid] at hrm2⟩
      exact TcpLayerTopRecoverable.finishedAckOkCalls_append_right (hfin_closed n hn_l c hc_old hna_old)
  · -- no ACK deadline missed by `t` on an active row
    intro j rj incj ⟨hs2j, hne_cl, hlastj, hrmj⟩ idx r0 hi hna
    rcases hslot2_cases j rj hs2j with ⟨hja, hrjeq⟩ | ⟨hja, hs_old⟩
    · subst hja; subst hrjeq
      rw [hrid, hcs'_nm, List.getLast?_append_of_ne_nil init (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq] at hlastj
      subst hlastj
      have h0 := hproto_t _ (List.mem_of_getElem? hi)
      simp only [Event.time] at h0
      right; left
      rw [h0, hxt']
      simp [ackDelayMs]
    · have hnm_ne : slotRecordId j rj ≠ nm := hother_ne j rj hja
      have hnm_l : slotRecordId j rj ∈ names (toHostLog l) := (hnames' _).mp hrmj.in_names
      rw [hcs'_other _ hnm_ne hnm_l] at hlastj
      have hwf_old := hrows.slot_wf j rj hs_old
      have hrm_old_j : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId j rj) rj incj := by
        cases hstj : rj.state with
        | Closed => exact absurd hstj hne_cl
        | Listen =>
          obtain ⟨-, inc0, hlast0, hrm0, -⟩ := hwf_old.listener hstj
          rw [hlastj] at hlast0; obtain rfl := Option.some.inj hlast0; exact hrm0
        | _ =>
          have hftj : HasFourTuple rj.state := by simp [HasFourTuple, hstj]
          obtain ⟨_, hlast0, hrm0, -⟩ := (hwf_old.connected hftj).matched
          rw [hlastj] at hlast0; obtain rfl := Option.some.inj hlast0; exact hrm0
      rcases hlive_t j rj incj ⟨hs_old, hne_cl, hlastj, hrm_old_j⟩ idx r0 hi hna with
        ⟨k, tx, hik, hk, htime, hacks⟩ | hlt | hdb
      · exact Or.inl ⟨k, tx, hik, hk,
          htime.imp id TcpLayerTopRecoverable.ackDeferredBelow_append_right, hacks⟩
      · exact Or.inr (Or.inl hlt)
      · exact Or.inr (Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdb))
  · exact unmatched
  · exact pathOk

#print axioms cookie_seat_host_and_ontime

end TcpLayerCookieHost2
