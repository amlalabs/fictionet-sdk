import TcpLayer.Lemmas.Handshake.Cookie.Probe.Ctx
import TcpLayer.Lemmas.Handshake.Cookie.Probe.OpenTrace
import TcpLayer.Lemmas.Handshake.Cookie.Host2.SeatOnTime
import TcpLayer.Lemmas.Handshake.Cookie.Host.IncOk
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess

/-!
# The host half of a seated window probe

RFC 4987 §3.6 with RFC 9293 §3.10.7.4: the record of the LISTEN row logs the
rebuilt <SYN> and <SYN,ACK> at the probe's ISN and then the probe, which it
answers with an <ACK> (owed, not processed: no reaction entries). The host's
reading of the grown log (`HostReads` at `seatedLogs` with the record's final
log `probeOf`), the layer's record (`Kept`), and the events' timing (`At`,
`OnTime`).

The counterpart of the <ACK> case's
`TcpLayerCookieHost2.cookie_seat_host_and_ontime`, with no reaction events:
both are `seat_host_and_ontime_of_reads` over `hostReads_seat_open`. What the
probe does to the opened log differs: it is not processed, so the log has not
ended by `ended_snoc_nonProcessReply`, and the opened log meets its rules by
`openInc_ok_of_trace` from `probe_open_trace`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataGeneralProcEvs TcpLayerTopDataHostBurst TcpLayerTopDataKept
open TcpLayerCookieShape TcpLayerCookieHost2

set_option autoImplicit false

namespace TcpLayerCookieProbe

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- **The host half of a seated window probe.** See the module comment. -/
theorem probe_seat_host_and_ontime {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s2 : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {now : U64} {b : Bl} {tag : Cookie.Tag}
    {srcA dstA : fictionet_core.addresses.Address} {net0 : fictionet_proto_tcp.segment.Network}
    {sp dp : U16} {p : Pair Address}
    {net : Network} {a : Agreed} {peerMss localMss : Nat}
    {r : Rx} {rm : RecvMore} {sx : Tx} {sm : SendMore} {y : Rx} {ym : RecvMore}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (keyed : tcpCookieTags cookieKey = some tag)
    -- The row in LISTEN that takes the probe, and the pair the lookup named.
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
    -- The probe confirms a cookie, at the call's clock; the rebuilt segments are the ones it determines.
    (hxt : y.t = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    {irs : UInt32} (confirms : Cookie.confirms tag net y.t y.seg = some (peerMss, irs))
    (synSeg : r.seg = Cookie.rebuiltSyn net y.seg irs peerMss)
    (synAckSeg : sx.seg = Cookie.rebuiltSynAck net y.seg irs localMss)
    (synAt : r.t = y.t) (synAckAt : sx.t = y.t)
    (valid : ValidTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0 a
      [.received r, .sent sx, .received y])
    (localBound : ∀ address, TcpLayerTopInv.boundToAddr row.bound = some address →
      net.localAddress = address)
    (synTaken : r.d.action = .process) (answered : y.d.action = .replyAck)
    (opens : ListenOpens r.arrival)
    (unmapped : TcpEffect.mappedOf net0 = false)
    -- The rebuilt <SYN> arrives as the probe did, with its RecvMore.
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
    -- What the layer below handed: the probe on the pair.
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment p.remoteSocket.address p.localSocket.address (y.input ym)))
    -- The host the take leaves (part (c)) and its slot `at_`.
    (hclk' : ClockInv mem laws config key cookieKey deviceMtu s2
      (l ++ (openEvs (slotRecordId at_ row) p r rm sx sm y ym)))
    (hq' : HostQueueInv mem laws s2 (l ++ (openEvs (slotRecordId at_ row) p r rm sx sm y ym)))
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
    let evs := openEvs nm p r rm sx sm y ym
    let cs' := seatedLogs cs (toHostLog l) nm (init ++ [TcpLayerCookieProbe.probeOf inc p a r rm sx sm y ym])
    Kept R tcpReading (l ++ evs) (h ++ [.below b]) ∧
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ evs)) cs'
      (tcpCookieTags cookieKey) ∧
    R.At t evs ∧
    (RowsInv mem laws config key cookieKey deviceMtu s2 cs' (l ++ evs) → OnTime R l evs t t) := by
  have hclk_le : s.clock.val ≤ y.t := by
    rw [hxt, hRel.clock_inv.clock_eq]; exact latest_le_clock l now
  have hostTimes : ∀ e ∈ toHostLog l, ∀ te, e.time = some te → te ≤ y.t := fun e he te hte =>
    (hRel.clock_inv.host_time_le e he te hte).trans hclk_le
  -- the record's log in LISTEN
  have hrm_old : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc := by
    obtain ⟨-, inc0, hlast0, hrm0, -⟩ := (hrows.slot_wf at_ row hslot).listener hlis
    rw [hcs, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
      Option.some.injEq] at hlast0
    subst hlast0
    exact hrm0
  have reads := hreads.1 _ hrm_old.in_names
  rw [hcs] at reads
  have hmem : inc ∈ init ++ [inc] := List.mem_append_right _ (List.mem_singleton_self _)
  have hstart := TcpLayerTopHandshakeListenSynTrace.inc_start_fresh_or_listen reads hclean.1
  have notReopened : inc.start.isReopened = false := by
    rcases hstart with h0 | h0 <;> rw [h0] <;> rfl
  obtain ⟨oldNet, -, -, checked⟩ := reads.incOk inc hmem
  rw [notReopened] at checked
  -- the record's log with the rebuilt pair and the probe meets the endpoint rules
  have opened3 := TcpLayerCookieTrace.probe_open_trace (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu)
    key (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key oldNet net inc.agreed a tcpEndpointConfig
    row.bound (entries inc.log) tag peerMss localMss r rm sx sm y ym checked hclean.2.2.1 awaiting before
    (TcpLayerCookieHost.validNil_of_valid valid) rfl localBound confirms synSeg synAckSeg synAt synAckAt
    valid synTaken answered synPassive synFresh synRoute ackRoute synAddr synAckAddr ackAddr ttl
    synThrottle ackThrottle
  have notDropped : ∀ (i : Nat) (x : Rx) (m : RecvMore),
      (entries inc.log ++ [Entry.received r rm, .sent sx sm, .received y ym])[i]? =
        some (Entry.received x m) → x.d.action ≠ RxAction.dropSilent := by
    intro i x m at_i
    rcases List.mem_append.mp (List.mem_of_getElem? at_i) with inLog | inThree
    · exact absurd (hclean.2.2.1 _ inLog) (by simp [TcpLayerTopHandshakeListenSynTrace.ListenEntryOk])
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at inThree
      rcases inThree with h0 | h0 | h0
      · obtain ⟨rfl, rfl⟩ := Entry.received.inj h0; rw [synTaken]; nofun
      · cases h0
      · obtain ⟨rfl, rfl⟩ := Entry.received.inj h0; rw [answered]; nofun
  have incOk : ∀ offer handed, (TcpLayerCookieShape.openInc inc p a r rm sx sm y ym []).Ok
      (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key 0 tcpEndpointConfig offer handed :=
    fun _ _ => TcpLayerCookieHost.openInc_ok_of_trace (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key
      tcpEndpointConfig (reads.incOk inc hmem) hstart hclean.2.1 pairNet opened3 notDropped
      (fun h0 => by rw [List.append_nil]; exact h0) (fun e he => by cases he)
  -- the probe is not processed: the opened log has not ended
  have notEnded : ended ([Event.received r, .sent sx] ++ proj ([Entry.received y ym] : List (Entry Msg))) = false := by
    show ended ([Event.received r, .sent sx] ++ [.received y]) = false
    rw [TcpLayerTopDataArriveRfcCore.ended_snoc_nonProcessReply _ _ (Or.inl answered)]
    simp [ended, withPrefix, withPrefixAux, awaitingRstClose, lastRxTx, synTaken]
  have hproto' : (TcpLayerCookieShape.openInc inc p a r rm sx sm y ym []).proto =
      [.received r, .sent sx, .received y] := by
    show proj (entries (TcpLayerCookieShape.openInc inc p a r rm sx sm y ym []).log) = _
    rw [TcpLayerCookieHost.openInc_entries, List.append_nil, Uniq.proj_append,
      show proj (entries inc.log) = inc.proto from rfl, hclean.1]
    rfl
  have hR := hostReads_seat_open (es := []) (rest := []) hreads hrows keyed hostTimes hslot hlis hcs
    hclean htakes hnet_of hp pairNet fits confirms synSeg synAckSeg synAt synAckAt synTaken opens
    unmapped arrivalEq moreEq ackKept synAddr synAckAddr ackAddr (fun e he => by cases he) rfl notEnded incOk
  have core := seat_host_and_ontime_of_reads (es := []) (rest := []) hRel hreads hrows hslot hlis hcs
    hclean hp synAt synAckAt hxt (by simpa only [List.append_assoc] using hR) hproto'
    (fun e he => by cases he) hb
    (by rw [List.append_nil]; exact hclk') (by rw [List.append_nil]; exact hq') hs2_cnt hs2_at hs2_ne
    hr'_gen hr'_ft
  simpa only [List.append_nil, probeOf] using core

end TcpLayerCookieProbe
