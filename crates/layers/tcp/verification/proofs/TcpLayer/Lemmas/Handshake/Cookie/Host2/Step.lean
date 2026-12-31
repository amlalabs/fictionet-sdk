import TcpLayer.Lemmas.Handshake.Cookie.Host2.Reads
import TcpLayer.Lemmas.Handshake.Cookie.Host2.SeatOnTime

/-!
# The host half of a seated cookie confirmation: `Kept`, `HostReads`, `At`, `OnTime`

Wrapper over `seat_host_and_ontime_of_reads` (`SeatOnTime.lean`) and
`hostReads_cookie_seat` (`Reads.lean`).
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

namespace TcpLayerCookieHost2

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- **The host half of a seated cookie confirmation.** -/
theorem cookie_seat_host_and_ontime {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s2 : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {now : U64} {b : Bl} {tag : Cookie.Tag}
    {srcA dstA : fictionet_core.addresses.Address} {net0 : fictionet_proto_tcp.segment.Network}
    {sp dp : U16} {p : Pair Address}
    {net : Network} {a : Agreed} {peerMss localMss : Nat}
    {r : Rx} {rm : RecvMore} {sx : Tx} {sm : SendMore} {y : Rx} {ym : RecvMore}
    {optUrg : Option Nat} {cv : CongestionVars} {rest : List (CallsEv Msg)}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (keyed : tcpCookieTags cookieKey = some tag)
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
    (hxt : y.t = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    {irs : UInt32} (confirms : Cookie.confirms tag net y.t y.seg = some (peerMss, irs))
    (synSeg : r.seg = Cookie.rebuiltSyn net y.seg irs peerMss)
    (synAckSeg : sx.seg = Cookie.rebuiltSynAck net y.seg irs localMss)
    (synAt : r.t = y.t) (synAckAt : sx.t = y.t)
    (valid : ValidTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0 a
      [.received r, .sent sx, .received y])
    (localBound : ∀ address, TcpLayerTopInv.boundToAddr row.bound = some address →
      net.localAddress = address)
    (synTaken : r.d.action = .process) (ackTaken : y.d.action = .process)
    (opens : ListenOpens r.arrival)
    (unmapped : TcpEffect.mappedOf net0 = false)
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
    (urgent : UrgentOk a (entries inc.log ++ [.received r rm, .sent sx sm]) y optUrg)
    (record : CongestionRecordOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) net a
      (entries inc.log ++ [.received r rm, .sent sx sm] ++ Entry.received y ym ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report y.t (.urgent n))) cv)
    (hrest_host : toHostLog rest =
      (cookieEs y.t optUrg cv).map fun e => HostEv.conn (slotRecordId at_ row) (reactTag e))
    (hrest : ∀ e ∈ rest, IsInternalConnEv (slotRecordId at_ row) y.t e)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment p.remoteSocket.address p.localSocket.address (y.input ym)))
    (hclk' : ClockInv mem laws config key cookieKey deviceMtu s2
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
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ evs)) cs'
      (tcpCookieTags cookieKey) ∧
    R.At t evs ∧
    (RowsInv mem laws config key cookieKey deviceMtu s2 cs' (l ++ evs) → OnTime R l evs t t) := by
  have hle_l : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := latest_le_clock l now
  have hclk_le_t : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
    rw [hRel.clock_inv.clock_eq]; exact hle_l
  have hostTimes : ∀ e ∈ toHostLog l, ∀ te, e.time = some te → te ≤ y.t := fun e he te hte =>
    (hRel.clock_inv.host_time_le e he te hte).trans (hxt ▸ hclk_le_t)
  have hR' := hostReads_cookie_seat hreads hrows keyed hostTimes hslot hlis hcs hclean htakes hnet_of
    hp awaiting pairNet fits before confirms synSeg synAckSeg synAt synAckAt valid localBound
    synTaken ackTaken opens unmapped arrivalEq moreEq ackKept synPassive synFresh synRoute ackRoute synAddr
    synAckAddr ackAddr ttl synThrottle ackThrottle urgent record hrest_host
  exact seat_host_and_ontime_of_reads hRel hreads hrows hslot hlis hcs hclean hp synAt synAckAt hxt
    (by simpa only [List.append_assoc] using hR') (openInc_proto hclean.1) hrest hb hclk' hq'
    hs2_cnt hs2_at hs2_ne hr'_gen hr'_ft

#print axioms cookie_seat_host_and_ontime

end TcpLayerCookieHost2
