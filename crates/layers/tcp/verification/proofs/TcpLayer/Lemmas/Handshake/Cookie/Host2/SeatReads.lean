import TcpLayer.Lemmas.Handshake.Cookie.Host.Open
import TcpLayer.Lemmas.Handshake.Cookie.Host2.Congr
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Specs.ListenerTakes
import TcpLayer.Lemmas.Handshake.SynRecv.ListenRules
import TcpLayer.Lemmas.Handshake.Arrive.Base.MappedSource
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Handshake.OnTime.HostReadsClean

/-!
# The host's reading after a seated cookie confirmation, from the relation

RFC 4987 §3.6: the row in LISTEN at slot `at_` (record `nm`) takes a
confirming <ACK> `y` for the pair `p` the lookup named. Part (b)'s
`hostReads_cookie_open` reads the new log at the record logs with `nm`'s
last log opened; this file supplies its premises from the relation:

* the record holds the listener's awaits and it takes `p`, and no record
  holds a TCB of `p` (`ListenerTakes`, `recordAt_listen`,
  `mem_held_tcbs_iff`). The record logs are read with those of records the
  log does not name empty (`seatedLogs`, as the listen-accept step does): a
  record log outside the log would be read at its start, and could hold a
  TCB of `p`;
* the times of the old log, from `ClockInv`;
* the <ACK>'s reactions `cookieEs` (`cookie_react`): reaction entries at
  `y.t` that keep the endpoint rules.

`openInc_proto`: the opened log's protocol log is the rebuilt <SYN>, the
rebuilt <SYN,ACK> and the <ACK>.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSpecs (ListenerTakes)
open TcpLayerTopHandshakeArriveDispatch (matchesPeerListen_iff_takes mem_held_tcbs_iff recordAt_listen
  matchesPeerConn_iff_endsToPair)
open TcpLayerTopDataGeneralGoReads (ReactEntry reactTag)
open TcpLayerCookieShape TcpLayerCookieHost

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieHost2

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- **The host's reading after a seated cookie confirmation.** See the
module comment. -/
theorem hostReads_seat_open {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {at_ : Usize} {row : conn.Conn Bf Rn} {tag : Cookie.Tag}
    {srcA dstA : fictionet_core.addresses.Address} {net0 : fictionet_proto_tcp.segment.Network}
    {sp dp : U16} {p : Pair Address}
    {net : Network} {a : Agreed} {peerMss localMss : Nat}
    {r : Rx} {rm : RecvMore} {sx : Tx} {sm : SendMore} {y : Rx} {ym : RecvMore}
    {es : List (Entry Msg)} {rest : List (CallsEv Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (keyed : tcpCookieTags cookieKey = some tag)
    (hostTimes : ∀ e ∈ toHostLog l, ∀ te, e.time = some te → te ≤ y.t)
    -- The row in LISTEN that takes the <ACK>, and the pair the lookup named.
    (hslot : SlotSome mem s at_ row) (hlis : row.state = .Listen)
    (hcs : cs (slotRecordId at_ row) = init ++ [inc])
    (hclean : TcpLayerTopHandshakeListenSynTrace.ListenClean l (slotRecordId at_ row) row.bound inc)
    (htakes : ListenerTakes mem s row net0 sp dp)
    (hnet_of : network_of srcA dstA = ok (some net0))
    (hp : p = ⟨⟨tcpToAddr dstA, UInt16.ofNat dp.val⟩, ⟨tcpToAddr srcA, UInt16.ofNat sp.val⟩⟩)
    (pairNet : network p = some net)
    (fits : y.seg.header.dstPort = p.localSocket.port ∧ y.seg.header.srcPort = p.remoteSocket.port)
    -- The segment confirms a cookie; the rebuilt segments are the ones it determines.
    {irs : UInt32} (confirms : Cookie.confirms tag net y.t y.seg = some (peerMss, irs))
    (synSeg : r.seg = Cookie.rebuiltSyn net y.seg irs peerMss)
    (synAckSeg : sx.seg = Cookie.rebuiltSynAck net y.seg irs localMss)
    (synAt : r.t = y.t) (synAckAt : sx.t = y.t)
    (synTaken : r.d.action = .process)
    (opens : ListenOpens r.arrival)
    (unmapped : TcpEffect.mappedOf net0 = false)
    -- The rebuilt <SYN> arrives as the segment did, with its RecvMore.
    (arrivalEq : r.arrival = { y.arrival with segment := r.seg }) (moreEq : rm = ym)
    (ackKept : discardsIngress y.arrival = false)
    (synAddr : rm.localAddress = net.localAddress) (synAckAddr : sm.localAddress = net.localAddress)
    (ackAddr : ym.localAddress = net.localAddress)
    -- The segment's reactions.
    (hes : ∀ e ∈ es, ReactEntry e ∧ e.time = y.t)
    (hrest : toHostLog rest =
      es.map fun e => HostEv.conn (slotRecordId at_ row) (reactTag e))
    -- The opened log has not ended, and meets its rules at any offer.
    (notEnded : ended ([Event.received r, .sent sx] ++ proj (Entry.received y ym :: es)) = false)
    (incOk : ∀ offer handed, (openInc inc p a r rm sx sm y ym es).Ok
      (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key 0 tcpEndpointConfig offer handed) :
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ openEvs (slotRecordId at_ row) p r rm sx sm y ym ++ rest))
      (seatedLogs cs (toHostLog l) (slotRecordId at_ row)
        (init ++ [openInc inc p a r rm sx sm y ym es]))
      (tcpCookieTags cookieKey) := by
  subst hp
  set nm := slotRecordId at_ row with hnm
  set cs0 : Nat → List (Inc Msg) := fun n => if n ∈ names (toHostLog l) then cs n else [] with hcs0
  have hreads0 := TcpLayerTopHandshakeOnTime.hostReads_clean hreads
  have hrec0 : ∀ n, n ∈ names (toHostLog l) → recordAt cs0 (toHostLog l) n = recordAt cs (toHostLog l) n :=
    fun n hn => by simp [recordAt, cs0, hn]
  have hrm_old : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc := by
    obtain ⟨-, inc0, hlast0, hrm0, -⟩ := (hrows.slot_wf at_ row hslot).listener hlis
    rw [hcs, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
      Option.some.injEq] at hlast0
    subst hlast0
    exact hrm0
  have hwtk := ((matchesPeerListen_iff_takes row srcA dstA net0 sp dp hnet_of).mp htakes.1).2
  have hnt : (⟨⟨tcpToAddr dstA, UInt16.ofNat dp.val⟩, ⟨tcpToAddr srcA, UInt16.ofNat sp.val⟩⟩ :
      Pair Address) ∉ (held cs (toHostLog l)).tcbs := by
    intro hmem
    obtain ⟨j, rj, hsj, hft, hpeq⟩ := (mem_held_tcbs_iff hreads hrows _).mp hmem
    exact htakes.2 j rj hsj ((matchesPeerConn_iff_endsToPair rj srcA dstA net0 sp dp hnet_of).mpr
      ⟨hft, hpeq⟩)
  have huniq : ∀ nm', nm' ≠ nm →
      (⟨⟨tcpToAddr dstA, UInt16.ofNat dp.val⟩, ⟨tcpToAddr srcA, UInt16.ofNat sp.val⟩⟩ :
        Pair Address) ∉ (recordAt cs0 (toHostLog l) nm').tcbs := by
    intro nm' _ hmem
    by_cases hin : nm' ∈ names (toHostLog l)
    · rw [hrec0 nm' hin] at hmem
      exact hnt (List.mem_flatMap.mpr ⟨nm', hin, hmem⟩)
    · have hempty : recordAt cs0 (toHostLog l) nm' = ⟨[], []⟩ := by
        simp [recordAt, stateOf, current, cs0, hin]
      rw [hempty] at hmem
      cases hmem
  have hlisten : Holds cs0 (toHostLog l) nm
      (.listen ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩) := by
    show (recordAt cs0 (toHostLog l) nm).listening = _
    rw [hrec0 nm hrm_old.in_names, recordAt_listen hreads hrows hslot hlis]
  have hcs0_nm : cs0 nm = init ++ [inc] := by simp [cs0, hrm_old.in_names, hcs]
  have hupd : ∀ X, Function.update cs0 nm X = seatedLogs cs (toHostLog l) nm X := by
    intro X
    funext n
    by_cases hn : n = nm
    · subst hn; simp [seatedLogs]
    · rw [Function.update_of_ne hn]; simp only [seatedLogs, hn, ↓reduceIte, cs0]
  have cleanEntries : ∀ e ∈ entries inc.log, TcpLayerCookieTrace.ListenEntry e :=
    fun e he => TcpLayerCookieTrace.listenEntry_of_ok (hclean.2.2.1 e he)
  rw [← hupd]
  exact hostReads_cookie_open (es := es) hreads0 keyed hrm_old.in_names hcs0_nm hclean
    hrows.handOffs_complete hlisten hwtk pairNet huniq fits hostTimes confirms synSeg
    synAckSeg synAt synAckAt synTaken opens
    ((mappedSource_of_network hnet_of).trans unmapped) arrivalEq moreEq ackKept
    synAddr synAckAddr ackAddr hes hrest notEnded incOk

#print axioms hostReads_seat_open

end TcpLayerCookieHost2
