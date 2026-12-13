import TcpLayer.Lemmas.Handshake.Cookie.Host.Open
import TcpLayer.Lemmas.Handshake.Cookie.Host2.React
import TcpLayer.Lemmas.Handshake.Cookie.Host2.Congr
import TcpLayer.Lemmas.Handshake.Cookie.OpenTrace
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Specs.ListenerTakes
import TcpLayer.Lemmas.Handshake.SynRecv.ListenRules
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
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

/-- The cookie <ACK>'s reactions are reaction entries at its time. -/
theorem cookieEs_react (t : Nat) (optUrg : Option Nat) (cv : CongestionVars) :
    ∀ e ∈ (cookieEs t optUrg cv : List (Entry Msg)), ReactEntry e ∧ e.time = t := by
  intro e he
  simp only [cookieEs, List.mem_append, List.mem_singleton] at he
  rcases he with he | rfl
  · cases optUrg with
    | none => simp at he
    | some n =>
      simp only [TcpLayerTopDataProcBurst.optEntry_some, List.mem_singleton] at he
      subst he
      exact ⟨Or.inr (Or.inl ⟨_, _, rfl⟩), rfl⟩
  · exact ⟨Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)), rfl⟩

/-- The cookie <ACK>'s reactions project to no protocol event. -/
theorem proj_cookieEs (t : Nat) (optUrg : Option Nat) (cv : CongestionVars) :
    proj (cookieEs t optUrg cv : List (Entry Msg)) = [] := by
  cases optUrg <;> rfl

/-- The opened log's protocol log: the rebuilt <SYN>, the rebuilt
<SYN,ACK> and the <ACK>, after the listener's empty protocol log. -/
theorem openInc_proto {inc : Inc Msg} {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore}
    {s : Tx} {sm : SendMore} {y : Rx} {ym : RecvMore} {optUrg : Option Nat} {cv : CongestionVars}
    (hproto : inc.proto = []) :
    (openInc inc p a r rm s sm y ym (cookieEs y.t optUrg cv)).proto =
      [.received r, .sent s, .received y] := by
  show proj (entries (openInc inc p a r rm s sm y ym (cookieEs y.t optUrg cv)).log) = _
  rw [openInc_entries, Uniq.proj_append, Uniq.proj_append, proj_cookieEs,
    show proj (entries inc.log) = inc.proto from rfl, hproto]
  rfl

variable {M Bf Rn Rw Ow : Type}

/-- **The host's reading after a seated cookie confirmation.** See the
module comment. -/
theorem hostReads_cookie_seat {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {at_ : Usize} {row : conn.Conn Bf Rn} {tag : Cookie.Tag}
    {srcA dstA : fictionet_core.addresses.Address} {net0 : fictionet_proto_tcp.segment.Network}
    {sp dp : U16} {p : Pair Address}
    {net : Network} {a : Agreed} {peerMss localMss : Nat}
    {r : Rx} {rm : RecvMore} {sx : Tx} {sm : SendMore} {y : Rx} {ym : RecvMore}
    {optUrg : Option Nat} {cv : CongestionVars} {rest : List (CallsEv Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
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
    (awaiting : listening (entries inc.log) = true)
    (pairNet : network p = some net)
    (fits : y.seg.header.dstPort = p.localSocket.port ∧ y.seg.header.srcPort = p.remoteSocket.port)
    (before : ∀ e ∈ entries inc.log, e.time ≤ y.t)
    -- The <ACK> confirms a cookie; the rebuilt segments are the ones it determines.
    (confirms : Cookie.confirms tag net y.t y.seg = some peerMss)
    (synSeg : r.seg = Cookie.rebuiltSyn net y.seg peerMss)
    (synAckSeg : sx.seg = Cookie.rebuiltSynAck net y.seg localMss)
    (synAt : r.t = y.t) (synAckAt : sx.t = y.t)
    (valid : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 a
      [.received r, .sent sx, .received y])
    (localBound : ∀ address, TcpLayerTopInv.boundToAddr row.bound = some address →
      net.localAddress = address)
    (synTaken : r.d.action = .process) (ackTaken : y.d.action = .process)
    (opens : ListenOk false r.arrival .opens)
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
    (hrest : toHostLog rest =
      (cookieEs y.t optUrg cv).map fun e => HostEv.conn (slotRecordId at_ row) (reactTag e)) :
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ openEvs (slotRecordId at_ row) p r rm sx sm y ym ++ rest))
      (seatedLogs cs (toHostLog l) (slotRecordId at_ row)
        (init ++ [openInc inc p a r rm sx sm y ym (cookieEs y.t optUrg cv)]))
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
  exact hostReads_cookie_open (es := cookieEs y.t optUrg cv) hreads0 keyed hrm_old.in_names hcs0_nm hclean
    hrows.handOffs_complete hlisten hwtk awaiting pairNet huniq fits hostTimes before confirms synSeg
    synAckSeg synAt synAckAt valid localBound synTaken ackTaken opens arrivalEq moreEq ackKept
    synPassive synFresh
    synRoute ackRoute synAddr synAckAddr ackAddr ttl synThrottle ackThrottle
    (cookieEs_react y.t optUrg cv) hrest
    (fun htr => cookie_react cleanEntries before synAt synAckAt ackTaken urgent record htr)

#print axioms hostReads_cookie_seat

end TcpLayerCookieHost2
