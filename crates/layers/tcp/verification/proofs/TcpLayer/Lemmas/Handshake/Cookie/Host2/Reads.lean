import TcpLayer.Lemmas.Handshake.Cookie.Seated.Trace.ListenEntry
import TcpLayer.Lemmas.Handshake.Cookie.Host2.SeatReads
import TcpLayer.Lemmas.Handshake.Cookie.Host2.React
import TcpLayer.Lemmas.Handshake.Cookie.OpenTrace

/-!
# The host's reading after a seated cookie confirmation, from the relation

Wrapper over `hostReads_seat_open` (`SeatReads.lean`) for the confirming <ACK>
with reactions `cookieEs`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopHandshakeSpecs (ListenerTakes)
open TcpLayerTopDataGeneralGoReads (ReactEntry reactTag mem_proj_burst ended_append_burst)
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

/-- **The host's reading after a seated cookie confirmation.** -/
theorem hostReads_cookie_seat {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {at_ : Usize} {row : conn.Conn Bf Rn} {tag : Cookie.Tag}
    {srcA dstA : fictionet_core.addresses.Address} {net0 : fictionet_proto_tcp.segment.Network}
    {sp dp : U16} {p : Pair Address}
    {net : Network} {a : Agreed} {peerMss localMss : Nat}
    {r : Rx} {rm : RecvMore} {sx : Tx} {sm : SendMore} {y : Rx} {ym : RecvMore}
    {optUrg : Option Nat} {cv : CongestionVars} {rest : List (CallsEv Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (keyed : tcpCookieTags cookieKey = some tag)
    (hostTimes : ∀ e ∈ toHostLog l, ∀ te, e.time = some te → te ≤ y.t)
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
    (hrest : toHostLog rest =
      (cookieEs y.t optUrg cv).map fun e => HostEv.conn (slotRecordId at_ row) (reactTag e)) :
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ openEvs (slotRecordId at_ row) p r rm sx sm y ym ++ rest))
      (seatedLogs cs (toHostLog l) (slotRecordId at_ row)
        (init ++ [openInc inc p a r rm sx sm y ym (cookieEs y.t optUrg cv)]))
      (tcpCookieTags cookieKey) := by
  have hrm_old : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc := by
    obtain ⟨-, inc0, hlast0, hrm0, -⟩ := (hrows.slot_wf at_ row hslot).listener hlis
    rw [hcs, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
      Option.some.injEq] at hlast0
    subst hlast0; exact hrm0
  have reads := hreads.1 (slotRecordId at_ row) hrm_old.in_names
  rw [hcs] at reads
  have hend2 : ended [Event.received r, .sent sx] = false := by
    simp [ended, withPrefix, withPrefixAux, awaitingRstClose, lastRxTx, synTaken]
  have hes := cookieEs_react y.t optUrg cv
  have hburst : ∀ e ∈ Entry.received y ym :: cookieEs y.t optUrg cv,
      (e = .received y ym ∨ ReactEntry e) ∧ e.time = y.t := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨Or.inl rfl, rfl⟩
    · exact ⟨Or.inr (hes e he).1, (hes e he).2⟩
  exact hostReads_seat_open hreads hrows keyed hostTimes hslot hlis hcs hclean htakes hnet_of
    hp pairNet fits confirms synSeg synAckSeg synAt synAckAt synTaken opens unmapped
    arrivalEq moreEq ackKept synAddr synAckAddr ackAddr hes hrest
    (ended_append_burst ackTaken hend2 (fun e he => (mem_proj_burst hburst e he).1))
    (fun offer handed => openInc_ok (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key tcpEndpointConfig
      (reads.incOk inc (List.mem_append_right _ (List.mem_singleton_self _)))
      (TcpLayerTopHandshakeListenSynTrace.inc_start_fresh_or_listen reads hclean.1)
      hclean.2.1 hclean.2.2.1 awaiting before pairNet rfl localBound confirms synSeg synAckSeg synAt
      synAckAt valid synTaken ackTaken synPassive synFresh synRoute ackRoute synAddr synAckAddr
      ackAddr ttl synThrottle ackThrottle
      (fun htr => cookie_react (fun e he => TcpLayerCookieTrace.listenEntry_of_listenEntryOk (hclean.2.2.1 e he)) before synAt synAckAt ackTaken urgent record htr)
      (fun e he => by
        rcases (hes e he).1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
          trivial))

#print axioms hostReads_cookie_seat

end TcpLayerCookieHost2
