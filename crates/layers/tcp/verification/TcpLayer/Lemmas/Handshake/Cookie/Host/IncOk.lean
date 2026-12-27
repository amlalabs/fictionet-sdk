import TcpLayer.Lemmas.Handshake.Cookie.OpenTrace
import TcpLayer.Lemmas.Handshake.Cookie.Shape
import TcpLayer.Lemmas.Handshake.Cookie.Host.ValidNil

/-!
# The connection log of a cookie open meets its rules

A record in LISTEN opens from a confirming <ACK> `y` (RFC 4987 §3.6): its
last log `inc` becomes `openInc inc p a r rm s sm y ym es`, the listener's
log at the cookie connection's pair `p` and agreement `a`, with the rebuilt
<SYN> `r`, the rebuilt <SYN,ACK> `s`, the <ACK> and its reaction entries
`es`. The log carries rebuilt entries, so `Inc.Ok` reads it with
`cookie := true`.

* `openInc_entries`, `openInc_rebuilt`: its endpoint log and its cookie flag.
* `trace_offer_handed`: a log whose received entries are all processed reads
  alike with any host-supplied Timestamps offer (`TimestampOfferOkWith` reads
  the offer only at a TIME-WAIT <SYN> dropped silently), and a cookie
  connection owes no clock-driven ISS (`IsnClockDrivenOkWith` with
  `cookie := true`), whatever the hand-off flag.
* `openInc_ok`: `Inc.Ok` of the opened log, at the host's offers. The three
  entries meet the endpoint rules by `cookie_open_trace_of_listen`; the
  reaction entries extend them as the arrival's own reaction does (`react`,
  stated as the go step's reaction is, at the cookie flag).
-/

open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerCookieHost

open TcpLayerCookieShape

theorem openInc_entries (inc : Inc Msg) (p : Lookup.Pair AddressesRoutes.Address) (a : Agreed)
    (r : Rx) (rm : RecvMore) (s : Tx) (sm : SendMore) (y : Rx) (ym : RecvMore) (es : List (Entry Msg)) :
    entries (openInc inc p a r rm s sm y ym es).log =
      entries inc.log ++ [.received r rm, .sent s sm, .received y ym] ++ es := by
  show entries (inc.carried ++ (inc.own ++ [Ev.rebuilt (Entry.received r rm), Ev.rebuilt (Entry.sent s sm)] ++
    (Entry.received y ym :: es).map Ev.entry)) = _
  rw [← List.append_assoc, ← List.append_assoc, HostCalls.Uniq.entries_append,
    HostCalls.Uniq.entries_append, TcpLayerTopDataGeneralGoLog.entries_map_entry]
  show entries inc.log ++ [Entry.received r rm, .sent s sm] ++ (Entry.received y ym :: es) = _
  simp

theorem openInc_rebuilt (inc : Inc Msg) (p : Lookup.Pair AddressesRoutes.Address) (a : Agreed)
    (r : Rx) (rm : RecvMore) (s : Tx) (sm : SendMore) (y : Rx) (ym : RecvMore) (es : List (Entry Msg)) :
    (openInc inc p a r rm s sm y ym es).own.any Ev.isRebuilt = true := by
  show (inc.own ++ [Ev.rebuilt (Entry.received r rm), Ev.rebuilt (Entry.sent s sm)] ++
    (Entry.received y ym :: es).map Ev.entry).any Ev.isRebuilt = true
  simp [Ev.isRebuilt]

/-- A log whose received entries are all processed meets the endpoint rules
at any host-supplied Timestamps offer, and with `cookie := true` at any
hand-off flag. -/
theorem trace_offer_handed {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Msg)}
    {reopened : Bool} {s₁ s₂ : Nat → List (Option Bool)} {h₁ h₂ : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened s₁ h₁ true)
    (notDropped : ∀ (i : Nat) (x : Rx) (m : RecvMore), tr[i]? = some (Entry.received x m) →
      x.d.action ≠ RxAction.dropSilent) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened s₂ h₂ true := by
  have offers : TimestampOfferOkWith s₂ a tr reopened := by
    refine (timestampOfferOkWith_congr (s₁ := s₁) (fun i x m atRx drop => ?_)).mp
      trace.timestampOfferOk
    have hne := notDropped i x m atRx
    simp [isTwSynDrop, hne] at drop
  exact (trace.replace_timestampOfferOk offers).replace_isnClockDrivenOk
    (fun _ cookie => absurd cookie (by decide))

/-- **The opened log meets its rules, from the three opening entries' trace.**
Both the confirming <ACK> (`openInc_ok`) and the window probe call this. -/
theorem openInc_ok_of_trace {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (cfg : EndpointConfig)
    {inc : Inc Msg} {p : Lookup.Pair AddressesRoutes.Address} {a : Agreed} {net : Network}
    {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx} {ym : RecvMore}
    {es : List (Entry Msg)}
    {offer0 offer3 offer : Nat → List (Option Bool)} {handed0 handed3 handed : Bool}
    (old : inc.Ok cfgOf secret 0 cfg offer0 handed0)
    (hstart : inc.start = .fresh ∨ inc.start = .listen)
    (hno_addr : ∀ e ∈ inc.own, e.addressed = false ∧ e.ends = none)
    (hnet : network p = some net)
    (opened3 : EndpointTraceUntimed cfgOf secret net 0 cfg a
      (entries inc.log ++ [.received r rm, .sent s sm, .received y ym]) false offer3 handed3 true)
    (notDropped : ∀ (i : Nat) (x : Rx) (m : RecvMore),
      (entries inc.log ++ [Entry.received r rm, .sent s sm, .received y ym])[i]? =
        some (Entry.received x m) → x.d.action ≠ RxAction.dropSilent)
    (react : ∀ {offer' : Nat → List (Option Bool)} {handed' : Bool},
      EndpointTraceUntimed cfgOf secret net 0 cfg a
          (entries inc.log ++ [.received r rm, .sent s sm, .received y ym]) false offer' handed' true →
        EndpointTraceUntimed cfgOf secret net 0 cfg a
          (entries inc.log ++ [.received r rm, .sent s sm, .received y ym] ++ es) false offer' handed'
          true)
    (esOk : ∀ e ∈ es, (Ev.entry e).Ok net) :
    (openInc inc p a r rm s sm y ym es).Ok cfgOf secret 0 cfg offer handed := by
  obtain ⟨oldNet, -, oldEvents, -⟩ := id old
  have notReopened : inc.start.isReopened = false := by
    rcases hstart with h | h <;> rw [h] <;> rfl
  have atOffer := react (trace_offer_handed (s₂ := offer) (h₂ := handed) opened3 notDropped)
  refine ⟨net, hnet, fun e member => ?_, ?_⟩
  · change e ∈ inc.own ++ [Ev.rebuilt (Entry.received r rm), Ev.rebuilt (Entry.sent s sm)] ++
      (Entry.received y ym :: es).map Ev.entry at member
    rcases List.mem_append.mp member with front | back
    · rcases List.mem_append.mp front with own | rebuilt
      · have oldOk := oldEvents e own
        cases e with
        | entry en => cases en <;> trivial
        | rebuilt en => cases en <;> trivial
        | dropped t' bs err => exact absurd (hno_addr _ own).1 (by simp [Ev.addressed])
        | reset t' bs err => exact absurd (hno_addr _ own).1 (by simp [Ev.addressed])
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at rebuilt
        rcases rebuilt with rfl | rfl <;> trivial
    · obtain ⟨en, enMem, rfl⟩ := List.mem_map.mp back
      rcases List.mem_cons.mp enMem with rfl | reaction
      · trivial
      · exact esOk en reaction
  · rw [openInc_entries, openInc_rebuilt,
      show (openInc inc p a r rm s sm y ym es).start.isReopened = false from notReopened]
    exact atOffer

/-- **The opened log meets its rules.** The listener's log `inc` met them
(`old`, at its own pair and agreement); it is in LISTEN and awaits a <SYN>;
the record opens from the <ACK> `y`, which confirms a cookie, with the
rebuilt segments it determines at its time; the protocol log of the three
meets the RFC 9293 event rules (`valid`); the reaction entries `es` extend
the log's endpoint rules (`react`), are no segments received, and are entries
the reading allows. Then the opened log meets `Inc.Ok` at any host-supplied
offers. -/
theorem openInc_ok {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (cfg : EndpointConfig) {inc : Inc Msg} {p : Lookup.Pair AddressesRoutes.Address}
    {net : Network} {a : Agreed} {bound : conn.Bound} {tag : Cookie.Tag} {peerMss localMss : Nat}
    {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx} {ym : RecvMore}
    {es : List (Entry Msg)} {so : Nat → List (Option Bool)} {ho : Bool}
    {offer : Nat → List (Option Bool)} {handed : Bool}
    -- The record in LISTEN.
    (old : inc.Ok cfgOf secret 0 cfg so ho)
    (hstart : inc.start = .fresh ∨ inc.start = .listen)
    (hno_addr : ∀ e ∈ inc.own, e.addressed = false ∧ e.ends = none)
    (clean : ∀ e ∈ entries inc.log, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk bound e)
    (awaiting : listening (entries inc.log) = true)
    (before : ∀ e ∈ entries inc.log, e.time ≤ y.t)
    -- The cookie connection's network and agreement.
    (hnet : network p = some net)
    (timestamps : (cfgOf secret).timestampsForNew = cfg.timestampsForNew)
    (localBound : ∀ address, TcpLayerTopInv.boundToAddr bound = some address →
      net.localAddress = address)
    -- The <ACK> confirms a cookie; the rebuilt segments are the ones it determines, at its time.
    {irs : UInt32} (confirms : Cookie.confirms tag net y.t y.seg = some (peerMss, irs))
    (synSeg : r.seg = Cookie.rebuiltSyn net y.seg irs peerMss)
    (synAckSeg : s.seg = Cookie.rebuiltSynAck net y.seg irs localMss)
    (synAt : r.t = y.t) (synAckAt : s.t = y.t)
    (valid : ValidTraceUntimed cfgOf secret net 0 a [.received r, .sent s, .received y])
    -- What the record decided, and what IP passed with the segments.
    (synTaken : r.d.action = .process) (ackTaken : y.d.action = .process)
    (synPassive : r.d.activeOpen = false) (synFresh : r.d.reopen = false)
    (synRoute : r.arrival.returnRoute = none)
    (ackRoute : y.arrival.returnRoute.isSome = true → ym.ipOptions.any ipOptionUnderstood = true)
    (synAddr : rm.localAddress = net.localAddress) (synAckAddr : sm.localAddress = net.localAddress)
    (ackAddr : ym.localAddress = net.localAddress)
    (ttl : sm.ttl = ttlNow cfg (entries inc.log))
    (synThrottle : r.d.hostThrottled = false ∧ r.d.throttled = false)
    (ackThrottle : y.d.hostThrottled = false ∧ y.d.throttled = false)
    -- The <ACK>'s reaction entries.
    (react : ∀ {offer' : Nat → List (Option Bool)} {handed' : Bool},
      EndpointTraceUntimed cfgOf secret net 0 cfg a
          (entries inc.log ++ [.received r rm, .sent s sm, .received y ym]) false offer' handed' true →
        EndpointTraceUntimed cfgOf secret net 0 cfg a
          (entries inc.log ++ [.received r rm, .sent s sm, .received y ym] ++ es) false offer' handed'
          true)
    (esOk : ∀ e ∈ es, (Ev.entry e).Ok net) :
    (openInc inc p a r rm s sm y ym es).Ok cfgOf secret 0 cfg offer handed := by
  have notReopened : inc.start.isReopened = false := by
    rcases hstart with h | h <;> rw [h] <;> rfl
  obtain ⟨oldNet, -, -, checked⟩ := id old
  rw [notReopened] at checked
  obtain ⟨opened3, -⟩ := TcpLayerCookieTrace.cookie_open_trace_of_listen cfgOf secret cfgOf secret
    oldNet net inc.agreed a cfg bound (entries inc.log) tag peerMss localMss r rm s sm y ym
    checked clean awaiting before (validNil_of_valid valid) timestamps localBound confirms synSeg synAckSeg synAt
    synAckAt valid synTaken ackTaken synPassive synFresh synRoute ackRoute synAddr synAckAddr
    ackAddr ttl synThrottle ackThrottle
  exact openInc_ok_of_trace cfgOf secret cfg old hstart hno_addr hnet opened3
    (fun i x m at_i => by
      rcases List.mem_append.mp (List.mem_of_getElem? at_i) with inLog | inThree
      · exact absurd (clean _ inLog) (by simp [TcpLayerTopHandshakeListenSynTrace.ListenEntryOk])
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at inThree
        rcases inThree with h | h | h
        · obtain ⟨rfl, rfl⟩ := Entry.received.inj h; rw [synTaken]; decide
        · cases h
        · obtain ⟨rfl, rfl⟩ := Entry.received.inj h; rw [ackTaken]; decide)
    react esOk

end TcpLayerCookieHost
