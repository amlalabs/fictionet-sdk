import TcpLayer.Lemmas.Handshake.Cookie.Host.AppendListen
import TcpLayer.Lemmas.Handshake.Cookie.Host.IncOk
import TcpLayer.Lemmas.Data.General.Go.Reads

/-!
# The host's reading after a cookie open

RFC 4987 §3.6: a record `nm` in LISTEN that takes a confirming <ACK> `y`
logs, in one take, the rebuilt <SYN> `r`, the rebuilt <SYN,ACK> `s` and the
<ACK> (`TcpLayerCookieShape.openEvs`), then the <ACK>'s reaction events
`rest` (the entries `es`, as the go step logs them). Its log in LISTEN `inc`
becomes `openInc inc p a r rm s sm y ym es`: the cookie connection's pair
`p` and agreement `a`, the three entries and the reactions.

`hostReads_cookie_open`: the host still reads its events, at the host's
cookie key. By `hostReads_append_listen`, from:

* each event's arrival rule: the rebuilt pair names a pair and needs no
  dispatch; the <ACK> is dispatched to the TCB of `p`, which the record holds
  after the rebuilt <SYN,ACK> (SYN-RECEIVED, `phase_rs`); the reactions meet
  the rule anywhere;
* no other record holds a TCB of `p`;
* the opened log's rules (`openInc_ok`, with `cookie := true`);
* `CookieOpensOk` of the extended log (`cookieOpensOk_append_open`).
-/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopHandshakeHostLog (totalOwn totalOwn_append totalOwn_cons totalOwn_nil
  current_append_right)
open TcpLayerTopDataGeneralGoReads (ReactEntry reactTag reactTag_ok mem_proj_burst ended_append_burst)
open TcpLayerTopDataGeneralGoReadsAppend (subLog_map_conn stateOf_live)
open TcpLayerCookieShape

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerCookieHost

/-- The record's log after the listener's events and the first `j` new ones. -/
theorem current_opened_at {M : Type} (init : List (Inc M)) (inc : Inc M)
    (p : Lookup.Pair AddressesRoutes.Address) (a : Agreed) (evs : List (Ev M)) (j : Nat) :
    current (init ++ [opened inc p a evs]) (totalOwn init + inc.own.length + j) =
      some (opened inc p a evs, inc.log ++ evs.take j) := by
  rw [current_append_right _ _ (by simp) (by omega)]
  have hk : totalOwn init + inc.own.length + j - totalOwn init = inc.own.length + j := by omega
  rw [hk]
  simp [current, opened, List.take_append, Conn.log]

/-- A record in LISTEN holds no TCB. -/
theorem tcbs_nil_of_listening {M : Type} {cs : List (Inc M)} {k : Nat}
    {aw : Option (Lookup.Awaits AddressesRoutes.Address)} {w : Lookup.Awaits AddressesRoutes.Address}
    (h : (stateOf cs k aw).listening = [w]) : (stateOf cs k aw).tcbs = [] := by
  unfold stateOf at h ⊢
  cases hc : current cs k with
  | none => simp [hc] at h
  | some pr =>
    obtain ⟨c, l⟩ := pr
    simp only [hc] at h ⊢
    cases aw
    all_goals split_ifs at h ⊢
    all_goals simp_all

/-- The cookie open's events as record events. -/
def openTags (p : Lookup.Pair AddressesRoutes.Address) (r : Rx) (rm : RecvMore) (s : Tx)
    (sm : SendMore) (y : Rx) (ym : RecvMore) (es : List (Entry Msg)) : List (Tagged Msg) :=
  [⟨some p, none, .rebuilt (.received r rm)⟩, ⟨some p, none, .rebuilt (.sent s sm)⟩,
    ⟨some p, none, .entry (.received y ym)⟩] ++ es.map reactTag

theorem openInc_eq_opened (inc : Inc Msg) (p : Lookup.Pair AddressesRoutes.Address) (a : Agreed)
    (r : Rx) (rm : RecvMore) (s : Tx) (sm : SendMore) (y : Rx) (ym : RecvMore) (es : List (Entry Msg)) :
    openInc inc p a r rm s sm y ym es = opened inc p a ((openTags p r rm s sm y ym es).map Tagged.ev) := by
  simp [openInc, opened, openTags, reactTag, Function.comp_def]

theorem toHostLog_open (l : List (CallsEv Msg)) (nm : Nat) (p : Lookup.Pair AddressesRoutes.Address)
    (r : Rx) (rm : RecvMore) (s : Tx) (sm : SendMore) (y : Rx) (ym : RecvMore)
    (rest : List (CallsEv Msg)) (es : List (Entry Msg))
    (hrest : toHostLog rest = es.map fun e => HostEv.conn nm (reactTag e)) :
    toHostLog (l ++ openEvs nm p r rm s sm y ym ++ rest) =
      toHostLog l ++ (openTags p r rm s sm y ym es).map (HostEv.conn nm) := by
  rw [toHostLog_append, toHostLog_append, toHostLog_openEvs, hrest]
  simp [openTags, TcpLayerCookieOpens.openEvents, Function.comp_def]

theorem toHostLog_open' (l : List (CallsEv Msg)) (nm : Nat) (p : Lookup.Pair AddressesRoutes.Address)
    (r : Rx) (rm : RecvMore) (s : Tx) (sm : SendMore) (y : Rx) (ym : RecvMore)
    (es : List (Entry Msg)) :
    toHostLog l ++ (openTags p r rm s sm y ym es).map (HostEv.conn nm) =
      toHostLog l ++ TcpLayerCookieOpens.openEvents nm p r rm s sm y ym ++
        es.map fun e => HostEv.conn nm (reactTag e) := by
  simp [openTags, TcpLayerCookieOpens.openEvents, Function.comp_def]

/-- **The host's reading after a cookie open.** -/
theorem hostReads_cookie_open {rb : Usize} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {tag : Cookie.Tag}
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {bound : conn.Bound}
    {init : List (Inc Msg)} {inc : Inc Msg} {p : Lookup.Pair AddressesRoutes.Address}
    {net : Network} {a : Agreed} {lw : Lookup.Awaits AddressesRoutes.Address}
    {peerMss localMss : Nat}
    {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx} {ym : RecvMore}
    {rest : List (CallsEv Msg)} {es : List (Entry Msg)}
    (hR : HostReads (tcpLocalConfigOf rb deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (keyed : tcpCookieTags cookieKey = some tag)
    -- The record in LISTEN that takes the <ACK>, and the pair.
    (hnm : nm ∈ names (toHostLog l)) (hcs : cs nm = init ++ [inc])
    (hclean : TcpLayerTopHandshakeListenSynTrace.ListenClean l nm bound inc)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (listen : Holds cs (toHostLog l) nm (.listen lw)) (takes : lw.takes p)
    (awaiting : listening (entries inc.log) = true)
    (pairNet : network p = some net)
    (huniq : ∀ nm', nm' ≠ nm → p ∉ (recordAt cs (toHostLog l) nm').tcbs)
    (fits : y.seg.header.dstPort = p.localSocket.port ∧ y.seg.header.srcPort = p.remoteSocket.port)
    -- Times: the three events and the reactions come at the <ACK>'s time.
    (htime : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ y.t)
    (before : ∀ e ∈ entries inc.log, e.time ≤ y.t)
    -- The <ACK> confirms a cookie; the rebuilt segments are the ones it determines.
    (confirms : Cookie.confirms tag net y.t y.seg = some peerMss)
    (synSeg : r.seg = Cookie.rebuiltSyn net y.seg peerMss)
    (synAckSeg : s.seg = Cookie.rebuiltSynAck net y.seg localMss)
    (synAt : r.t = y.t) (synAckAt : s.t = y.t)
    -- The cookie connection's network, agreement and event rules.
    (valid : ValidTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net 0 a [.received r, .sent s, .received y])
    (localBound : ∀ address, TcpLayerTopInv.boundToAddr bound = some address →
      net.localAddress = address)
    -- What the record decided, and what IP passed with the segments.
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
    -- The <ACK>'s reactions.
    (hes : ∀ e ∈ es, ReactEntry e ∧ e.time = y.t)
    (hrest : toHostLog rest = es.map fun e => HostEv.conn nm (reactTag e))
    (react : ∀ {offer' : Nat → List (Option Bool)} {handed' : Bool},
      EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net 0 tcpEndpointConfig a
          (entries inc.log ++ [.received r rm, .sent s sm, .received y ym]) false offer' handed' true →
        EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net 0 tcpEndpointConfig a
          (entries inc.log ++ [.received r rm, .sent s sm, .received y ym] ++ es) false offer'
          handed' true) :
    HostReads (tcpLocalConfigOf rb deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ openEvs nm p r rm s sm y ym ++ rest))
      (Function.update cs nm (init ++ [openInc inc p a r rm s sm y ym es])) (tcpCookieTags cookieKey) := by
  obtain ⟨hproto, hno_addr, hent, hpair_none⟩ := hclean
  set xs := openTags p r rm s sm y ym es with hxs_def
  set c' := opened inc p a (xs.map Tagged.ev) with hc'
  set cs' := Function.update cs nm (init ++ [c']) with hcs'def
  have hcs' : cs' nm = init ++ [c'] := by simp [cs']
  have hother : ∀ n, n ≠ nm → cs' n = cs n := fun n h => by simp [cs', h]
  have sh := TcpLayerCookieTrace.shape_of confirms synSeg synAckSeg synTaken ackTaken
  have localNet : net.localAddress = p.localSocket.address :=
    TcpLayerTopRecoverable.network_localAddress pairNet
  have reads := hR.1 nm hnm
  rw [hcs] at reads
  have hflat : (subLog nm (toHostLog l)).map Tagged.ev = ((init ++ [inc]).map fun c => c.own).flatten :=
    reads.ownEvents
  have htot : (subLog nm (toHostLog l)).length = totalOwn (init ++ [inc]) := by
    have hlen := congrArg List.length hflat
    simpa [totalOwn] using hlen
  have hrec_full : ∀ n, recordAt cs' (toHostLog l) n = recordAt cs (toHostLog l) n := by
    intro n
    have h := recordAt_opened_pre (log := toHostLog l) hcs hcs' hother hproto hent htot
      (toHostLog l).length n
    rwa [List.take_length] at h
  rw [toHostLog_open l nm p r rm s sm y ym rest es hrest, openInc_eq_opened]
  -- The events' protocol log: the rebuilt pair, the <ACK>, and `cwndReduced`s.
  have hproj2 : proj (entries inc.log ++ [Entry.received r rm, .sent s sm]) =
      [Event.received r, .sent s] := by
    rw [Uniq.proj_append]
    rw [show proj (entries inc.log) = inc.proto from rfl, hproto]
    rfl
  have hend2 : ended [Event.received r, .sent s] = false := by
    simp [ended, withPrefix, withPrefixAux, awaitingRstClose, lastRxTx, synTaken]
  have hburst : ∀ e ∈ Entry.received y ym :: es, (e = .received y ym ∨ ReactEntry e) ∧ e.time = y.t := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨Or.inl rfl, rfl⟩
    · exact ⟨Or.inr (hes e he).1, (hes e he).2⟩
  refine hostReads_append_listen (t := y.t) hR hnm hcs hproto hno_addr hent hpair_none
    (by simp [xs, openTags]) htime ?_ ?_ ?_ ?_ complete huniq ?_ ?_ ?_ ?_
  · -- times
    intro x hx
    simp only [xs, openTags, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at hx
    rcases hx with (rfl | rfl | rfl) | ⟨e, he, rfl⟩
    · simp [Ev.time, Entry.time, synAt]
    · simp [Ev.time, Entry.time, synAckAt]
    · simp [Ev.time, Entry.time]
    · simp [reactTag, Ev.time, (hes e he).2]
  · -- the events fit `p`
    intro x hx
    simp only [xs, openTags, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at hx
    rcases hx with (rfl | rfl | rfl) | ⟨e, he, rfl⟩
    · refine ⟨fun q h => (Option.some.inj h).symm, fun _ => rfl, fun lp rp la h => ?_, trivial⟩
      simp only [Ev.ends, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [synSeg, TcpLayerCookieTrace.rebuiltSyn_dstPort, TcpLayerCookieTrace.rebuiltSyn_srcPort,
        synAddr, localNet]
      exact ⟨fits.1, fits.2, rfl⟩
    · refine ⟨fun q h => (Option.some.inj h).symm, fun _ => rfl, fun lp rp la h => ?_, trivial⟩
      simp only [Ev.ends, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [synAckSeg, TcpLayerCookieTrace.rebuiltSynAck_srcPort,
        TcpLayerCookieTrace.rebuiltSynAck_dstPort, synAckAddr, localNet]
      exact ⟨fits.1, fits.2, rfl⟩
    · exact TagOk.received fits.1 fits.2 (ackAddr.trans localNet)
    · exact (reactTag_ok (mmsS := fun _ => 0) (hes e he).1).1
  · -- no OPEN
    intro x hx
    simp only [xs, openTags, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at hx
    rcases hx with (rfl | rfl | rfl) | ⟨e, he, rfl⟩
    · rfl
    · rfl
    · rfl
    · exact (reactTag_ok (mmsS := fun _ => 0) (p := p) (hes e he).1).2.2.1
  · -- no hand-off close
    intro x hx u
    simp only [xs, openTags, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at hx
    rcases hx with (rfl | rfl | rfl) | ⟨e, he, rfl⟩
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · rcases (hes e he).1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
        (intro h; cases h)
  · -- each event's arrival rule
    intro j x hj
    match j, hj with
    | 0, hj =>
      simp only [xs, openTags, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      trivial
    | 1, hj =>
      simp only [xs, openTags, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hj
      subst hj
      trivial
    | 2, hj =>
      simp only [xs, openTags, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hj
      subst hj
      -- After the rebuilt <SYN,ACK> the record holds the TCB of `p`.
      have hsub : subLog nm (toHostLog l ++ (xs.take 2).map (HostEv.conn nm)) =
          subLog nm (toHostLog l) ++ xs.take 2 := by
        rw [TcpLayerTopHandshakeHostLog.subLog_append, subLog_map_conn]; simp
      have hlen : (subLog nm (toHostLog l ++ (xs.take 2).map (HostEv.conn nm))).length =
          totalOwn init + inc.own.length + 2 := by
        rw [hsub, List.length_append, htot, totalOwn_append, totalOwn_cons, totalOwn_nil]
        simp [xs, openTags]
      have htake : (xs.map Tagged.ev).take 2 = [.rebuilt (.received r rm), .rebuilt (.sent s sm)] := by
        simp [xs, openTags]
      have hcur := current_opened_at init inc p a (xs.map Tagged.ev) 2
      rw [htake] at hcur
      have hentries : entries (inc.log ++ [Ev.rebuilt (Entry.received r rm), .rebuilt (.sent s sm)]) =
          entries inc.log ++ [Entry.received r rm, .sent s sm] := by
        rw [Uniq.entries_append]; rfl
      have hstate : ∀ aw, stateOf (init ++ [c']) (totalOwn init + inc.own.length + 2) aw = ⟨[p], []⟩ :=
        fun aw => stateOf_live aw hcur (by rw [hentries, hproj2]; exact hend2)
          (by rw [hentries, hproj2, opened_agreed, TcpLayerCookieTrace.phase_rs a sh]; decide)
      have hholds : Holds cs' (toHostLog l ++ (xs.take 2).map (HostEv.conn nm)) nm (.tcb p) := by
        show (recordAt cs' _ nm).tcbs = [p]
        unfold recordAt
        rw [hlen, hcs', hstate]
      have hpair : pairOf p y = p := by
        unfold pairOf
        rw [fits.1, fits.2]
      refine ⟨.tcb p, ⟨ackKept, hpair.symm, ?_⟩, hholds, fun _ h => by cases h⟩
      rw [hpair]
      unfold held
      refine List.mem_flatMap.mpr ⟨nm, ?_, ?_⟩
      · rw [TcpLayerTopHandshakeHostLog.names_append]
        exact List.mem_append_left _ hnm
      · rw [show (recordAt cs' _ nm).tcbs = [p] from hholds]
        exact List.mem_singleton_self _
    | k + 3, hj =>
      simp only [xs, openTags, List.cons_append, List.getElem?_cons_succ, List.nil_append,
        List.getElem?_map, Option.map_eq_some_iff] at hj
      obtain ⟨e, he, rfl⟩ := hj
      exact (reactTag_ok (mmsS := (tcpLocalConfigOf rb deviceMtu key).mmsSAtOpen) (p := p)
        (hes e (List.mem_of_getElem? he)).1).2.2.2 _ _ nm _
  · -- the opened log has not ended
    have hproto' : c'.proto = [Event.received r, .sent s] ++ proj (Entry.received y ym :: es) := by
      show proj (entries c'.log) = _
      rw [hc', ← openInc_eq_opened, openInc_entries,
        show entries inc.log ++ [Entry.received r rm, .sent s sm, .received y ym] ++ es =
          (entries inc.log ++ [Entry.received r rm, .sent s sm]) ++ (Entry.received y ym :: es) by
            simp,
        Uniq.proj_append, hproj2]
    rw [hproto']
    exact ended_append_burst ackTaken hend2 (fun e he => (mem_proj_burst hburst e he).1)
  · -- the opened log meets its rules
    rw [← openInc_eq_opened]
    exact openInc_ok (tcpLocalConfigOf rb deviceMtu) key tcpEndpointConfig
      (reads.incOk inc (List.mem_append_right _ (List.mem_singleton_self _)))
      (TcpLayerTopHandshakeListenSynTrace.inc_start_fresh_or_listen reads hproto) hno_addr hent
      awaiting before pairNet rfl localBound confirms synSeg synAckSeg synAt
      synAckAt valid synTaken ackTaken synPassive synFresh synRoute ackRoute synAddr synAckAddr
      ackAddr ttl synThrottle ackThrottle react
      (fun e he => by
        rcases (hes e he).1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
          trivial)
  · -- `CookieOpensOk` of the extended log
    rw [keyed, toHostLog_open']
    have old := hR.2.cookieOpensOk
    have hmap : ((tcpCookieTags cookieKey).map fun tag =>
        (⟨tag, (tcpLocalConfigOf rb deviceMtu key).mmsR⟩ : Cookie.Keyed)).map Cookie.Keyed.tag = some tag := by
      rw [keyed]; rfl
    rw [hmap] at old
    refine TcpLayerCookieOpens.cookieOpensOk_append_open old
      (fun i hi n => recordAt_opened_pre hcs hcs' hother hproto hent htot i n) pairNet synAt synAckAt
      confirms ?_ ?_ takes synSeg synTaken opens synAckSeg arrivalEq moreEq ?_
    · intro member
      unfold held at member
      obtain ⟨n, _, hn⟩ := List.mem_flatMap.mp member
      rw [hrec_full n] at hn
      by_cases same : n = nm
      · subst same
        have hl : (recordAt cs (toHostLog l) n).listening = [lw] := listen
        unfold recordAt at hl hn
        rw [tcbs_nil_of_listening hl] at hn
        cases hn
      · exact huniq n same hn
    · show (recordAt cs' (toHostLog l) nm).listening = [lw]
      rw [hrec_full]
      exact listen
    · intro e he n x en same
      obtain ⟨e', _, rfl⟩ := List.mem_map.mp he
      obtain ⟨rfl, rfl⟩ := HostEv.conn.inj same
      intro h; cases h

#print axioms hostReads_cookie_open

end TcpLayerCookieHost
