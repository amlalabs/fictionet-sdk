import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynStamps
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.EndpointTraceUntimedAndNoPendingSnocListenSyn
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 1 (`Handshake`): `Listen + SYN → SynReceived` arrival proof components

Complete proof for `arrive_transport_listen_syn`:
* `arrive_listen_syn_step`: unpacks `Tcp.arrive_ready mem` → `Tcp.take` / `take_with_ce` →
  `take_general` → `tick_row_for_take` → `arrive_row_with` → `listen` (`ts_offset` + `accept_syn`).
* `accept_syn_row_wf`: proves all `RowsInv.slot_wf`, `ColdMaskSound`, `NotBeforeInv`, and
  `DueInv` obligations for the post-`accept_syn` `.SynReceived` row `row'`.
* `accept_syn_rowMatchesInc_core`: proves full `RowMatchesInc` for `row'` and `inc'`.
* `arrive_listen_syn_host_and_ontime`: proves `Kept`, `ClockInv`, `HostQueueInv`, `HostReads`,
  `At`, and `OnTime` (via `TcpLayerTopRecoverable.recoverable_of_rel_at`).
* `arrive_transport_listen_syn`: complete `ArriveObl` for `Listen + SYN → SynReceived`.
-/

/-! The parts, each its own module:

- `TcpLayerTopHandshakeArriveListenSynHelpers`: local flag, settings, stream and RTO helpers for an accepted SYN
- `TcpLayerTopHandshakeArriveListenSynStep`: stepping Tcp.arrive for LISTEN + SYN to SYN-RECEIVED
- `TcpLayerTopHandshakeArriveListenSynRowWf`: the new row's well-formedness and NotBeforeInv
- `TcpLayerTopHandshakeArriveListenSynRowMatch`: RowMatchesInc for LISTEN + SYN to SYN-RECEIVED
- `TcpLayerTopHandshakeArriveListenSynHost`: Kept, ClockInv, HostQueueInv, HostReads, At and OnTime
- `TcpLayerTopHandshakeArriveListenSynAccept`: the complete ArriveObl for LISTEN + SYN to SYN-RECEIVED
- `TcpLayerTopHandshakeArriveListenSynZeroMss`: a listener's reply to a SYN with a zero MSS, and the listener kept
- `TcpLayerTopHandshakeArriveListenSynTimestamps`: the listener's Timestamps settings across a passive open
- `TcpLayerTopHandshakeArriveListenSynDecoded`: the decoded LISTEN + SYN arrival with the records
-/

/-! # TcpLayerTopHandshakeArriveListenSyn: local flag, settings, stream and RTO helpers for an accepted SYN -/

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

open TcpLayerAcceptable (ok_of_spec)

open TcpLayerTopInv TcpLayerTopAssembly

open TcpLayerTopHandshakeSpecs

open TcpLayerTopHandshakeRowSpecs

open TcpLayerTopHandshakeConnSpecs

open TcpLayerTopHandshakeHostSpecs

open TcpLayerTopHandshakeConnOps

open TcpLayerTopHandshakeArriveBase

open TcpLayerTopHandshakeTrace

open TcpLayerTopHandshakeHostLog

open TcpLayerTopHandshakeArriveDispatch

open TcpLayerTopHandshakeListenSynTrace

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveListenSyn

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! ## Local helpers -/


theorem flag_test_iff (flags flag : U8) (k : Nat) (hfk : flag.val = 2 ^ k) (_hk : k < 8) :
    ((flags &&& flag) != 0#u8) = true ↔ flags.val.testBit k = true := by
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro hne
    by_contra hf
    apply hne
    apply UScalar.eq_of_val_eq
    simp only [UScalar.val_and, hfk, UScalar.ofNatCore_val_eq]
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hkj : k = j
    · subst hkj; simp_all
    · simp [hkj]
  · intro ht heq
    have hv := congrArg (fun x : U8 => x.val.testBit k) heq
    simp only [UScalar.val_and, hfk, Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true,
      UScalar.ofNatCore_val_eq, Nat.zero_testBit] at hv
    rw [ht] at hv; cases hv

theorem runsInv_zero {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (lo hi : Nat)
    (hlen : r.len = 0#usize) :
    TcpLayerSackInv.RunsInv lw r lo hi := by
  refine ⟨by rw [hlen]; exact Nat.zero_le _, ?_, ?_⟩
  · simp [TcpLayerSackInv.boardOf, hlen, TcpProtoSpec.SackRecovery.Apart]
  · intro x hx; simp [TcpLayerSackInv.boardOf, hlen] at hx

def swapNet : fictionet_proto_tcp.segment.Network → fictionet_proto_tcp.segment.Network
  | .V4 s d => .V4 d s
  | .V6 s d => .V6 d s

private theorem lastCall_append_received {M α : Type} (tr : List (Entry M)) (rx : Rx) (more : RecvMore)
    (f : UserCall → Option α) :
    lastCall (tr ++ [.received rx more]) f = lastCall tr f := by
  unfold lastCall
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.filterMap_cons]

theorem settings_snoc_received {M : Type} (cfg : EndpointConfig) (tr : List (Entry M))
    (rx : Rx) (more : RecvMore) :
    nagleOn cfg (tr ++ [.received rx more]) = nagleOn cfg tr ∧
    cubicOn (tr ++ [.received rx more]) = cubicOn tr ∧
    r2Now cfg (tr ++ [.received rx more]) = r2Now cfg tr ∧
    userTimeoutNow (tr ++ [.received rx more]) = userTimeoutNow tr ∧
    keepAliveNow cfg (tr ++ [.received rx more]) = keepAliveNow cfg tr ∧
    reportsOn cfg (tr ++ [.received rx more]) = reportsOn cfg tr ∧
    diffservNow cfg (tr ++ [.received rx more]) = diffservNow cfg tr ∧
    ttlNow cfg (tr ++ [.received rx more]) = ttlNow cfg tr ∧
    openedPassively (tr ++ [.received rx more]) = openedPassively tr := by
  have settings (defaults : Settings) := TcpLayerTopHandshakeTickTrace.settings_read_snoc_nonUser
    defaults tr (.received rx more) (fun _ _ h => nomatch h)
  exact ⟨by simp only [nagleOn, settingsNow, settings, lastCall_append_received],
    by simp only [cubicOn, settings, lastCall_append_received],
    by simp only [r2Now, settingsNow, settings, lastCall_append_received],
    by simp only [userTimeoutNow, settings, lastCall_append_received],
    by simp only [keepAliveNow, settingsNow, settings, lastCall_append_received],
    by simp only [reportsOn, settingsNow, settings, lastCall_append_received],
    by simp only [diffservNow, settingsNow, settings, lastCall_append_received],
    by simp only [ttlNow, settingsNow, settings, lastCall_append_received],
    by rw [openedPassively, openedPassively, lastCall_append_received]⟩

/-- The single receive appended by a listener accepting an initial SYN. -/
abbrev listenSynRx (time : Nat) (arrival : Arrival) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded) (timestampOffer : Bool) : Rx :=
  { t := time
    arrival := arrival
    bytes := tcpOcts bytes.val
    d :=
      { action := .process
        verdict := .accept
        inWindow := true
        invalidate := false
        queued := []
        rttSampleTicks := none
        tsVal := decoded.options.timestamps.map (fun ts => UInt32.ofNat ts.value.val)
        rstEcho := none
        ceHonored := false
        rcvNxt := 0
        rcvWnd := 0
        timestampOffer := timestampOffer } }

/-- The public byte and IP metadata reads reconstruct the packet that
produced the ordinary listener receive. -/
theorem listenSynRx_input {time : Nat} {arrival : HostForm.Arriving} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {offer : Bool}
    (bytesRead : arrival.s.bytes = tcpOcts bytes.val)
    (sourceRead : arrival.s.facts.sourceUnspecified = unspecifiedSource arrival.source) :
    (listenSynRx time arrival.arrival bytes decoded offer).input arrival.s.ip = arrival.s := by
  obtain ⟨source, destination, ⟨packetBytes, facts, ip⟩, wire⟩ := arrival
  obtain ⟨payload, broadcast, sourceValid, more, ce, route, unspecified⟩ := facts
  cases payload
  simp only [HostForm.Arriving.s, SegmentIn.bytes] at bytesRead
  simp only [HostForm.Arriving.s, HostForm.Arriving.source, StackBoundary.Arrival.sourceUnspecified] at sourceRead
  subst packetBytes
  subst unspecified
  rfl

/-- The settings agreed by the ordinary native listener acceptance. -/
abbrev listenSynAgreed {B E : Type} (row : conn.Conn B E) (network : TcpProtoSpec.Network)
    (decoded : fictionet_proto_tcp.segment.Decoded) : Agreed :=
  { sendMss := match decoded.options.mss with
      | none => defaultSendMss network.version
      | some m => max m.val 48
    rcvShift := row.agreed.receive_shift.val
    sndShift := row.agreed.send_shift.val
    tsOk := match row.agreed.stamps with | .On => true | .Off => false
    pawsEnabled := true }

/-- The current listener's own tags are unaddressed, as recorded in its host history. -/
theorem listen_clean_of_history {M B E R O Secret : Type} {mem : memory.Memory M B E R O}
    {laws : TcpStorageLaws mem} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn B E} {inc : Inc Msg} {init : List (Inc Msg)}
    {staleOffer : Inc Msg → Nat → List (Option Bool)} {handedOff : Inc Msg → Bool}
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (state : row.state = .Listen)
    (reads : RecReads cfgOf secret tolPpm cfg (subLog nm (toHostLog l)) (init ++ [inc])
      staleOffer handedOff) : ListenClean l nm row.bound inc := by
  obtain ⟨_, _, quiet, _, entriesClean, tagsClean⟩ := matched.listen_sync state
  have hent_ok : ∀ e ∈ entries inc.log, ListenEntryOk row.bound e := by
    intro e he
    have known := entriesClean e he
    cases e with
    | user _ call =>
      cases call with
      | receive data => cases data <;> exact known
      | _ => exact known
    | refused _ call _ => cases call <;> exact known
    | _ => exact known
  have hno_addr : ∀ e ∈ inc.own, e.addressed = false ∧ e.ends = none := by
    intro e member
    let tagged := subLog nm (toHostLog l)
    let prior := (init.map fun c => c.own).flatten
    have events : tagged.map Tagged.ev = prior ++ inc.own := by
      simpa [tagged, prior, List.map_append, List.flatten_append] using reads.ownEvents
    obtain ⟨k, inOwn, indexed⟩ := List.getElem_of_mem member
    let i := prior.length + k
    have inLog : i < tagged.length := by
      have lengths := congrArg List.length events
      simp [i] at lengths ⊢
      omega
    have read : tagged[i]? = some tagged[i] := List.getElem?_eq_getElem inLog
    obtain ⟨_, _, tagOk⟩ := reads.tagAt read
    have same : tagged[i].ev = e := by
      have mapped : (tagged.map Tagged.ev)[i]? = some tagged[i].ev := by
        rw [List.getElem?_map, read]; rfl
      rw [events, List.getElem?_append_right (by dsimp [i]; omega)] at mapped
      simp only [i, Nat.add_sub_cancel_left] at mapped
      rw [List.getElem?_eq_getElem inOwn, indexed, Option.some.injEq] at mapped
      exact mapped.symm
    have noPair : tagged[i].pair = none := by
      apply tagsClean
      have offset : tagged.length - inc.own.length = prior.length := by
        have lengths := congrArg List.length events
        simp at lengths
        omega
      change tagged[i] ∈ tagged.drop (tagged.length - inc.own.length)
      rw [offset]
      apply List.mem_of_getElem? (i := k)
      rw [List.getElem?_drop]
      exact read
    have unaddressed : e.addressed = false := by
      cases addressed : e.addressed with
      | false => rfl
      | true =>
        have hp := tagOk.2.1 (by rwa [same])
        rw [noPair] at hp
        cases hp
    refine ⟨unaddressed, ?_⟩
    cases e with
    | entry x => cases x <;> simp [Ev.addressed, Ev.ends] at unaddressed ⊢
    | rebuilt x => cases x <;> simp [Ev.addressed, Ev.ends] at unaddressed ⊢
    | dropped _ _ _ => simp [Ev.addressed] at unaddressed
    | reset _ _ _ => simp [Ev.addressed] at unaddressed
  exact ⟨quiet, hno_addr, hent_ok, tagsClean⟩

theorem sendStream_nil_of_listenClean {M : Type} {bound : conn.Bound} {tr : List (Entry M)}
    (h : ∀ e ∈ tr, ListenEntryOk bound e) : sendStream tr = [] := by
  induction tr with
  | nil => rfl
  | cons e rest ih =>
    have he := h e List.mem_cons_self
    have hr := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases e with
    | user _ c =>
      cases c <;> simp [ListenEntryOk, UserCall.isSetting] at he
      all_goals simpa [sendStream] using hr
    | refused _ c _ => simpa [sendStream] using hr
    | _ => simp [ListenEntryOk, UserCall.isSetting] at he

theorem closeCall_false_of_listenClean {M : Type} {bound : conn.Bound} {tr : List (Entry M)}
    (h : ∀ e ∈ tr, ListenEntryOk bound e) : tr.any Entry.closeCall = false := by
  rw [List.any_eq_false]
  intro e he
  have hok := h e he
  cases e with
  | user _ c => cases c <;> simp [ListenEntryOk, Entry.closeCall, UserCall.isSetting] at hok ⊢
  | refused _ _ _ => simp [Entry.closeCall]
  | _ => simp [ListenEntryOk, UserCall.isSetting] at hok

theorem sentNew_zero_of_listenClean {M : Type} {bound : conn.Bound} (a : Agreed) {tr : List (Entry M)}
    (h : ∀ e ∈ tr, ListenEntryOk bound e) (rx : Rx) (more : RecvMore) :
    sentNew a (tr ++ [.received rx more]) = 0 := by
  have haux : ∀ (acc : List (Entry M)) (rest : List (Entry M)),
      (∀ e ∈ rest, ListenEntryOk bound e ∨ e = .received rx more) →
      ((prefixesAux acc rest).map fun pe =>
        match pe.2 with
        | .sent x _ => newOctets a (proj pe.1) x.seg
        | _ => 0).sum = 0 := by
    intro acc rest hrest
    induction rest generalizing acc with
    | nil => rfl
    | cons e rs ih =>
      have he := hrest e List.mem_cons_self
      have hrs := ih (acc ++ [e]) (fun x hx => hrest x (List.mem_cons_of_mem _ hx))
      simp only [prefixesAux, List.map_cons, List.sum_cons]
      rcases he with hok | rfl
      · cases e with
        | user _ _ => simpa using hrs
        | refused _ _ _ => simpa using hrs
        | _ => simp [ListenEntryOk, UserCall.isSetting] at hok
      · simpa using hrs
  unfold sentNew prefixes
  exact haux [] (tr ++ [.received rx more]) (fun e he => by
    rcases List.mem_append.mp he with h1 | h2
    · exact Or.inl (h e h1)
    · exact Or.inr (List.mem_singleton.mp h2))

theorem latest_append_eq_clock {receiveBytes : Nat → Usize} {key : Std.Array U8 32#usize}
    (l : List (CallsEv Msg)) (ev : CallsEv Msg) (now : U64)
    (ht : ev.time = some ((tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)) :
    (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ [ev]) =
      (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
  let r := tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)
  have hlat_app : ∀ (a b : List (CallsEv Msg)), r.latest (a ++ b) = max (r.latest a) (r.latest b) := by
    intro a b
    induction a with
    | nil => simp [Rfc.latest]
    | cons x rest ih => simp only [List.cons_append, Rfc.latest, ih, Nat.max_assoc]
  rw [hlat_app]
  have hsing : r.latest [ev] = r.clock l now := by
    have ht_ev : r.time ev = some (r.clock l now) := ht
    simp only [Rfc.latest, ht_ev, Option.getD_some, Nat.max_zero]
  rw [hsing]
  show max (r.latest l) (max (callTime now) (r.latest l)) = max (callTime now) (r.latest l)
  omega

theorem rtoAfter_listen_syn {M : Type} {bound : conn.Bound} (p : RtoProfile) (a : Agreed)
    {tr : List (Entry M)} (h : ∀ e ∈ tr, ListenEntryOk bound e) (rx : Rx) (more : RecvMore) :
    rtoAfter p a (tr ++ [.received rx more]) =
      { estimate := none, rto := p.initial, backoffs := 0, shortSyn := false } := by
  have haux : ∀ (st : RtoState) (acc rest : List (Entry M)),
      st.shortSyn = false →
      (∀ e ∈ rest, ListenEntryOk bound e ∨ e = .received rx more) →
      (prefixesAux acc rest).foldl (rtoStep p a) st = st := by
    intro st acc rest hshort hrest
    induction rest generalizing acc st with
    | nil => rfl
    | cons e rs ih =>
      have he := hrest e List.mem_cons_self
      have hrs := ih st (acc ++ [e]) hshort (fun x hx => hrest x (List.mem_cons_of_mem _ hx))
      simp only [prefixesAux, List.foldl_cons]
      have hstep : rtoStep p a st (acc, e) = st := by
        rcases he with hok | rfl
        · cases e with
          | user _ _ => simp [rtoStep, hshort]
          | refused _ _ _ => simp [rtoStep, hshort]
          | _ => simp [ListenEntryOk, UserCall.isSetting] at hok
        · simp [rtoStep, hshort]
      rw [hstep]; exact hrs
  unfold rtoAfter prefixes
  exact haux { estimate := none, rto := p.initial, backoffs := 0, shortSyn := false }
    [] (tr ++ [.received rx more]) rfl (fun e he => by
    rcases List.mem_append.mp he with h1 | h2
    · exact Or.inl (h e h1)
    · exact Or.inr (List.mem_singleton.mp h2))

theorem wholeRto_listen_syn {bound : conn.Bound} (p : RtoProfile) (a : Agreed)
    {tr : List (Entry Msg)} (h : ∀ e ∈ tr, ListenEntryOk bound e) (rx : Rx) (more : RecvMore) :
    TcpLayerRtoWhole.wholeRto p a (tr ++ [.received rx more]) = p.initial := by
  refine TcpLayerRtoWhole.wholeRto_same (tr := []) (rtoAfter_listen_syn p a h rx more) fun e member => ?_
  rcases List.mem_append.mp member with set | received
  · have ok := h e set
    cases e <;> first | rfl | simp [ListenEntryOk] at ok
  · rw [List.mem_singleton.mp received]; rfl

variable {M Bf Rn Rw Ow : Type}

/-- The actual accepted-SYN row writer installs the newly initialized
estimator for the listener's receive history. -/
theorem accept_syn_write_containment
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (rows : Rw) (at_ : Usize) (row row' : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (ts_off : U32)
    (mss : Option U16) (ws : Option U8) (sack : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (mutation : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut rows at_ = ok (some row, back))
    (listening : row.state = .Listen)
    (accepted : user.Conn.accept_syn_with_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mss ws sack seg ends now deviceMtu = ok row')
    (agreed : Agreed) (tr : List (Entry Msg)) (rx : Rx) (more : RecvMore)
    (prefixOk : ∀ e ∈ tr, ListenEntryOk row.bound e) :
    let written := { row' with incarnation.send_cold := { row'.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off } }
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some written)) at_ = ok (some written) ∧
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp written.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto agreed (tr ++ [.received rx more])).estimate := by
  obtain ⟨_, empty, _, _⟩ := accept_syn_with_mtu_estimator_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw laws) row row' mss ws sack seg ends now deviceMtu listening accepted
  dsimp only
  obtain ⟨_, read⟩ := laws.rows.2.1 rows at_ row back mutation
    { row' with incarnation.send_cold := { row'.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off } }
  refine ⟨by simpa only [↓reduceIte] using read at_, ?_⟩
  rw [rtoAfter_listen_syn tcpEndpointConfig.rto agreed prefixOk rx more]
  change RttSpec.Precision.ContainsEstimate (RttProofs.tcp row'.rtt).estimate none
  simp only [RttProofs.tcp, empty, Option.map_none, RttSpec.Precision.ContainsEstimate]

#print axioms accept_syn_write_containment

theorem urgentEndOffset_listen_syn {M : Type} {bound : conn.Bound}
    {tr : List (Entry M)} (h : ∀ e ∈ tr, ListenEntryOk bound e) (rx : Rx) (more : RecvMore) :
    urgentEndOffset (tr ++ [.received rx more]) = none := by
  have haux : ∀ (acc rest : List (Entry M)),
      (∀ e ∈ rest, ListenEntryOk bound e ∨ e = .received rx more) →
      (prefixesAux acc rest).foldl (fun u pe => match pe.2 with
        | .user _ (.send bs true _) => some (written pe.1 + bs.length)
        | _ => u) none = none := by
    intro acc rest hrest
    induction rest generalizing acc with
    | nil => rfl
    | cons e rs ih =>
      have he := hrest e List.mem_cons_self
      have hrs := ih (acc ++ [e]) (fun x hx => hrest x (List.mem_cons_of_mem _ hx))
      simp only [prefixesAux, List.foldl_cons]
      rcases he with hok | rfl
      · cases e with
        | user _ uc => cases uc <;> simp [ListenEntryOk, UserCall.isSetting] at hok <;> exact hrs
        | refused _ _ _ => exact hrs
        | _ => simp [ListenEntryOk, UserCall.isSetting] at hok
      · exact hrs
  unfold urgentEndOffset prefixes
  exact haux [] (tr ++ [.received rx more]) (fun e he => by
    rcases List.mem_append.mp he with h1 | h2
    · exact Or.inl (h e h1)
    · exact Or.inr (List.mem_singleton.mp h2))

end TcpLayerTopHandshakeArriveListenSyn
