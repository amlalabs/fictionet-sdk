import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import Endpoints
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Reclaim.NoPendingSnocNonClosed
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Lists
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Shapes
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.Icmp.Specs.FlightAbort.IcmpOpeningHardActiveResult
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Reading
import TcpLayer.Lemmas.Handshake.Icmp.Trace.EndpointTraceUntimedSnocIcmpClosedAbort
import TcpLayer.Lemmas.Handshake.Icmp.Trace.ValidTraceUntimedSnocClosedAbort
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.EndpointFinish.EndpointTraceUntimedAndNoPendingSnocAbortRst
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Extend
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopHandshakeArriveIcmpEnd: the trace, batch entries and IncReopens of a hard ICMP error on an opening row -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerTopRecoverable
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmpEnd

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open TcpLayerScoreboard (ok_inj)

/-- The ended opening trace includes the new ICMP report exactly when the
native error handler has reports enabled. -/
theorem opening_hard_icmp_trace {B E Secret : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : Inc Msg}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (t : Nat)
    (ie : IcmpError Msg) (passive : Bool)
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (opening : (row.state = .SynSent ∧ row.send.iss.val < row.send.max.val) ∨
      row.state = .SynReceived)
    {offer : Nat → List (Option Bool)} {handed : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt))
    (times : ∀ e ∈ entries inc.log, e.time ≤ t)
    (hard : ie.hard = true) (flight : ie.seqInFlight inc.agreed inc.proto = true)
    (mtu : IcmpPathMtuOk (cfgOf secret) inc.agreed
      (entries inc.log ++ [.icmp t ie, .wire (.closed t (.hardIcmp passive))])) :
    let tail : List (Entry Msg) := [.icmp t ie, .wire (.closed t (.hardIcmp passive))] ++
      match row.settings.reports with
      | .On => [.report t (.icmp ie.ipv6 ie.type ie.code)]
      | .Off => []
    let tr := entries inc.log ++ tail
    EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed tr inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt) ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed tr inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) ∧
      ended (proj tr) = true ∧ owedReplies inc.agreed (proj tr) = [] ∧
      pendingAbort inc.agreed (proj tr) = false := by
  have state : row.state = .SynSent ∨ row.state = .SynReceived := opening.imp_left And.left
  have tuple : HasFourTuple row.state := by
    rcases state with st | st <;> rw [st] <;> trivial
  have phaseOpen : phase inc.agreed inc.proto = .synSent ∨ phase inc.agreed inc.proto = .synReceived := by
    rw [matched.phase_eq]
    unfold rowPhase
    rcases opening with ⟨st, sent⟩ | st
    · rw [st]
      exact Or.inl (ite_eq_left sent)
    · rw [st]
      exact Or.inr rfl
  have wait : timeWait inc.agreed inc.proto = false := by
    have readback := (matched.state_sync tuple).1
    rcases state with st | st <;> rwa [st] at readback
  have lastAck : TcpProtoSpec.lastAck inc.agreed inc.proto = false := by
    have readback := (matched.state_sync tuple).2.2.1
    rcases state with st | st <;> rwa [st] at readback
  obtain ⟨closed, clear, ended, replies, abort, _, _⟩ :=
    endpointTraceUntimed_snoc_hard_icmp_close cfgOf secret net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened t ie passive trace matched.no_pending_obl
      times hard flight matched.not_ended matched.not_awaiting_rst matched.not_pending_abort
      matched.no_abort_call phaseOpen lastAck wait mtu
  cases reportSetting : row.settings.reports
  · exact ⟨closed, clear, ended, replies, abort⟩
  · have noPending := TcpLayerTopDataReclaim.noPending_snoc_nonSoftIcmp
      matched.no_pending_obl t ie (icmp_hard_implies_not_soft hard)
    have report := TcpLayerTopRecoverable.endpointTraceUntimed_and_noPending_snoc_report_hardIcmp
      net inc.agreed (entries inc.log) inc.start.isReopened t ie passive
      (by simpa only [List.append_assoc, List.singleton_append] using closed)
      noPending times (icmp_hard_implies_not_quench hard) flight
    have rightProjection :
        proj (entries inc.log ++ [.icmp t ie, .wire (.closed t (.hardIcmp passive)),
          .report t (.icmp ie.ipv6 ie.type ie.code)]) =
          proj (entries inc.log ++ [.icmp t ie, .wire (.closed t (.hardIcmp passive))]) := by
      rw [TcpLayerTopDataRfc.proj_append, TcpLayerTopDataRfc.proj_append]
      rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using report.1
    · simpa only [List.append_assoc, List.singleton_append] using report.2
    · exact rightProjection.symm ▸ ended
    · exact rightProjection.symm ▸ replies
    · exact rightProjection.symm ▸ abort

/-- The events of one hard ICMP response, in host order. -/
def openingHardIcmpEntries (t : Nat) (ie : IcmpError Msg) (passive reported : Bool) :
    List (Entry Msg) :=
  [.icmp t ie, .wire (.closed t (.hardIcmp passive))] ++
    if reported then [.report t (.icmp ie.ipv6 ie.type ie.code)] else []

/-- The hard ICMP response sends nothing. -/
theorem openingHardIcmpEntries_quiet (t : Nat) (ie : IcmpError Msg) (passive reported : Bool) :
    (proj (entries ((openingHardIcmpEntries t ie passive reported).map Ev.entry))).any
      TcpProtoSpec.HostCalls.plainSend = false := by
  cases reported <;> rfl

theorem openingHardIcmpEntries_sends (t : Nat) (ie : IcmpError Msg) (passive reported : Bool) :
    (proj (entries ((openingHardIcmpEntries t ie passive reported).map Ev.entry))).any
      (fun e => e.rx?.isSome) = false := by
  cases reported <;> rfl

/-- No timer expires in the hard ICMP response. -/
theorem openingHardIcmpEntries_timer (pair : Lookup.Pair Address) (t : Nat) (ie : IcmpError Msg)
    (passive reported : Bool) : ((openingHardIcmpEntries t ie passive reported).map
      (TcpLayerTopTimersTickReads.tickTag pair)).any (fun x => Uniq.ofTimer x.ev) = false := by
  cases reported <;> rfl

/-- Every event of the hard ICMP response has its actual host readback in the
batch, including the quoted tuple and the close's adjacent ICMP. -/
theorem opening_hard_icmp_batch_entry_ok {mmsS : TcpProtoSpec.IpVersion → Nat} {dropSynFin : Bool}
    (cs : Nat → List (Inc Msg)) (log : List (HostEv Msg)) (nm t : Nat)
    (init next : List (Inc Msg)) (inc : Inc Msg) (ie : IcmpError Msg) (passive reported : Bool)
    (count : (subLog nm log).length = totalOwn (init ++ [inc]))
    (records : cs nm = (init ++ [TcpLayerTopTimersTickReads.extendMany inc
      ((openingHardIcmpEntries t ie passive reported).map Ev.entry)]) ++ next)
    (notEnded : ended inc.proto = false)
    (phaseOpen : phase inc.agreed inc.proto = .synSent ∨ phase inc.agreed inc.proto = .synReceived)
    (tcp : ie.protocol = 6) (quote : icmpQuotedPair ie = some inc.pair)
    (hard : ie.hard = true) (notTooBig : ie.ipv6 = true ∨ ie.code ≠ 4)
    (flight : ie.seqInFlight inc.agreed inc.proto = true)
    (role : (openedPassively (entries inc.log) && !closeRequestedIn inc.proto) = passive) :
    let tags := (openingHardIcmpEntries t ie passive reported).map
      (TcpLayerTopTimersTickReads.tickTag inc.pair)
    ∀ j x, tags[j]? = some x →
      EvOk mmsS cs (log ++ (tags.take j).map (HostEv.conn nm)) (.conn nm x) dropSynFin := by
  intro tags j x atTag
  let errorTag : Tagged Msg := ⟨some inc.pair, none, .entry (.icmp t ie)⟩
  let closeTag : Tagged Msg := ⟨some inc.pair, none, .entry (.wire (.closed t (.hardIcmp passive)))⟩
  let reportTag : Tagged Msg := ⟨none, none, .entry (.report t (.icmp ie.ipv6 ie.type ie.code))⟩
  let rest : List (Ev Msg) := Ev.entry (.wire (.closed t (.hardIcmp passive))) ::
    if reported then [.entry (.report t (.icmp ie.ipv6 ie.type ie.code))] else []
  let grown : Inc Msg := { inc with own := inc.own ++ errorTag.ev :: rest }
  have grow : cs nm = (init ++ [grown]) ++ next := by
    cases reported <;> exact records
  have tagsEq : tags = errorTag :: closeTag :: if reported then [reportTag] else [] := by
    cases reported <;> rfl
  have start : phase inc.agreed inc.proto ≠ .start := by
    rcases phaseOpen with h | h <;> rw [h] <;> decide
  have before : current (cs nm) (subLog nm log).length = some (grown, inc.log) := by
    rw [count, grow]
    have offset : totalOwn (init ++ [inc]) = totalOwn init + inc.own.length := by
      rw [totalOwn_append, totalOwn_cons, totalOwn_nil, Nat.add_zero]
    rw [offset, current_append_left (init ++ [grown]) next (by
      rw [totalOwn_append, totalOwn_cons, totalOwn_nil]
      simp [grown])]
    rw [current_append_right init [grown] (by simp) (by omega)]
    rw [Nat.add_sub_cancel_left]
    simp [current, grown, List.take_append_of_le_length]
    rfl
  cases j with
  | zero =>
    have tag : x = errorTag := by rw [tagsEq] at atTag; exact (Option.some.inj atTag).symm
    subst x
    have holds : Holds cs log nm (.tcb inc.pair) := by
      unfold Holds recordAt stateOf
      rw [before]
      simp only [grown, show proj (entries inc.log) = inc.proto from rfl,
        notEnded, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne start]
    exact ⟨inc.pair, tcp, quote, by simpa only [List.take_zero, List.map_nil, List.append_nil] using holds,
      fun _ h => (Option.some.inj h).symm⟩
  | succ j =>
    cases j with
    | zero =>
      have tag : x = closeTag := by rw [tagsEq] at atTag; exact (Option.some.inj atTag).symm
      subst x
      have earlier : (tags.take 1).map (HostEv.conn nm) = [.conn nm errorTag] := by rw [tagsEq]; rfl
      rw [earlier]
      exact hard_icmp_close_host_event cs log nm t init next inc ie passive rest
        (by simp [rest]) count grow tcp quote hard notTooBig flight role phaseOpen
    | succ j =>
      cases reported with
      | false => rw [tagsEq] at atTag; simp at atTag
      | true =>
        cases j with
        | zero =>
          have tag : x = reportTag := by rw [tagsEq] at atTag; exact (Option.some.inj atTag).symm
          subst x
          exact trivial
        | succ j => rw [tagsEq] at atTag; simp at atTag

private theorem sndState_snoc_closed (a : Agreed) (p : List Event) (t : Nat) (cause : CloseCause) :
    (sndState a (p ++ [.closed t cause])).iss = (sndState a p).iss := by
  unfold sndState
  rw [withPrefix_snoc, List.foldl_append]
  rfl

theorem incReopens_append_icmp_close {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {net : Network} (init : List (Inc M)) (inc : Inc M) (t : Nat) (ie : IcmpError M) (cause : CloseCause)
    (notListenTimeout : cause ≠ .toListenTimeout)
    (hnet : network inc.pair = some net)
    (hL : Linked none ((init ++ [inc]).map Inc.toConn))
    (hP : PairsLinked (init ++ [inc]))
    (hRe : IncReopens cfgOf secret tolPpm (init ++ [inc]))
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm inc.agreed (inc.proto ++ [.closed t cause]))
    (ht_ge : ∀ r ∈ init, ∀ last, r.proto.getLast? = some last → last.time ≤ t) :
    IncReopens cfgOf secret tolPpm
      (init ++ [{ inc with own := inc.own ++ [.entry (.icmp t ie), .entry (.wire (.closed t cause))] }]) := by
  let e1 : Ev M := .entry (.icmp t ie)
  let e2 : Ev M := .entry (.wire (.closed t cause))
  let inc1 : Inc M := extendLast inc e1
  let inc2 : Inc M := extendLast inc1 e2
  have hinc2_eq : inc2 = { inc with own := inc.own ++ [e1, e2] } := by
    simp [inc2, inc1, extendLast, List.append_assoc]
  rw [← hinc2_eq]
  have hproto1 : inc1.proto = inc.proto := by
    show proj (entries (inc.carried ++ (inc.own ++ [e1]))) = proj (entries (inc.carried ++ inc.own))
    rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
    simp [entries, proj, List.filterMap_append, Entry.event?, e1]
  have hproto2 : inc2.proto = inc.proto ++ [.closed t cause] := by
    show proj (entries (inc1.carried ++ (inc1.own ++ [e2]))) = _
    rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
    have hp1 : proj (entries (inc1.carried ++ inc1.own)) = inc.proto := hproto1
    simp only [entries, proj, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      Entry.event?, e2]
    exact congrArg (· ++ [.closed t cause]) hp1
  have hRe1 : IncReopens cfgOf secret tolPpm (init ++ [inc1]) :=
    incReopens_append_quiet init inc (.icmp t ie) rfl hRe
  have hL1 : Linked none ((init ++ [inc1]).map Inc.toConn) := by
    rw [List.map_append] at hL ⊢
    exact linked_congr_last inc.toConn inc1.toConn rfl rfl none _ hL
  have hP1 : PairsLinked (init ++ [inc1]) :=
    pairsLinked_congr_last inc inc1 rfl rfl (by simp [inc1, extendLast]) init hP
  refine incReopens_extendLast (pre := init) (c := inc1) (e := e2) hnet hL1 hP1 hRe1
    (by rw [show extendLast inc1 e2 = inc2 from rfl, hproto2]; exact hvalid')
    (by rw [show extendLast inc1 e2 = inc2 from rfl, hproto2, hproto1]; exact sndState_snoc_closed _ _ _ _)
    (fun z hz => by
      rw [show extendLast inc1 e2 = inc2 from rfl, hproto2] at hz
      simp at hz)
    (fun z hz => by
      rw [show extendLast inc1 e2 = inc2 from rfl, hproto2] at hz
      simp [notListenTimeout] at hz)
    (fun r hr last hlast ev hev => by
      have hev_eq : ev = .closed t cause := by
        simpa [e2, entries, proj, Entry.event?] using hev
      subst hev_eq
      exact ht_ge r hr last hlast)

/-- Read the validated quote against the selected opening record. -/
theorem opening_hard_icmp_model_inputs {M B E W O : Type}
    {mem : memory.Memory M B E W O} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn B E} {inc : Inc Msg}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l slot row inc)
    (tuple : HasFourTuple row.state)
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (ie : IcmpError Msg)
    (hardRead : icmp.reading msg v6 = ok .Hard)
    (version : ie.ipv6 = v6) (kind : ie.type = msg.kind.val) (code : ie.code = msg.code.val)
    (quote : icmpQuotedPair ie = some (endsToPair row.ends))
    (quotedSeq : U32) (pos : U64) (quotedSequence : ie.quotedSeq = some (UInt32.ofNat quotedSeq.val))
    (position : seq.lift_seq row.send.una quotedSeq = ok pos)
    (inFlight : row.send.una ≤ pos ∧ pos < row.send.max) :
    icmpQuotedPair ie = some inc.pair ∧ ie.hard = true ∧ (ie.ipv6 = true ∨ ie.code ≠ 4) ∧
      ie.seqInFlight inc.agreed inc.proto = true ∧
      ∀ t passive, IcmpPathMtuOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId slot row)) deviceMtu key) inc.agreed
        (entries inc.log ++ [.icmp t ie, .wire (.closed t (.hardIcmp passive))]) := by
  have matched := active.2.2.2
  have present : inc ∈ cs (slotRecordId slot row) := List.mem_of_getLast? active.2.2.1
  obtain ⟨_, _, _, trace⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc present
  obtain ⟨hard, notTooBig, feedback⟩ := hard_icmp_quote_facts ie msg v6 hardRead version kind code
  have wf := (rows.slot_wf slot row active.1).connected tuple
  have sent : row.send.iss.val < row.send.max.val := by
    have lower := wf.iss_le_una
    have before : row.send.una.val ≤ pos.val := inFlight.1
    have after : pos.val < row.send.max.val := inFlight.2
    omega
  obtain ⟨iss, una, nxt, _, _⟩ := matched.snd_sync tuple sent
  have cyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have limit : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have flight : ie.seqInFlight inc.agreed inc.proto = true :=
    seqInFlight_of_lift_seq (by rw [iss]; rfl) una nxt quotedSequence
      (by have := wf.iss_min; have := wf.iss_le_una; omega)
      (by have := wf.una_le_next; have := wf.next_le_max; have := wf.max_lt_limit; omega)
      (span_of_room wf.send_room) position inFlight.1 inFlight.2
  refine ⟨by rw [← matched.pair_eq tuple]; exact quote, hard, notTooBig, flight, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, ⟨_, path⟩, _⟩ := trace
  intro t passive
  exact hard_icmp_close_preserves_path_limits t ie passive path (feedback inc.agreed inc.proto)

end TcpLayerTopHandshakeArriveIcmpEnd
