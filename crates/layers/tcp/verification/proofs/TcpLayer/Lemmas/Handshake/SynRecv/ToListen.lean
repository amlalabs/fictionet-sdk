import RfcFormTcpUniq
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Cookie.Tag

/-! # A passive SYN-RECEIVED back to LISTEN: the next connection log

RFC 9293 §3.10.7.4, second check: "If this connection was initiated with a
passive OPEN (i.e., came from the LISTEN state), then return this connection
to LISTEN state and return." (and §3.10.7.4 fourth check, RFC 5961 §4.2, for
an in-window SYN). The record's connection log ends with the arrival
(`RxAction.toListen`) and the next one starts in LISTEN with the log before
as it was in LISTEN (`Start.listen`, `listenCarried`).

Pure `rfc-form` / `rfc/tcp` facts, read off `RowMatchesInc` only through its
named fields:

* `startPrefix_snoc`, `listenCarried_snoc_rx`: the arrival does not change
  what the next log carries.
* `ended_snoc_toListen`, `owedReplies_snoc_toListen`, `pendingAbort_snoc_received`:
  the ended log has ended, owes no reply and has no ABORT reset pending
  (the `closed_inc_ended` facts that read only its protocol log).
* `follows_toListen`: the next log follows the ended one (`Follows`).
* `listenNext`: that next log (own events none, same pair and agreed values).
* `incOk_listenNext`: it is correct for its pair (`Inc.Ok`), from
  `RowMatchesInc.syn_recv_listen_carried`.
* `listenNext_proto`, `listenNext_not_ended`: its protocol log is empty.
-/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvToListen

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## What the next log carries -/

/-- A processed initial SYN ends the LISTEN prefix. Later events cannot
move the prefix past that SYN. -/
theorem startPrefix_of_syn_arrival {M : Type} (a : Agreed) (before after : List (Ev M))
    (r : Rx) (m : RecvMore) (start : phase a (proj (entries before)) = .start)
    (syn : r.seg.isInitialSyn = true) (process : r.d.action = .process) :
    startPrefix a (before ++ .entry (.received r m) :: after) = before := by
  have flag : r.seg.isSyn = true := by
    exact ((Bool.and_eq_true _ _).mp syn).1
  let through := before ++ [.entry (.received r m)]
  have peer : (peerSyn (proj (entries through))).isSome = true := by
    unfold through
    rw [Uniq.entries_append, Uniq.proj_append]
    rw [show proj (entries [.entry (.received r m)]) = [.received r] from rfl]
    unfold peerSyn rxs
    rw [List.filterMap_append, List.find?_append]
    cases (List.filterMap Event.rx? (proj (entries before))).find? (fun x => x.seg.isSyn && x.d.action == .process) <;>
      simp [Event.rx?, flag, process]
  have pastStart (suffix : List (Ev M)) :
      phase a (proj (entries (through ++ suffix))) ≠ .start := by
    rw [Uniq.entries_append, Uniq.proj_append]
    intro impossible
    have hs := Uniq.phase_eq_start_iff a (proj (entries through) ++ proj (entries suffix))
    rw [impossible] at hs
    have hs' := Uniq.isStartPhase_prefix (p := proj (entries through)) (q := proj (entries suffix)) hs.symm
    have none := ((Bool.and_eq_true _ _).mp hs').1
    cases seen : peerSyn (proj (entries through)) <;> simp [seen] at none peer
  have fixed := Uniq.startPrefix_of_phase_start a before start
  have throughFixed := Uniq.startPrefix_snoc a before (.entry (.received r m)) (by simpa only [List.append_nil, through] using pastStart [])
  rw [show before ++ .entry (.received r m) :: after = through ++ after by simp [through, List.append_assoc]]
  induction after using List.reverseRecOn with
  | nil => simpa [through, fixed] using throughFixed.trans fixed
  | append_singleton tail event ih =>
    rw [← List.append_assoc, Uniq.startPrefix_snoc _ _ _ (by
      simpa only [List.append_assoc] using pastStart (tail ++ [event])), ih]

/-- Appending the donor close and the accepted SYN records a handoff at the
listener's next own event. The donor close does not change its own offset. -/
theorem handoff_append_receipt {M : Type} {log : List (HostEv M)} {cs : Nat → List (Inc M)}
    {donor listener prior k : Nat} {previous connection : Inc M} {oldLog listenLog : List (Ev M)}
    (syn : Rx) (more : RecvMore) (distinct : donor ≠ listener)
    (close : Tagged M) (closes : close.ev = .entry (.wire (.closed syn.t .handOff)))
    (donorCurrent : current (cs donor) (subLog donor log).length = some (previous, oldLog))
    (selected : firstMatchingListener cs log previous.pair = some listener)
    (pair : connection.pair = previous.pair)
    (process : syn.d.action = .process)
    (fresh : twSynMayReopen syn.d.timestampOffer previous.agreed (proj (entries oldLog)) syn.seg = true)
    (offset : (subLog listener log).length = prior + k)
    (own : connection.own[k]? = some (.entry (.received syn more)))
    (listenerCurrent : current (cs listener) (prior + k) = some (connection, listenLog))
    (live : ended (proj (entries listenLog)) = false)
    (start : phase connection.agreed (proj (entries listenLog)) = .start)
    (passive : listens listenLog = true)
    (suffix : List (HostEv M) := []) :
    let receive : Tagged M := ⟨some previous.pair, none, .entry (.received syn more)⟩
    ∃ receipt : HostHandoffAtOffset (log ++ .conn donor close :: .conn listener receive :: suffix)
      cs listener prior connection,
      receipt.index = log.length ∧ receipt.previous = previous ∧ receipt.previousLog = oldLog := by
  dsimp only
  refine ⟨{
    index := log.length
    previousName := donor
    close := close
    time := syn.t
    previous := previous
    previousLog := oldLog
    recipient := ⟨some previous.pair, none, .entry (.received syn more)⟩
    syn := syn
    more := more
    ownIndex := k
    different := distinct
    hasRecipient := by simp
    atClose := by rw [List.getElem?_append_right (Nat.le_refl _)]; simp
    closes := closes
    previousCurrent := by simpa only [List.take_left] using donorCurrent
    selects := by simpa only [List.take_left] using selected
    atRecipient := by rw [List.getElem?_append_right (by omega)]; simp
    receives := rfl
    recipientPair := rfl
    connectionPair := pair
    sameTime := rfl
    processes := process
    eligible := fresh
    offset := ?_
    ownBound := (List.getElem?_eq_some_iff.mp own).1
    ownEvent := own
    listenLog := listenLog
    listenerCurrent := listenerCurrent
    listenerLive := live
    listenerStart := start
    listenerPassivelyOpen := passive }, rfl, rfl, rfl⟩
  rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, Uniq.subLog_append]
  simpa [subLog, distinct] using offset

/-- A receipt at the last incarnation's sole offset supplies its host
handoff observation. -/
theorem handoff_listener_observation {M : Type} {log : List (HostEv M)}
    {cs : Nat → List (Inc M)} {listener : Nat} {pre : List (Inc M)} {connection : Inc M}
    (history : cs listener = pre ++ [connection]) (new : connection ∉ pre)
    (receipt : HostHandoffAtOffset log cs listener
      (pre.foldl (fun n c => n + c.own.length) 0) connection) :
    hostHandedOff log cs listener connection = true := by
  apply hostHandedOff_eq_true_iff.mpr
  have offsets := congrArg (fun xs => incPriorLens xs connection) history |>.trans
    (incPriorLens_last_of_not_mem new)
  refine ⟨by rw [offsets]; simp, fun offset member => ?_⟩
  rw [offsets] at member
  have same := List.mem_singleton.mp member
  subst offset
  exact hostHandedOffAtOffset_receipt.mpr ⟨receipt⟩

/-- The inherited native floor is the last sequence number in the donor's
send history. The donor has already sent its SYN. -/
theorem handoff_recipient_floor_of_row {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {log : List (CallsEv Msg)} {donor : Nat} {previous recipient : conn.Conn B E} {inc : Inc Msg}
    (matched : RowMatchesInc deviceMtu lwB lwE log donor previous inc)
    (connected : HasFourTuple previous.state)
    (issued : previous.send.iss.val < previous.send.max.val)
    (inherited : recipient.reopen =
      { from_tw := true, prev_max := previous.incarnation.send.max }) :
    LastBefore recipient.reopen.prev_max ((sndState inc.agreed inc.proto).nxt - 1) := by
  obtain ⟨_, _, next, _⟩ := matched.snd_sync connected issued
  have positive : 1 ≤ previous.send.max.val := by omega
  rw [inherited, next]
  exact ⟨positive, by rw [TcpLayerArrive.ofNat_mod, TcpLayerArrive.ofNat_sub_one positive]⟩

private theorem hostHandedOff_listen_prefix {M : Type} {log : List (HostEv M)}
    {cs : Nat → List (Inc M)} {nm : Nat} {c : Inc M}
    (handed : hostHandedOff log cs nm c = true) :
    ∃ k r m, c.own[k]? = some (.entry (.received r m)) ∧
      r.seg.isInitialSyn = true ∧ r.d.action = .process ∧
      let pre := c.carried ++ c.own.take k
      ended (proj (entries pre)) = false ∧
        phase c.agreed (proj (entries pre)) = .start ∧ listens pre = true := by
  obtain ⟨nonempty, every⟩ := hostHandedOff_eq_true_iff.mp handed
  obtain ⟨prior, member⟩ := List.exists_mem_of_ne_nil (incPriorLens (cs nm) c) nonempty
  obtain ⟨receipt⟩ := hostHandedOffAtOffset_receipt.mp (every prior member)
  have currentEq := (current_incPriorLens member receipt.ownBound).symm.trans receipt.listenerCurrent
  have history : receipt.listenLog = c.carried ++ c.own.take receipt.ownIndex :=
    (Prod.mk.inj (Option.some.inj currentEq)).2.symm
  refine ⟨receipt.ownIndex, receipt.syn, receipt.more,
    receipt.ownEvent.trans (congrArg some receipt.receives), receipt.initialSyn, receipt.processes, ?_⟩
  rw [← history]
  exact ⟨receipt.listenerLive, receipt.listenerStart, receipt.listenerPassivelyOpen⟩

/-- A completed host handoff preserves the recipient's actual LISTEN history
up to the accepted SYN. -/
theorem handoff_startPrefix {M : Type} {log : List (HostEv M)} {cs : Nat → List (Inc M)}
    {nm : Nat} {c : Inc M} (handed : hostHandedOff log cs nm c = true) :
    let pre := startPrefix c.agreed c.log
    ended (proj (entries pre)) = false ∧
      phase c.agreed (proj (entries pre)) = .start ∧ listens pre = true := by
  obtain ⟨k, r, m, got, syn, process, active, start, listening⟩ := hostHandedOff_listen_prefix handed
  obtain ⟨within, atSyn⟩ := List.getElem?_eq_some_iff.mp got
  have logSplit : c.log = (c.carried ++ c.own.take k) ++ .entry (.received r m) :: c.own.drop (k + 1) := by
    unfold Conn.log
    rw [List.append_assoc, ← atSyn, ← List.drop_eq_getElem_cons within, List.take_append_drop]
  rw [logSplit, startPrefix_of_syn_arrival _ _ _ _ _ start syn process]
  exact ⟨active, start, listening⟩

/-- The carried log keeps the recipient in LISTEN after the connection ends. -/
theorem handoff_listenCarried {M : Type} {log : List (HostEv M)} {cs : Nat → List (Inc M)}
    {nm : Nat} {c : Inc M} (handed : hostHandedOff log cs nm c = true) :
    listens (listenCarried c.agreed c.log) = true ∧
      listening (entries (listenCarried c.agreed c.log)) = true := by
  obtain ⟨live, start, openLog⟩ := handoff_startPrefix handed
  have carriedOpen : listens (listenCarried c.agreed c.log) = true := by
    unfold listenCarried
    rw [TcpLayerTopTimersTickReads.listens_append_noOpen _ _ (fun event member => ?_)
      (fun event member t c same => ?_)]
    · exact openLog
    · have setting := (List.mem_filter.mp member).2
      have setting' : event.setting = true := by
        cases event with
        | entry entry => cases entry <;> exact setting
        | rebuilt entry => cases entry <;> exact setting
        | _ => exact setting
      cases opened : event.isOpen
      · rfl
      · rw [Uniq.not_setting_of_isOpen opened] at setting'
        cases setting'
    · subst same
      have setting : (Ev.entry (.user t c) : Ev M).setting = true := (List.mem_filter.mp member).2
      cases opened : (Ev.entry (.user t c) : Ev M).isOpen
      · rfl
      · rw [Uniq.not_setting_of_isOpen opened] at setting
        cases setting
  refine ⟨carriedOpen, ?_⟩
  have before : Uniq.isStartPhase (proj (entries (startPrefix c.agreed c.log))) = true := by
    rw [← Uniq.phase_eq_start_iff, start]
    rfl
  change (listens (listenCarried c.agreed c.log) &&
    !ended (proj (entries (listenCarried c.agreed c.log))) &&
    (peerSyn (proj (entries (listenCarried c.agreed c.log)))).isNone &&
    (ourSyns (proj (entries (listenCarried c.agreed c.log)))).isEmpty) = true
  rw [carriedOpen, Uniq.proj_listenCarried, live]
  simpa only [Uniq.isStartPhase, Bool.true_and, Bool.not_false] using before

theorem handoff_row_listens {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) (floor : row.reopen.from_tw = true) :
    listens (listenCarried inc.agreed inc.log) = true ∧
      listening (entries (listenCarried inc.agreed inc.log)) = true :=
  handoff_listenCarried (rows.handoff_recipient i row inc active floor)

/-- An arrival after which the log is no longer in `Phase.start` does not
change what a return to LISTEN carries. -/
theorem listenCarried_snoc_rx {M : Type} (a : Agreed) (l : List (Ev M)) (x : Rx) (m : RecvMore)
    (hph : phase a (proj (entries (l ++ [.entry (.received x m)]))) ≠ .start) :
    listenCarried a (l ++ [.entry (.received x m)]) = listenCarried a l := by
  unfold listenCarried
  dsimp only
  rw [Uniq.startPrefix_snoc a l _ hph]
  have hle : (startPrefix a l).length ≤ l.length :=
    Uniq.startPrefix_length_le a l
  rw [List.drop_append_of_le_length hle, List.filter_append]
  simp [List.filter_cons]

/-- A log in `SYN-RECEIVED` stays out of `Phase.start` whatever follows. -/
theorem phase_ne_start_of_synReceived (a : Agreed) (p q : List Event)
    (h : phase a p = .synReceived) : phase a (p ++ q) ≠ .start := by
  have hps : (peerSyn p).isSome = true := by
    unfold phase at h
    cases hps : (peerSyn p).isSome with
    | true => rfl
    | false => simp [hps, established] at h; split at h <;> cases h
  have hps' := Uniq.peerSyn_isSome_mono p q hps
  unfold phase
  rw [hps']
  split <;> simp

/-! ## The ended log and the next one -/

/-- A `toListen` arrival ends the log (`ended`). -/
theorem ended_snoc_toListen (p : List Event) (x : Rx) (hact : x.d.action = .toListen) :
    ended (p ++ [.received x]) = true := by
  unfold ended
  rw [Uniq.withPrefix_snoc, List.any_append]
  simp [hact]

/-- A log whose next log returns to LISTEN has ended (its last event is a
`toListen` arrival or a `toListenTimeout` close). -/
theorem ended_of_nextStart_listen {M : Type} (c : Conn M) (before : Option (Conn M))
    (h : nextStart c before = .listen) : ended c.proto = true := by
  unfold nextStart at h
  cases hl : c.proto.getLast? with
  | none => simp only [hl] at h; simp at h
  | some e =>
    rw [← List.dropLast_append_getLast? e hl]
    unfold ended
    rw [Uniq.withPrefix_snoc, List.any_append]
    simp only [hl] at h
    cases e with
    | received x =>
      by_cases ha : x.d.action = .toListen
      · simp [ha]
      · exfalso
        simp only [ha, ↓reduceIte] at h
        split at h <;> cases h
    | closed t k => simp
    | _ => simp at h

/-- A `toListen` arrival leaves no reply owed: the connection it ends owes
none (`owedStep`). -/
theorem owedReplies_snoc_toListen (a : Agreed) (p : List Event) (x : Rx)
    (hact : x.d.action = .toListen) :
    owedReplies a (p ++ [.received x]) = [] := by
  unfold owedReplies
  rw [Uniq.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [TcpProtoSpec.owedStep, hact]

/-- No ABORT reset is pending after an arrival (`pendingAbort` reads the last
event, a reset sent). -/
theorem pendingAbort_snoc_received (a : Agreed) (p : List Event) (x : Rx) :
    pendingAbort a (p ++ [.received x]) = false := by
  unfold pendingAbort
  simp

theorem proto_snoc_rx {M : Type} (c : Conn M) (x : Rx) (m : RecvMore) :
    ({ c with own := c.own ++ [.entry (.received x m)] } : Conn M).proto =
      c.proto ++ [.received x] := by
  unfold Conn.proto Conn.log
  rw [← List.append_assoc, Uniq.entries_append, Uniq.proj_append]
  simp [entries, proj, Entry.event?]

/-- A `toListen` arrival starts the next log in LISTEN with its carried history. -/
theorem follows_toListen {M : Type} (before : Option (Conn M)) (c d : Conn M) (x : Rx)
    (m : RecvMore) (hact : x.d.action = .toListen)
    (hd_start : d.start = .listen)
    (hd_car : d.carried = listenCarried c.agreed (c.log ++ [.entry (.received x m)])) :
    Follows before { c with own := c.own ++ [.entry (.received x m)] } d := by
  have hp := proto_snoc_rx c x m
  refine ⟨?_, ?_, ?_⟩
  · rw [hp]
    unfold ended
    rw [Uniq.withPrefix_snoc, List.any_append]
    simp [hact]
  · rw [hd_start]
    unfold nextStart
    rw [hp]
    simp [hact]
  · rw [hd_start]
    dsimp only
    rw [hd_car]
    simp [Conn.log, List.append_assoc]

/-- The next log after a passive SYN-RECEIVED returns to LISTEN: no own
events, the same pair and agreed values, and what it carries back to LISTEN. -/
def listenNext {M : Type} (inc : Inc M) (x : Rx) (m : RecvMore) : Inc M where
  start := .listen
  agreed := inc.agreed
  carried := listenCarried inc.agreed (inc.log ++ [.entry (.received x m)])
  own := []
  pair := inc.pair

/-- The arrival does not change what the next log carries, when the record's
log is in `SYN-RECEIVED`. -/
theorem listenNext_carried {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hst : row.state = .SynReceived)
    (x : Rx) (m : RecvMore) :
    (listenNext inc x m).carried = listenCarried inc.agreed inc.log := by
  have hph : phase inc.agreed inc.proto = .synReceived := by
    rw [hm.phase_eq]; simp [rowPhase, hst]
  have hph' : phase inc.agreed (proj (entries (inc.log ++ [.entry (.received x m)]))) ≠ .start := by
    rw [Uniq.entries_append, Uniq.proj_append]
    exact phase_ne_start_of_synReceived _ _ _ hph
  exact listenCarried_snoc_rx _ _ x m hph'

/-- The next log's protocol log is empty: the log before was in LISTEN. -/
theorem listenNext_proto {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (x : Rx) (m : RecvMore) :
    (listenNext inc x m).proto = [] := by
  have hf := hm.syn_recv_listen_carried hst hop
  dsimp only at hf
  obtain ⟨-, -, -, hproj, -⟩ := hf
  unfold Conn.proto Conn.log
  have hc := listenNext_carried hm hst x m
  simp only [listenNext] at hc ⊢
  rw [hc, List.append_nil]
  exact hproj

theorem listenNext_not_ended {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (x : Rx) (m : RecvMore) :
    ended (listenNext inc x m).proto = false := by
  rw [listenNext_proto hm hst hop x m]
  rfl

/-- The empty log meets the untimed rules for the agreed values of any log that does. -/
theorem validTraceUntimed_nil {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (a : Agreed) {tr : List Event}
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a tr) :
    ValidTraceUntimed cfgOf secret net tolPpm a [] := by
  obtain ⟨_, h2, h3, h4, h5, h6, _⟩ := hv
  refine ⟨by simp [ConnectionPortsOk], h2, h3,
    fun cap hc => ⟨by simp [sndState, withPrefix, withPrefixAux, SndState.init], (h4 cap hc).2⟩,
    h5, h6, trivial, by simp [txs], by simp [ourSyns, txs],
    ⟨fun k => by simp [acksSpent, rxs, withPrefix, withPrefixAux],
      fun pe hpe => by simp [withPrefix, withPrefixAux] at hpe⟩,
    fun pe hpe => by simp [withPrefix, withPrefixAux] at hpe⟩

/-- The next log is correct for its pair (`Inc.Ok`): what it carries is the
LISTEN log `RowMatchesInc.syn_recv_listen_carried` keeps. -/
theorem incOk_listenNext {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (hnet : network inc.pair = some net) (x : Rx) (m : RecvMore)
    (timestamps : (cfgOf secret).timestampsForNew = tcpEndpointConfig.timestampsForNew)
    (hv0 : ValidTraceUntimed cfgOf secret net 0 inc.agreed [])
    (hloc : ∀ a, boundToAddr row.bound = some a → net.localAddress = a) :
    (listenNext inc x m).Ok cfgOf secret 0 tcpEndpointConfig := by
  have hf := hm.syn_recv_listen_carried hst hop
  dsimp only at hf
  obtain ⟨-, -, -, -, -, -, hetu⟩ := hf
  refine ⟨net, hnet, fun e he => by simp [listenNext] at he, ?_⟩
  have hc := listenNext_carried hm hst x m
  have hlog : (listenNext inc x m).log = listenCarried inc.agreed inc.log := by
    show (listenNext inc x m).carried ++ ([] : List (Ev Msg)) = listenCarried inc.agreed inc.log
    rw [hc, List.append_nil]
  rw [hlog]
  exact (hetu Secret cfgOf secret net inc.agreed timestamps hv0 hloc).1

/-- The ended log and its `listenNext` follow each other after a LISTEN return. -/
theorem follows_listenNext {M : Type} {inc : Inc M} (before : Option (Conn M))
    (x : Rx) (m : RecvMore) (hact : x.d.action = .toListen) :
    Follows before ({ inc with own := inc.own ++ [.entry (.received x m)] } : Inc M).toConn
      (listenNext inc x m).toConn := by
  exact follows_toListen before inc.toConn (listenNext inc x m).toConn x m hact rfl rfl

end TcpLayerTopHandshakeSynRecvToListen
