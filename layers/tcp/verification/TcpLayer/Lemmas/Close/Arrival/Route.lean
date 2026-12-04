import TcpLayer.Lemmas.Close.Arrive.TimeWait
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Close.Call.Records
import TcpLayer.Lemmas.Close.Abort.Records
import TcpLayer.Lemmas.Close.Pull.Step
import TcpLayer.Lemmas.Handshake.Arrive.Base
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines (callTime)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveTwClassify
open TcpLayerTopCloseArriveTimeWait TcpLayerTopCloseArriveSpec
open TcpLayerTopHandshakeArriveBase TcpLayerTopCloseArriveCommon

set_option autoImplicit false

namespace TcpLayerTopCloseArrivalRoute

/-- The native transport selection and the history of its active slot. -/
structure SelectedCloseArrival {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg))
    (b : Bl) (i : Usize) (row : conn.Conn Bf Rn) (hasFin : Bool) : Prop where
  target : TargetsRow mem s b i row hasFin
  active : ∃ (cs : Nat → List (Inc Msg)) (inc : Inc Msg),
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs ∧
    RowsInv mem laws config key s cs l ∧
    NotBeforeInv mem laws s cs l ∧ DueInv mem laws s cs l ∧
    ActiveRowInc mem laws s cs l i row inc

theorem selectedCloseArrival {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {b : Bl} {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (rel : TcpTopRel mem laws config key s l h) (target : TargetsRow mem s b i row hasFin)
    (four : HasFourTuple row.state) : SelectedCloseArrival mem laws config key s l b i row hasFin := by
  have selected : SlotSome mem s i row := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, slot, _⟩ := target
    exact slot
  obtain ⟨cs, reads, rows, notBefore, due⟩ := rel.witness
  have wf := rows.slot_wf i row selected
  obtain ⟨inc, last, matched, _⟩ := (wf.connected four).matched
  have live : row.state ≠ .Closed := by
    intro closed
    rw [closed] at four
    exact four
  exact ⟨target, cs, inc, reads, rows, notBefore, due, selected, live, last, matched⟩

/-- The translated TIME-WAIT deadline is reached at the arrival clock. -/
def TimeWaitArrivalDue {M Bf Rn Rw Ow : Type}
    (s : Tcp M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) (now : U64) : Prop :=
  isTimeWaitDue row (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) = true

theorem timeWaitUserTimeout {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {b : Bl} {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .TimeWait) : row.user_timeout_at = seq.FAR := by
  obtain ⟨_, _, _, _, notBefore, _, active⟩ := selected.active
  have deadlines := notBefore.idle_deadlines_exact i row active.1
  have timeout : userTimeoutDeadline row = seq.FAR.val := by
    unfold userTimeoutDeadline
    simp [state]
  cases idle : row.idle
  · exact (deadlines.2.2.1 idle).2.1
  · exact UScalar.eq_of_val_eq ((deadlines.2.2.2.1 idle).2.trans timeout)

/-- The unresolved receive continuations, each indexed by the actual native
selected row. Live TIME-WAIT uses its observer facts. -/
structure CloseArrivalInputs {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (b : Bl) : Prop where
  time_wait_due : ∀ i row hasFin, SelectedCloseArrival mem laws config key s l b i row hasFin →
    row.state = .TimeWait → TimeWaitArrivalDue s row now → ArriveObl mem laws config key s l h now b
  time_wait_stay : ∀ i row hasFin, SelectedCloseArrival mem laws config key s l b i row hasFin →
    row.state = .TimeWait → ¬ TimeWaitArrivalDue s row now →
    ∀ cs inc (after : conn.Conn Bf Rn) (rx : Rx) (clock : U64),
      ActiveRowInc mem laws s cs l i row inc → TwStayRel row after clock inc rx → TwStayOpen row after inc rx
  time_wait_retransmit : ∀ i row hasFin, SelectedCloseArrival mem laws config key s l b i row hasFin →
    row.state = .TimeWait → row.incarnation.timers.retransmit = seq.FAR
  time_wait_timestamp : ∀ i row hasFin, SelectedCloseArrival mem laws config key s l b i row hasFin →
    row.state = .TimeWait → ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      row.settings.offer_timestamps = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened
  time_wait_challenge : ∀ i row hasFin, SelectedCloseArrival mem laws config key s l b i row hasFin →
    row.state = .TimeWait →
    ∃ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs ∧
      RowsInv mem laws config key s cs l ∧
      NotBeforeInv mem laws s cs l ∧ DueInv mem laws s cs l ∧
      ∀ inc, ActiveRowInc mem laws s cs l i row inc →
        row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
        row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
        row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
          (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
          row.incarnation.challenge.window_ms.val
  prepare_owed : 0 < s.owed_len.val → Machines.Calls.OwesPrepare (tcpTakes mem) s now
  time_wait_no_room : ∀ i row hasFin, SelectedCloseArrival mem laws config key s l b i row hasFin →
    row.state = .TimeWait → ¬ TimeWaitArrivalDue s row now →
    s.owed_len ≠ Slice.len ((owedLaw laws).view s.owed) →
    (∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem s b i decoded seg →
      canReopenTw row seg = true ∧ TcpLayerTopCloseArriveReopen.reopenSendRoom row decoded seg = 0) →
    ArriveObl mem laws config key s l h now b
  closing : ∀ i row hasFin, SelectedCloseArrival mem laws config key s l b i row hasFin →
    row.state = .Closing → ArriveObl mem laws config key s l h now b
  last_ack : ∀ i row hasFin, SelectedCloseArrival mem laws config key s l b i row hasFin →
    row.state = .LastAck → ArriveObl mem laws config key s l h now b
  peer_fin : ∀ i row, SelectedCloseArrival mem laws config key s l b i row true →
    IsOpenDataState row.state → ArriveObl mem laws config key s l h now b

/-- Dispatch the public close arrival. TIME-WAIT uses the translated deadline
checks and the existing live reopen-or-stay proof. -/
private theorem arrive_phase_three_unicast {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (rel : TcpTopRel mem laws config key s l h) (phase : IsPhase3Arrival mem s b)
    (inputs : CloseArrivalInputs mem laws config key s l h now b)
    (unicast : DestinationUnicast b) :
    ArriveObl mem laws config key s l h now b := by
  obtain ⟨i, row, hasFin, target, kind⟩ := phase
  have four : HasFourTuple row.state := by
    rcases kind with closing | ⟨openRow, _⟩
    · cases state : row.state <;> simp_all [IsClosingState, HasFourTuple]
    · cases state : row.state <;> simp_all [IsOpenDataState, HasFourTuple]
  have selected := selectedCloseArrival rel target four
  rcases kind with closing | ⟨openRow, flag⟩
  · cases state : row.state
    case Closing => exact inputs.closing i row hasFin selected state
    case LastAck => exact inputs.last_ack i row hasFin selected state
    case TimeWait =>
      by_cases due : TimeWaitArrivalDue s row now
      · exact inputs.time_wait_due i row hasFin selected state due
      · have timeWait := Bool.eq_false_of_not_eq_true due
        have userTimeout : ¬ (row.user_timeout_at.val < seq.FAR.val ∧
            row.user_timeout_at.val ≤ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val) := by
          rw [timeWaitUserTimeout selected state]
          exact fun expired => Nat.lt_irrefl _ expired.1
        exact arrive_phase3_timeWait_live mem laws config key now b rel target state timeWait
          userTimeout unicast (inputs.time_wait_retransmit i row hasFin selected state)
          (inputs.time_wait_timestamp i row hasFin selected state)
          inputs.prepare_owed
          (inputs.time_wait_no_room i row hasFin selected state due)
          (fun ordinary => arrive_phase3_timeWait mem laws config key now b rel target state timeWait
            userTimeout unicast (inputs.time_wait_retransmit i row hasFin selected state)
            (inputs.time_wait_timestamp i row hasFin selected state)
            (inputs.time_wait_challenge i row hasFin selected state) ordinary
            (inputs.time_wait_stay i row hasFin selected state due))
    all_goals simp [state, IsClosingState] at closing
  · subst hasFin
    exact inputs.peer_fin i row selected openRow

/-- A selected close arrival uses the decoded group verdict before touching a row: either
the destination is unicast, or the arrival is the group discard, with the facts
`arrive_transport_group` reads. -/
theorem arrive_close_transport_cases {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {P : Prop}
    (now : U64) (b : Bl)
    (rel : TcpTopRel mem laws config key s l h) (phase : IsPhase3Arrival mem s b)
    (unicast : DestinationUnicast b → P)
    (onGroup : ∀ (eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (input : SegmentIn) (seg : TcpProtoSpec.Segment),
      b = .Upward (.Transport proto dg) →
      eff.val = max s.clock.val (callTime now) →
      (∀ e ∈ toHostLog l, ∀ t, e.time = some t →
        t ≤ (tcpHostForm config.receive_bytes key).clock l now) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) =
        ok (.Done, { s with clock := eff }) →
      input.facts.broadcastDestination = true →
      input.bytes = tcpOcts bytes.val →
      input.ip.localAddress = tcpToAddr dst →
      (∀ sp dp : UInt16, HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ =
        some (netSwap (TcpSegmentRfc.netOf net))) →
      tcpReading.below (Machines.Calls.downs h) (.record (.Upward (.Transport proto dg))) =
        .host (.segment (tcpToAddr src) (tcpToAddr dst) input) →
      Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept seg) → P) :
    P := by
  obtain ⟨i, row, hasFin, target, _⟩ := phase
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb, addresses, network, datagram, decode,
    _, _, _, _, _⟩ := target
  subst b
  obtain ⟨src', dst', net', bytes', _, _, input, addresses', network', datagram',
    _, _, inputBytes, inputLocal, broadcast, _, pairNet, below, clockOnly, _⟩ :=
      arrive_transport_setup mem proto dg h
  rw [addresses] at addresses'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses')
  rw [network] at network'
  obtain rfl := Option.some.inj (Result.ok_injective network')
  rw [datagram] at datagram'
  obtain rfl := Result.ok_injective datagram'
  cases group : input.facts.broadcastDestination with
  | true =>
      obtain ⟨eff, clock, effVal, _, _⟩ := TcpLayerStepClock.step_clock_spec mem s now
      have hostTime : ∀ event ∈ toHostLog l, ∀ time, event.time = some time →
          time ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        intro event member time recorded
        have before := rel.clock_inv.host_time_le event member time recorded
        rw [rel.clock_inv.clock_eq] at before
        exact Nat.le_trans before (Nat.le_max_right _ _)
      obtain ⟨seg, wire, _⟩ := TcpLayerCalls.decode_received_rfc_detailed net bytes (.Ok decoded) decode
      have received : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept seg) := by
        cases net <;> exact wire
      exact onGroup eff proto dg src dst net bytes input seg rfl effVal hostTime
        (clockOnly s now eff group clock) group inputBytes inputLocal pairNet below received
  | false =>
      apply unicast
      intro p d s' d' n' transport readAddr readNetwork
      cases transport
      rw [addresses] at readAddr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective readAddr)
      rw [network] at readNetwork
      obtain rfl := Option.some.inj (Result.ok_injective readNetwork)
      exact broadcast.symm.trans group

/-- A selected close arrival uses the decoded group verdict before touching a row. -/
theorem arrive_close_transport {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (rel : TcpTopRel mem laws config key s l h) (phase : IsPhase3Arrival mem s b)
    (unicast : DestinationUnicast b → ArriveObl mem laws config key s l h now b) :
    ArriveObl mem laws config key s l h now b :=
  arrive_close_transport_cases now b rel phase unicast
    fun eff proto dg src dst net bytes input seg routed effVal hostTime arrived group inputBytes
      inputLocal pairNet below received => by
      subst routed
      exact arrive_transport_group now eff proto dg src dst net bytes input seg rel effVal
        hostTime arrived group inputBytes inputLocal pairNet below received

/-- Dispatch the unicast close branches and the native group discard. -/
theorem arrive_phase_three {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (rel : TcpTopRel mem laws config key s l h) (phase : IsPhase3Arrival mem s b)
    (inputs : CloseArrivalInputs mem laws config key s l h now b) :
    ArriveObl mem laws config key s l h now b :=
  arrive_close_transport now b rel phase (arrive_phase_three_unicast now b rel phase inputs)

/-- Assemble the close phase once its remaining receive producers are given. -/
theorem phase_three_close {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    (receive : ∀ {s l h} (now : U64) (b : Bl),
      TcpTopRel mem laws config key s l h →
      IsPhase3Arrival mem s b → CloseArrivalInputs mem laws config key s l h now b) :
    Phase3Close mem laws config key where
  arrive_close_fin := fun now b rel phase => arrive_phase_three now b rel phase (receive now b rel phase)
  call_close := TcpLayerTopCloseCall.call_close
  call_abort := TcpLayerTopCloseAbort.call_abort
  pull_step := TcpLayerTopClosePullStep.pull_step

#print axioms arrive_phase_three
#print axioms phase_three_close

end TcpLayerTopCloseArrivalRoute
