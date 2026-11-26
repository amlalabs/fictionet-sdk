import TcpLayerTopCloseArriveTimeWait
import TcpLayerTopCloseCall
import TcpLayerTopCloseAbort
import TcpLayerTopClosePullStep

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveTwClassify
open TcpLayerTopCloseArriveTimeWait TcpLayerTopCloseArriveUntaken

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

private theorem selectedCloseArrival {M Bf Rn Rw Ow : Type}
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
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, last, matched, _⟩ := wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 four
  have live : row.state ≠ .Closed := by
    intro closed
    rw [closed] at four
    exact four
  exact ⟨target, cs, inc, reads, rows, notBefore, due, selected, live, last, matched⟩

/-- The receive must use the due route when either TIME-WAIT deadline is due. -/
def TimeWaitArrivalDue {M Bf Rn Rw Ow : Type}
    (s : Tcp M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) (now : U64) : Prop :=
  let clock := if now > s.clock then now else s.clock
  isTimeWaitDue row clock = true ∨
    (row.user_timeout_at.val < seq.FAR.val ∧ row.user_timeout_at.val ≤ clock.val)

/-- The TIME-WAIT observer facts used by the live receive proof. -/
structure LiveTimeWaitInputs {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg))
    (b : Bl) (i : Usize) (row : conn.Conn Bf Rn) : Prop where
  classify : ∀ cs,
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key s cs l →
    ∀ inc, ActiveRowInc mem laws s cs l i row inc →
    ∀ decoded seg segSpec,
      (∃ proto dg src dst net bytes sy,
        b = .Upward (.Transport proto dg) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
        network_of src dst = ok (some net) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
        arrive.seg_of decoded (Slice.len bytes) = ok seg ∧
        Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec) ∧
        TcpSegmentRfc.Rep decoded.options segSpec.options ∧
        syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
        Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i)) →
      TwPre2GHyp row inc seg segSpec
  stay : ∀ cs inc (after : conn.Conn Bf Rn) (rx : Rx) (clock : U64),
    ActiveRowInc mem laws s cs l i row inc → TwStayRel row after clock inc rx → TcpLayerTopCloseArriveTimeWait.TwStayOpen row after inc rx

/-- The unresolved receive continuations, each indexed by the actual native
selected row. Live TIME-WAIT uses its classifier and observer facts. -/
structure CloseArrivalInputs {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (b : Bl) : Prop where
  time_wait_due : ∀ i row hasFin, SelectedCloseArrival mem laws config key s l b i row hasFin →
    row.state = .TimeWait → TimeWaitArrivalDue s row now → ArriveObl mem laws config key s l h now b
  time_wait_live : ∀ i row hasFin, SelectedCloseArrival mem laws config key s l b i row hasFin →
    row.state = .TimeWait → ¬ TimeWaitArrivalDue s row now →
    LiveTimeWaitInputs mem laws config key s l b i row
  closing : ∀ i row hasFin, SelectedCloseArrival mem laws config key s l b i row hasFin →
    row.state = .Closing → ArriveObl mem laws config key s l h now b
  last_ack : ∀ i row hasFin, SelectedCloseArrival mem laws config key s l b i row hasFin →
    row.state = .LastAck → ArriveObl mem laws config key s l h now b
  peer_fin : ∀ i row, SelectedCloseArrival mem laws config key s l b i row true →
    IsOpenDataState row.state → ArriveObl mem laws config key s l h now b

/-- Dispatch the public close arrival. TIME-WAIT uses the translated deadline
checks and the existing live reopen-or-stay proof. -/
theorem arrive_phase_three {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (rel : TcpTopRel mem laws config key s l h) (phase : IsPhase3Arrival mem s b)
    (inputs : CloseArrivalInputs mem laws config key s l h now b) :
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
      · have timeWait : isTimeWaitDue row (if now > s.clock then now else s.clock) = false :=
          Bool.eq_false_of_not_eq_true (fun expired => due (Or.inl expired))
        have userTimeout : ¬ (row.user_timeout_at.val < seq.FAR.val ∧
            row.user_timeout_at.val ≤ (if now > s.clock then now else s.clock).val) :=
          fun expired => due (Or.inr expired)
        have facts := inputs.time_wait_live i row hasFin selected state due
        exact arrive_phase3_timeWait_live mem laws config key now b rel target state timeWait
          userTimeout facts.classify facts.stay
    all_goals simp [state, IsClosingState] at closing
  · subst hasFin
    exact inputs.peer_fin i row selected openRow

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
