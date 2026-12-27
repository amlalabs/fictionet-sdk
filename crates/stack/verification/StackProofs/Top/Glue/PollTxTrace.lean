import StackProofs.Top.Glue.PollTurnOrder

/-! The device calls represented by a joined egress trace. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {D : Type} {driver : device.Device D} {now : time.Instant}

/-- The successful frames in order, with every denied call and its writeback
between them. A short loan returns its original slice without sending. -/
inductive TxDeviceTrace (driver : device.Device D) (now : time.Instant) :
    D → List (FrameOp D) → D → Prop
  | nil (dev : D) : TxDeviceTrace driver now dev [] dev
  | denied {dev done : D} {len : Usize} {raw : Option (Slice U8)} {back : Option (Slice U8) → D}
      {frames : List (FrameOp D)}
      (transmit : driver.transmit dev now len = ok (raw, back))
      (unavailable : raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < len)
      (rest : TxDeviceTrace driver now (back raw) frames done) :
      TxDeviceTrace driver now dev frames done
  | sent {dev done sent : D} {len : Usize} {buf bytes : Slice U8} {back : Option (Slice U8) → D}
      {frames : List (FrameOp D)}
      (transmit : driver.transmit dev now len = ok (some buf, back))
      (exactLen : buf.len = len)
      (send : driver.send (back (some bytes)) = ok sent)
      (rest : TxDeviceTrace driver now sent frames done) :
      TxDeviceTrace driver now dev (⟨dev, len, buf, bytes, sent⟩ :: frames) done

theorem TxDeviceTrace.append {dev mid out : D} {frames rest : List (FrameOp D)}
    (first : TxDeviceTrace driver now dev frames mid)
    (next : TxDeviceTrace driver now mid rest out) :
    TxDeviceTrace driver now dev (frames ++ rest) out := by
  induction first with
  | nil => exact next
  | denied transmit unavailable _ ih => exact .denied transmit unavailable (ih next)
  | sent transmit exactLen send _ ih => exact .sent transmit exactLen send (ih next)

variable {R MB : Usize}
variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "SocketState" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "LayerState" => Joined R MB TM UM B G C O U P Rows Addr

variable {went : iface.Went} {frames : List (FrameOp D)}

theorem turn_step_tx_trace
    {state state' : iface.InterfaceOf R MB} {dev dev' : D} {ss ss' : SocketState}
    {control control' : Control} {j j' : LayerState}
    {relatedState : TurnRelation R MB TM UM TE UE B G C O U P Rows Addr}
    (step : TransportStep driver tcp udp now relatedState state dev ss control j went frames
      state' dev' ss' control' j') :
    TxDeviceTrace driver now dev frames dev' := by
  cases step with
  | sent _ _ _ _ transmit size _ send _ _ => exact .sent transmit size send (.nil _)
  | fullNone _ _ transmit wrote _ _ =>
    rw [wrote]
    exact .denied transmit (.inl rfl) (.nil _)
  | fullShort _ _ transmit short wrote _ _ =>
    rw [wrote]
    exact .denied transmit (.inr ⟨_, rfl, short⟩) (.nil _)
  | retry | nothingJoined | nothingHalf => exact .nil _

theorem tcp_turn_tx_trace {isIp udpMay sent finished : Bool}
    {state state' : iface.InterfaceOf R MB} {dev dev' : D} {ss ss' : SocketState}
    {control control' : Control} {j j' : LayerState}
    {relatedState : TurnRelation R MB TM UM TE UE B G C O U P Rows Addr}
    (run : TcpTransportTrace isIp driver tcp udp now udpMay relatedState state dev ss control j sent
      state' dev' ss' control' j' finished went frames) :
    TxDeviceTrace driver now dev frames dev' := by
  induction run with
  | stop _ _ witness | sentIdle _ witness _ _ _ | sentYieldWake _ witness _ _ _ _ | sentYield _ witness _ _ =>
    exact turn_step_tx_trace witness
  | sentMoreWake _ witness _ _ _ _ _ ih | sentMore _ witness _ _ _ ih =>
    exact (turn_step_tx_trace witness).append ih

theorem udp_turn_tx_trace {isIp tcpDue sent finished : Bool}
    {state state' : iface.InterfaceOf R MB} {dev dev' : D} {ss ss' : SocketState}
    {control control' : Control} {j j' : LayerState}
    {relatedState : TurnRelation R MB TM UM TE UE B G C O U P Rows Addr}
    (run : UdpTransportTrace isIp driver tcp udp now tcpDue relatedState state dev ss control j sent
      state' dev' ss' control' j' finished went frames) :
    TxDeviceTrace driver now dev frames dev' := by
  induction run with
  | stop _ _ witness | sentYield _ witness _ => exact turn_step_tx_trace witness
  | sentMore _ witness _ _ ih => exact (turn_step_tx_trace witness).append ih

local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr

private theorem tcp_leg_tx_trace {before after : Point} {isIp eligible udpMay : Bool}
    (trace : IfEligible eligible (TcpLeg driver now tcp udp isIp udpMay) before went frames after) :
    TxDeviceTrace driver now before.concrete.dev frames after.concrete.dev := by
  cases eligible with
  | false =>
    obtain ⟨_, rfl, rfl, _⟩ := trace
    exact .nil _
  | true =>
    obtain ⟨_, _, _, run, _, _⟩ := trace
    exact tcp_turn_tx_trace run

private theorem udp_leg_tx_trace {before after : Point} {isIp eligible tcpDue : Bool}
    (trace : IfEligible eligible (UdpLeg driver now tcp udp isIp tcpDue) before went frames after) :
    TxDeviceTrace driver now before.concrete.dev frames after.concrete.dev := by
  cases eligible with
  | false =>
    obtain ⟨_, rfl, rfl, _⟩ := trace
    exact .nil _
  | true =>
    obtain ⟨_, run⟩ := trace
    exact udp_turn_tx_trace run

/-- Append the two device traces when the first leg yields to the fallback. -/
theorem turn_order_tx_trace {before after : Point} {isIp tcpDue udpMay : Bool}
    (trace : TurnOrder driver now tcp udp isIp tcpDue udpMay before went frames after) :
    TxDeviceTrace driver now before.concrete.dev frames after.concrete.dev := by
  unfold TurnOrder at trace
  cases turn : before.concrete.ifaceState.stack.turn with
  | First =>
    simp only [turn] at trace
    cases trace with
    | stop first _ => exact tcp_leg_tx_trace first
    | next first next => exact (tcp_leg_tx_trace first).append (udp_leg_tx_trace next)
  | Second =>
    simp only [turn] at trace
    cases trace with
    | stop first _ => exact udp_leg_tx_trace first
    | next first next => exact (udp_leg_tx_trace first).append (tcp_leg_tx_trace next)

theorem lower_call_tx_trace {before after : Point} {frame : Option (Slice U8)}
    (step : LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst before went frame after) :
    ∃ ops, TxDeviceTrace driver now before.concrete.dev ops after.concrete.dev ∧
      ops.map FrameOp.bytes = frame.toList := by
  cases step with
  | idle _ _ _ _ unchanged =>
    rw [unchanged]
    exact ⟨[], .nil _, rfl⟩
  | denied _ _ _ _ transmit unavailable wrote =>
    rw [wrote]
    exact ⟨[], .denied transmit unavailable (.nil _), rfl⟩
  | sent _ _ _ _ transmit size _ send =>
    exact ⟨_, .sent transmit size send (.nil _), rfl⟩

theorem lower_run_tx_trace {before after : Point} {calls : List iface.Went} {frames : List (Option (Slice U8))}
    (run : Admission.Run (LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst) before calls frames after) :
    ∃ ops, TxDeviceTrace driver now before.concrete.dev ops after.concrete.dev ∧
      ops.map FrameOp.bytes = frames.flatMap Option.toList := by
  induction run with
  | nil => exact ⟨[], .nil _, rfl⟩
  | cons step _ ih =>
    obtain ⟨firstOps, first, bytes⟩ := lower_call_tx_trace step
    obtain ⟨restOps, rest, restBytes⟩ := ih
    exact ⟨firstOps ++ restOps, first.append rest, by simp only [List.map_append, bytes, restBytes, List.flatMap_cons]⟩

#print axioms turn_order_tx_trace
#print axioms lower_run_tx_trace

#print axioms turn_step_tx_trace
#print axioms tcp_turn_tx_trace
#print axioms udp_turn_tx_trace

end StackGlue.Poll
