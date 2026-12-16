import StackProofs.Top.Glue.PollLinkDeviceFramesReceive
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressEthernetLower
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressOrdinaryIpSent
import StackProofs.Top.Glue.PollDeviceGrantTrace

/-! # Exact device transmission in the reached Link history

An Ethernet transport frame records its transmitted prefix in Link's
history. The native bare-IP transport path writes directly to the device
and keeps Link unchanged. The ordered observation distinguishes that case.
-/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {D : Type}

/-- A native transmit may go through Link, or go directly from bare IP. -/
inductive DeviceTransmitFrame (D : Type) where
  | throughLink (op : GrantFrameOp D)
  | fromIp (op : GrantFrameOp D)

def DeviceTransmitFrame.operation : DeviceTransmitFrame D → GrantFrameOp D
  | .throughLink op | .fromIp op => op

def DeviceTransmitFrame.linkFrame : DeviceTransmitFrame D → Option LinkDeviceFrame
  | .throughLink op => some (.transmitted op.emitted.val)
  | .fromIp _ => none

/-- Ordered device writes and the exact frame projection of the same Link
history suffix. The device trace retains denied loans and full writebacks. -/
structure LinkDeviceTransmitTrace (driver : device.Device D) (now : time.Instant)
    (before after : D) (history : List PollLinkEv) (frames : List (DeviceTransmitFrame D)) : Prop where
  device : TxGrantTrace driver now before (frames.map DeviceTransmitFrame.operation) after
  linkFrames : linkDeviceFrames history = frames.filterMap DeviceTransmitFrame.linkFrame

variable {driver : device.Device D} {now : time.Instant}

theorem LinkDeviceTransmitTrace.append
    {before middle after : D} {firstHistory nextHistory : List PollLinkEv}
    {firstFrames nextFrames : List (DeviceTransmitFrame D)}
    (first : LinkDeviceTransmitTrace driver now before middle firstHistory firstFrames)
    (next : LinkDeviceTransmitTrace driver now middle after nextHistory nextFrames) :
    LinkDeviceTransmitTrace driver now before after (firstHistory ++ nextHistory)
      (firstFrames ++ nextFrames) := by
  constructor
  · rw [List.map_append]
    exact first.device.append next.device
  · rw [linkDeviceFrames_append, first.linkFrames, next.linkFrames, List.filterMap_append]

/-- Appending a TX run after RX orders the device observations in the same
Link suffix used by the reached Link relation. -/
theorem linkDeviceFrames_receive_then_transmit
    {before after : D} {rxHistory txHistory : List PollLinkEv}
    {received : List (Slice U8)} {sent : List (DeviceTransmitFrame D)}
    (rx : linkDeviceFrames rxHistory = received.map (fun frame => .received frame.val))
    (tx : LinkDeviceTransmitTrace driver now before after txHistory sent) :
    linkDeviceFrames (rxHistory ++ txHistory) =
      received.map (fun frame => .received frame.val) ++ sent.filterMap DeviceTransmitFrame.linkFrame := by
  rw [linkDeviceFrames_append, rx, tx.linkFrames]

/-- Device calls of each reached public phase, indexed by its actual clock. -/
inductive LinkDevicePhase (D : Type) where
  | receive (clock : time.Instant) (frames : List (Slice U8))
  | transmit (clock : time.Instant) (frames : List (DeviceTransmitFrame D))

def LinkDevicePhase.linkFrames : LinkDevicePhase D → List LinkDeviceFrame
  | .receive _ frames => frames.map fun frame => .received frame.val
  | .transmit _ frames => frames.filterMap DeviceTransmitFrame.linkFrame

/-- Compose device receive/release and grant/send phases at their common
native device and Link-history boundaries. Other actual phases can append
Link observations with no device frames while preserving the device value. -/
inductive LinkDeviceHistory (driver : device.Device D) :
    D → List PollLinkEv → List (LinkDevicePhase D) → D → Prop where
  | nil (dev : D) : LinkDeviceHistory driver dev [] [] dev
  | quiet {dev out : D} {history restHistory : List PollLinkEv} {phases : List (LinkDevicePhase D)}
      (quiet : linkDeviceFrames history = [])
      (rest : LinkDeviceHistory driver dev restHistory phases out) :
      LinkDeviceHistory driver dev (history ++ restHistory) phases out
  | receive {clock : time.Instant} {dev middle out : D} {frames : List (Slice U8)}
      {history restHistory : List PollLinkEv} {phases : List (LinkDevicePhase D)}
      (native : RxDeviceTrace driver clock dev frames middle)
      (crossed : linkDeviceFrames history = frames.map (fun frame => .received frame.val))
      (rest : LinkDeviceHistory driver middle restHistory phases out) :
      LinkDeviceHistory driver dev (history ++ restHistory) (.receive clock frames :: phases) out
  | transmit {clock : time.Instant} {dev middle out : D} {frames : List (DeviceTransmitFrame D)}
      {history restHistory : List PollLinkEv} {phases : List (LinkDevicePhase D)}
      (native : LinkDeviceTransmitTrace driver clock dev middle history frames)
      (rest : LinkDeviceHistory driver middle restHistory phases out) :
      LinkDeviceHistory driver dev (history ++ restHistory) (.transmit clock frames :: phases) out

theorem LinkDeviceHistory.append {before middle after : D}
    {firstHistory nextHistory : List PollLinkEv} {first next : List (LinkDevicePhase D)}
    (left : LinkDeviceHistory driver before firstHistory first middle)
    (right : LinkDeviceHistory driver middle nextHistory next after) :
    LinkDeviceHistory driver before (firstHistory ++ nextHistory) (first ++ next) after := by
  induction left with
  | nil => exact right
  | quiet quiet _ ih =>
    simpa only [List.append_assoc] using LinkDeviceHistory.quiet quiet (ih right)
  | receive native crossed _ ih =>
    simpa only [List.append_assoc, List.cons_append] using LinkDeviceHistory.receive native crossed (ih right)
  | transmit native _ ih =>
    simpa only [List.append_assoc, List.cons_append] using LinkDeviceHistory.transmit native (ih right)

theorem LinkDeviceHistory.frames {before after : D}
    {history : List PollLinkEv} {phases : List (LinkDevicePhase D)}
    (native : LinkDeviceHistory driver before history phases after) :
    linkDeviceFrames history = phases.flatMap LinkDevicePhase.linkFrames := by
  induction native with
  | nil => rfl
  | quiet quiet _ ih => rw [linkDeviceFrames_append, quiet, List.nil_append, ih]
  | receive native crossed rest ih =>
    rw [linkDeviceFrames_append, crossed, ih]
    rfl
  | transmit native rest ih =>
    rw [linkDeviceFrames_append, native.linkFrames, ih]
    rfl

private theorem txGrantTrace_sent_of_writeback {dev dev' : D} {len : Usize}
    {grant emitted written : Slice U8} {back : Option (Slice U8) → D}
    (transmit : driver.transmit dev now len = ok (some grant, back))
    (room : len.val ≤ grant.length) (length : emitted.length = len.val)
    (wrote : written.val = emitted.val ++ grant.val.drop len.val)
    (send : driver.send (back (some written)) = ok dev') :
    TxGrantTrace driver now dev [⟨dev, len, grant, emitted, written, dev'⟩] dev' := by
  have enough : len ≤ grant.len := by
    change len.val ≤ grant.len.val
    simpa only [Slice.len_val] using room
  have emittedLen : emitted.len = len := UScalar.eq_of_val_eq length
  have fits : emitted.length ≤ grant.length := length ▸ room
  have writeback : written = grantWriteback grant emitted := by
    apply Slice.ext
    rw [grantWriteback_val fits, length]
    exact wrote
  exact .sent transmit enough emittedLen writeback send (.nil _)

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}

/-- Lane 129's actual Link wrap and the actual device send on the same
Ethernet UDP result agree on every transmitted octet, excluding excess loan
bytes from the frame while keeping them in the actual writeback. -/
theorem EthernetUdpSent.link_device_transmit
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Socks}
    {v : EthernetUdpValues D UM U P Rows Addr} {pack : LinkBundlePack linkBase mtu E}
    {ll le : List E} {lh : List PollLinkEv}
    (sent : EthernetUdpSent driver udp s s' now dev dev' set set' v)
    (lower : EthernetUdpLowerReturn pack s.stack s'.stack v ll lh le) :
    ∃ op : GrantFrameOp D,
      op.emitted.val = v.frame.val.take v.plan.frame_len.val ∧ op.writtenBuf = v.frame ∧
      (let history : List PollLinkEv := [.above (.unit v.header.requested v.slices.ipWire.val),
        .down (.unit () op.emitted.val)]
       pack.Rel₁ s'.stack.link (ll ++ le) (lh ++ history) ∧
       LinkDeviceTransmitTrace driver now dev dev' history [.throughLink op]) := by
  let bytes := v.slices.linkWire.val ++ List.replicate
    (v.plan.frame_len.val - v.plan.total.val) (0#u8)
  have size : bytes.length = v.plan.frame_len.val := by
    have room : v.plan.total.val ≤ v.plan.frame_len.val := by rw [sent.minimum]; omega
    have wireLength : v.slices.linkWire.val.length = v.plan.total.val := sent.written.linkLength
    simp only [bytes, List.length_append, List.length_replicate, wireLength]
    omega
  let emitted := Slice.from bytes (by rw [size]; scalar_tac)
  have emittedBytes : emitted.val = bytes := by simp only [emitted, Slice.from_val]
  have emitLength : emitted.length = v.plan.frame_len.val := by
    change emitted.val.length = _
    rw [emittedBytes, size]
  have full : v.frame.val = emitted.val ++ v.buf.val.drop v.plan.frame_len.val := by
    rw [emittedBytes]
    exact sent.written.out
  have exactPrefix : v.frame.val.take v.plan.frame_len.val = emitted.val := by
    rw [full, ← emitLength]
    exact List.take_left
  let op : GrantFrameOp D := ⟨dev, v.plan.frame_len, v.buf, emitted, v.frame, dev'⟩
  refine ⟨op, exactPrefix.symm, rfl, ?_, ?_⟩
  · simpa only [exactPrefix] using lower.link
  · exact ⟨txGrantTrace_sent_of_writeback sent.transmit sent.room emitLength full sent.send, rfl⟩

/-- The actual bare-IP UDP write bypasses Link. Link's state and full history
stay equal, and the transmitted prefix is the native IP wrap output. -/
theorem IpUdpSent.link_device_transmit
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Socks}
    {v : IpUdpValues D UM U P Rows Addr} {pack : LinkBundlePack linkBase mtu E}
    {ll : List E} {lh : List PollLinkEv}
    (sent : IpUdpSent driver udp s s' now dev dev' set set' v)
    (link : pack.Rel₁ s.stack.link ll lh) :
    let op : GrantFrameOp D := ⟨dev, v.total, v.buf, v.ipWire, v.frame, dev'⟩
    s'.stack.link = s.stack.link ∧ pack.Rel₁ s'.stack.link ll lh ∧
      LinkDeviceTransmitTrace driver now dev dev' [] [.fromIp op] := by
  intro op
  have same : s'.stack.link = s.stack.link := congrArg (fun i => i.stack.link) sent.interface
  exact ⟨same, same.symm ▸ link,
    txGrantTrace_sent_of_writeback sent.transmit sent.room sent.ipLength sent.frame sent.send, rfl⟩

#print axioms LinkDeviceTransmitTrace.append
#print axioms linkDeviceFrames_receive_then_transmit
#print axioms LinkDeviceHistory.append
#print axioms LinkDeviceHistory.frames
#print axioms EthernetUdpSent.link_device_transmit
#print axioms IpUdpSent.link_device_transmit

end StackGlue.Poll
