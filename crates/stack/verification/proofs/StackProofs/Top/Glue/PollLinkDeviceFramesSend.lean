import StackProofs.Top.Glue.PollLinkDeviceFramesReceive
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
structure LinkDeviceTransmitTrace (driver : device.Device D) (now : fictionet_core.Time)
    (before after : D) (history : List PollLinkEv) (frames : List (DeviceTransmitFrame D)) : Prop where
  device : TxGrantTrace driver now before (frames.map DeviceTransmitFrame.operation) after
  linkFrames : linkDeviceFrames history = frames.filterMap DeviceTransmitFrame.linkFrame

variable {driver : device.Device D} {now : fictionet_core.Time}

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
  | receive (clock : fictionet_core.Time) (frames : List (Slice U8))
  | transmit (clock : fictionet_core.Time) (frames : List (DeviceTransmitFrame D))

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
  | receive {clock : fictionet_core.Time} {dev middle out : D} {frames : List (Slice U8)}
      {history restHistory : List PollLinkEv} {phases : List (LinkDevicePhase D)}
      (native : RxDeviceTrace driver clock dev frames middle)
      (crossed : linkDeviceFrames history = frames.map (fun frame => .received frame.val))
      (rest : LinkDeviceHistory driver middle restHistory phases out) :
      LinkDeviceHistory driver dev (history ++ restHistory) (.receive clock frames :: phases) out
  | transmit {clock : fictionet_core.Time} {dev middle out : D} {frames : List (DeviceTransmitFrame D)}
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

#print axioms LinkDeviceTransmitTrace.append
#print axioms linkDeviceFrames_receive_then_transmit
#print axioms LinkDeviceHistory.append
#print axioms LinkDeviceHistory.frames
end StackGlue.Poll
