import StackProofs.Top.Glue.PollRelation
import StackProofs.Top.Glue.PollLowerPrepare
import StackProofs.Top.Driven.EmitLower
import FictionetStack.Groups.tx_LowerStep_frame_len
import FictionetStack.Groups.iface_egress_lent
import FictionetStack.Groups.iface_egress_InterfaceOf_lower_send
import FictionetStack.Groups.iface_egress_InterfaceOf_lower_step

/-! Lower-step correspondence (`lent`, `lower_send`, and `lower_step`) against
the four-layer join via `PollRelation`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

open StackDriven.Prepare (linkTakes ipLayer chainPrepare ifacePrepare ifaceEmit)

variable {D : Type} {R MB : Usize}
variable {TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}

/-! ## Device buffer lending and `lower_send` -/

/-- When the device declines a transmit buffer, `lent` returns `none` and calls
the transmit writeback with `none`. -/
theorem lent_none (driver : device.Device D) (dev : D) (now : time.Instant)
    (len : Usize) (back : Option (Slice U8) → D)
    (denied : driver.transmit dev now len = ok (none, back)) :
    iface.egress.lent driver dev now len = ok (none, fun _ => back none) := by
  unfold iface.egress.lent
  simp only [denied, Std.bind_ok, uncurry_apply_pair]

/-- When the device lends a buffer shorter than requested, `lent` treats it as
TX denial and passes the untouched buffer back to the transmit writeback. -/
theorem lent_short (driver : device.Device D) (dev : D) (now : time.Instant)
    (len : Usize) (buf : Slice U8) (back : Option (Slice U8) → D)
    (short : driver.transmit dev now len = ok (some buf, back))
    (tooShort : buf.len < len) :
    iface.egress.lent driver dev now len = ok (none, fun _ => back (some buf)) := by
  have notEnough : ¬ (buf.len ≥ len) := not_le.mpr tooShort
  unfold iface.egress.lent
  simp only [short, Std.bind_ok, uncurry_apply_pair, notEnough, ↓reduceIte]

/-- When the device lends at least `len` octets, `lent` yields the buffer and
routes the written buffer back into the transmit writeback. -/
theorem lent_granted (driver : device.Device D) (dev : D) (now : time.Instant)
    (len : Usize) (buf : Slice U8) (back : Option (Slice U8) → D)
    (grant : driver.transmit dev now len = ok (some buf, back))
    (enough : len ≤ buf.len) :
    iface.egress.lent driver dev now len =
      ok (some buf, fun o => back (some (match o with | some s => s | none => buf))) := by
  have hGe : buf.len ≥ len := enough
  unfold iface.egress.lent
  simp only [grant, Std.bind_ok, uncurry_apply_pair, hGe, ↓reduceIte]
  congr 2
  funext o
  cases o <;> rfl

/-- `lower_send` returns `Went.Full` without emitting or calling `send` when
the device declines a buffer. -/
theorem lower_send_full_none (driver : device.Device D) (stack : Stack R MB)
    (now : time.Instant) (dev : D) (step : tx.LowerStep) (len : Usize)
    (back : Option (Slice U8) → D)
    (frameLen : tx.LowerStep.frame_len step = ok len)
    (denied : driver.transmit dev now len = ok (none, back)) :
    iface.egress.InterfaceOf.lower_send driver stack now dev step =
      ok (.Full, stack, back none) := by
  unfold iface.egress.InterfaceOf.lower_send
  rw [frameLen, Std.bind_ok, lent_none driver dev now len back denied]
  simp only [Std.bind_ok, uncurry_apply_pair]

/-- `lower_send` returns `Went.Full` without emitting or calling `send` when
the device lends fewer octets than the planned frame length. -/
theorem lower_send_full_short (driver : device.Device D) (stack : Stack R MB)
    (now : time.Instant) (dev : D) (step : tx.LowerStep) (len : Usize)
    (buf : Slice U8) (back : Option (Slice U8) → D)
    (frameLen : tx.LowerStep.frame_len step = ok len)
    (short : driver.transmit dev now len = ok (some buf, back))
    (tooShort : buf.len < len) :
    iface.egress.InterfaceOf.lower_send driver stack now dev step =
      ok (.Full, stack, back (some buf)) := by
  unfold iface.egress.InterfaceOf.lower_send
  rw [frameLen, Std.bind_ok, lent_short driver dev now len buf back short tooShort]
  simp only [Std.bind_ok, uncurry_apply_pair]

/-- When the device grants enough octets, `lower_send` runs `emit_lower`,
returns the filled slice through the writeback closure, and calls `send`. -/
theorem lower_send_sent (driver : device.Device D) (stack stack' : Stack R MB)
    (now : time.Instant) (dev dev' : D) (step : tx.LowerStep) (len : Usize)
    (buf out : Slice U8) (back : Option (Slice U8) → D)
    (frameLen : tx.LowerStep.frame_len step = ok len)
    (grant : driver.transmit dev now len = ok (some buf, back))
    (enough : len ≤ buf.len)
    (emitted : tx.Stack.emit_lower stack step buf = ok (stack', out))
    (sent : driver.send (back (some out)) = ok dev') :
    iface.egress.InterfaceOf.lower_send driver stack now dev step =
      ok (.Sent, stack', dev') := by
  unfold iface.egress.InterfaceOf.lower_send
  rw [frameLen, Std.bind_ok, lent_granted driver dev now len buf back grant enough]
  simp only [Std.bind_ok, uncurry_apply_pair, emitted, sent]


/-! ## `InterfaceOf.lower_step` correspondence -/

/-- Idle `lower_step`: no device call occurs, `chainPrepare` returns `none`, and
`Poll.Related` advances with `networkPending := .Nothing`. -/
theorem lower_step_nothing
    (driver : device.Device D) (now : time.Instant) (dev : D)
    (s : iface.InterfaceOf R MB) (nextStack : Stack R MB)
    (socketSet : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (related : Related s socketSet control joined)
    (prep : tx.Stack.prepare_lower s.stack = ok (none, nextStack))
    (chain : chainPrepare R MB ⟨s.stack.link, s.stack.ip, control.networkPending⟩ s.stack.last_now =
      ok (none, ⟨nextStack.link, nextStack.ip, .Nothing⟩))
    (turnSame : nextStack.turn = s.stack.turn) :
    iface.egress.InterfaceOf.lower_step driver s.stack now dev =
      ok (.Nothing, nextStack, dev) ∧
    chainPrepare R MB joined.lower s.stack.last_now =
      ok (none, ⟨nextStack.link, nextStack.ip, .Nothing⟩) ∧
    Related { s with stack := nextStack } socketSet
      { control with networkPending := .Nothing }
      ⟨⟨nextStack.link, nextStack.ip, .Nothing⟩, joined.upper, control.transportPending⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · unfold iface.egress.InterfaceOf.lower_step
    rw [prep]
    simp only [Std.bind_ok, uncurry_apply_pair]
  · rw [related]
    exact chain
  · refine Related.frame related
      (fun j => ⟨⟨nextStack.link, nextStack.ip, .Nothing⟩, j.upper, control.transportPending⟩) ?_
    simp [joinedView, turnSame]

/-- TX denial (`transmit = none`): `lower_step` returns `Went.Full`, invokes
`back none` without calling `emit_lower` or `send`, and threads the prepared
non-`Nothing` `control'` through `Poll.Related`. -/
theorem lower_step_full_none
    (tcp : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udp : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    (driver : device.Device D) (now : time.Instant) (dev : D)
    (s : iface.InterfaceOf R MB) (nextStack : Stack R MB)
    (socketSet : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control' : Control)
    (joined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (step : tx.LowerStep) (len : Usize)
    (header : layer.Header fictionet_interface_frames.Device)
    (back : Option (Slice U8) → D)
    (prep : tx.Stack.prepare_lower s.stack = ok (some step, nextStack))
    (frameLen : tx.LowerStep.frame_len step = ok len)
    (joinedPrep : ifacePrepare tcp udp R MB joined s.stack.last_now = ok (some header, joined'))
    (relAfter : Related { s with stack := nextStack } socketSet control' joined')
    (denied : driver.transmit dev now len = ok (none, back)) :
    iface.egress.InterfaceOf.lower_step driver s.stack now dev =
      ok (.Full, nextStack, back none) ∧
    ifacePrepare tcp udp R MB joined s.stack.last_now = ok (some header, joined') ∧
    Related { s with stack := nextStack } socketSet control' joined' := by
  refine ⟨?_, joinedPrep, relAfter⟩
  unfold iface.egress.InterfaceOf.lower_step
  rw [prep]
  simp only [Std.bind_ok, uncurry_apply_pair]
  exact lower_send_full_none driver nextStack now dev step len back frameLen denied

/-- TX denial (short buffer `buf.len < len`): `lower_step` returns `Went.Full`,
passes `some buf` to `back` without calling `emit_lower` or `send`, and threads
the prepared `control'` through `Poll.Related`. -/
theorem lower_step_full_short
    (tcp : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udp : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    (driver : device.Device D) (now : time.Instant) (dev : D)
    (s : iface.InterfaceOf R MB) (nextStack : Stack R MB)
    (socketSet : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control' : Control)
    (joined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (step : tx.LowerStep) (len : Usize)
    (header : layer.Header fictionet_interface_frames.Device)
    (buf : Slice U8) (back : Option (Slice U8) → D)
    (prep : tx.Stack.prepare_lower s.stack = ok (some step, nextStack))
    (frameLen : tx.LowerStep.frame_len step = ok len)
    (joinedPrep : ifacePrepare tcp udp R MB joined s.stack.last_now = ok (some header, joined'))
    (relAfter : Related { s with stack := nextStack } socketSet control' joined')
    (short : driver.transmit dev now len = ok (some buf, back))
    (tooShort : buf.len < len) :
    iface.egress.InterfaceOf.lower_step driver s.stack now dev =
      ok (.Full, nextStack, back (some buf)) ∧
    ifacePrepare tcp udp R MB joined s.stack.last_now = ok (some header, joined') ∧
    Related { s with stack := nextStack } socketSet control' joined' := by
  refine ⟨?_, joinedPrep, relAfter⟩
  unfold iface.egress.InterfaceOf.lower_step
  rw [prep]
  simp only [Std.bind_ok, uncurry_apply_pair]
  exact lower_send_full_short driver nextStack now dev step len buf back frameLen short tooShort

/-- Link frame emission through `lower_step`: matches `ifacePrepare` followed by
`ifaceEmit` on the exact granted device buffer, runs `back (some out)` + `send`,
and clears both pendings in `Poll.Related`. -/
theorem lower_step_sent_link
    (tcp : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udp : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    (driver : device.Device D) (now : time.Instant) (dev dev' : D)
    (s : iface.InterfaceOf R MB) (midStack : Stack R MB)
    (socketSet : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined midJoined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (len : Usize) (header : layer.Header fictionet_interface_frames.Device)
    (buf out : Slice U8) (back : Option (Slice U8) → D)
    (l : StackDriven.LinkState) (ip : StackDriven.IpState R MB)
    (prep : tx.Stack.prepare_lower s.stack = ok (some (.Link ⟨len, len⟩), midStack))
    (joinedPrep : ifacePrepare tcp udp R MB joined s.stack.last_now = ok (some header, midJoined))
    (relMid : Related { s with stack := midStack } socketSet
      { control with networkPending := .Lower, transportPending := .Lower } midJoined)
    (midClock : midStack.last_now = s.stack.last_now)
    (grant : driver.transmit dev now len = ok (some buf, back))
    (exactLen : buf.len = len)
    (emitted : linkTakes.LayerInst.emit midStack.link midStack.last_now buf = ok (l, out))
    (progress : (ipLayer R MB).lower_progress midStack.ip = ok ip)
    (sameLen : out.length = buf.length)
    (sent : driver.send (back (some out)) = ok dev') :
    let finalStack : Stack R MB :=
      { midStack with link := l, ip := ip, link_due := if l.due < l.arp_due then l.due else l.arp_due }
    let finalJoined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses :=
      ⟨⟨l, ip, .Nothing⟩, midJoined.upper, .Nothing⟩
    iface.egress.InterfaceOf.lower_step driver s.stack now dev =
      ok (.Sent, finalStack, dev') ∧
    ifacePrepare tcp udp R MB joined s.stack.last_now = ok (some header, midJoined) ∧
    ifaceEmit tcp udp R MB midJoined s.stack.last_now buf = ok (finalJoined, out) ∧
    Related { s with stack := finalStack } socketSet
      { control with networkPending := .Nothing, transportPending := .Nothing } finalJoined := by
  dsimp only
  obtain ⟨hEmitFast, hEmitJoin⟩ := StackDriven.Prepare.iface_link_emit tcp udp midStack
    socketSet.tcp.host socketSet.udp.udp control.holder buf out l ip emitted progress sameLen
  rw [exactLen] at hEmitFast
  have hStep : iface.egress.InterfaceOf.lower_step driver s.stack now dev =
      ok (.Sent, { midStack with link := l, ip := ip, link_due := if l.due < l.arp_due then l.due else l.arp_due }, dev') := by
    unfold iface.egress.InterfaceOf.lower_step
    rw [prep, Std.bind_ok]
    exact lower_send_sent driver midStack _ now dev dev' (.Link ⟨len, len⟩) len buf out back
      rfl grant (le_of_eq exactLen.symm) hEmitFast sent
  refine ⟨hStep, joinedPrep, ?_, ?_⟩
  · rw [relMid, ← midClock]
    exact hEmitJoin
  · refine Related.frame relMid
      (fun j => ⟨⟨l, ip, .Nothing⟩, j.upper, .Nothing⟩) ?_
    rfl

/-- IP frame emission through `lower_step`: matches `ifacePrepare` followed by
`ifaceEmit` on the exact granted device buffer (including link wrap and
zero-padding), runs `back (some out)` + `send`, and clears both pendings in
`Poll.Related`. -/
theorem lower_step_sent_ip
    (tcp : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udp : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    (driver : device.Device D) (now : time.Instant) (dev dev' : D)
    (s : iface.InterfaceOf R MB) (midStack : Stack R MB)
    (socketSet : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined midJoined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (plan : tx.IpOnlyPlan) (header : layer.Header fictionet_interface_frames.Device)
    (buf body payload frame wire out : Slice U8)
    (put wrap : Slice U8 → Slice U8) (back : Option (Slice U8) → D)
    (l : StackDriven.LinkState) (ip : StackDriven.IpState R MB)
    (prep : tx.Stack.prepare_lower s.stack = ok (some (.Ip plan), midStack))
    (joinedPrep : ifacePrepare tcp udp R MB joined s.stack.last_now = ok (some header, midJoined))
    (relMid : Related { s with stack := midStack } socketSet
      { control with networkPending := .Upper plan.link_len plan.request plan.total, transportPending := .Lower } midJoined)
    (midClock : midStack.last_now = s.stack.last_now)
    (grant : driver.transmit dev now plan.frame_len = ok (some buf, back))
    (exactLen : buf.len = plan.frame_len)
    (head : plan.link_len ≤ plan.total)
    (room : plan.total ≤ plan.frame_len)
    (part : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8)
      buf { start := plan.link_len, «end» := plan.total } = ok (body, put))
    (emitted : (ipLayer R MB).emit midStack.ip midStack.last_now body = ok (ip, payload))
    (beforePad : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (put payload) { «end» := plan.total } = ok (frame, wrap))
    (wrapped : linkTakes.LayerInst.wrap midStack.link midStack.last_now plan.request frame = ok (l, wire))
    (same : (wrap wire).len = plan.frame_len)
    (pad : (if plan.total < plan.frame_len then do
        let (tail, backPad) ← core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (wrap wire) { start := plan.total }
        let bytes ← core.slice.Slice.fill core.clone.CloneU8 tail 0#u8
        ok (backPad bytes)
      else ok (wrap wire)) = ok out)
    (sent : driver.send (back (some out)) = ok dev') :
    let finalStack : Stack R MB :=
      { midStack with link := l, ip := ip, link_due := if l.due < l.arp_due then l.due else l.arp_due }
    let finalJoined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses :=
      ⟨⟨l, ip, .Nothing⟩, midJoined.upper, .Nothing⟩
    iface.egress.InterfaceOf.lower_step driver s.stack now dev =
      ok (.Sent, finalStack, dev') ∧
    ifacePrepare tcp udp R MB joined s.stack.last_now = ok (some header, midJoined) ∧
    ifaceEmit tcp udp R MB midJoined s.stack.last_now buf = ok (finalJoined, out) ∧
    Related { s with stack := finalStack } socketSet
      { control with networkPending := .Nothing, transportPending := .Nothing } finalJoined := by
  dsimp only
  obtain ⟨hEmitFast, hEmitJoin⟩ := StackDriven.Prepare.iface_ip_emit tcp udp midStack
    socketSet.tcp.host socketSet.udp.udp control.holder buf body payload frame wire put wrap l ip
    plan head room exactLen.symm part emitted beforePad wrapped same out pad
  have hStep : iface.egress.InterfaceOf.lower_step driver s.stack now dev =
      ok (.Sent, { midStack with link := l, ip := ip, link_due := if l.due < l.arp_due then l.due else l.arp_due }, dev') := by
    unfold iface.egress.InterfaceOf.lower_step
    rw [prep, Std.bind_ok]
    exact lower_send_sent driver midStack _ now dev dev' (.Ip plan) plan.frame_len buf out back
      rfl grant (le_of_eq exactLen.symm) hEmitFast sent
  refine ⟨hStep, joinedPrep, ?_, ?_⟩
  · rw [relMid, ← midClock]
    exact hEmitJoin
  · refine Related.frame relMid
      (fun j => ⟨⟨l, ip, .Nothing⟩, j.upper, .Nothing⟩) ?_
    rfl

#print axioms lent_none
#print axioms lent_short
#print axioms lent_granted
#print axioms lower_send_full_none
#print axioms lower_send_full_short
#print axioms lower_send_sent
#print axioms lower_step_nothing
#print axioms lower_step_full_none
#print axioms lower_step_full_short
#print axioms lower_step_sent_link
#print axioms lower_step_sent_ip

end StackGlue.Poll
