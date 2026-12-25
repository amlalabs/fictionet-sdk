import Admission.Run
import Library
import StackProofs.Top.Glue.LowerDrain
import StackProofs.Top.Glue.PollLowerStep
import StackProofs.Top.Glue.TransportIdle
import StackProofs.Top.Glue.PollEgressRound

/-! Matching a lower-only drain to its actual ordered joined calls. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open StackDriven.Prepare (chainPrepare ifacePrepare ifaceEmit)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- A concrete point of the lower drain and its joined counterpart. -/
structure EgressPoint (R MB : Usize) (D TM UM TE UE B G C O U P Rows Addr : Type) where
  concrete : EgressState R MB D TM UM TE UE B G C O U P Rows Addr
  control : Control
  joined : Joined R MB TM UM B G C O U P Rows Addr

/-- A lower step does not ask the transports when the network is idle.
For a held reservation the device is asked exactly once, and on success
the emitted bytes are the bytes passed back before sending. -/
inductive LowerCall
    (driver : device.Device D) (now : time.Instant)
    (tcp : fictionet_layer_tcp.memory.Memory TM B G C O)
    (udp : fictionet_layer_udp.memory.Memory UM U P Rows Addr) :
    EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr → iface.Went →
      Option (Slice U8) → EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr → Prop
  | idle {before after : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
      (step : iface.egress.InterfaceOf.lower_step driver before.concrete.ifaceState.stack now
        before.concrete.dev = ok (.Nothing, after.concrete.ifaceState.stack, after.concrete.dev))
      (prepared : chainPrepare R MB before.joined.lower before.concrete.ifaceState.stack.last_now =
        ok (none, after.joined.lower))
      (upper : after.joined.upper = before.joined.upper)
      (pending : after.joined.pending = before.joined.pending)
      (device : after.concrete.dev = before.concrete.dev) :
      LowerCall driver now tcp udp before .Nothing none after
  | denied {before after : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
      {header : layer.Header fictionet_interface_frames.Device} {len : Usize}
      {lent : Option (Slice U8)} {back : Option (Slice U8) → D}
      (step : iface.egress.InterfaceOf.lower_step driver before.concrete.ifaceState.stack now
        before.concrete.dev = ok (.Full, after.concrete.ifaceState.stack, after.concrete.dev))
      (network : chainPrepare R MB before.joined.lower before.concrete.ifaceState.stack.last_now =
        ok (some header, after.joined.lower))
      (prepared : ifacePrepare tcp udp R MB before.joined before.concrete.ifaceState.stack.last_now =
        ok (some header, after.joined))
      (size : header.len = len)
      (transmit : driver.transmit before.concrete.dev now len = ok (lent, back))
      (noBuffer : lent = none ∨ ∃ bytes, lent = some bytes ∧ bytes.len < len)
      (writeback : after.concrete.dev = back lent) :
      LowerCall driver now tcp udp before .Full none after
  | sent {before after : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
      {staged : Joined R MB TM UM B G C O U P Rows Addr}
      {header : layer.Header fictionet_interface_frames.Device} {len : Usize}
      {buf bytes : Slice U8} {back : Option (Slice U8) → D}
      (step : iface.egress.InterfaceOf.lower_step driver before.concrete.ifaceState.stack now
        before.concrete.dev = ok (.Sent, after.concrete.ifaceState.stack, after.concrete.dev))
      (network : chainPrepare R MB before.joined.lower before.concrete.ifaceState.stack.last_now =
        ok (some header, staged.lower))
      (prepared : ifacePrepare tcp udp R MB before.joined before.concrete.ifaceState.stack.last_now =
        ok (some header, staged))
      (size : header.len = len)
      (transmit : driver.transmit before.concrete.dev now len = ok (some buf, back))
      (grant : buf.len = len)
      (emitted : ifaceEmit tcp udp R MB staged before.concrete.ifaceState.stack.last_now buf =
        ok (after.joined, bytes))
      (send : driver.send (back (some bytes)) = ok after.concrete.dev) :
      LowerCall driver now tcp udp before .Sent (some bytes) after

/-- The lower call reads the interface and device and leaves the socket set alone. -/
theorem LowerCall.withSockets
    {driver : device.Device D} {now : time.Instant}
    {tcp : fictionet_layer_tcp.memory.Memory TM B G C O}
    {udp : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    {before after : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    {went : iface.Went} {frame : Option (Slice U8)}
    (call : LowerCall driver now tcp udp before went frame after)
    (sockets : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) :
    LowerCall driver now tcp udp
      { before with concrete := { before.concrete with sockets } } went frame
      { after with concrete := { after.concrete with sockets } } := by
  cases call with
  | idle step prepared upper pending device => exact .idle step prepared upper pending device
  | denied step network prepared size transmit unavailable back =>
    exact .denied step network prepared size transmit unavailable back
  | sent step network prepared size transmit grant emitted send =>
    exact .sent step network prepared size transmit grant emitted send

/-- A lower send attempt identifies the prepared network frame before
the transport pair could be consulted. -/
theorem lower_attempted_network_prepare
    {driver : device.Device D} {now : time.Instant}
    {tcp : fictionet_layer_tcp.memory.Memory TM B G C O}
    {udp : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    {before after : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    {went : iface.Went} {frame : Option (Slice U8)}
    (step : LowerCall driver now tcp udp before went frame after)
    (attempted : went ≠ .Nothing) :
    ∃ header next, chainPrepare R MB before.joined.lower before.concrete.ifaceState.stack.last_now =
      ok (some header, next) := by
  cases step with
  | idle => exact (attempted rfl).elim
  | denied _ network | sent _ network => exact ⟨_, _, network⟩

#print axioms lower_attempted_network_prepare

/-- The lower step can send, stop, or be denied by the device. The
scheduler's defensive Retry branch is unreachable from lower_step. -/
theorem lower_step_not_retry (driver : device.Device D) (now : time.Instant)
    (s next : Stack R MB) (dev nextDev : D)
    (step : iface.egress.InterfaceOf.lower_step driver s now dev = ok (.Retry, next, nextDev)) :
    False := by
  unfold iface.egress.InterfaceOf.lower_step at step
  obtain ⟨⟨plan, mid⟩, _, answer⟩ := Library.bind_ok_inv step
  cases plan with
  | none =>
    have impossible := congrArg Prod.fst (Library.ok_inj answer)
    cases impossible
  | some plan =>
    change iface.egress.InterfaceOf.lower_send driver mid now dev plan = _ at answer
    unfold iface.egress.InterfaceOf.lower_send at answer
    obtain ⟨len, _, answer⟩ := Library.bind_ok_inv answer
    obtain ⟨⟨lent, back⟩, _, answer⟩ := Library.bind_ok_inv answer
    cases lent with
    | none =>
      have impossible := congrArg Prod.fst (Library.ok_inj answer)
      cases impossible
    | some buf =>
      obtain ⟨⟨final, bytes⟩, _, answer⟩ := Library.bind_ok_inv answer
      obtain ⟨sent, _, answer⟩ := Library.bind_ok_inv answer
      have impossible := congrArg Prod.fst (Library.ok_inj answer)
      cases impossible

/-- Lift the concrete lower drain through any live invariant that discharges
the three C1 call cases. The resulting run keeps the call inputs, device
writebacks, exact emitted frames, and final related state in order. -/
theorem lower_drain_lift
    {driver : device.Device D} {now : time.Instant}
    {tcp : fictionet_layer_tcp.memory.Memory TM B G C O}
    {udp : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    (inv : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr → Prop)
    (matchStep : ∀ (point : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr)
      (answer : iface.Went) (stack : Stack R MB) (dev : D), inv point →
      iface.egress.InterfaceOf.lower_step driver point.concrete.ifaceState.stack now
        point.concrete.dev = ok (answer, stack, dev) →
      ∃ control joined output,
        let concrete := { point.concrete with
          ifaceState := { point.concrete.ifaceState with stack }, dev := dev }
        let next := (⟨concrete, control, joined⟩ : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr)
        LowerCall driver now tcp udp point answer output next ∧ inv next)
    {s out : Stack R MB} {dev outDev : D} {changed continued marked : Bool}
    (run : LowerDrain driver now s dev changed out outDev continued marked) :
    ∀ point : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr,
      point.concrete.ifaceState.stack = s → point.concrete.dev = dev → inv point →
      ∃ (final : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr) (calls : List iface.Went) (frames : List (Option (Slice U8))),
        Admission.Run (LowerCall driver now tcp udp) point calls frames final ∧
        final.concrete = { point.concrete with
          ifaceState := { point.concrete.ifaceState with stack := out }, dev := outDev } ∧ inv final := by
  induction run with
  | idle step =>
    intro point st d live
    obtain ⟨control, joined, output, call, kept⟩ := matchStep point .Nothing _ _ live (by simpa only [st, d] using step)
    exact ⟨_, _, _, Admission.Run.single call, rfl, kept⟩
  | blocked step =>
    intro point st d live
    obtain ⟨control, joined, output, call, kept⟩ := matchStep point .Full _ _ live (by simpa only [st, d] using step)
    exact ⟨_, _, _, Admission.Run.single call, rfl, kept⟩
  | retry step => exact (lower_step_not_retry driver now _ _ _ _ step).elim
  | @sent s mid out dev midDev outDev before continued marked step rest ih =>
    intro point st d live
    obtain ⟨control, joined, output, call, kept⟩ := matchStep point .Sent mid midDev live (by simpa only [st, d] using step)
    obtain ⟨final, calls, frames, matched, finish, kept⟩ := ih _ rfl rfl kept
    exact ⟨final, .Sent :: calls, output :: frames, .cons call matched, finish, kept⟩

/-- When both transport preparations are empty, combine that pair of writebacks
with the earlier network writeback into one full joined prepare. -/
theorem lower_idle_then_transport_idle
    {driver : device.Device D} {now : time.Instant}
    {tcp : fictionet_layer_tcp.memory.Memory TM B G C O}
    {udp : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    {before after : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    {nextTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {nextUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    (related : Related before.concrete.ifaceState before.concrete.sockets before.control before.joined)
    (lower : LowerCall driver now tcp udp before .Nothing none after)
    (tcpIdle : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      tcp before.concrete.sockets.tcp.host before.concrete.ifaceState.stack.last_now = ok (none, nextTcp))
    (udpIdle : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      udp before.concrete.sockets.udp.udp before.concrete.ifaceState.stack.last_now = ok (none, nextUdp)) :
    ifacePrepare tcp udp R MB before.joined before.concrete.ifaceState.stack.last_now =
      ok (none, { after.joined with
        upper := { before.joined.upper with first := nextTcp, second := nextUdp }, pending := .Nothing }) := by
  cases lower with
  | idle _ chain _ _ _ =>
    rw [related] at chain ⊢
    exact (prepare_idle_transports_eq tcp udp before.concrete.ifaceState.stack
      before.concrete.sockets.tcp.host nextTcp before.concrete.sockets.udp.udp nextUdp
      before.control.holder before.control.networkPending before.control.transportPending
      after.joined.lower chain tcpIdle udpIdle).2.2.2.2

#print axioms lower_idle_then_transport_idle

/-- A blocking round asks for resume when it ended with a message IP can send now, with a datagram
of UDP that it still wants to send now, or after a transport retry whose lower step found no frame. The resumed state includes that idle writeback. -/
theorem egress_round_retry_of_resume
    {isIp udpEmpty tcpIdle : Bool} {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {changed marked : Bool} {ended : EgressEnd}
    (step : egressRound isIp udpEmpty tcpIdle driver now tcp udp start changed = ok (.stop out marked ended))
    (again : ended.resumes = true) :
    StackEffect.owesNow out.ifaceState.stack = true ∨
    (udpEmpty = false ∧ fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
      udp.fictionet_layer_udpmemoryMemoryInst out.sockets.udp.udp = ok 0#u64) ∨
    ∃ tick udpState due waits ifaceState dev afterSockets changedAfter stack nextDev,
      Stack.impl.last_now start.ifaceState.stack = ok tick ∧ (due || waits) = true ∧
      iface.egress.InterfaceOf.turn isIp driver tcp udp start.ifaceState now start.dev
        { start.sockets with tcp := { start.sockets.tcp with now := tick }, udp := udpState }
        (due, waits) changed =
        ok (.Retry, ifaceState, dev, afterSockets, changedAfter) ∧
      iface.egress.InterfaceOf.lower_step driver ifaceState.stack now dev =
        ok (.Nothing, stack, nextDev) ∧
      out = ⟨{ ifaceState with stack }, nextDev, afterSockets⟩ ∧ marked = true := by
  unfold egressRound egressRoundBody at step
  obtain ⟨tick, clock, step⟩ := Library.bind_ok_inv step
  obtain ⟨due, _, step⟩ := Library.bind_ok_inv step
  obtain ⟨⟨udpState, waits⟩, asks, step⟩ := Library.bind_ok_inv step
  simp only [uncurry_apply_pair] at step
  by_cases enabled : (due || waits) = true
  · simp only [enabled, ↓reduceIte] at step
    obtain ⟨⟨went, state, dev, sockets, changedAfter⟩, turn, step⟩ := Library.bind_ok_inv step
    cases went with
    | Retry =>
      obtain ⟨⟨lower, stack, nextDev⟩, sent, step⟩ := Library.bind_ok_inv step
      cases lower with
      | Nothing =>
        have eq := Library.ok_inj step
        cases eq
        exact .inr (.inr ⟨tick, udpState, due, waits, state, dev, sockets, changedAfter, stack, nextDev,
          clock, enabled, turn, sent, rfl, rfl⟩)
      | Retry => exact (lower_step_not_retry driver now _ _ _ _ sent).elim
      | Full => obtain ⟨_, _, step⟩ := Library.bind_ok_inv step; cases Library.ok_inj step; cases again
      | Sent =>
        obtain ⟨⟨canContinue, drained, outDev, changed⟩, _, step⟩ := Library.bind_ok_inv step
        obtain ⟨_, _, step⟩ := Library.bind_ok_inv step
        cases canContinue <;> cases Library.ok_inj step
        cases again
    | Sent => cases Library.ok_inj step
    | Nothing =>
      obtain ⟨_, on, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step
      obtain rfl : _ = true := again
      refine (StackEffect.goesOn_true on).imp_right fun ⟨asked, wake⟩ => .inl ⟨?_, wake⟩
      cases udpEmpty with
      | false => rfl
      | true => cases asked; cases Library.ok_inj asks
    | Full => cases Library.ok_inj step; cases again
  · simp only [enabled] at step
    cases Library.ok_inj step; exact .inl again

#print axioms egress_round_retry_of_resume

#print axioms lower_step_not_retry
#print axioms lower_drain_lift

end StackGlue.Poll
