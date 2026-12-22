import StackProofs.Top.Driven.EmitLower
import StackProofs.Top.Glue.Wake
import StackProofs.Top.Glue.TcpPrepare
import FictionetStack.Groups.Stack_clamped_now
import StackProofs.Top.Driven.PrepareLower
import StackProofs.Effect.Tx.PrepareLowerIdle
import StackProofs.Effect.Stack.ClampedNow
import FictionetStack.Groups.Stack_advance_clock
import FictionetStack.Groups.Upper

/-! # Lower output during a transport retry

These equations compare the lower-only part of the retry on the exact
device buffer. The transport states supplied to this part are the ones
returned by the wait or refusal, and the lower step carries both forward
with their turn and holder. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open StackDriven.Prepare (linkTakes ipLayer ifacePrepare ifaceEmit)

set_option autoImplicit false

namespace StackGlue

variable {R MB : Usize} {T B G C O X U P D A : Type}
variable (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
variable (udp : fictionet_layer_udp.memory.Memory X U P D A)

/-- Preparing and emitting a Link frame during a retry agrees on bytes
and full writeback, including IP lower progress. This also applies when
a lower IP wait or refusal caused the second Link prepare. -/
theorem retry_lower_link_emit_eq (s : Stack R MB)
    (t : fictionet_layer_tcp.Tcp T B G C O) (u : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (inner outer : _) (header : layer.Header fictionet_interface_frames.Device)
    (input output : Slice U8) (link ip finalLink finalIp : _)
    (fastPrepare : tx.Stack.prepare_lower s =
      ok (some (.Link ⟨input.len, input.len⟩), { s with
        link
        ip
        link_due := if link.due < link.arp_due then link.due else link.arp_due }))
    (joinedPrepare : StackDriven.Prepare.chainPrepare R MB ⟨s.link, s.ip, inner⟩ s.last_now =
      ok (some { header with len := input.len }, ⟨link, ip, .Lower⟩))
    (emitted : linkTakes.LayerInst.emit link s.last_now input = ok (finalLink, output))
    (progress : (ipLayer R MB).lower_progress ip = ok finalIp)
    (same : output.length = input.length) :
    (do
      let (plan, pre) ← tx.Stack.prepare_lower s
      match plan with
      | none => ok (pre, input)
      | some plan => tx.Stack.emit_lower pre plan input) =
      ok ({ s with
        link := finalLink
        ip := finalIp
        link_due := if finalLink.due < finalLink.arp_due then finalLink.due else finalLink.arp_due }, output) ∧
    (do
      let (frame, pre) ← ifacePrepare tcp udp R MB
        ⟨⟨s.link, s.ip, inner⟩, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
          s.turn, holder⟩, outer⟩ s.last_now
      match frame with
      | none => ok (pre, input)
      | some _ => ifaceEmit tcp udp R MB pre s.last_now input) =
      ok (⟨⟨finalLink, finalIp, .Nothing⟩, ⟨t, fictionet_layer_tcp.PROTOCOL, u,
        fictionet_layer_udp.PROTOCOL, s.turn, holder⟩, .Nothing⟩, output) := by
  let pre := { s with link, ip, link_due := if link.due < link.arp_due then link.due else link.arp_due }
  have joined := StackDriven.Prepare.prepare_network_first tcp udp R MB _ _
    ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, s.turn, holder⟩
    outer s.last_now _ joinedPrepare
  have phases := StackDriven.Prepare.iface_link_emit tcp udp pre t u holder input output finalLink finalIp
    emitted progress same
  constructor
  · rw [fastPrepare, bind_ok, uncurry_apply_pair]
    exact phases.1
  · rw [joined, bind_ok, uncurry_apply_pair]
    exact phases.2

/-- When a retry produces an IP packet, preparing and emitting that packet
agrees on the padded bytes and the Link and IP writebacks. -/
theorem retry_lower_ip_emit_eq (s : Stack R MB)
    (t : fictionet_layer_tcp.Tcp T B G C O) (u : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (inner outer : _) (header : layer.Header fictionet_interface_frames.Device)
    (plan : tx.IpOnlyPlan) (link ip finalLink finalIp : _)
    (input body payload frame wire output : Slice U8) (put wrap : Slice U8 → Slice U8)
    (fastPrepare : tx.Stack.prepare_lower s =
      ok (some (.Ip plan), { s with
        link
        ip
        link_due := if link.due < link.arp_due then link.due else link.arp_due }))
    (joinedPrepare : StackDriven.Prepare.chainPrepare R MB ⟨s.link, s.ip, inner⟩ s.last_now =
      ok (some { header with len := plan.frame_len }, ⟨link, ip, .Upper plan.link_len plan.request plan.total⟩))
    (head : plan.link_len ≤ plan.total) (room : plan.total ≤ plan.frame_len)
    (grant : plan.frame_len = input.len)
    (part : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8)
      input { start := plan.link_len, «end» := plan.total } = ok (body, put))
    (emitted : (ipLayer R MB).emit ip s.last_now body = ok (finalIp, payload))
    (prefixWrite : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (put payload) { «end» := plan.total } = ok (frame, wrap))
    (wrapped : linkTakes.LayerInst.wrap link s.last_now plan.request frame = ok (finalLink, wire))
    (same : (wrap wire).len = plan.frame_len)
    (pad : (if plan.total < plan.frame_len then do
        let (tail, back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
          (wrap wire) { start := plan.total }
        let bytes ← core.slice.Slice.fill core.clone.CloneU8 tail 0#u8
        ok (back bytes)
      else ok (wrap wire)) = ok output) :
    (do
      let (step, pre) ← tx.Stack.prepare_lower s
      match step with
      | none => ok (pre, input)
      | some step => tx.Stack.emit_lower pre step input) =
      ok ({ s with
        link := finalLink
        ip := finalIp
        link_due := if finalLink.due < finalLink.arp_due then finalLink.due else finalLink.arp_due }, output) ∧
    (do
      let (frame, pre) ← ifacePrepare tcp udp R MB
        ⟨⟨s.link, s.ip, inner⟩, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
          s.turn, holder⟩, outer⟩ s.last_now
      match frame with
      | none => ok (pre, input)
      | some _ => ifaceEmit tcp udp R MB pre s.last_now input) =
      ok (⟨⟨finalLink, finalIp, .Nothing⟩, ⟨t, fictionet_layer_tcp.PROTOCOL, u,
        fictionet_layer_udp.PROTOCOL, s.turn, holder⟩, .Nothing⟩, output) := by
  let pre := { s with link, ip, link_due := if link.due < link.arp_due then link.due else link.arp_due }
  have joined := StackDriven.Prepare.prepare_network_first tcp udp R MB _ _
    ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, s.turn, holder⟩
    outer s.last_now _ joinedPrepare
  have phases := StackDriven.Prepare.iface_ip_emit tcp udp pre t u holder input body payload frame wire
    put wrap finalLink finalIp plan head room grant part emitted prefixWrite wrapped same output pad
  constructor
  · rw [fastPrepare, bind_ok, uncurry_apply_pair]
    exact phases.1
  · rw [joined, bind_ok, uncurry_apply_pair]
    exact phases.2

/-- An idle lower retry leaves the complete network state and no pending
frame. This step calls only the Link/IP chain. -/
theorem retry_lower_idle_eq (s : Stack R MB) (inner : _)
    (linkIdle : tx.Stack.needs_link_drain s = ok false)
    (ipIdle : tx.Stack.needs_ip_drain s = ok false)
    (cache : s.link_due.val = min s.link.due.val s.link.arp_due.val)
    (linkClock : Machines.callNow s.last_now ≤ s.link.now)
    (linkBefore : s.link.now.val ≤ s.last_now.val)
    (ipClock : Machines.callNow s.last_now ≤ s.ip.host.now)
    (want : s.ip.host.want_wake = core.num.U64.MAX ∨ s.ip.host.now < s.ip.host.want_wake)
    (identification : s.ip.host.ident4_wake = 0#u64 ∨ s.ip.host.now < s.ip.host.ident4_wake)
    (routes4 : s.ip.host.routes4_len = 0#usize) (routes6 : s.ip.host.routes6_len = 0#usize)
    (queued : s.ip.host.icmp.len = 0#usize)
    (fragments : s.ip.reasm.earliest = core.num.U64.MAX) :
    tx.Stack.prepare_lower s = ok (none, s) ∧
      StackDriven.Prepare.chainPrepare R MB ⟨s.link, s.ip, inner⟩ s.last_now =
        ok (none, ⟨s.link, s.ip, .Nothing⟩) :=
  StackDriven.Prepare.prepare_lower_before_ip_timers s inner linkIdle ipIdle cache linkClock
    linkBefore ipClock want identification routes4 routes6 queued fragments

/-- When TCP's finite wake is the earliest layer deadline, the joined
stack wakes at the same time and the fused clock accepts that time. -/
theorem tcp_retry_wake_eq (s : Stack R MB) (u : upper.Transports T X B G C O U P D A)
    (holder : layer.Turn) (inner outer : _) (wake lower udpWake : U64)
    (tcpDue : (tcpLayer tcp).wake u.tcp = ok wake)
    (lowerDue : Stack.lower_wake s = ok lower)
    (udpDue : (udpLayer udp).wake u.udp = ok udpWake)
    (beforeLower : wake ≤ lower) (beforeUdp : wake ≤ udpWake) (clock : s.last_now ≤ wake) :
    layer.Chain.Insts.Fictionet_coreLayerLayer.wake
      (StackDriven.Prepare.transportsTakes tcp udp) (StackDriven.Prepare.transportsTakes tcp udp).LayerInst
      (StackDriven.Prepare.networkTakes R MB) (StackDriven.Prepare.networkTold R MB)
      (StackDriven.Prepare.transportsLearns tcp udp)
      ⟨⟨s.link, s.ip, inner⟩, ⟨u.tcp, fictionet_layer_tcp.PROTOCOL, u.udp,
        fictionet_layer_udp.PROTOCOL, s.turn, holder⟩, outer⟩ = ok wake ∧
    Stack.advance_clock s wake = ok (wake, { s with last_now := wake }) := by
  constructor
  · rw [← wake_of_layers_eq tcp udp s u holder inner outer]
    change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
      tcp u.tcp = _ at tcpDue
    change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
      udp u.udp = _ at udpDue
    simp only [lowerDue, tcpDue, udpDue, bind_ok]
    by_cases early : wake < udpWake
    · simp only [early, ↓reduceIte, not_lt.mpr beforeLower]
    · have same : udpWake = wake := le_antisymm (not_lt.mp early) beforeUdp
      simp only [same, lt_irrefl, ↓reduceIte, not_lt.mpr beforeLower]
  · simp only [StackEffect.advance_clock_eq, StackEffect.clampedNow, not_lt.mpr clock, ↓reduceIte]

#print axioms retry_lower_link_emit_eq
#print axioms retry_lower_ip_emit_eq
#print axioms retry_lower_idle_eq
#print axioms tcp_retry_wake_eq

end StackGlue
