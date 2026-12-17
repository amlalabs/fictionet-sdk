import StackProofs.Top.Glue.PollReturnsStepParts
import StackProofs.Top.Glue.PollPublicPollJoinTurnLimit

/-! # One TCP step returns

TCP prepares a segment, IP and Link say whether it can go, the device lends room, and the three
layers write it. The step asks for at most the longest frame of the interface, and gives the room
back as long as it was. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls StackHeadlineJoin
open StackEffect.Tx (linkMem ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p}
local notation "TcpMem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpState" => fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O

private abbrev tcpOf (p : PublicProfile) := (tcpTakes p.tcp.fictionet_layer_tcpmemoryMemoryInst).LayerInst

/-- TCP's answer to `prepare`, with what it can do with a unit. -/
private def TcpPrepares (u : TcpState) (now : U64) : Prop :=
  ∃ unit next, (tcpOf p).prepare u now = ok (unit, next) ∧ ∀ some_, unit = some some_ → UnitSends (tcpOf p) next now some_

/-- A segment planned on bare IP: what its write goes by. -/
private structure IpPlanned (m : PublicModel p) (s s' : Stack p.R p.MB) (u : TcpState) (plan : tx.IpPlan) : Prop where
  ip : s'.ip = s.ip
  now : s'.last_now = s.last_now
  planned : ∃ unit hd, UnitSends (tcpOf p) u s.last_now unit ∧ IpCarries m s unit.requested (.Now hd) ∧
    plan.request = unit.requested ∧ plan.hdr_len = hd.len ∧ plan.total.val = hd.len.val + unit.len.val

private theorem IpPlanned.most {s s' : Stack p.R p.MB} {u : TcpState} {plan : tx.IpPlan} (planned : IpPlanned m s s' u plan) :
    plan.total.val ≤ m.base.mtu.val := by
  obtain ⟨_, _, unit, hd, sends, carries, _, _, total⟩ := planned
  obtain ⟨_, bytes, fits⟩ := carries.short hd rfl
  have := sends.size
  omega

private theorem prepare_tcp_ip_returns {s : Stack p.R p.MB} (at_ : LowerAt m s) {u : TcpState}
    (prepares : TcpPrepares u s.last_now) :
    ∃ step s' u', tx.Stack.prepare_tcp_ip TcpMem s u = ok (step, s', u') ∧
      ∀ plan, step = .Emit plan → IpPlanned m s s' u' plan := by
  obtain ⟨unit, next, run, some_⟩ := prepares
  unfold tx.Stack.prepare_tcp_ip
  rw [show fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare TcpMem u
    s.last_now = _ from run, Std.bind_ok, uncurry_apply_pair]
  cases unit with
  | none => exact ⟨_, _, _, rfl, nofun⟩
  | some unit =>
    have sends := some_ unit rfl
    obtain ⟨answer, carries⟩ := at_.ip_carries unit.requested
    obtain ⟨sending, header, which⟩ := carries.stack_header .First
    dsimp only
    rw [header, Std.bind_ok]
    cases sending with
    | Now hd =>
      obtain rfl | ⟨_, no⟩ := which
      swap
      · cases no
      obtain ⟨short, bytes, fits⟩ := carries.short hd rfl
      have size := sends.size
      obtain ⟨total, adds, totalIs⟩ := Library.ok_of_spec
        (Usize.add_spec (x := hd.len) (y := unit.len) (by have := at_.mtu_small; scalar_tac))
      dsimp only
      rw [adds, Std.bind_ok]
      exact ⟨_, _, _, rfl, fun plan is => by
        obtain rfl := tx.TcpIpStep.Emit.inj is
        exact ⟨rfl, rfl, unit, hd, sends, carries, rfl, rfl, totalIs⟩⟩
    | Later =>
      obtain ⟨ip, wants⟩ := carries.wants
      obtain ⟨u', defers⟩ := sends.deferred
      dsimp only
      rw [show fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want _ s.ip
        s.last_now unit.requested = _ from wants, Std.bind_ok,
        show fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred TcpMem next
          s.last_now = _ from defers, Std.bind_ok]
      exact ⟨_, _, _, rfl, nofun⟩
    | Never why =>
      obtain ⟨u', refuses⟩ := sends.unsent why
      dsimp only
      rw [show fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent TcpMem next
          s.last_now why = _ from refuses, Std.bind_ok]
      exact ⟨_, _, _, rfl, nofun⟩

private theorem emit_tcp_ip_returns {s s' : Stack p.R p.MB} {u : TcpState} {plan : tx.IpPlan}
    (planned : IpPlanned m s s' u plan) (out : Slice U8) (room : plan.total.val ≤ out.length) :
    ∃ after u' out', tx.Stack.emit_tcp_ip TcpMem s' u plan out = ok (after, u', out') ∧ out'.length = out.length := by
  obtain ⟨ip, now, unit, hd, sends, carries, request, hdr, total⟩ := planned
  have size : (Slice.len out).val = out.length := Slice.len_val out
  have first : plan.hdr_len ≤ plan.total := by change plan.hdr_len.val ≤ plan.total.val; rw [hdr]; omega
  have last : plan.total ≤ Slice.len out := by change plan.total.val ≤ (Slice.len out).val; omega
  obtain ⟨packet, put0, cut0, window0⟩ := room_to out plan.total room
  have long : (Slice.len packet).val = plan.total.val := (Slice.len_val packet).trans window0.size
  have head : plan.hdr_len ≤ Slice.len packet := by change plan.hdr_len.val ≤ (Slice.len packet).val; rw [long]; exact first
  obtain ⟨part, put, cut, window⟩ := room_between packet plan.hdr_len plan.total first (Nat.le_of_eq window0.size.symm)
  obtain ⟨u', written, emits, _⟩ := sends.emit part (by rw [window.size, hdr, total]; omega)
  obtain ⟨part1, put1, cut1, window1⟩ := room_to (put0 (put written)) plan.total (by rw [window0.put]; exact room)
  obtain ⟨ip', wrapped, wraps, _⟩ := carries.wraps hd rfl part1 (by rw [window1.size, total, sends.size])
  unfold tx.Stack.emit_tcp_ip
  simp only [last, ↓reduceIte]
  rw [cut0, Std.bind_ok, uncurry_apply_pair]
  simp only [head, ↓reduceIte]
  rw [cut, Std.bind_ok, uncurry_apply_pair, now, ip, request,
    show fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit TcpMem u s.last_now
      part = _ from emits, Std.bind_ok, uncurry_apply_pair]
  rw [cut1, Std.bind_ok, uncurry_apply_pair,
    show fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap _ s.ip s.last_now
      unit.requested part1 = _ from wraps, Std.bind_ok, uncurry_apply_pair]
  exact ⟨_, _, _, rfl, (window1.put wrapped).trans (window0.put _)⟩

/-- A segment planned on Ethernet. -/
private structure EthPlanned (m : PublicModel p) (s s' : Stack p.R p.MB) (u : TcpState) (plan : tx.EthPlan) : Prop where
  ip : s'.ip = s.ip
  now : s'.last_now = s.last_now
  planned : ∃ unit hd, UnitSends (tcpOf p) u s.last_now unit ∧ IpCarries m s unit.requested (.Now hd) ∧
    plan.ip_request = unit.requested ∧ plan.link_request = hd.requested ∧
    LinkCarries s.last_now s.link hd.requested (.Now plan.mac) s'.link ∧
    EthLengths m.base hd.len.val unit.len.val plan.hdr_len plan.total plan.frame_len

private theorem unresolved_returns {s : Stack p.R p.MB} {u : TcpState} {now : U64}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} (sends : UnitSends (tcpOf p) u now unit)
    {rq : fictionet_interface_packets.Frame U32} {asked : StackDriven.LinkState} {token : Option U64}
    (wants : StackDriven.Prepare.linkTakes.LayerInst.want s.link now rq = ok asked)
    (resolving : StackDriven.Prepare.linkTakes.LayerInst.resolving_v6 asked rq = ok (token, asked))
    (named : ∀ hop, token = some hop → hop ≠ 0#u64 ∧ ∃ a, unit.requested.destination = .V6 a) :
    ∃ after u', tx.Stack.defer_tcp_eth TcpMem s u now rq = ok (after, u') := by
  unfold tx.Stack.defer_tcp_eth
  rw [show fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want _ s.link now rq = _
      from wants, Std.bind_ok,
    show fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 _ asked rq = _
      from resolving, Std.bind_ok, uncurry_apply_pair]
  obtain ⟨due, dues⟩ := link_due_returns { s with link := asked }
  cases token with
  | none =>
    obtain ⟨u', defers⟩ := sends.deferred
    dsimp only
    rw [Std.bind_ok, dues, Std.bind_ok,
      show fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred TcpMem u now = _
        from defers, Std.bind_ok]
    exact ⟨_, _, rfl⟩
  | some hop =>
    obtain ⟨some_, six⟩ := named hop rfl
    obtain ⟨marked, u', marks, defers⟩ := sends.waiting hop some_ six
    dsimp only
    rw [show fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 TcpMem u
        hop = _ from marks, Std.bind_ok, dues, Std.bind_ok,
      show fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred TcpMem marked
        now = _ from defers, Std.bind_ok]
    exact ⟨_, _, rfl⟩

private theorem prepare_tcp_eth_returns {s : Stack p.R p.MB} (at_ : LowerAt m s) (medium : s.link.medium = .Ethernet)
    {u : TcpState} (prepares : TcpPrepares u s.last_now) :
    ∃ step s' u', tx.Stack.prepare_tcp_eth TcpMem s u = ok (step, s', u') ∧
      ∀ plan, step = .Emit plan → EthPlanned m s s' u' plan := by
  obtain ⟨unit, next, run, some_⟩ := prepares
  unfold tx.Stack.prepare_tcp_eth
  rw [show fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare TcpMem u
    s.last_now = _ from run, Std.bind_ok, uncurry_apply_pair]
  cases unit with
  | none => exact ⟨_, _, _, rfl, nofun⟩
  | some unit =>
    have sends := some_ unit rfl
    obtain ⟨answer, carries⟩ := at_.ip_carries unit.requested
    obtain ⟨sending, header, which⟩ := carries.stack_header .First
    dsimp only
    rw [header, Std.bind_ok]
    cases sending with
    | Later =>
      obtain ⟨ip, wants⟩ := carries.wants
      obtain ⟨u', defers⟩ := sends.deferred
      dsimp only
      rw [show fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want _ s.ip
        s.last_now unit.requested = _ from wants, Std.bind_ok,
        show fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred TcpMem next
          s.last_now = _ from defers, Std.bind_ok]
      exact ⟨_, _, _, rfl, nofun⟩
    | Never why =>
      obtain ⟨u', refuses⟩ := sends.unsent why
      dsimp only
      rw [show fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent TcpMem next
          s.last_now why = _ from refuses, Std.bind_ok]
      exact ⟨_, _, _, rfl, nofun⟩
    | Now hd =>
      obtain rfl | ⟨_, no⟩ := which
      swap
      · cases no
      obtain ⟨short, bytes, fits⟩ := carries.short hd rfl
      have size := sends.size
      obtain ⟨said, link, link_⟩ := at_.link_carries medium s.last_now hd.requested
      dsimp only
      have whole := link_
      cases link_ with
      | never sendTo =>
        rename_i why
        obtain ⟨said, answers⟩ := transport_refusal_returns why hd.len
        obtain ⟨u', refuses⟩ := sends.unsent said
        rw [sendTo, Std.bind_ok, uncurry_apply_pair]
        dsimp only
        rw [answers, Std.bind_ok,
          show fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent TcpMem next
            s.last_now said = _ from refuses, Std.bind_ok]
        exact ⟨_, _, _, rfl, nofun⟩
      | later sendTo wants resolving named =>
        obtain ⟨after, u', defers⟩ := unresolved_returns (s := { s with link := link, turn := .First }) sends wants
          resolving fun hop is => by
            obtain ⟨some_, a, six⟩ := named hop is
            refine ⟨some_, ?_⟩
            cases family : unit.requested.destination with
            | V6 b => exact ⟨b, rfl⟩
            | V4 b =>
              obtain ⟨_, hop4⟩ := IpLayerPads.ipv4_header_hop (ipMem p.R p.MB) s.ip s.ip unit.requested hd family carries.header
              rw [hop4] at six
              cases six
        rw [sendTo, Std.bind_ok, uncurry_apply_pair]
        dsimp only
        rw [defers, Std.bind_ok, uncurry_apply_pair]
        exact ⟨_, _, _, rfl, nofun⟩
      | now sendTo _ =>
        obtain ⟨first, total, adds, sums, low, high⟩ :=
          eth_lengths m.base at_.mtu_small (header := hd.len) (unit := unit.len) short (by omega)
        rw [sendTo, Std.bind_ok, uncurry_apply_pair]
        dsimp only
        rw [adds, Std.bind_ok, sums, Std.bind_ok]
        split
        · rename_i less
          exact ⟨_, _, _, rfl, fun plan is => by
            obtain rfl := tx.TcpEthStep.Emit.inj is
            exact ⟨rfl, rfl, unit, hd, sends, carries, rfl, rfl, whole, low less⟩⟩
        · rename_i more
          exact ⟨_, _, _, rfl, fun plan is => by
            obtain rfl := tx.TcpEthStep.Emit.inj is
            exact ⟨rfl, rfl, unit, hd, sends, carries, rfl, rfl, whole, high more⟩⟩

private theorem emit_tcp_eth_returns {s s' : Stack p.R p.MB} {u : TcpState} {plan : tx.EthPlan}
    (planned : EthPlanned m s s' u plan) (out : Slice U8) (room : plan.frame_len.val ≤ out.length) :
    ∃ after u' out', tx.Stack.emit_tcp_eth TcpMem s' u plan out = ok (after, u', out') ∧ out'.length = out.length := by
  obtain ⟨ip, now, unit, hd, sends, carries, request, linkRequest, link_, lengths⟩ := planned
  obtain ⟨start, length, whole, _⟩ := lengths
  have fourteen : fictionet_layer_link.HEADER.val = 14 := by simp [fictionet_layer_link.HEADER]
  have size : (Slice.len out).val = out.length := Slice.len_val out
  have bytes := (carries.short hd rfl).2.1
  have unitSize := sends.size
  have one : fictionet_layer_link.HEADER ≤ plan.hdr_len := by
    change fictionet_layer_link.HEADER.val ≤ plan.hdr_len.val; omega
  have two : plan.hdr_len ≤ plan.total := by change plan.hdr_len.val ≤ plan.total.val; omega
  have three : plan.total ≤ plan.frame_len := whole
  have four : plan.frame_len ≤ Slice.len out := by change plan.frame_len.val ≤ (Slice.len out).val; omega
  obtain ⟨frame, put0, cut0, window0⟩ := room_to out plan.frame_len room
  have inside : plan.total.val ≤ frame.length := by rw [window0.size]; exact whole
  obtain ⟨part, put, cut, window⟩ := room_between frame plan.hdr_len plan.total two inside
  obtain ⟨u', written, emits, _⟩ := sends.emit part (by rw [window.size, start, length]; omega)
  obtain ⟨part1, put1, cut1, window1⟩ := room_between (put written) fictionet_layer_link.HEADER plan.total
    (by omega) (by rw [window.put]; exact inside)
  obtain ⟨ip', wrapped, wraps, _⟩ := carries.wraps hd rfl part1 (by rw [window1.size, length, fourteen]; omega)
  have long1 : (put1 wrapped).length = frame.length := by rw [window1.put, window.put]
  have roomy : 14 ≤ frame.length := by omega
  -- the rest of the frame is zeros, and the frame goes back into the room
  have pads : ∀ framed : Slice U8, framed.length = frame.length → ∃ part3 put3 filled,
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) framed
        { start := plan.total } = ok (part3, put3) ∧
      core.slice.Slice.fill core.clone.CloneU8 part3 0#u8 = ok filled := fun framed long => by
    obtain ⟨part3, put3, cut3, _⟩ := room_from framed plan.total (by rw [long]; exact inside)
    obtain ⟨filled, fills⟩ := room_filled part3 0#u8
    exact ⟨part3, put3, filled, cut3, fills⟩
  unfold tx.Stack.emit_tcp_eth
  simp only [one, two, three, four, decide_true, Bool.and_self, ↓reduceIte]
  rw [cut0, Std.bind_ok, uncurry_apply_pair, cut, Std.bind_ok, uncurry_apply_pair, now, ip, request,
    show fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit TcpMem u s.last_now
      part = _ from emits, Std.bind_ok, uncurry_apply_pair]
  rw [cut1, Std.bind_ok, uncurry_apply_pair,
    show fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap _ s.ip s.last_now
      unit.requested part1 = _ from wraps, Std.bind_ok, uncurry_apply_pair, linkRequest]
  cases link_ with
  | now _ resolved =>
  cases hd.requested.next_hop with
  | V4 hop =>
    obtain ⟨a, putA, cutA, windowA⟩ := room_between (put1 wrapped) 0#usize 6#usize (by decide) (by rw [long1]; scalar_tac)
    obtain ⟨a', copyA⟩ := room_copied a (Array.to_slice plan.mac) (by rw [windowA.size]; simp [Slice.length])
    obtain ⟨b, putB, cutB, windowB⟩ := room_between (putA a') 6#usize 12#usize (by decide)
      (by rw [windowA.put, long1]; scalar_tac)
    obtain ⟨b', copyB⟩ := room_copied b (Array.to_slice s'.link.address) (by rw [windowB.size]; simp [Slice.length])
    obtain ⟨c, putC, cutC, windowC⟩ := room_between (putB b') 12#usize 14#usize (by decide)
      (by rw [windowB.put, windowA.put, long1]; scalar_tac)
    obtain ⟨c', copyC⟩ := room_copied c (Array.to_slice (Array.make 2#usize [8#u8, 0#u8]))
      (by rw [windowC.size]; simp [Slice.length])
    have long2 : (putC c').length = frame.length := by rw [windowC.put, windowB.put, windowA.put, long1]
    obtain ⟨part3, put3, filled, cut3, fills⟩ := pads _ long2
    dsimp only
    rw [cutA, Std.bind_ok, uncurry_apply_pair]
    simp only [lift, Std.bind_ok]
    rw [copyA, Std.bind_ok]
    rw [cutB, Std.bind_ok, uncurry_apply_pair, copyB, Std.bind_ok]
    rw [cutC, Std.bind_ok, uncurry_apply_pair, copyC, Std.bind_ok, Std.bind_ok, uncurry_apply_pair]
    dsimp only
    split
    · rw [cut3, Std.bind_ok, uncurry_apply_pair, fills, Std.bind_ok]
      exact ⟨_, _, _, rfl, window0.put _⟩
    · exact ⟨_, _, _, rfl, window0.put _⟩
  | V6 hop =>
    obtain ⟨part2, put2, cut2, window2⟩ := room_to (put1 wrapped) plan.total (by rw [long1]; exact inside)
    obtain ⟨link', framed, frames, _⟩ := resolved part2 (by rw [window2.size, length, bytes]; omega)
    obtain ⟨due, dues⟩ := link_due_returns { s' with last_now := s.last_now, link := link', ip := ip' }
    obtain ⟨part3, put3, filled, cut3, fills⟩ := pads (put2 framed) (by rw [window2.put, long1])
    dsimp only
    rw [cut2, Std.bind_ok, uncurry_apply_pair,
      show fictionet_layer_link.Link.wrap_resolved _ s'.link s.last_now hd.requested plan.mac part2 = _ from frames,
      Std.bind_ok, uncurry_apply_pair, dues, Std.bind_ok]
    rw [Std.bind_ok, uncurry_apply_pair]
    split
    · rw [cut3, Std.bind_ok, uncurry_apply_pair, fills, Std.bind_ok]
      exact ⟨_, _, _, rfl, window0.put _⟩
    · exact ⟨_, _, _, rfl, window0.put _⟩

variable {Holds : p.D → Prop} {most : Nat}

private theorem send_tcp_ip_returns (device : DeviceSends p.driver Holds most) {s s' : Stack p.R p.MB} {ss : p.Sockets}
    {plan : tx.IpPlan} (planned : IpPlanned m s s' ss.tcp.host plan) (fits : plan.total.val ≤ most) (now : time.Instant)
    {dev : p.D} (holds : Holds dev) :
    ∃ sent after ss' dev', iface.egress.InterfaceOf.send_tcp_ip p.driver p.tcp p.udp s' ss plan now dev =
      ok (sent, after, ss', dev') ∧ Holds dev' := by
  obtain ⟨room, back, lends, none_, some_⟩ := device.lends holds now fits
  unfold iface.egress.InterfaceOf.send_tcp_ip
  rw [lends, Std.bind_ok, uncurry_apply_pair]
  cases room with
  | none => exact ⟨_, _, _, _, rfl, none_ rfl⟩
  | some buf =>
    obtain ⟨enough, gives⟩ := some_ buf rfl
    obtain ⟨after, u', out, emits, long⟩ := emit_tcp_ip_returns planned buf enough
    obtain ⟨dev', sends, holds'⟩ := gives out long
    dsimp only
    rw [emits, Std.bind_ok, uncurry_apply_pair]
    simp only [uncurry_apply_pair]
    rw [sends, Std.bind_ok]
    exact ⟨_, _, _, _, rfl, holds'⟩

private theorem send_tcp_eth_returns (device : DeviceSends p.driver Holds most) {s s' : Stack p.R p.MB} {ss : p.Sockets}
    {plan : tx.EthPlan} (planned : EthPlanned m s s' ss.tcp.host plan) (fits : plan.frame_len.val ≤ most) (now : time.Instant)
    {dev : p.D} (holds : Holds dev) :
    ∃ sent after ss' dev', iface.egress.InterfaceOf.send_tcp_eth p.driver p.tcp p.udp s' ss plan now dev =
      ok (sent, after, ss', dev') ∧ Holds dev' := by
  obtain ⟨room, back, lends, none_, some_⟩ := device.lends holds now fits
  unfold iface.egress.InterfaceOf.send_tcp_eth
  rw [lends, Std.bind_ok, uncurry_apply_pair]
  cases room with
  | none => exact ⟨_, _, _, _, rfl, none_ rfl⟩
  | some buf =>
    obtain ⟨enough, gives⟩ := some_ buf rfl
    obtain ⟨after, u', out, emits, long⟩ := emit_tcp_eth_returns planned buf enough
    obtain ⟨dev', sends, holds'⟩ := gives out long
    dsimp only
    rw [emits, Std.bind_ok, uncurry_apply_pair]
    simp only [uncurry_apply_pair]
    rw [sends, Std.bind_ok]
    exact ⟨_, _, _, _, rfl, holds'⟩

/-- The step on a Link without the receive limit, which it does not read. -/
private theorem unlimited_step_returns (device : DeviceSends p.driver Holds m.base.frameMost) {i : p.Iface} {ss : p.Sockets}
    {dev : p.D} (at_ : LowerAt m i.stack) (prepares : TcpPrepares ss.tcp.host i.stack.last_now) (now : time.Instant)
    (holds : Holds dev) :
    ∃ r, iface.egress.InterfaceOf.tcp_step (isIpMediumBool i.stack.link.medium) p.driver p.tcp p.udp i now dev ss = ok r ∧
      Holds r.2.2.1 := by
  have medium := at_.medium
  unfold iface.egress.InterfaceOf.tcp_step
  cases kind : i.stack.link.medium with
  | Ip =>
    obtain ⟨step, s', u', run, plans⟩ := prepare_tcp_ip_returns at_ prepares
    simp only [isIpMediumBool, ↓reduceIte]
    rw [run, Std.bind_ok, uncurry_apply_pair]
    cases step with
    | None | Retry => exact ⟨_, rfl, holds⟩
    | Emit plan =>
      have planned := plans plan rfl
      have fits : plan.total.val ≤ m.base.frameMost := by
        unfold PublicBase.frameMost
        rw [← medium, kind]
        exact planned.most
      obtain ⟨sent, after, ss', dev', sends, holds'⟩ := send_tcp_ip_returns device
        (ss := { ss with tcp := { ss.tcp with host := u' } }) planned fits now holds
      simp only [uncurry_apply_pair]
      erw [sends]
      rw [Std.bind_ok]
      simp only [uncurry_apply_pair]
      cases sent <;> exact ⟨_, rfl, holds'⟩
  | Ethernet =>
    obtain ⟨step, s', u', run, plans⟩ := prepare_tcp_eth_returns at_ kind prepares
    simp only [isIpMediumBool, Bool.false_eq_true, ↓reduceIte]
    rw [run, Std.bind_ok, uncurry_apply_pair]
    cases step with
    | None | Retry => exact ⟨_, rfl, holds⟩
    | Emit plan =>
      have planned := plans plan rfl
      have fits : plan.frame_len.val ≤ m.base.frameMost := by
        unfold PublicBase.frameMost
        rw [← medium, kind]
        obtain ⟨_, _, _, _, _, _, _, _, _, lengths⟩ := planned
        exact lengths.most
      obtain ⟨sent, after, ss', dev', sends, holds'⟩ := send_tcp_eth_returns device
        (ss := { ss with tcp := { ss.tcp with host := u' } }) planned fits now holds
      simp only [uncurry_apply_pair]
      erw [sends]
      rw [Std.bind_ok]
      simp only [uncurry_apply_pair]
      cases sent <;> exact ⟨_, rfl, holds'⟩

theorem tcp_step_returns (p : PublicProfile) : TcpStepReturns p := fun {Holds before m} now device holds reached synced ready => by
  let free : p.Iface := { before.ifaceState with stack := unlimitedStack before.ifaceState.stack }
  obtain ⟨⟨went, i, dev, ss⟩, run, holds'⟩ := unlimited_step_returns device (i := free) (ss := before.sockets)
    ready.lowerAt (reached.tcp_prepares synced before.ifaceState.stack.last_now) now holds
  have own := TurnLimit.tcp_step_free p.driver p.tcp p.udp (isIpMediumBool before.ifaceState.stack.link.medium) free
    (before.ifaceState.stack.link.receive_limit, before.ifaceState.stack.config_gen) now before.dev before.sockets
  rw [show iface.egress.InterfaceOf.tcp_step (isIpMediumBool before.ifaceState.stack.link.medium) p.driver p.tcp p.udp free
    now before.dev before.sockets = _ from run, bind_tc_eq, Std.bind_ok] at own
  exact ⟨went, ⟨{ i with stack := TurnLimit.limited (before.ifaceState.stack.link.receive_limit,
    before.ifaceState.stack.config_gen) i.stack }, dev, ss⟩, own, holds'⟩

#print axioms tcp_step_returns

end StackGlue.Poll
