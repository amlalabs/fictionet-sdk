import StackProofs.Top.Glue.TcpUnitRequest
import IpLayer.Top.HostWrap
import LinkLayer.Top.Called.TakesKnown
import LinkLayer.Top.ReceiveLimit
import StackProofs.Top.Glue.PollReturnsStepParts
import StackProofs.Top.Glue.PollReturnsTurnBack
import StackProofs.Top.Glue.PollPublicPollJoinTurnLimit
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.SendTcpIp
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Tx.SendTcpEth

/-! # One TCP step returns

TCP prepares a segment, IP and Link say whether it can go, the device lends room, and the three
layers write it. The step asks for at most the longest frame of the interface, and gives the room
back as long as it was. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls StackHeadlineJoin
open StackEffect.Tx (ipMem)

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
private structure IpPlanned (m : PublicModel p) (s s' : stackOn! p.link p.ip) (u : TcpState) (plan : tx.IpPlan) : Prop where
  ip : s'.ip = s.ip
  now : s'.last_now = s.last_now
  bare : plan.request.options.len = 0#u8
  planned : ∃ unit hd, UnitSends (tcpOf p) u s.last_now unit ∧ IpCarries m s unit.requested (.Now hd) ∧
    plan.request = unit.requested ∧ plan.hdr_len = hd.len ∧ plan.total.val = hd.len.val + unit.len.val

private theorem IpPlanned.most {s s' : stackOn! p.link p.ip} {u : TcpState} {plan : tx.IpPlan} (planned : IpPlanned m s s' u plan) :
    plan.total.val ≤ m.base.mtu.val := by
  obtain ⟨_, _, _, unit, hd, sends, carries, _, _, total⟩ := planned
  obtain ⟨_, bytes, fits⟩ := carries.short hd rfl
  have := sends.size
  omega

private theorem prepare_tcp_ip_returns {s : stackOn! p.link p.ip} (at_ : LowerAt m s) {u : TcpState}
    (prepares : TcpPrepares u s.last_now) :
    ∃ step s' u', tx.Stack.prepare_tcp_ip p.link.mem p.ip.mem TcpMem s u = ok (step, s', u') ∧
      ∀ plan, step = .Emit plan → IpPlanned m s s' u' plan := by
  obtain ⟨unit, next, run, some_⟩ := prepares
  cases unit with
  | none => exact ⟨_, _, _, (StackEffect.Tx.PrepareTcpIp.idle run).run, nofun⟩
  | some unit =>
    have sends := some_ unit rfl
    obtain ⟨answer, carries⟩ := at_.ip_carries unit.requested
    obtain ⟨sending, header, which⟩ := carries.stack_header .First
    rw [StackEffect.Tx.tx_ip_header_turn] at header
    obtain ⟨home, answer, found⟩ := at_.header_found unit.requested (outside := sending)
    rw [← header] at found
    cases answer with
    | Now hd =>
      have size := sends.size
      cases found with
      | stays inside home =>
        obtain ⟨_, total⟩ := inside_total inside size
        exact ⟨_, _, _, (StackEffect.Tx.PrepareTcpIp.inside run (.stays inside home) total).run, nofun⟩
      | leaves now away =>
      cases Library.ok_inj (header.symm.trans now)
      obtain rfl | ⟨_, no⟩ := which
      swap
      · cases no
      obtain ⟨short, bytes, fits⟩ := carries.short hd rfl
      obtain ⟨total, adds, totalIs⟩ := Library.ok_of_spec
        (Usize.add_spec (x := hd.len) (y := unit.len) (by have := at_.mtu_small; scalar_tac))
      exact ⟨_, _, _, (StackEffect.Tx.PrepareTcpIp.emit run header adds away).run, fun plan is => by
        obtain rfl := tx.TcpIpStep.Emit.inj is
        exact ⟨rfl, rfl, (tcp_unit_request run).2.2, unit, hd, sends, carries, rfl, rfl, totalIs⟩⟩
    | Later =>
      obtain ⟨ip, wants⟩ := carries.wants
      obtain ⟨u', defers⟩ := sends.deferred
      exact ⟨_, _, _, (StackEffect.Tx.PrepareTcpIp.later run found wants defers).run, nofun⟩
    | Never why =>
      obtain ⟨u', refuses⟩ := sends.unsent why
      exact ⟨_, _, _, (StackEffect.Tx.PrepareTcpIp.never run found refuses).run, nofun⟩

private theorem emit_tcp_ip_returns {s s' : stackOn! p.link p.ip} {u : TcpState} {plan : tx.IpPlan}
    (planned : IpPlanned m s s' u plan) (out : Slice U8) (room : plan.total.val ≤ out.length) :
    ∃ after u' out', tx.Stack.emit_tcp_ip p.link.mem p.ip.mem TcpMem s' u plan out = ok (after, u', out') ∧ out'.length = out.length := by
  obtain ⟨ip, now, bare, unit, hd, sends, carries, request, hdr, total⟩ := planned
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
  obtain ⟨_, rfl, went⟩ := IpLayerTop.wrap_iff.mp wraps
  rw [request] at bare
  unfold tx.Stack.emit_tcp_ip
  simp only [last, ↓reduceIte]
  rw [cut0, Std.bind_ok, uncurry_apply_pair]
  simp only [head, ↓reduceIte]
  rw [cut, Std.bind_ok, uncurry_apply_pair, now, ip, request,
    show fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit TcpMem u s.last_now
      part = _ from emits, Std.bind_ok, uncurry_apply_pair]
  rw [cut1, Std.bind_ok, uncurry_apply_pair,
    show fictionet_layer_ip.Host.wrap_bare _ s.ip.host s.last_now
      unit.requested part1 = _ from (IpLayerTop.host_wrap_bare_iff bare).mp went, Std.bind_ok, uncurry_apply_pair]
  exact ⟨_, _, _, rfl, (window1.put wrapped).trans (window0.put _)⟩

/-- A segment planned on Ethernet. -/
private structure EthPlanned (m : PublicModel p) (s s' : stackOn! p.link p.ip) (u : TcpState) (plan : tx.EthPlan) : Prop where
  ip : s'.ip = s.ip
  now : s'.last_now = s.last_now
  bare : plan.ip_request.options.len = 0#u8
  planned : ∃ unit hd, UnitSends (tcpOf p) u s.last_now unit ∧ IpCarries m s unit.requested (.Now hd) ∧
    plan.ip_request = unit.requested ∧ plan.link_request = hd.requested ∧
    LinkCarries s.last_now s.link hd.requested (.Now plan.mac) s'.link ∧
    EthLengths m.base hd.len.val unit.len.val plan.hdr_len plan.total plan.frame_len

private theorem unresolved_returns {s : stackOn! p.link p.ip} {u : TcpState} {now : U64}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)} (sends : UnitSends (tcpOf p) u now unit)
    {rq : fictionet_interface_packets.Frame U32} {asked : stackOn! p.link p.ip}
    (asks : StackEffect.Tx.ask s now rq = ok asked)
    (named : ∀ a, rq.next_hop = .V6 a → ∃ a, unit.requested.destination = .V6 a) :
    ∃ after u', StackEffect.Tx.DeferTcpEth TcpMem s u now rq after u' := by
  obtain ⟨due, dues⟩ := link_due_returns asked
  obtain ⟨token, resolving, token_⟩ := LinkEffect.resolving_v6_read asked.link rq
  cases token with
  | none =>
    obtain ⟨u', defers⟩ := sends.deferred
    exact ⟨_, _, .waits asks resolving rfl dues defers⟩
  | some hop =>
    obtain ⟨a, _, _, six, _, _, _, _, _, _, _, some_⟩ := token_ hop rfl
    obtain ⟨marked, u', marks, defers⟩ := sends.waiting hop some_ (named a six)
    exact ⟨_, _, .waits asks resolving marks dues defers⟩

private theorem prepare_tcp_eth_returns {s : stackOn! p.link p.ip} (at_ : LowerAt m s) (medium : s.link.medium = .Ethernet)
    (called : LinkLayerTop.LinkCalled .DEFAULT False s.link) {u : TcpState} (prepares : TcpPrepares u s.last_now) :
    ∃ step s' u', tx.Stack.prepare_tcp_eth p.link.mem p.ip.mem TcpMem s u = ok (step, s', u') ∧
      ∀ plan, step = .Emit plan → EthPlanned m s s' u' plan := by
  obtain ⟨unit, next, run, some_⟩ := prepares
  cases unit with
  | none => exact ⟨_, _, _, (StackEffect.Tx.PrepareTcpEth.idle run).run, nofun⟩
  | some unit =>
    have sends := some_ unit rfl
    obtain ⟨answer, carries⟩ := at_.ip_carries unit.requested
    obtain ⟨sending, header, which⟩ := carries.stack_header .First
    replace header := (StackEffect.Tx.tx_ip_header_turn _ .First _).symm.trans header
    obtain ⟨home, answer, found⟩ := at_.header_found unit.requested (outside := sending)
    rw [← header] at found
    cases answer with
    | Later =>
      obtain ⟨ip, wants⟩ := carries.wants
      obtain ⟨u', defers⟩ := sends.deferred
      exact ⟨_, _, _, (StackEffect.Tx.PrepareTcpEth.later run found wants defers).run, nofun⟩
    | Never why =>
      obtain ⟨u', refuses⟩ := sends.unsent why
      exact ⟨_, _, _, (StackEffect.Tx.PrepareTcpEth.never run found refuses).run, nofun⟩
    | Now hd =>
      have size := sends.size
      cases found with
      | stays inside home =>
        obtain ⟨_, total⟩ := inside_total inside size
        exact ⟨_, _, _, (StackEffect.Tx.PrepareTcpEth.inside run (.stays inside home) total).run, nofun⟩
      | leaves now away =>
      cases Library.ok_inj (header.symm.trans now)
      obtain rfl | ⟨_, no⟩ := which
      swap
      · cases no
      obtain ⟨short, bytes, fits⟩ := carries.short hd rfl
      obtain ⟨said, link, link_⟩ := at_.link_carries medium s.last_now hd.requested
      have whole := link_
      cases link_ with
      | never sendTo =>
        rename_i why
        obtain ⟨said, answers⟩ := transport_refusal_returns why hd.len
        obtain ⟨u', refuses⟩ := sends.unsent said
        exact ⟨_, _, _, (StackEffect.Tx.PrepareTcpEth.refused run header sendTo answers refuses away).run, nofun⟩
      | later sendTo wants =>
        obtain ⟨_, asks⟩ := StackEffect.Tx.ask_returns (s := { s with link := link, turn := .First })
          ((called.send_to sendTo).takes_known_returns hd.requested.next_hop) wants
        obtain ⟨after, u', defers⟩ := unresolved_returns sends asks fun _ six => by
          cases family : unit.requested.destination with
          | V6 b => exact ⟨b, rfl⟩
          | V4 b =>
            obtain ⟨_, hop4⟩ := IpLayerPads.ipv4_header_hop (ipMem p.ip) s.ip s.ip unit.requested hd family
              carries.header
            rw [hop4] at six
            cases six
        exact ⟨_, _, _, (StackEffect.Tx.PrepareTcpEth.unresolved run header sendTo defers away).run, nofun⟩
      | now sendTo _ =>
        obtain ⟨first, total, adds, sums, low, high⟩ :=
          eth_lengths m.base at_.mtu_small (header := hd.len) (unit := unit.len) short (by omega)
        refine ⟨_, _, _, (StackEffect.Tx.PrepareTcpEth.emit run header sendTo adds sums away).run, fun plan is => ?_⟩
        obtain rfl := tx.TcpEthStep.Emit.inj is
        refine ⟨rfl, rfl, (tcp_unit_request run).2.2, unit, hd, sends, carries, rfl, rfl, whole, ?_⟩
        dsimp only
        split
        · rename_i less; exact low less
        · rename_i more; exact high more

private theorem emit_tcp_eth_returns {s s' : stackOn! p.link p.ip} {u : TcpState} {plan : tx.EthPlan}
    (planned : EthPlanned m s s' u plan) (out : Slice U8) (room : plan.frame_len.val ≤ out.length) :
    ∃ after u' out', tx.Stack.emit_tcp_eth p.link.mem p.ip.mem TcpMem s' u plan out = ok (after, u', out') ∧ out'.length = out.length := by
  obtain ⟨ip, now, bare, unit, hd, sends, carries, request, linkRequest, link_, lengths⟩ := planned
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
  obtain ⟨host', rfl, went⟩ := IpLayerTop.wrap_iff.mp wraps
  rw [request] at bare
  unfold tx.Stack.emit_tcp_eth
  simp only [one, two, three, four, decide_true, Bool.and_self, ↓reduceIte]
  rw [cut0, Std.bind_ok, uncurry_apply_pair, cut, Std.bind_ok, uncurry_apply_pair, now, ip, request,
    show fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit TcpMem u s.last_now
      part = _ from emits, Std.bind_ok, uncurry_apply_pair]
  rw [cut1, Std.bind_ok, uncurry_apply_pair,
    show fictionet_layer_ip.Host.wrap_bare _ s.ip.host s.last_now
      unit.requested part1 = _ from (IpLayerTop.host_wrap_bare_iff bare).mp went, Std.bind_ok, uncurry_apply_pair, linkRequest]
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
    obtain ⟨due, dues⟩ := link_due_returns { s' with last_now := s.last_now, link := link', ip := { s.ip with host := host' } }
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

private theorem send_tcp_ip_returns (device : DeviceSends p.driver Holds most) {s s' : stackOn! p.link p.ip} {ss : p.Sockets}
    {plan : tx.IpPlan} (planned : IpPlanned m s s' ss.tcp.host plan) (fits : plan.total.val ≤ most) (now : fictionet_core.Time)
    {dev : p.D} (holds : Holds dev) :
    ∃ sent after ss' dev', iface.egress.InterfaceOf.send_tcp_ip p.link.mem p.ip.mem p.driver p.tcp p.udp s' ss plan now dev =
      ok (sent, after, ss', dev') ∧ Holds dev' := by
  obtain ⟨room, back, lends, none_, some_⟩ := device.lends holds now fits
  cases room with
  | none => exact ⟨_, _, _, _, (StackEffect.Tx.SendTcpIp.refused lends).run, none_ rfl⟩
  | some buf =>
    obtain ⟨enough, gives⟩ := some_ buf rfl
    obtain ⟨after, u', out, emits, long⟩ := emit_tcp_ip_returns planned buf enough
    obtain ⟨dev', sends, holds'⟩ := gives out long
    exact ⟨_, _, _, _, (StackEffect.Tx.SendTcpIp.sent lends emits sends).run, holds'⟩

private theorem send_tcp_eth_returns (device : DeviceSends p.driver Holds most) {s s' : stackOn! p.link p.ip} {ss : p.Sockets}
    {plan : tx.EthPlan} (planned : EthPlanned m s s' ss.tcp.host plan) (fits : plan.frame_len.val ≤ most) (now : fictionet_core.Time)
    {dev : p.D} (holds : Holds dev) :
    ∃ sent after ss' dev', iface.egress.InterfaceOf.send_tcp_eth p.link.mem p.ip.mem p.driver p.tcp p.udp s' ss plan now dev =
      ok (sent, after, ss', dev') ∧ Holds dev' := by
  obtain ⟨room, back, lends, none_, some_⟩ := device.lends holds now fits
  cases room with
  | none => exact ⟨_, _, _, _, (StackEffect.Tx.SendTcpEth.refused lends).run, none_ rfl⟩
  | some buf =>
    obtain ⟨enough, gives⟩ := some_ buf rfl
    obtain ⟨after, u', out, emits, long⟩ := emit_tcp_eth_returns planned buf enough
    obtain ⟨dev', sends, holds'⟩ := gives out long
    exact ⟨_, _, _, _, (StackEffect.Tx.SendTcpEth.sent lends emits sends).run, holds'⟩

/-- The step on a Link without the receive limit, which it does not read. -/
private theorem unlimited_step_returns (device : DeviceSends p.driver Holds m.base.frameMost) {i : p.Iface} {ss : p.Sockets}
    {dev : p.D} (at_ : LowerAt m i.stack)
    (called : LinkLayerTop.LinkCalled .DEFAULT False i.stack.link)
    (prepares : TcpPrepares ss.tcp.host i.stack.last_now) (now : fictionet_core.Time)
    (holds : Holds dev)
    (stays : TcpTurnsBack i ss) :
    ∃ r, iface.egress.InterfaceOf.tcp_step (isIpMediumBool i.stack.link.medium) p.link.mem p.ip.mem p.driver p.tcp p.udp i now dev ss = ok r ∧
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
    | Local plan =>
      obtain ⟨_, back⟩ := stays.ip run
      simp only [uncurry_apply_pair]
      rw [back, Std.bind_ok]
      exact ⟨_, rfl, holds⟩
  | Ethernet =>
    obtain ⟨step, s', u', run, plans⟩ := prepare_tcp_eth_returns at_ kind called prepares
    simp only [isIpMediumBool, Bool.false_eq_true, ↓reduceIte]
    rw [run, Std.bind_ok, uncurry_apply_pair]
    cases step with
    | None | Retry => exact ⟨_, rfl, holds⟩
    | Emit plan =>
      have planned := plans plan rfl
      have fits : plan.frame_len.val ≤ m.base.frameMost := by
        unfold PublicBase.frameMost
        rw [← medium, kind]
        obtain ⟨_, _, _, _, _, _, _, _, _, _, lengths⟩ := planned
        exact lengths.most
      obtain ⟨sent, after, ss', dev', sends, holds'⟩ := send_tcp_eth_returns device
        (ss := { ss with tcp := { ss.tcp with host := u' } }) planned fits now holds
      simp only [uncurry_apply_pair]
      erw [sends]
      rw [Std.bind_ok]
      simp only [uncurry_apply_pair]
      cases sent <;> exact ⟨_, rfl, holds'⟩
    | Local plan =>
      obtain ⟨_, back⟩ := stays.eth run
      simp only [uncurry_apply_pair]
      rw [back, Std.bind_ok]
      exact ⟨_, rfl, holds⟩

theorem tcp_step_returns (p : PublicProfile) : TcpStepReturns p := fun {Holds before m} now device holds reached synced ready => by
  let free : p.Iface := { before.ifaceState with stack := unlimitedStack before.ifaceState.stack }
  obtain ⟨⟨went, i, dev, ss⟩, run, holds'⟩ := unlimited_step_returns device (i := free) (ss := before.sockets)
    ready.lowerAt
    (reached.lower.called.set_receive_limit (LinkLayerTop.set_receive_limit_eq p.link.mem _ _))
    (reached.tcp_prepares synced before.ifaceState.stack.last_now) now holds
    (tcp_turns_back reached synced ready)
  have own := TurnLimit.tcp_step_free p.driver p.tcp p.udp (isIpMediumBool before.ifaceState.stack.link.medium) free
    (before.ifaceState.stack.link.receive_limit, before.ifaceState.stack.config_gen) now before.dev before.sockets
  rw [show iface.egress.InterfaceOf.tcp_step (isIpMediumBool before.ifaceState.stack.link.medium) p.link.mem p.ip.mem p.driver p.tcp p.udp free
    now before.dev before.sockets = _ from run, bind_tc_eq, Std.bind_ok] at own
  exact ⟨went, ⟨{ i with stack := TurnLimit.limited (before.ifaceState.stack.link.receive_limit,
    before.ifaceState.stack.config_gen) i.stack }, dev, ss⟩, own, holds'⟩

#print axioms tcp_step_returns

end StackGlue.Poll
