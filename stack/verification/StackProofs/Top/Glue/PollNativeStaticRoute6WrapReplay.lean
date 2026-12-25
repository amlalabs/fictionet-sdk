import StackProofs.Top.Glue.PollNativeStaticRoute6Replay
import StackProofs.Top.Glue.PollAnyIpSender6
import StackProofs.Top.Glue.PollEntryIpTakenPaths
import StackProofs.Top.Glue.PollNativeStaticRoutes4Clean

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams
open IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host Machines
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The actual IPv6 header and write give a provisional singleton send with
exact wrapped bytes, the native max clock and persistent send history. -/
theorem ipNative_route6_wrap_replay
    {s : Stack R MB} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} {rq : IpSend U32 Unit} {sa da : Array U8 16#usize}
    {hop : U128} {address : TakenAddress} {out out' : Slice U8}
    {hd : layer.Header (fictionet_interface_packets.Frame U32)}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s.ip q)
    (ready : IpLast6FreshAtPollClock s) (aged : q.aged = s.ip.host.now.val)
    (source : rq.source = .V6 sa) (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem R MB) s.ip.host rq = ok (.Now hd))
    (lookup : Host.route6_for (ipMem R MB) s.ip.host rq (core.num.U128.from_be_bytes da) =
      ok (.Ok (some (.V6 (core.num.U128.to_be_bytes hop)))))
    (outSize : out.length = 40 + rq.payload.val)
    (written : SenderWrote6 (hostConfigTaking (hostOf c e4 e6 g4 g6) address) c rq sa da hop out out')
    (unfragmented : chainHasFragment (v6NextHeader (wire out'.val)) (v6Payload (wire out'.val)) = false) :
    let selected := selectRoute6 r6 (core.num.U128.from_be_bytes da) (callNow s.last_now)
    let cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none selected) address
    let req := sendOf rq (wire (out.val.drop 40))
    let frame : StackBoundary.Frame := ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
    let after := { q with sent6 := q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] }
    let now := max (callTime s.last_now) s.ip.host.now.val
    ∃ s',
      (ipLayer R MB).wrap s.ip s.last_now rq out = ok (s', out') ∧
      out'.length = out.length ∧ out'.val.drop 40 = out.val.drop 40 ∧
      s'.host.now.val = now ∧ Last6Fresh r6 s' ∧
      LongestPrefixRoute6 (r6.map toSpecRoute6) (addr6 (destination6 frame.bytes)) now (selected.map UScalar.bv) ∧
      StaticRouteSendReplay cfg q (redirOf s.ip.host) true (.send6 now req [frame] .sent) after ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s' after ∧
      redirOf s'.host = redirOf s.ip.host ∧
      (IpNativeStaticRoutes4Clean e4 r4 s.ip q.paths → IpNativeStaticRoutes4Clean e4 r4 s' after.paths) := by
  let dst := core.num.U128.from_be_bytes da
  let cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none (selectRoute6 r6 dst (callNow s.last_now))) address
  let req := sendOf rq (wire (out.val.drop 40))
  let frame : StackBoundary.Frame := ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
  let now := max (callTime s.last_now) s.ip.host.now.val
  obtain ⟨headerHop, limit, hopEq, headerNext, limitRun, fits, _, _, _, headerTos⟩ :=
    ipNative_header6_now_at_poll_clock inv ready destination header
  have actualHop := ipNative_route6_for_at_poll_clock inv ready lookup
  rw [hopEq] at actualHop
  have nextHop : hd.requested.next_hop = .V6 (core.num.U128.to_be_bytes hop) :=
    headerNext.trans (Option.some.inj actualHop).symm
  have frameEq : frame = ⟨natBytes 16 hop.val, wire out'.val, rq.tos.val⟩ := by
    simp only [frame, nextHop, headerTos, (addrOf_v6 hop).2]
  have keyEq : Whole.key6 frame.bytes = ⟨true, wire sa.val, natBytes 16 dst.val, rq.tos.val⟩ := by
    simp only [Whole.key6, frame, written.source_eq, written.destination_eq, written.traffic_class_eq,
      dst, u128_from_be_bytes_wire]
  have packetDst : destination6 frame.bytes = natBytes 16 dst.val := by
    rw [written.destination_eq, u128_from_be_bytes_wire]
  obtain ⟨longest, first⟩ := ipNative_route6_firstHop (frame := frame) inv ready lookup
    packetDst (by rw [frameEq, u128_to_be_bytes_wire])
  obtain ⟨nativeLimit, nativeRun, limitEq⟩ := inv.payload_max6_at s.ip.host.now (fun _ => aged)
    dst (wire sa.val) rq.tos.val
  have sameLimit := Library.ok_inj (nativeRun.symm.trans limitRun)
  have length : frame.bytes.length = 40 + rq.payload.val := by
    change (wire out'.val).length = _
    rw [wire_length]
    exact written.length_eq.trans outSize
  have within : frame.bytes.length ≤ min (q.cfg6 cfg).mtu6
      (q.paths.sendLimit (q.cfg6 cfg) (Whole.key6 frame.bytes)) := by
    rw [keyEq, length]
    change _ ≤ min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
      (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) _)
    rw [sameLimit] at limitEq
    have payloadFits : rq.payload.val ≤ limit.val := by scalar_tac
    omega
  have sent : Whole.Sends6 cfg req frame := by
    rw [frameEq]
    exact written.built
  have df : Ipv6DontFragmentHonored req [frame] .sent :=
    fun _ _ => Or.inl ⟨rfl, by simp, fun f mem => (List.mem_singleton.mp mem).symm ▸ unfragmented⟩
  have nd : Ipv6NdNoFragment req [frame] :=
    fun _ _ f mem => (List.mem_singleton.mp mem).symm ▸ unfragmented
  have replay := staticRouteSendReplay_send6 (now := now) inv.paths sent.1 sent df nd (by
      rw [Whole.firstHop_cfg6] at first ⊢
      exact (firstHop6_taking rfl).mpr first)
    (Or.inl ((Nat.le_min.mp within).2)) (Nat.le_min.mp within).1
    (by simp only [frame, headerTos, written.traffic_class_eq])
  have clock (nonempty : r6 ≠ []) : s.ip.host.now.val = callTime s.last_now :=
    ready.1 (.of_routes6 (by rwa [inv.routes6Take]))
  obtain ⟨host', wrapped, clock', _, redirect, fresh, inv'⟩ := ipNativeEvolvedInv_wrap6_exact_with_redirect inv
    (fun nonempty => (clock nonempty).le) source destination written.write_eq
  refine ⟨{ s.ip with host := host' }, wrapped, written.length_eq, written.drop_eq, clock',
    fresh, ?_, replay.1, { inv' with pmax := inv'.pmax.frame rfl rfl rfl }, redirect,
    fun clean => clean.of_same_redir_routes redirect rfl⟩
  rw [packetDst, addr6_natBytes]
  by_cases empty : r6 = []
  · simp [empty, dst, selectRoute6_nil, LongestPrefixRoute6]
  · have timeEq : max (callTime s.last_now) s.ip.host.now.val = (callNow s.last_now).val := by
      rw [clock empty, Nat.max_self]
      exact (callNow_val s.last_now).symm
    rw [timeEq]
    exact longest

/-- The actual IPv6 header and write on the off-link static branch give a
provisional singleton send with exact wrapped bytes and persistent history. -/
theorem ipNative_static_route6_wrap_replay
    {s : Stack R MB} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} {rq : IpSend U32 Unit} {sa da : Array U8 16#usize}
    {gateway : U128} {address : TakenAddress} {out out' : Slice U8}
    {hd : layer.Header (fictionet_interface_packets.Frame U32)}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s.ip q)
    (ready : IpLast6FreshAtPollClock s) (aged : q.aged = s.ip.host.now.val)
    (source : rq.source = .V6 sa) (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem R MB) s.ip.host rq = ok (.Now hd))
    (chosen : selectRoute6 r6 (core.num.U128.from_be_bytes da) (callNow s.last_now) = some gateway)
    (lookup : Host.route6_for (ipMem R MB) s.ip.host rq (core.num.U128.from_be_bytes da) =
      ok (.Ok (some (.V6 (core.num.U128.to_be_bytes gateway)))))
    (remote : direct6 (hostOf c e4 e6 g4 g6) (wire da.val) = false)
    (outSize : out.length = 40 + rq.payload.val)
    (written : SenderWrote6 (hostConfigTaking (hostOf c e4 e6 g4 g6) address) c rq sa da gateway out out')
    (unfragmented : chainHasFragment (v6NextHeader (wire out'.val)) (v6Payload (wire out'.val)) = false) :
    let cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none (some gateway)) address
    let req := sendOf rq (wire (out.val.drop 40))
    let frame : StackBoundary.Frame := ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
    let after := { q with sent6 := q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] }
    let now := (callNow s.last_now).val
    ∃ s',
      (ipLayer R MB).wrap s.ip s.last_now rq out = ok (s', out') ∧
      out'.length = out.length ∧ out'.val.drop 40 = out.val.drop 40 ∧
      s'.host.now.val = now ∧ Last6Fresh r6 s' ∧
      LongestPrefixRoute6 (r6.map toSpecRoute6) (addr6 (destination6 frame.bytes)) now (some gateway.bv) ∧
      StaticRouteSendReplay cfg q (redirOf s.ip.host) true (.send6 now req [frame] .sent) after ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s' after ∧
      redirOf s'.host = redirOf s.ip.host ∧
      (IpNativeStaticRoutes4Clean e4 r4 s.ip q.paths → IpNativeStaticRoutes4Clean e4 r4 s' after.paths) := by
  let dst := core.num.U128.from_be_bytes da
  have nonempty : r6 ≠ [] := by
    intro empty
    simp [empty, selectRoute6_nil] at chosen
  have clock : s.ip.host.now.val = callTime s.last_now :=
    ready.1 (.of_routes6 (by rwa [inv.routes6Take]))
  have timeEq : max (callTime s.last_now) s.ip.host.now.val = (callNow s.last_now).val := by
    rw [clock, Nat.max_self]
    exact (callNow_val s.last_now).symm
  have replay := ipNative_route6_wrap_replay inv ready aged source destination header lookup
    outSize written unfragmented
  dsimp only at replay ⊢
  rw [chosen, timeEq] at replay
  obtain ⟨s', outRun, length, drop, nowEq, fresh, _, send, after, redir, clean⟩ := replay
  let frame : StackBoundary.Frame := ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
  have frameDestination : destination6 frame.bytes = natBytes 16 dst.val := by
    rw [written.destination_eq, u128_from_be_bytes_wire]
  have frameRemote : direct6 (hostOf c e4 e6 g4 g6) (destination6 frame.bytes) = false := by
    simpa only [frame, written.destination_eq] using remote
  have clockHop := ipNative_route6_for_at_poll_clock inv ready lookup
  obtain ⟨headerHop, _, gatewayEq, headerNext, _, _, _, _, _, _⟩ :=
    ipNative_header6_now_at_poll_clock inv ready destination header
  rw [gatewayEq] at clockHop
  have headerGateway : hd.requested.next_hop = .V6 (core.num.U128.to_be_bytes gateway) :=
    headerNext.trans (Option.some.inj clockHop).symm
  have route := ipNative_static_route6_firstHop (frame := frame) inv ready chosen lookup
    frameDestination frameRemote (congrArg addrOf headerGateway)
  refine ⟨s', outRun, length, drop, nowEq, fresh, ?_, send, after, redir, clean⟩
  rw [frameDestination, addr6_natBytes]
  exact route.1

#print axioms ipNative_route6_wrap_replay
#print axioms ipNative_static_route6_wrap_replay

end StackGlue.Poll
