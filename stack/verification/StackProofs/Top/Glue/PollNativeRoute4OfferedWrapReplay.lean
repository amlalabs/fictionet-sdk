import StackProofs.Top.Glue.PollEntryIpNativeHeaderRefusalsAux
import StackProofs.Top.Glue.PollNativeStaticRoute4WrapReplay

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host Machines
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem header4_now_ready_and_fits
    {s : StackDriven.IpState R MB} {rq : IpSend U32 Unit} {src dst : U32}
    {address : Option addresses.Address} {hd : layer.Header (fictionet_interface_packets.Frame U32)}
    (header : Host.header4 (ipMem R MB) s.host rq src dst address = ok (.Now hd)) :
    IpEffect.Ready4 (ipMem R MB) s.host rq src dst ∧
      ∃ most, Host.payload_max4 (ipMem R MB) s.host dst = ok most ∧ rq.payload.val ≤ most.val := by
  refine ⟨IpEffect.header4_ready (ipMem R MB) header, ?_⟩
  unfold fictionet_layer_ip.Host.header4 at header
  obtain ⟨most, limit, tail⟩ := CodecMeaning.bind_eq_ok header
  obtain ⟨answer, offered, tail⟩ := CodecMeaning.bind_eq_ok tail
  cases answer with
  | Now offer =>
    have run := (IpEffect.header_to_effect rq v4.HEADER most address (.Now offer)).mp offered
    cases run with
    | now within _ _ => exact ⟨most, limit, by scalar_tac⟩
  | Later => simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, ok.injEq, reduceCtorEq] at tail
  | Never _ => simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, ok.injEq, reduceCtorEq] at tail

private theorem header_for_now_ready_and_fits4
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {sa da : Array U8 4#usize}
    {hd : layer.Header (fictionet_interface_packets.Frame U32)}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (source : rq.source = .V4 sa) (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd)) :
    let src := core.num.U32.from_be_bytes sa
    let dst := core.num.U32.from_be_bytes da
    IpEffect.Ready4 (ipMem R MB) s.host rq src dst ∧
      ∃ most, Host.payload_max4 (ipMem R MB) s.host dst = ok most ∧ rq.payload.val ≤ most.val := by
  let src := core.num.U32.from_be_bytes sa
  let dst := core.num.U32.from_be_bytes da
  have routed {top : U32} (run : IpEffect.Route4 (ipMem R MB) s.host rq top src dst (.Now hd)) :
      IpEffect.Ready4 (ipMem R MB) s.host rq src dst ∧
        ∃ most, Host.payload_max4 (ipMem R MB) s.host dst = ok most ∧ rq.payload.val ≤ most.val := by
    cases run with
    | routed _ _ _ _ _ run => exact header4_now_ready_and_fits run
  have run := (IpEffect.header_for_effect (ipMem R MB) s.host rq (.Now hd)).mp header
  cases run with
  | unspecified dest src _ _ _ _ run | held dest src _ _ _ _ run =>
    cases addresses.Address.V4.inj (dest.symm.trans destination)
    cases addresses.Address.V4.inj (src.symm.trans source)
    exact routed run
  | anyIp dest src _ _ _ _ ours _ =>
    cases addresses.Address.V4.inj (dest.symm.trans destination)
    cases addresses.Address.V4.inj (src.symm.trans source)
    have disabled := IpLayerAnyIpOff.any_ip_ours4_off (ipMem R MB) s.host
      (core.num.U32.from_be_bytes sa) (by rw [inv.cfgEq]; exact inv.anyIpOff)
    cases Library.ok_inj (ours.symm.trans disabled)
  | v6 dest _ _ | v6Refused dest _ => rw [destination] at dest; cases dest

/-- The actual IPv4 offer supplies the next hop, payload bounds, and wrap
readiness for replay with the same frame and persistent send history. -/
theorem ipNative_route4_wrap_of_offered_header
    {s : StackDriven.IpState R MB} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} {rq : IpSend U32 Unit} {da : Array U8 4#usize}
    {hd : layer.Header (fictionet_interface_packets.Frame U32)}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (aged : q.aged = s.host.now.val)
    (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd))
    (now : U64) (out : Slice U8) (size : out.length = hd.requested.bytes.val) :
    let req := sendOf rq (wire (out.val.drop hd.len.val))
    ∃ selected : Option U32, ∃ s' out' dg,
      let cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) selected none
      (ipLayer R MB).wrap s now rq out = ok (s', out') ∧
      out'.length = out.length ∧
      (wire out'.val).length = hd.requested.bytes.val ∧
      out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
      s'.host.now.val = max (callTime now) s.host.now.val ∧
      LongestPrefixRoute4 (r4.map toSpecRoute4) (addr4 req.destination) q.aged (selected.map UScalar.bv) ∧
      (let fr : StackBoundary.Frame :=
          ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
       let ev := Whole.Ev.send4 s'.host.now.val 0 req (.sent fr.nextHop [dg]) [fr] .sent
       let after := { q with
         paths := persistentPathsAfterWrap4 q.paths (redirOf s.host) (redirOf s'.host)
         sent4 := q.sent4 ++ [(s'.host.now.val, dg)] }
       IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s' after ∧
       (IpNativeStaticRoutes4Clean e4 r4 s q.paths → IpNativeStaticRoutes4Clean e4 r4 s' after.paths) ∧
       after.paths.route (sendKey req) = q.paths.route (sendKey req) ∧
       ((redirOf s'.host = redirOf s.host ∧ after.paths = q.paths ∧
           StaticRouteSendReplay cfg q (redirOf s.host) false ev after) ∨
         (∃ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) ∧
           redirOf s'.host = none ∧ q.owed = [] ∧
           after.paths = redirectEvictedPaths q.paths rs rd rt ∧
           after.paths.route (redirectPathKey rs rd rt) = none ∧
           StaticRouteSendReplayEvict cfg q rs rd rt rg ev after))) := by
  obtain ⟨answer, post⟩ := ipNativeEvolvedInv_header_v4 inv aged destination
  have same := Library.ok_inj (post.header_eq.symm.trans header)
  obtain ⟨_, _, _, bytes, traffic, offered, _, _⟩ := post.now hd same
  simp only [destination] at offered
  obtain ⟨sa, hop, source, len, nextHop, configured⟩ := offered
  obtain ⟨selected, longest, choice⟩ := configured
  have routeRows : r4.map toSpecRoute4 = staticRoutes4Of r4 := rfl
  rw [← routeRows] at longest
  obtain ⟨ttl, sourceOk, destinationDefined, destinationNotLoopback⟩ :=
    ipNative_header_v4_arguments inv destination source header (by intro absurd; cases absurd)
  obtain ⟨ready, most, limit, fits⟩ := header_for_now_ready_and_fits4 inv source destination header
  have length : hd.len.val = 20 := by rw [len]; rfl
  have bufferSize : out.length = 20 + rq.payload.val := by rw [size, bytes, length]
  obtain ⟨s', out', dg, wrap, outLen, payload, clock, longest, replay⟩ :=
    ipNative_route4_wrap_replay_of_choice inv aged source destination ttl sourceOk destinationDefined
      destinationNotLoopback ready longest choice limit fits now out bufferSize
  refine ⟨selected, s', out', dg, wrap, outLen, ?_, ?_, clock, ?_, ?_⟩
  · rw [wire_length]
    exact outLen.trans size
  · rw [length]
    exact payload
  · rw [length]
    exact longest
  · simpa only [length, nextHop, (addrOf_v4 hop).2, traffic] using replay

#print axioms ipNative_route4_wrap_of_offered_header

end StackGlue.Poll
