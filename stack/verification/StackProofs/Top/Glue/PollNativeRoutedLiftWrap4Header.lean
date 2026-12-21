import StackProofs.Top.Glue.PollNativeRoutedLiftWrap4HeaderReplay
import StackProofs.Top.Glue.PollNativeRoutedLiftWrap4
import StackProofs.Top.Glue.PollNativeRoute4WrapStep

/-! The actual IPv4 wrap after an accepted header, as one routed native send. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The actual IPv4 wrap after an accepted header gives one typed selected-route
event. The route is the one the header chose at its own clock, the Redirect is
kept or cleared as native does, and every other native field is read back. -/
theorem ipNativeRoutedInv_wrap4_of_header
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize} {hd : layer.Header (Frame U32)}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (aged : st.q.aged = s.host.now.val)
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (anyIp : st.anyIp = c.any_ip) (addressed : st.addrs4 = e4) (rows : st.routes4 = r4)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd))
    (now : U64) (out : Slice U8) (outSize : out.length = hd.requested.bytes.val) :
    ∃ (selected : Option U32) (s' : StackDriven.IpState R MB) (out' : Slice U8)
      (dg : Ipv4Datagram) (evicted : Bool),
      let req := sendOf rq (wire (out.val.drop hd.len.val))
      let frame : StackBoundary.Frame := ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
      let after : Whole.State := { st.q with
        paths := persistentPathsAfterWrap4 st.q.paths (redirOf s.host) (redirOf s'.host)
        sent4 := st.q.sent4 ++ [(s'.host.now.val, (hostOf c e4 e6 g4 g6).mdl, dg)] }
      let ev : IpNativeRoutedEv := .evolved (.routedWrap4
        (.send4 s'.host.now.val 0 req (.sent frame.nextHop [dg]) [frame] .sent)
        st.q.aged (senderOf c e4 e6 r4 r6 s.host.now rq) selected (redirOf s.host) evicted)
      (ipLayer R MB).wrap s now rq out = ok (s', out') ∧
      out'.length = out.length ∧ out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
      s'.host.now.val = max (callTime now) s.host.now.val ∧
      NativeWrap4Selected c e4 r4 (redirOf s.host) rq hd s.host.now selected ∧
      LongestPrefixRoute4 (r4.map toSpecRoute4) (addr4 req.destination) st.q.aged (selected.map UScalar.bv) ∧
      Ipv4Encodes dg frame.bytes ∧
      Ipv4IdentificationUniqueEach after.sent4 ∧
      IpWrapFieldsPreserved s s' now ∧
      s'.host.last6 = s.host.last6 ∧ s'.host.last6_until = s.host.last6_until ∧
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s' after ∧
      (r4 = [] ∨ NoStaleRoute4 (redirOf s'.host) after.paths) ∧
      (IpNativeStaticRoutes6Clean r6 st.q.paths → IpNativeStaticRoutes6Clean r6 after.paths) ∧
      ((evicted = false ∧ redirOf s'.host = redirOf s.host ∧ after.paths = st.q.paths) ∨
        (evicted = true ∧ ∃ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) ∧
          redirOf s'.host = none ∧ st.q.owed = [] ∧
          after.paths = redirectEvictedPaths st.q.paths rs rd rt ∧
          after.paths.route (redirectPathKey rs rd rt) = none)) ∧
      IpNativeRoutedStep c₀ st ev { st with q := after } := by
  obtain ⟨_, post⟩ := ipNativeRoutedInv_header_v4 inv aged destination
  obtain ⟨_, _, _, bytes, traffic, answered, _, _⟩ :=
    post.now hd (Library.ok_inj (post.header_eq.symm.trans header))
  simp only [destination] at answered
  obtain ⟨sa, _, source, len, _, _⟩ := answered
  obtain ⟨ttl, sourceOk, dstDefined, dstNotLoopback, ready, ⟨most, limit, fits⟩, selected, choice⟩ :=
    ipNativeRouted_header4_now inv source destination header
  have choice' := choice
  obtain ⟨sa', da', hop, source', destination', ordered, native, nextHop⟩ := choice
  cases addresses.Address.V4.inj (source'.symm.trans source)
  cases addresses.Address.V4.inj (destination'.symm.trans destination)
  set src := core.num.U32.from_be_bytes sa
  set dst := core.num.U32.from_be_bytes da
  have length : hd.len.val = 20 := by rw [len]; rfl
  have longest := ordered.toLongestPrefixRoute4
  have taking : ∃ clock : U64, clock.val = st.q.aged ∧
      st.Taking c₀ clock (senderOf c e4 e6 r4 r6 s.host.now rq) none := by
    rw [senderOf_v4 source destination]
    exact ⟨s.host.now, aged.symm, senderAddress4_taking anyIp addressed rows host⟩
  have first : FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) selected none)
      (senderOf c e4 e6 r4 r6 s.host.now rq))
      (staticRoutePathView st.q.paths (redirOf s.host) false)
      ⟨false, natBytes 4 src.val, natBytes 4 dst.val, rq.tos.val⟩ (natBytes 4 hop.val) :=
    (inv.sender_firstHop4 source destination longest _).mpr ⟨hop, native, rfl⟩
  obtain ⟨host', out', dg, q', wrap, outLen, suffix, clock, rfl, inv', branch⟩ :=
    ipNativeRoutedInv_wrap4_static_replay_rebuild inv aged source destination ttl sourceOk dstDefined
      dstNotLoopback limit fits ready now out (by rw [outSize, bytes, length]) first
  let req := sendOf rq (wire (out.val.drop 20))
  have dstEq : addr4 req.destination = dst.bv := by
    simp only [req, RfcFormIpReading.ipSendOf, destination, RfcFormIpReading.ipAddrOf,
      IpLayerSend.ipWire_eq_wire]
    rw [← u32_from_be_bytes_wire da, addr4_natBytes]
  have longest' : LongestPrefixRoute4 (r4.map toSpecRoute4) (addr4 req.destination) st.q.aged
      (selected.map UScalar.bv) := by rw [dstEq, aged]; exact longest
  have keyEq : sendKey req = ⟨false, natBytes 4 src.val, natBytes 4 dst.val, rq.tos.val⟩ := by
    simp [req, sendKey, RfcFormIpReading.ipSendOf, source, destination,
      RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, src, dst, ← u32_from_be_bytes_wire]
  have cfgEq : hostConfigWithStatic (st.hostConfig c₀) selected none =
      hostConfigWithStatic (hostOf c e4 e6 g4 g6) selected none := by rw [host]
  have mdlEq : (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) selected none)
      (senderOf c e4 e6 r4 r6 s.host.now rq)).mdl = (hostOf c e4 e6 g4 g6).mdl := rfl
  have bound := fun rs rd rt rg redirect => (inv.paths.inForce rs rd rt rg redirect)
  have encodes : Ipv4Encodes dg (wire out'.val) := by
    rcases branch with ⟨_, _, _, step, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, step, _⟩ <;>
    · obtain ⟨_, facts⟩ := Whole.step_send4_facts step
      exact (facts.hands_link.2 (dg, _) (List.mem_singleton.mpr rfl)).2.1
  have last6 := ip_wrap4_keeps_last6 source destination wrap
  rcases branch with ⟨same, paths, replay⟩ |
      ⟨rs, rd, rt, rg, was, gone, quiet, _, paths, cleared, sendKept, replay⟩
  · have step := ipNativeEvolvedStep_routedWrap4_of_replay (c₀ := c₀) taking
      (rows.symm ▸ longest') bound (by rw [cfgEq]; exact replay)
    refine ⟨selected, { s with host := host' }, out', dg, false, wrap, outLen,
      by simpa only [length] using suffix, clock, choice', by simpa only [length] using longest',
      encodes, inv'.sent4Ids.unique, ip_wrap_fields_preserved wrap, last6.1, last6.2, inv',
      noStale.imp id fun fresh => ?_, persistentPathsAfterWrap4_clean6, Or.inl ⟨rfl, same, paths⟩, ?_⟩
    · rw [paths, same]; exact fresh
    · exact ⟨by simpa only [length, nextHop, (addrOf_v4 hop).2, traffic, mdlEq] using step, IpEvolvedEv.noEnd4 rfl⟩
  · have step := ipNativeEvolvedStep_routedWrap4_of_replay_evict (c₀ := c₀) taking
      (rows.symm ▸ longest') (bound rs rd rt rg was) quiet (by rw [cfgEq]; exact replay) cleared
      (by rw [keyEq]; exact sendKept)
    refine ⟨selected, { s with host := host' }, out', dg, true, wrap, outLen,
      by simpa only [length] using suffix, clock, choice', by simpa only [length] using longest',
      encodes, inv'.sent4Ids.unique, ip_wrap_fields_preserved wrap, last6.1, last6.2, inv',
      noStale.imp id fun fresh => ?_, persistentPathsAfterWrap4_clean6,
      Or.inr ⟨rfl, rs, rd, rt, rg, was, gone, quiet, paths, cleared⟩, ?_⟩
    · rw [paths, gone]; exact noStaleRoute4_redirectEvictedPaths (was ▸ fresh)
    · exact ⟨by simpa only [length, nextHop, (addrOf_v4 hop).2, traffic, was, mdlEq] using step, IpEvolvedEv.noEnd4 rfl⟩

#print axioms ipNativeRoutedInv_wrap4_of_header

end StackGlue.Poll
