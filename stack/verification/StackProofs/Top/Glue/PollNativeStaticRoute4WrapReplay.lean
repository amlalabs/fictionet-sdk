import StackProofs.Top.Glue.PollNativeStaticRoute4Replay
import StackProofs.Top.Glue.PollNativeStaticRoutes4Clean

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Replay the native IPv4 wrap from its configured next-hop choice,
including an initializing IPv4 sender, and retain the persistent route view. -/
theorem ipNative_route4_wrap_replay_of_choice
    {s : StackDriven.IpState R MB} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} {rq : IpSend U32 Unit} {sa da : Array U8 4#usize} {gateway most : U32}
    {selected : Option U32}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (aged : q.aged = s.host.now.val)
    (source : rq.source = .V4 sa) (destination : rq.destination = .V4 da)
    (ttl : (rq.hop_limit.getD c.hop_limit).val ≠ 0)
    (sourceOk : SendSource4 c e4 r4 s.host.now rq (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))
    (destinationDefined : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 0)
    (destinationNotLoopback : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 127)
    (ready : IpEffect.Ready4 (ipMem R MB) s.host rq
      (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))
    (longest : LongestPrefixRoute4 (r4.map toSpecRoute4) (core.num.U32.from_be_bytes da).bv
      s.host.now.val (selected.map UScalar.bv))
    (choice : some gateway = senderHop4 c e4 r4 (redirOf s.host) s.host.now selected
      (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da) rq.tos)
    (limit : Host.payload_max4 (ipMem R MB) s.host (core.num.U32.from_be_bytes da) = ok most)
    (fits : rq.payload.val ≤ most.val)
    (now : U64) (out : Slice U8) (outSize : out.length = 20 + rq.payload.val) :
    let req := sendOf rq (wire (out.val.drop 20))
    let cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) selected none)
      (senderOf c e4 e6 r4 r6 s.host.now rq)
    ∃ s' out' dg,
      (ipLayer R MB).wrap s now rq out = ok (s', out') ∧
      out'.length = out.length ∧ out'.val.drop 20 = out.val.drop 20 ∧
      s'.host.now.val = max (callTime now) s.host.now.val ∧
      LongestPrefixRoute4 (r4.map toSpecRoute4) (addr4 req.destination) q.aged (selected.map UScalar.bv) ∧
      (let fr : StackBoundary.Frame :=
          ⟨addrOf (.V4 (core.num.U32.to_be_bytes gateway)), wire out'.val, rq.tos.val⟩
       let ev := Whole.Ev.send4 s'.host.now.val 0 req (.sent (natBytes 4 gateway.val) [dg]) [fr] .sent
       let after := { q with
         paths := persistentPathsAfterWrap4 q.paths (redirOf s.host) (redirOf s'.host)
         sent4 := q.sent4 ++ [(s'.host.now.val, cfg.mdl, dg)] }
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
  let src := core.num.U32.from_be_bytes sa
  let dst := core.num.U32.from_be_bytes da
  let req := sendOf rq (wire (out.val.drop 20))
  let cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) selected none)
      (senderOf c e4 e6 r4 r6 s.host.now rq)
  obtain ⟨entries, pmtuView, pmtuRead, pmtuFloor, pmtuTimes⟩ := inv.pmtu4
  obtain ⟨payload, payloadRun, payloadValue⟩ :=
    IpLayerPmtu.payload_max4_native (ipMem R MB) s.host entries pmtuView dst
  obtain rfl := Library.ok_inj (payloadRun.symm.trans limit)
  have payloadLink : payload.val ≤ c.mtu.val - 20 := by
    rw [payloadValue, inv.pmax.payload4]
    split <;> omega
  have mtu := (nativeConfigOk_mtu4_ge_68 inv.cfgOk).1
  have cacheLimit : q.pmtu4.limit c.mtu.val dst.bv = payload.val + 20 := by
    rw [← IpLayerPmtu.limit_estimates4, pmtuRead, aged, ← IpLayerPmtu.ipv4CacheAt_eq_N,
      IpLayerPmtu.ipv4CacheAt_limit, payloadValue, inv.pmax.payload4]
    by_cases holds : IpLayerPmtu.holds4 (IpLayerPmtu.pathSlot4 entries s.host.path_mtu_entries.1.val dst)
        dst s.host.now s.host.config.path_mtu_expiry_ms.1
    · have floor := IpLayerPmtu.pathSlot4_floor entries _ dst
        (fun row mem live => (pmtuFloor row mem live).1) holds.1
      simp only [holds, ↓reduceIte]
      omega
    · simp only [holds, ↓reduceIte]
      omega
  have keyEq : sendKey req = ⟨false, natBytes 4 src.val, natBytes 4 dst.val, rq.tos.val⟩ := by
    simp [req, sendKey, RfcFormIpReading.ipSendOf, source, destination,
      RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, src, dst, ← u32_from_be_bytes_wire]
  have dstEq : addr4 req.destination = dst.bv := by
    have bytes := congrArg PathKey.destination keyEq
    change req.destination = natBytes 4 dst.val at bytes
    rw [bytes, addr4_natBytes]
  have currentLimit : Whole.sendLimit4 cfg q.paths q.pmtu4 req = payload.val + 20 := by
    change Whole.sendLimit4 (hostOf c e4 e6 g4 g6) q.paths q.pmtu4 req = _
    unfold Whole.sendLimit4
    have discover : (hostOf c e4 e6 g4 g6).discover4 = false := rfl
    rw [discover, ite_eq_right (by decide), sendLimit_hostOf, keyEq, dstEq]
    exact cacheLimit
  have firstReq : FirstHop cfg (staticRoutePathView q.paths (redirOf s.host) false)
      (sendKey req) (natBytes 4 gateway.val) := keyEq ▸ (inv.sender_firstHop4 source destination longest _).mpr ⟨gateway, choice.symm, rfl⟩
  obtain ⟨host', out', dg, wrapped, lengthEq, dropEq, clock, effective, _, built,
    encodes, total, tos, unique, redirect, rebuild⟩ :=
    ipNativeEvolvedInv_wrap4_core inv pmtuView source destination ttl sourceOk
      destinationDefined destinationNotLoopback (fits.trans payloadLink) ready now out outSize
  let t := host'.now.val
  let keep := IpLayerPmtu.keep4At entries t s.host.config.path_mtu_expiry_ms.1
  have held : (q.pmtu4.keep keep).floorHeld (addr4 req.destination) =
      IpLayerPmtu.floorHeld4 entries s.host.path_mtu_entries.1.val dst
        (if callNow now > s.host.now then callNow now else s.host.now)
        s.host.config.path_mtu_expiry_ms.1 := by
    rw [dstEq]
    change (IpLayerPmtu.estimates4 (q.pmtu4.keep keep)).floorHeld dst.bv = _
    have advanced : q.aged ≤ t := by rw [aged, show t = _ from clock]; exact Nat.le_max_right _ _
    unfold keep
    rw [IpLayerPmtu.estimates4_keep, pmtuRead, ← IpLayerPmtu.ipv4CacheAtN_age advanced,
      show t = _ from effective, ← IpLayerPmtu.ipv4CacheAt_eq_N, IpLayerPmtu.ipv4CacheAt_floorHeld]
    rfl
  have builtAt : Ipv4Built cfg 0 req dg (floorHeld := (q.pmtu4.keep keep).floorHeld
      (addr4 req.destination)) := by
    rw [held]
    exact built
  have linkFit : out'.length ≤ cfg.mtu4 := by
    rw [lengthEq, outSize]
    change _ ≤ c.mtu.val
    omega
  let fr : StackBoundary.Frame :=
    ⟨addrOf (.V4 (core.num.U32.to_be_bytes gateway)), wire out'.val, rq.tos.val⟩
  have hands : HandsLink4 cfg (.sent (natBytes 4 gateway.val) [dg]) [fr] := by
    refine ⟨rfl, ?_⟩
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, forall_eq]
    exact ⟨(addrOf_v4 gateway).2, encodes, by simpa [fr, wire_length] using linkFit, tos.symm⟩
  have wireFits : dg.header.totalLength.toNat ≤ Whole.sendLimit4 cfg q.paths q.pmtu4 req := by
    rw [total, lengthEq, outSize, currentLimit]
    omega
  have branch : redirOf host' = redirOf s.host ∨
      ∃ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) ∧ redirOf host' = none := by
    rcases redirect with same | ⟨rs, rd, rt, rg, before, after, _, _⟩
    · exact Or.inl same
    · exact Or.inr ⟨rs, rd, rt, rg, before, after⟩
  obtain ⟨persistent, pmtu, _, _, _, _, _, _, replay⟩ :=
    staticRouteSendReplay_send4_of_redirect_branch inv.paths branch
      (fun i drop occupied => IpLayerPmtu.keep4At_dropped pmtuRead pmtuTimes i drop occupied)
      builtAt (fun h => by cases h) (Or.inl ⟨wireFits, rfl⟩) firstReq hands unique
  obtain ⟨_, _, _, _, _, routeProjection⟩ :=
    ipNativeEvolvedInv_wrap4_rebuild_of_redirect_branch inv.paths redirect rebuild
  refine ⟨{ s with host := host' }, out', dg, wrapped, lengthEq, dropEq, clock, ?_, ?_⟩
  · rw [aged, dstEq]
    exact longest
  · refine ⟨rebuild _ persistent pmtu, fun clean => clean.after_wrap4 branch, ?_⟩
    rcases routeProjection with ⟨sameRedirect, samePaths⟩ | ⟨rs, rd, rt, rg, before, cleared, quiet, _, pathsEq, gone, sendKeyKept⟩
    · refine ⟨congrArg (fun paths : HostPaths => paths.route (sendKey req)) samePaths, ?_⟩
      rcases replay with retained | ⟨_, _, _, _, before, cleared, _, _⟩
      · exact Or.inl retained
      · rw [before, cleared] at sameRedirect
        cases sameRedirect
    · have kept := keyEq ▸ sendKeyKept
      have noSame : redirOf host' ≠ redirOf s.host := by rw [before, cleared]; simp
      rcases replay with ⟨same, _⟩ | ⟨rs', rd', rt', rg', before', _, _, evicted⟩
      · exact False.elim (noSame same)
      · have sameFields := Option.some.inj (before'.symm.trans before)
        obtain ⟨rfl, rfl, rfl, rfl⟩ := by simpa only [Prod.mk.injEq] using sameFields
        exact ⟨kept, Or.inr ⟨_, _, _, _, before, cleared, quiet, pathsEq, gone, evicted⟩⟩

/-- Replay the actual IPv4 wrap through the provisional family cache using the
native table result. The chosen hop respects on-link, Redirect, static and
default priority. -/
theorem ipNative_route4_wrap_replay
    {s : StackDriven.IpState R MB} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} {rq : IpSend U32 Unit} {sa da : Array U8 4#usize} {gateway most : U32}
    {selected : Option U32}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (aged : q.aged = s.host.now.val)
    (source : rq.source = .V4 sa) (destination : rq.destination = .V4 da)
    (ttl : (rq.hop_limit.getD c.hop_limit).val ≠ 0)
    (sourceOk : e4.any (fun entry => entry.address == core.num.U32.from_be_bytes sa) = true)
    (sourceDefined : (core.num.U32.from_be_bytes sa).val / 2 ^ 24 ≠ 0)
    (destinationDefined : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 0)
    (destinationNotLoopback : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 127)
    (ready : IpEffect.Ready4 (ipMem R MB) s.host rq
      (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))
    (table : routes.lookup4 s.host.routes4.to_slice s.host.routes4_len
      (core.num.U32.from_be_bytes da) s.host.now = ok selected)
    (lookup : Host.next_hop4_for_at (ipMem R MB) s.host (core.num.U32.from_be_bytes sa)
      (core.num.U32.from_be_bytes da) rq.tos s.host.now = ok (some gateway))
    (limit : Host.payload_max4 (ipMem R MB) s.host (core.num.U32.from_be_bytes da) = ok most)
    (fits : rq.payload.val ≤ most.val)
    (now : U64) (out : Slice U8) (outSize : out.length = 20 + rq.payload.val) :
    let req := sendOf rq (wire (out.val.drop 20))
    let cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) selected none
    ∃ s' out' dg,
      (ipLayer R MB).wrap s now rq out = ok (s', out') ∧
      out'.length = out.length ∧ out'.val.drop 20 = out.val.drop 20 ∧
      s'.host.now.val = max (callTime now) s.host.now.val ∧
      LongestPrefixRoute4 (r4.map toSpecRoute4) (addr4 req.destination) q.aged (selected.map UScalar.bv) ∧
      (let fr : StackBoundary.Frame :=
          ⟨addrOf (.V4 (core.num.U32.to_be_bytes gateway)), wire out'.val, rq.tos.val⟩
       let ev := Whole.Ev.send4 s'.host.now.val 0 req (.sent (natBytes 4 gateway.val) [dg]) [fr] .sent
       let after := { q with
         paths := persistentPathsAfterWrap4 q.paths (redirOf s.host) (redirOf s'.host)
         sent4 := q.sent4 ++ [(s'.host.now.val, cfg.mdl, dg)] }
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
  obtain ⟨longest, choice⟩ := ipNative_next_hop4_at_exact_static_lookup inv table lookup
  have no : takenSender4 c e4 r4 s.host.now (core.num.U32.from_be_bytes sa) = false :=
    takenSender4_of_held sourceOk
  have far : takenDirect4 e4 (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da) = false := by
    have held : e4.any (fun cidr => decide (cidr.address = core.num.U32.from_be_bytes sa)) = true := by
      rw [← sourceOk]
      exact List.any_congr rfl fun e => by by_cases h : e.address = core.num.U32.from_be_bytes sa <;> simp [h]
    unfold takenDirect4; rw [held]; rfl
  rw [far, Bool.and_false, ← senderHop4_of_no (r4 := r4) (clock := s.host.now) no] at choice
  have nothing : senderOf c e4 e6 r4 r6 s.host.now rq = {} := by
    rw [senderOf_v4 source destination, senderAddress4_of_no no]
  have replay := ipNative_route4_wrap_replay_of_choice inv aged source destination ttl
    (Or.inr ⟨sourceDefined, .inl sourceOk⟩) destinationDefined destinationNotLoopback ready
    longest choice limit fits now out outSize
  rw [nothing, hostConfigTaking_none] at replay
  exact replay

/-- The actual native IPv4 wrap yields the exact provisional static send and
its identification history. The persistent route projection depends on the
actual Redirect transition and preserves the SEND key's existing lookup. -/
theorem ipNative_static_route4_wrap_replay
    {s : StackDriven.IpState R MB} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} {rq : IpSend U32 Unit} {sa da : Array U8 4#usize} {gateway most : U32}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (aged : q.aged = s.host.now.val)
    (source : rq.source = .V4 sa) (destination : rq.destination = .V4 da)
    (ttl : (rq.hop_limit.getD c.hop_limit).val ≠ 0)
    (sourceOk : e4.any (fun entry => entry.address == core.num.U32.from_be_bytes sa) = true)
    (sourceDefined : (core.num.U32.from_be_bytes sa).val / 2 ^ 24 ≠ 0)
    (destinationDefined : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 0)
    (destinationNotLoopback : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 127)
    (ready : IpEffect.Ready4 (ipMem R MB) s.host rq
      (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))
    (table : routes.lookup4 s.host.routes4.to_slice s.host.routes4_len
      (core.num.U32.from_be_bytes da) s.host.now = ok (some gateway))
    (lookup : Host.next_hop4_for_at (ipMem R MB) s.host (core.num.U32.from_be_bytes sa)
      (core.num.U32.from_be_bytes da) rq.tos s.host.now = ok (some gateway))
    (limit : Host.payload_max4 (ipMem R MB) s.host (core.num.U32.from_be_bytes da) = ok most)
    (fits : rq.payload.val ≤ most.val)
    (now : U64) (out : Slice U8) (outSize : out.length = 20 + rq.payload.val) :
    let req := sendOf rq (wire (out.val.drop 20))
    let cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) (some gateway) none
    ∃ s' out' dg,
      (ipLayer R MB).wrap s now rq out = ok (s', out') ∧
      out'.length = out.length ∧ out'.val.drop 20 = out.val.drop 20 ∧
      s'.host.now.val = max (callTime now) s.host.now.val ∧
      LongestPrefixRoute4 (r4.map toSpecRoute4) (addr4 req.destination) q.aged (some gateway.bv) ∧
      (let fr : StackBoundary.Frame :=
          ⟨addrOf (.V4 (core.num.U32.to_be_bytes gateway)), wire out'.val, rq.tos.val⟩
       let ev := Whole.Ev.send4 s'.host.now.val 0 req (.sent (natBytes 4 gateway.val) [dg]) [fr] .sent
       let after := { q with
         paths := persistentPathsAfterWrap4 q.paths (redirOf s.host) (redirOf s'.host)
         sent4 := q.sent4 ++ [(s'.host.now.val, cfg.mdl, dg)] }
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
  obtain ⟨longest, _⟩ := ipNative_next_hop4_at_exact_static_lookup inv table lookup
  obtain ⟨s', out', dg, wrapped, length, payload, clock, _, replay⟩ :=
    ipNative_route4_wrap_replay inv aged source destination ttl sourceOk sourceDefined
      destinationDefined destinationNotLoopback ready table lookup limit fits now out outSize
  refine ⟨s', out', dg, wrapped, length, payload, clock, ?_, replay⟩
  have dstEq : addr4 (sendOf rq (wire (out.val.drop 20))).destination = (core.num.U32.from_be_bytes da).bv := by
    simp only [RfcFormIpReading.ipSendOf, destination, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire]
    rw [← u32_from_be_bytes_wire da, addr4_natBytes]
  rw [dstEq, aged]
  exact longest

#print axioms ipNative_route4_wrap_replay_of_choice
#print axioms ipNative_route4_wrap_replay
#print axioms ipNative_static_route4_wrap_replay

end StackGlue.Poll
