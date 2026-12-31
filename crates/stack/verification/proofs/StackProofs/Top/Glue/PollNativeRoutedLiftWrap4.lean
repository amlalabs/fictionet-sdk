import StackProofs.Top.Glue.PollNativeRoutedLiftOps
import StackProofs.Top.Glue.PollEntryIpNativeHeaderV6
import StackProofs.Top.Glue.PollNativeLowerQuietCache
import StackProofs.Top.Glue.PollStaticRouteSendReplay
import IpLayer.Top.HeaderMost

/-! Lifted IPv4 `Ip.wrap`, lookup, clock, `Later`, and static-route send-replay
theorems on `IpNativeRoutedInv`:
1. `IpNativeRoutedInv` lookup, `payload_max6_at`, `set_now_monotone`, and
   `Sending.Later` helpers;
2. `ipNativeEvolvedInv_wrap4_exact` and `ipNativeEvolvedInv_wrap4_core` over
   arbitrary live static routes `r4`/`r6` and arbitrary `c.gateway4` (including
   `0#u32` and broadcast defaults);
3. `ipNativeRoutedInv_wrap4_written`, what is written whatever the first hop, and
   `ipNativeRoutedInv_wrap4_static_replay_rebuild`, preserving `IpNativeRoutedInv`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedLiftWrap4

variable {im : IpMemory}

/-- What `Ip.wrap` wrote for the IPv4 send `rq`, with IP at `host` after it: the datagram `dg` on the octets `out'`. Of the first
hop it says nothing. -/
structure Wrote4 (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128) (s : StackDriven.IpState im) (q : Whole.State) (rq : IpSend U32 Unit) (now : U64)
    (out out' : Slice U8) (host : StackDifftest.StackHost im) (dg : Ipv4Datagram) : Prop where
  length : out'.length = out.length
  payload : out'.val.drop 20 = out.val.drop 20
  clock : host.now.val = max (Machines.callTime now) s.host.now.val
  /-- The datagram is one the host may send, by the path limits it has not forgotten. -/
  built : ∃ keep, (∀ i, keep i = false → (q.pmtu4.entry i).isSome = true →
      Ipv4PmtuIncreaseAllowed host.now.val (q.pmtu4.tooBigAt i) none) ∧
    Ipv4Built (sendHost c e4 e6 g4 g6 r4 r6 s.host.now rq) 0 (sendOf rq (wire (out.val.drop 20))) dg
      (floorHeld := (q.pmtu4.keep keep).floorHeld (addr4 (RfcFormIpReading.ipAddrOf rq.destination)))
  total : dg.header.totalLength.toNat = 20 + rq.payload.val
  hands : ∀ {cfg : HostConfig} (hop), 20 + rq.payload.val ≤ cfg.mtu4 →
    HandsLink4 cfg (.sent hop [dg]) [⟨hop, wire out'.val, rq.tos.val⟩]
  ids : ∀ req hop frame, IpLayerId4.IdsStep c q (IpLayerId4.hostIds s.host)
    (.send4 host.now.val 0 req (.sent hop [dg]) [frame] .sent)
    { q with sent4 := q.sent4 ++ [(host.now.val, (hostOf c e4 e6 g4 g6).mdl, dg)] } (IpLayerId4.hostIds host)
  redirect : redirOf host = redirOf s.host
  inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host }
    { q with sent4 := q.sent4 ++ [(host.now.val, (hostOf c e4 e6 g4 g6).mdl, dg)] }

variable {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {s : StackDriven.IpState im} {q : Whole.State} {rq : IpSend U32 Unit}
  {sa da : Array U8 4#usize} {most4 : U32}

/-- **An IPv4 send whose addresses and hop limit are allowed is written**, whatever its first hop, when IPv4 has datagrams of its
length. -/
theorem ipNativeRoutedInv_wrap4_written (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) (aged : q.aged = s.host.now.val)
    (hsrc_eq : rq.source = .V4 sa) (hdst_eq : rq.destination = .V4 da)
    (httl_nz : (rq.hop_limit.getD c.hop_limit).val ≠ 0)
    (hsrc_ok : SendSource4 c e4 r4 s.host.now rq (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))
    (hdst0 : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 0)
    (hdst_nlb : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 127) (hle_pay : rq.payload.val ≤ 65515)
    (now : U64) (out : Slice U8) (hout_val : out.length = 20 + rq.payload.val) :
    ∃ host out' dg, (ipLayer im).wrap s now rq out = ok ({ s with host }, out') ∧
      Wrote4 c e4 e6 r4 r6 g4 g6 s q rq now out out' host dg := by
  set dst32 := core.num.U32.from_be_bytes da
  obtain ⟨entries, pmtuView, pmtuRead, pmtuFloor, pmtuTimes⟩ := hinv.pmtu4
  obtain ⟨host_new, out', dg, hwrap, hlen, hdrop, hnow_new, hnow_eff, _, hbuilt,
      henc, htot, htos, hids, hredir_n, hmkInv⟩ :=
    ipNativeEvolvedInv_wrap4_core hinv pmtuView hsrc_eq hdst_eq httl_nz hsrc_ok hdst0 hdst_nlb
      hle_pay now out hout_val
  let keep4 := IpLayerPmtu.keep4At entries host_new.now.val s.host.config.path_mtu_expiry_ms.1
  let eff := if callNow now > s.host.now then callNow now else s.host.now
  have hlater : s.host.now.val ≤ host_new.now.val := by rw [hnow_new]; exact Nat.le_max_right _ _
  have hdst : addr4 (RfcFormIpReading.ipAddrOf rq.destination) = dst32.bv := by
    simp only [hdst_eq, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire]
    rw [← u32_from_be_bytes_wire da, addr4_natBytes]
  have hheld : (q.pmtu4.keep keep4).floorHeld (addr4 (RfcFormIpReading.ipAddrOf rq.destination)) =
      IpLayerPmtu.floorHeld4 entries s.host.path_mtu_entries.1.val dst32 eff s.host.config.path_mtu_expiry_ms.1 := by
    rw [hdst]
    change (IpLayerPmtu.estimates4 (q.pmtu4.keep keep4)).floorHeld dst32.bv = _
    unfold keep4
    rw [IpLayerPmtu.estimates4_keep, pmtuRead, ← IpLayerPmtu.ipv4CacheAtN_age (aged.le.trans hlater),
      hnow_eff, ← IpLayerPmtu.ipv4CacheAt_eq_N, IpLayerPmtu.ipv4CacheAt_floorHeld]; rfl
  exact ⟨host_new, out', dg, hwrap, {
    length := hlen
    payload := hdrop
    clock := hnow_new
    built := ⟨keep4, fun i drop occupied => IpLayerPmtu.keep4At_dropped pmtuRead pmtuTimes i drop occupied, by
      rw [hheld]; exact hbuilt⟩
    total := htot.trans (hlen.trans hout_val)
    hands := fun hop fits => by
      refine ⟨rfl, fun _ inside => ?_⟩
      obtain rfl := List.mem_singleton.mp inside
      exact ⟨rfl, henc, by rw [wire_length]; exact (hlen.trans hout_val).trans_le fits, htos.symm⟩
    ids := hids
    redirect := hredir_n
    inv := hmkInv q.paths hinv.paths rfl }⟩

/-- The send, with a first hop on the link that a static route names, is one event of the rules, and the invariant stays. -/
theorem ipNativeRoutedInv_wrap4_static_replay_rebuild {sg4 : Option U32} {hop : List UInt8}
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) (aged : q.aged = s.host.now.val)
    (hsrc_eq : rq.source = .V4 sa) (hdst_eq : rq.destination = .V4 da)
    (httl_nz : (rq.hop_limit.getD c.hop_limit).val ≠ 0)
    (hsrc_ok : SendSource4 c e4 r4 s.host.now rq (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))
    (hdst0 : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 0)
    (hdst_nlb : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 127)
    (hmost4_cap : Host.payload_max4 (ipMem im) s.host (core.num.U32.from_be_bytes da) = ok most4)
    (hle_pay : rq.payload.val ≤ most4.val)
    (now : U64) (out : Slice U8) (hout_val : out.length = 20 + rq.payload.val)
    (hfirst : FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none)
        (senderOf c e4 e6 r4 r6 s.host.now rq))
      (staticRoutePathView q.paths (redirOf s.host) false)
      ⟨false, natBytes 4 (core.num.U32.from_be_bytes sa).val,
        natBytes 4 (core.num.U32.from_be_bytes da).val, rq.tos.val⟩ hop) :
    let cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) (senderOf c e4 e6 r4 r6 s.host.now rq)
    ∃ host_new out' dg q',
      let fr : StackBoundary.Frame := ⟨hop, wire out'.val, rq.tos.val⟩
      let ev : Whole.Ev := .send4 host_new.now.val 0
        (sendOf rq (wire (out.val.drop 20))) (.sent hop [dg]) [fr] .sent
      (ipLayer im).wrap s now rq out = ok ({ s with host := host_new }, out') ∧
      out'.length = out.length ∧ out'.val.drop 20 = out.val.drop 20 ∧
      host_new.now.val = max (Machines.callTime now) s.host.now.val ∧
      q' = { q with sent4 := q.sent4 ++ [(host_new.now.val, cfg.mdl, dg)] } ∧
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host_new } q' ∧
      redirOf host_new = redirOf s.host ∧
      IpLayerId4.IdsStep c q (IpLayerId4.hostIds s.host) ev q' (IpLayerId4.hostIds host_new) ∧
      StaticRouteSendReplay4 cfg q (redirOf s.host) ev q' := by
  intro cfg
  obtain ⟨_, again, limit⟩ := hinv.routed.payload_limit4 aged (destination := core.num.U32.from_be_bytes da)
  cases Library.ok_inj (again.symm.trans hmost4_cap)
  have wide := nativeConfigOk_mtu4_ge_68 hinv.cfgOk
  have less := IpLayerPmtu.payload_max4_le hmost4_cap
  rw [hinv.pmax.payload4] at less
  obtain ⟨host, out', dg, run, wrote⟩ :=
    ipNativeRoutedInv_wrap4_written hinv aged hsrc_eq hdst_eq httl_nz hsrc_ok hdst0 hdst_nlb (by omega) now out hout_val
  obtain ⟨keep, mayForget, built⟩ := wrote.built
  have key : sendKey (sendOf rq (wire (out.val.drop 20))) = ⟨false, natBytes 4 (core.num.U32.from_be_bytes sa).val,
      natBytes 4 (core.num.U32.from_be_bytes da).val, rq.tos.val⟩ := by
    simp [sendKey, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
      RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, ← u32_from_be_bytes_wire]
  have fits : dg.header.totalLength.toNat ≤ Whole.sendLimit4 cfg q.paths q.pmtu4 (sendOf rq (wire (out.val.drop 20))) := by
    have link : q.paths.sendLimit cfg (sendKey (sendOf rq (wire (out.val.drop 20)))) = c.mtu.val := by
      rw [key]; exact (sendLimit_hostOf c e4 e6 g4 g6 _ _).trans (ite_eq_right (by simp))
    unfold Whole.sendLimit4
    rw [show cfg.discover4 = false from rfl, ite_eq_right (by decide), link, wrote.total]
    simp only [RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire]
    rw [← u32_from_be_bytes_wire da, addr4_natBytes, ← limit]
    omega
  obtain ⟨replay, _⟩ :=
    staticRouteSendReplay_send4 (cfg := cfg) (wire := [dg]) hinv.paths mayForget built
      (fun h => by simp [cfg, hostConfigTaking, hostConfigWithStatic, hostOf, RfcFormIpReading.ipHostOf] at h)
      (Or.inl ⟨fits, rfl⟩) (key.symm ▸ hfirst) (wrote.hands hop (by change _ ≤ c.mtu.val; omega)) (hostOf_mdl_pos c e4 e6 g4 g6)
  exact ⟨host, out', dg, _, run, wrote.length, wrote.payload, wrote.clock, rfl, wrote.inv, wrote.redirect, wrote.ids _ _ _, replay⟩

end RoutedLiftWrap4

#print axioms ipNativeRoutedInv_wrap4_written
#print axioms ipNativeRoutedInv_wrap4_static_replay_rebuild

end StackGlue.Poll
