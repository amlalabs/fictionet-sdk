import StackProofs.Top.Glue.PollEntryIpNativeHeaderWrap
import StackProofs.Top.Glue.PollEntryIpNativeRouted
import IpLayer.Lemmas.Send.HeaderSpecV4
import IpLayer.Lemmas.Id4.Sends

/-! Helper lemmas for native `68..65535` IPv4 header admission, IPv4
identification history, and `IpNativeEvolvedInv`-preserving `Ip.wrap` core. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeHeaderV4Aux

variable {im : IpMemory}

/-- Core IPv4 `Ip.wrap` step on `IpNativeEvolvedInv` for every length that IPv4 allows, returning
the wrapped host, datagram, what it does to the counters of Identifications, the kept Redirect, and
parametric `IpNativeEvolvedInv` rebuild for any compatible `paths_fin`. -/
theorem ipNativeEvolvedInv_wrap4_core
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    {rq : IpSend U32 Unit} {sa da : Array U8 4#usize} {entries : Slice PathMtu4}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (pmtuView : IpLayerPmtu.Pmtu4View (ipMem im) s.host entries)
    (hsrc_eq : rq.source = .V4 sa) (hdst_eq : rq.destination = .V4 da)
    (httl_nz : (rq.hop_limit.getD c.hop_limit).val ≠ 0)
    (hsrc_ok : SendSource4 c e4 r4 s.host.now rq (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))
    (hdst0 : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 0)
    (hdst_nlb : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 127)
    (hle_pay : rq.payload.val ≤ 65515)
    (now : U64) (out : Slice U8) (hout_val : out.length = 20 + rq.payload.val) :
    let dst32 := core.num.U32.from_be_bytes da
    let eff := if callNow now > s.host.now then callNow now else s.host.now
    let floorHeld := IpLayerPmtu.floorHeld4 entries s.host.path_mtu_entries.1.val
      dst32 eff s.host.config.path_mtu_expiry_ms.1
    ∃ host_new out' dg,
      (ipLayer im).wrap s now rq out = ok ({ s with host := host_new }, out') ∧
      out'.length = out.length ∧
      out'.val.drop 20 = out.val.drop 20 ∧
      host_new.now.val = max (Machines.callTime now) s.host.now.val ∧
      host_new.now.val = eff.val ∧
      host_new.icmp = s.host.icmp ∧
      Ipv4Built (sendHost c e4 e6 g4 g6 r4 r6 s.host.now rq) 0 (sendOf rq (wire (out.val.drop 20))) dg (floorHeld := floorHeld) ∧
      Ipv4Encodes dg (wire out'.val) ∧
      dg.header.totalLength.toNat = out'.length ∧
      dg.header.tos.toNat = rq.tos.val ∧
      (∀ req hop fr, IpLayerId4.IdsStep c q (IpLayerId4.hostIds s.host)
        (.send4 host_new.now.val 0 req (.sent hop [dg]) [fr] .sent)
        { q with sent4 := q.sent4 ++ [(host_new.now.val, (hostOf c e4 e6 g4 g6).mdl, dg)] } (IpLayerId4.hostIds host_new)) ∧
      redirOf host_new = redirOf s.host ∧
      (∀ paths_fin, RoutedPaths c (redirOf s.host) s.host.redirect4_router paths_fin → paths_fin.paths = q.paths.paths →
        IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := host_new }
          { q with paths := paths_fin, sent4 := q.sent4 ++ [(host_new.now.val, (hostOf c e4 e6 g4 g6).mdl, dg)] }) := by
  dsimp only
  set src32 := core.num.U32.from_be_bytes sa
  set dst32 := core.num.U32.from_be_bytes da
  have hcfg := hinv.cfgEq
  obtain ⟨hmtu_lo, hmtu_hi⟩ := nativeConfigOk_mtu4_ge_68 hinv.cfgOk
  obtain ⟨life, duration, bounded⟩ := identification_lifetime_spec (ipMem im) s.host
  let eff := if callNow now > s.host.now then callNow now else s.host.now
  let floorHeld := IpLayerPmtu.floorHeld4 entries s.host.path_mtu_entries.1.val
    dst32 eff s.host.config.path_mtu_expiry_ms.1
  have heff_val : eff.val = max (Machines.callTime now) s.host.now.val := by
    simpa [eff, Machines.callTime] using ipEff_val now s.host.now
  have hlater : s.host.now.val ≤ eff.val := by omega
  have hsafe : eff.val < U64.max := by
    have := hinv.nowBelowMax; rw [heff_val]; unfold Machines.callTime; omega
  obtain ⟨identification, after, allocation⟩ := allocation4 (ipMem im) s.host rq src32 dst32 eff
    ((sendOf rq []).df4 floorHeld) duration bounded
  rw [show s.host.config.reassembly_timeout_ms = c.reassembly_timeout_ms by rw [hcfg]] at allocation
  obtain ⟨out', dg, hwb⟩ := sender4_built_of_write (r4 := r4) (r6 := r6) (clock := s.host.now) hinv.cfgOk rq sa da out 0
    hsrc_eq hdst_eq (by omega) (by omega) httl_nz hsrc_ok hdst0 hdst_nlb floorHeld identification
  obtain ⟨last, until_, hwrap, hid_sel, hops, hcache, hredirect⟩ :=
    ipNativeEvolvedInv_wrap4_exact hinv entries pmtuView floorHeld rfl hsrc_eq hdst_eq
      hsrc_ok identification after allocation hwb.write_eq
  have hids (req : Send) (hop : List UInt8) (fr : StackBoundary.Frame) := IpLayerId4.idsStep_send4 (c := c) (q := q)
    (host' := { s.host with now := eff, last4 := last, last4_until := until_, ident4 := after })
    (q' := { q with sent4 := q.sent4 ++ [(eff.val, (hostOf c e4 e6 g4 g6).mdl, dg)] }) (clockMs := 0) (req := req)
    (r := .sent hop [dg]) (frames := [fr]) (u := .sent) (tuple := ⟨src32, dst32, rq.protocol⟩)
    hlater hsafe hinv.ident4Key rfl (hostOf_mdl_pos c e4 e6 g4 g6)
    (IpLayerId4.waiting_told hinv.owed) hwb.df_eq hwb.atomic hwb.key_eq hwb.identification_eq hid_sel
  have hkey : after.key = s.host.ident4.key := by
    rcases hid_sel with ⟨_, same⟩ | ⟨_, _, _, issue⟩
    · rw [same]
    · exact issue.key
  refine ⟨_, out', dg, hwrap, hwb.length_eq, hwb.drop_eq, heff_val, rfl, rfl, hwb.built, hwb.encodes,
    by rw [hwb.total_length, hwb.length_eq], hwb.tos_eq, fun req hop fr => (hids req hop fr).2, rfl,
    fun paths_fin hpaths_fin same => ?_⟩
  exact .of_routed (routedInv_frame hinv.routed [.now, .last4, .last4Until, .ident4] [.paths, .sent4]
    (by ip_frame_same) (by ip_frame_same) (by
      routed_frame_rest
      case last4 => exact hops
      case last4Redir => exact hredirect
      case routeCache => exact { hcache with }
      case limitLeNow => exact hinv.limitLeNow.trans hlater
      case nowBelowMax => exact hsafe
      case agedLe => exact hinv.agedLe.trans hlater
      case paths => exact hpaths_fin
      case pmtu => dsimp only; rw [same]; exact hinv.pmtu
      case ident4Key => exact hkey.trans hinv.ident4Key)) hinv.six.held_assigned

end NativeHeaderV4Aux

#print axioms ipNativeEvolvedInv_wrap4_core

end StackGlue.Poll
