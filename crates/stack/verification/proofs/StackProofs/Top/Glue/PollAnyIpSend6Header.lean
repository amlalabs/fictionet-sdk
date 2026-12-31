import StackProofs.Top.Glue.PollAnyIpSend6Event
import StackProofs.Top.Glue.PollEntryIpNativeHeaderV6
import StackProofs.Top.Glue.PollNativeLowerQuietCache
import IpLayer.Top.NotOwnAnswer6

/-! The header the host gives an IPv6 send, from any source it sends from: what the header says,
and the one event of the relation when the packet is then not sent. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {s : StackDriven.IpState im}
  {rq : IpSend U32 Unit} {da : Array U8 16#usize} {hd : layer.Header (Frame U32)}

theorem ipNative_header6_now_arguments_of_fresh {q : Whole.State}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (aged : q.aged = s.host.now.val)
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem im) s.host rq = ok (.Now hd)) :
    let dst := core.num.U128.from_be_bytes da
    ∃ (sa : Array U8 16#usize) (nh : U128),
      SendArguments6 c e6 r6 s.host.now rq sa da ∧
      hd.len = 40#usize ∧
      hd.requested.bytes.val = 40 + rq.payload.val ∧
      hd.requested.tos = rq.tos ∧
      hd.requested.next_hop = .V6 (core.num.U128.to_be_bytes nh) ∧
      ConfiguredHop6 c e6 r6 s.host.now dst (some nh) ∧
      40 + rq.payload.val ≤ min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
        (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6))
          ⟨true, wire sa.val, natBytes 16 dst.val, rq.tos.val⟩) ∧
      rq.payload.val ≤ 65535 := by
  dsimp only
  set dst := core.num.U128.from_be_bytes da
  obtain ⟨o, post⟩ := ipNativeEvolvedInv_header_v6 inv aged destination
  have hEqO : o = .Now hd := Library.ok_inj (post.header_eq.symm.trans header)
  obtain ⟨_, _, _, hBytes, hTos, hNowDst, _, _⟩ := post.now hd hEqO
  simp only [destination] at hNowDst
  obtain ⟨sa, nh, hSrcEq, hLenEq, hNextHop, hConf⟩ := hNowDst
  have hBytes40 : hd.requested.bytes.val = 40 + rq.payload.val := by
    rw [hBytes, hLenEq]; rfl
  have hrun := (IpEffect.header_for_effect (ipMem im) s.host rq (.Now hd)).mp header
  have hRouteAndLim :
      ∃ nextHop limit,
        Host.route6_for (ipMem im) s.host rq dst = ok (.Ok (some nextHop)) ∧
        Host.payload_max6 (ipMem im) s.host dst = ok limit ∧
        rq.payload.val ≤ limit.val ∧ rq.payload.val ≤ s.host.payload_max.2.val := by
    cases hrun with
    | unspecified hde _ _ _ _ _ _ | held hde _ _ _ _ _ _ | anyIp hde _ _ _ _ _ _ _ =>
      rw [destination] at hde; cases hde
    | v6 hde hfound hht =>
      obtain rfl := addresses.Address.V6.inj (destination.symm.trans hde)
      have hhop := (IpEffect.hop6_for_effect (ipMem im) s.host rq dst _).mp hfound
      cases hhop with
      | noHop _ _ =>
        have htr := (IpEffect.header_to_effect rq v6.HEADER s.host.payload_max.2 none _).mp hht
        cases htr
      | fits hrt hlim hle =>
        have htr := (IpEffect.header_to_effect rq v6.HEADER s.host.payload_max.2 _ _).mp hht
        cases htr with
        | now hlink _ _ =>
          exact ⟨_, _, hrt, hlim, le_of_not_gt hle, le_of_not_gt hlink⟩
    | v6Refused hde hfound =>
      obtain rfl := addresses.Address.V6.inj (destination.symm.trans hde)
      have hhop := (IpEffect.hop6_for_effect (ipMem im) s.host rq dst _).mp hfound
      cases hhop with
      | refused hrt =>
        have hrtRun := (IpEffect.route6_for_effect (ipMem im) s.host rq dst _).mp hrt
        cases hrtRun with
        | checked _ _ _ _ _ _ _ hpick =>
          cases hpick with
          | lookup _ _ hlu => cases hlu with | later _ _ turned => exact absurd turned IpLayerTop.notOwnAnswer6_ne_now
  obtain ⟨nextHop, limit, hrt0, hlim0, hleLim, hleLink⟩ := hRouteAndLim
  obtain ⟨r6cap, hr6cap, hr6capv⟩ := inv.payload_max6_at s.host.now (fun _ => aged) dst (wire sa.val) rq.tos.val
  have hLimEq : r6cap = limit := Library.ok_inj (hr6cap.symm.trans hlim0)
  rw [hLimEq] at hr6capv
  have hPay65 : rq.payload.val ≤ 65535 := by
    have hpm := inv.pmax.payload6
    omega
  have hFit : 40 + rq.payload.val ≤ min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
      (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6))
        ⟨true, wire sa.val, natBytes 16 dst.val, rq.tos.val⟩) := by
    omega
  obtain ⟨sa', args⟩ := inv.sendArguments6 destination hrt0
  obtain rfl := addresses.Address.V6.inj (hSrcEq.symm.trans args.source)
  exact ⟨sa, nh, args, hLenEq, hBytes40, hTos, hNextHop, hConf, hFit, hPay65⟩

/-- An IPv6 send whose header was given and whose packet the link then refused is one event on the
same state. The host reads only the IPv6 entries of the route cache: `entries` are those it has. -/
theorem SendView.unsent6_step {st : IpEvolvedState} {entries : List RouteEntry}
    (view : SendView c₀ c e4 e6 r4 r6 g4 g6 st)
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s
      { st.q with paths := { st.q.paths with routes := entries } })
    (first : ∀ {selected : Option U128} {dst hop : U128},
      LongestPrefixRoute6 (r6.map toSpecRoute6) dst.bv s.host.now.val (selected.map UScalar.bv) →
      hop6Of (selected.getD c.gateway6) e6 dst = some hop → ∀ (src : List UInt8) (tos : Nat),
      FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none selected) st.q.paths
        ⟨true, src, natBytes 16 dst.val, tos⟩ (natBytes 16 hop.val))
    (aged : st.q.aged = s.host.now.val) (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem im) s.host rq = ok (.Now hd)) :
    ∃ selected, ∀ (t : Nat) (why : StackBoundary.SendRefusal), IpEvolvedStep c₀ st
      (sendEv (.send6Unsent t (RfcFormIpReading.ipRequestOf rq) why (addrOf hd.requested.next_hop)
          hd.requested.bytes.val hd.requested.tos.val) s.host.now
        (senderOf c e4 e6 r4 r6 s.host.now rq) none selected) st := by
  obtain ⟨sa, nh, args, _, bytes, tos, hop, ⟨selected, longest, chosen⟩, fits, _⟩ :=
    ipNative_header6_now_arguments_of_fresh inv aged destination header
  refine ⟨selected, fun t why => view.send6_step (q' := st.q) (by simp [Whole.Ev.Reconfig]) rfl rfl aged
    (fun router h => by rw [h] at longest; exact longest)
    (Whole.StepSend6UnsentFacts.step ⟨fun pay length => ?_, bytes ▸ fits.trans (Nat.min_le_left ..), rfl⟩)⟩
  have length : pay.length = rq.payload.val := length
  obtain ⟨out, built, size⟩ := args.packet e4 g4 g6 r4 nh pay (by omega)
  rw [RfcFormIpReading.ipRequestOf_send]
  refine ⟨args.family pay, Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩,
    (fun _ _ => Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))), ?_, _, built, ?_, congrArg UScalar.val tos⟩
  · rw [args.key, hop, (addrOf_v6 nh).2]
    exact (firstHop6_taking rfl).mpr (first longest chosen.symm _ _)
  · rw [bytes, size, length]

#print axioms ipNative_header6_now_arguments_of_fresh
#print axioms SendView.unsent6_step

end StackGlue.Poll
