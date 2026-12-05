import LinkLayer.Inv.State.Builders
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Emit
import LinkLayer.Lemmas.Arp.Request
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Lemmas.Nd.Wire.Write
import LinkLayer.Lemmas.Progress.Encode
import LinkLayer.Lemmas.Progress.OnTime
import LinkLayer.Lemmas.Progress.Weight
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.WakeProgress.Burst
import LinkLayer.Lemmas.WakeProgress.Rank
import LinkLayer.Step.Arp.Free
import LinkLayer.Top.Deps.Emit
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Deps.Now
import LinkLayer.Top.Deps.SolicitAtInv
import LinkLayer.Top.Deps.Takes
import LinkLayer.Top.Deps.TopDeps
import LinkLayer.Top.Deps.Wrap

/-! # Top-level RFC refinement proof for `Link<Arrays>`

This file: `link_wake_spec`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerTop

local macro "memInst!" : term =>
  `(fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayOwed8)

local macro "arrayLink!" : term =>
  `(fictionet_layer_link.Link fictionet_layer_link.memory.Arrays
      (Std.Array Std.U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 4#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize))

local macro "arrayArenas!" : term =>
  `(fictionet_layer_link.memory.Arenas fictionet_layer_link.memory.Arrays
      (Std.Array Std.U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 4#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize))

local macro "linkTakes!" : term =>
  `(fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple memInst!)

local macro "macOf!" a:term:max : term =>
  `(Vector.ofFn fun i : Fin 6 => _root_.Link.ofWire (($a).val.getD i.val 0#u8))

local macro "bytes4!" a:term:max : term =>
  `((Wire.beBytes 4 ($a).val).map _root_.Link.ofWire)

local macro "bytes16!" a:term:max : term =>
  `((Wire.beBytes 16 ($a).val).map _root_.Link.ofWire)

local macro "readSendRefusal!" f:term:max : term =>
  `(match ($f : fictionet_interface_datagrams.SendRefusal) with
    | .Arguments => StackBoundary.SendRefusal.arguments
    | .NoRoute => StackBoundary.SendRefusal.noRoute
    | .TooLarge => StackBoundary.SendRefusal.tooLarge
    | .LocalNetwork => StackBoundary.SendRefusal.localNetwork)

local macro "readAddress!" a:term:max : term =>
  `(match ($a : fictionet_core.addresses.Address) with
    | .V4 b => b.val.map _root_.Link.ofWire
    | .V6 b => b.val.map _root_.Link.ofWire)

local macro "readAddressReport!" r:term:max : term =>
  `(match ($r : fictionet_interface_packets.AddressReport) with
    | .Assigned a => StackBoundary.AddressReport.assigned (bytes16! a)
    | .Duplicate a d => StackBoundary.AddressReport.duplicate (bytes16! a) d
    | .Preferred a => StackBoundary.AddressReport.preferred (bytes16! a)
    | .Deprecated a => StackBoundary.AddressReport.deprecated (bytes16! a)
    | .Invalid a => StackBoundary.AddressReport.invalid (bytes16! a))

local macro "readParameters!" p:term:max : term =>
  `(StackBoundary.LinkParameters.mk ($p).link_mtu.val ($p).cur_hop_limit.val)

local macro "linkReading!" : term =>
  `(Machines.Reading.mk
      (B := _root_.Link.Calls.Below) (U := _root_.Link.Calls.Up)
      (W := _root_.Link.Calls.Above) (D := _root_.Link.Calls.Down)
      (B' := Machines.Calls.Took (fictionet_interface_frames.Wire (Aeneas.Std.Slice Aeneas.Std.U8))
        fictionet_interface_datagrams.SendRefusal)
      (U' := Machines.Calls.Told (fictionet_interface_packets.ToIp (Aeneas.Std.Slice Aeneas.Std.U8))
        fictionet_interface_packets.LinkAnswer fictionet_interface_datagrams.SendRefusal)
      (W' := Machines.Calls.Asked (fictionet_interface_packets.Frame Aeneas.Std.U32)
        fictionet_interface_packets.Taken fictionet_interface_packets.LinkCall)
      (D' := Machines.Calls.Item fictionet_interface_frames.Device fictionet_interface_frames.Device)
      (fun _ t => match t with
        | .record w => _root_.Link.Calls.Below.frame (w.bytes.val.map _root_.Link.ofWire)
        | .never f => _root_.Link.Calls.Below.deviceRefused (readSendRefusal! f))
      (fun _ a => match a with
        | .unit rq body =>
            _root_.Link.Calls.Above.send
              ⟨readAddress! rq.next_hop, body.map _root_.Link.ofWire, rq.tos.val⟩
        | .request rq =>
            _root_.Link.Calls.Above.sendRequest (readAddress! rq.next_hop) rq.bytes.val
        | .refusal _ => _root_.Link.Calls.Above.taken
        | .call q => match q with
          | .Address4 (.Install addr) =>
              _root_.Link.Calls.Above.address4 (.install (bytes4! addr))
          | .Address4 (.Withdraw addr) =>
              _root_.Link.Calls.Above.address4 (.withdraw (bytes4! addr))
          | .Address (.Install addr anyc pref val) =>
              _root_.Link.Calls.Above.request
                (.install (bytes16! addr) anyc (pref.map (·.val)) (val.map (·.val)))
          | .Address (.Withdraw addr) =>
              _root_.Link.Calls.Above.request (.withdraw (bytes16! addr))
          | .Confirm cf =>
              _root_.Link.Calls.Above.confirm ⟨bytes16! cf.neighbor⟩
          | .Report addr =>
              _root_.Link.Calls.Above.queryReport (bytes16! addr)
          | .Parameters =>
              _root_.Link.Calls.Above.queryParameters)
      (fun t u => match t with
        | .record x => u = match x with
          | .Packet (.Ipv4 b cst) =>
              _root_.Link.Calls.Up.ip (.ipv4 (b.val.map _root_.Link.ofWire)
                (match cst with
                  | .Unicast => StackBoundary.LinkCast.unicast
                  | .Multicast => StackBoundary.LinkCast.multicast
                  | .Broadcast => StackBoundary.LinkCast.broadcast))
          | .Packet (.Ipv6 b m) =>
              _root_.Link.Calls.Up.ip (.ipv6 (b.val.map _root_.Link.ofWire) m)
          | .Packet (.Failure fl) =>
              _root_.Link.Calls.Up.ip (.failure
                { ipv6 := match fl.destination with | .V4 _ => false | .V6 _ => true
                  source := readAddress! fl.source
                  destination := readAddress! fl.destination
                  tos := fl.tos.val
                  nextHop := readAddress! fl.next_hop })
          | .Address r => _root_.Link.Calls.Up.report (readAddressReport! r)
          | .Parameters p => _root_.Link.Calls.Up.parameters (readParameters! p)
          | .Unreachable un => _root_.Link.Calls.Up.unreachable (readAddress! un.next_hop)
        | .answer a => u = match a with
          | .Done => _root_.Link.Calls.Up.answerDone
          | .Reported r => _root_.Link.Calls.Up.answerReport (some (readAddressReport! r))
          | .Unreported => _root_.Link.Calls.Up.answerReport none
          | .Parameters p => _root_.Link.Calls.Up.answerParameters (readParameters! p)
        | .never f => u = _root_.Link.Calls.Up.sendRefused (readSendRefusal! f))
      (fun d o => match d with
        | .unit _ body => o = _root_.Link.Calls.Down.frame (body.map _root_.Link.ofWire)
        | .request _ => o = _root_.Link.Calls.Down.deviceRequest
        | .refusal _ => False)
      none)

local macro "linkApi!" : term =>
  `(Machines.Calls.Api.mk
      (S := arrayLink!)
      (Q := fictionet_interface_packets.LinkCall)
      (A := fictionet_interface_packets.LinkAnswer)
      (fun s now q => fictionet_layer_link.Link.call memInst! s now q)
      (fun _ _ => True))

local macro "linkCfg!" address:term:max individual:term:max reachable:term:max : term =>
  `(_root_.Link.Calls.Config.mk
      { st := ⟨_root_.Link.Arp.hrdEthernet, ($address).val.map _root_.Link.ofWire, []⟩
        recog := ⟨macOf! ($address), ($individual), _root_.Link.Eth.isGroup, fun _ g => g, false⟩
        timeout := fictionet_layer_link.KEEP_MS.val
        flushes := ⟨by simp, by simp [fictionet_layer_link.KEEP_MS]⟩ }
      ⟨1500, 0, 30000, ($reachable), 1000⟩
      1
      false
      600
      198
      1000
      false
      (some 4)
      (some 4)
      (some 16)
      (some 32)
      false)

local macro "validCfg!" config:term:max : term =>
  `(($config).addresses.val ≤ 4 ∧ ($config).neighbours.val ≤ 8 ∧ ($config).addresses6.val ≤ 4 ∧
    ($config).neighbours6.val ≤ 8 ∧ ($config).routers6.val ≤ 2 ∧ ($config).owed.val ≤ 8)

/-- `MeetsRfc.wake` for `ArrayLink`. -/
theorem link_wake_spec {c : _root_.Link.Calls.Config}
    {s l h} (hrel : TopRel c s l h) :
    ∃ w : U64, linkLayer.wake s = ok w ∧
      ((_root_.Link.Calls.rfc c).Recoverable l ((_root_.Link.Calls.rfc c).latest l) →
        ∀ t, ¬ (_root_.Link.Calls.rfc c).Recoverable l t → w.val ≠ U64.max ∧ w.val < t) := by
  obtain ⟨q, hrun, -, inv, -, -, -⟩ := hrel
  exact LinkLayerProgress.wake_spec inv hrun

/-- Shared burst-decrease proof for `emit` and `unsent` after `prepare = ok (some hd, s')`. -/
theorem prepare_some_burst_lt {c : _root_.Link.Calls.Config} (deps : TopDeps c)
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} (now : U64)
    (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
    (inv : StateInv c s q) (hsol : SolicitAtInv s)
    (hprep : linkLayer.prepare s now = ok (some hd, s')) :
    (∀ out s'' out', out.length = hd.len.val →
      linkLayer.emit s' now out = ok (s'', out') →
      LinkLayerWakeProgress.linkBurst s'' < LinkLayerWakeProgress.linkBurst s) ∧
    (∀ f s'',
      linkLayer.unsent s' now f = ok s'' →
      LinkLayerWakeProgress.linkBurst s'' < LinkLayerWakeProgress.linkBurst s ∨
      (LinkLayerWakeProgress.linkBurst s'' ≤ LinkLayerWakeProgress.linkBurst s ∧
        LinkLayerWakeProgress.dadRetryRank s'' < LinkLayerWakeProgress.dadRetryRank s)) := by
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
  have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  have hnow_le_now1 : min now.val (U64.max - 1) ≤ now1.val := by rw [hnow1_val]; exact le_max_right _ _
  have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hle
  have hsol1 : SolicitAtInv s1 := solicitAtInv_tick hsol now1
  have hb1 : LinkLayerWakeProgress.linkBurst s1 = LinkLayerWakeProgress.linkBurst s :=
    LinkLayerWakeProgress.linkBurst_advance_eq s now1
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now = _ at hprep
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at hprep
  rw [advance_spec, Std.bind_ok] at hprep
  obtain ⟨s2, q2, htm, inv2, hsol2, hs2_now, hb2, hr2⟩ : ∃ s2 q2,
      (if s1.now >= s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s2 ∧
      StateInv c s2 q2 ∧ SolicitAtInv s2 ∧ s2.now = now1 ∧
      LinkLayerWakeProgress.linkBurst s2 ≤ LinkLayerWakeProgress.linkBurst s1 ∧
      LinkLayerWakeProgress.dadRetryRank s2 ≤ LinkLayerWakeProgress.dadRetryRank s1 := by
    by_cases hge : s1.now >= s1.due
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)]
      obtain ⟨s2, -, q2, htm, -, -, -, -, -, -, inv2, -, hs2n, -⟩ := deps.timers_spec inv1 hge
      exact ⟨s2, q2, htm, inv2, (timers_now_solicit htm).2 hsol1, hs2n,
        (LinkLayerWakeProgress.linkBurst_timers_le inv1 hge htm).1,
        (LinkLayerWakeProgress.linkBurst_timers_le inv1 hge htm).2.2.2⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]
      exact ⟨s1, q.at now1.val, rfl, inv1, hsol1, rfl, le_refl _, le_refl _⟩
  change (do let self2 ← (if s1.now >= s1.due then discovery.Link.timers Mem s1 s1.now else ok s1); _) = _ at hprep
  simp only [htm, bind_tc_ok, Std.bind_ok] at hprep
  obtain ⟨s3, q3, hpr, inv3, hsol3, hs3_now, hb3, hr3⟩ : ∃ s3 q3,
      (if s2.owed_len > 0#usize then discovery.Link.prune_owed Mem s2 s1.now else ok s2) = ok s3 ∧
      StateInv c s3 q3 ∧ SolicitAtInv s3 ∧ s3.now = now1 ∧
      LinkLayerWakeProgress.linkBurst s3 ≤ LinkLayerWakeProgress.linkBurst s2 ∧
      LinkLayerWakeProgress.dadRetryRank s3 ≤ LinkLayerWakeProgress.dadRetryRank s2 := by
    by_cases hpos : s2.owed_len > 0#usize
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hpos)]
      have h2n : s1.now = s2.now := hs2_now.symm; rw [h2n]
      obtain ⟨s3, -, q3, hpr, -, -, -, -, -, -, inv3, -, hs3n, -⟩ := deps.prune_owed_spec inv2
      exact ⟨s3, q3, hpr, inv3, (prune_owed_now_solicit hpr).2 hsol2, hs3n.trans hs2_now,
        (LinkLayerWakeProgress.linkBurst_prune_owed_le inv2 hpr).1,
        (LinkLayerWakeProgress.linkBurst_prune_owed_le inv2 hpr).2⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hpos)]
      exact ⟨s2, q2, rfl, inv2, hsol2, hs2_now, le_refl _, le_refl _⟩
  rw [hpr, Std.bind_ok] at hprep
  have hb3_le : LinkLayerWakeProgress.linkBurst s3 ≤ LinkLayerWakeProgress.linkBurst s := by omega
  have hr1 : LinkLayerWakeProgress.dadRetryRank s1 = LinkLayerWakeProgress.dadRetryRank s := rfl
  have hr3_le : LinkLayerWakeProgress.dadRetryRank s3 ≤ LinkLayerWakeProgress.dadRetryRank s := by omega
  obtain ⟨ready, ready_owed_offset_post⟩ :=
    LinkLayerProgress.ready_owed_offset_spec s3 inv3.owed_start_lt inv3.owed_len_le
  have hready := ready_owed_offset_post.off_run
  have hready_le := ready_owed_offset_post.le
  have hready_prev := ready_owed_offset_post.ready_all
  have hready_at := ready_owed_offset_post.at_off
  rw [hready, Std.bind_ok] at hprep
  have hadv3 : fictionet_layer_link.Link.advance Mem s3 now = ok s3 := by
    rw [advance_spec]
    have hnot : ¬ (callNow now > s3.now) := by intro h; have : s3.now.val < (callNow now).val := h; rw [hs3_now, callNow_val] at this; omega
    simp only [hnot, ↓reduceIte]
  by_cases hreq_eq : ready = s3.owed_len
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hreq_eq)] at hprep
    by_cases hge_due : s1.now >= s3.due
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hge_due)] at hprep
      obtain ⟨len, dad, ns, src, rs, nd_ready_len_post⟩ :=
        LinkLayerNdWire.nd_ready_len_spec s3 s1.now inv3.own_len_le
      have hdad := nd_ready_len_post.dad_run
      have hns := nd_ready_len_post.ns_run
      have hsrc := nd_ready_len_post.assigned
      have hrs := nd_ready_len_post.rs_run
      have hrl := nd_ready_len_post.len_run
      have hlen_le86 := nd_ready_len_post.len_le
      have hdad_l := nd_ready_len_post.len_dad
      have hns_l := nd_ready_len_post.len_ns
      have hrs_l := nd_ready_len_post.len_rs
      have h0_l := nd_ready_len_post.len_idle
      have hiff0 := nd_ready_len_post.len_zero_iff
      rw [hrl, Std.bind_ok] at hprep
      by_cases hpos : len > 0#usize
      · -- Branch A1: ND ready frame
        rw [ite_eq_left_of_eq_true _ _ (eq_true hpos), ok.injEq, Prod.mk.injEq] at hprep
        obtain ⟨hhd_eq, hs'_eq⟩ := hprep
        cases hhd_eq; subst hs'_eq
        have hlen_s3 : discovery.Link.nd_ready_len Mem s3 s3.now = ok len := by rw [hs3_now]; exact hrl
        have hdad_s3 : discovery.Link.ready_dad Mem s3 s3.now = ok dad := by rw [hs3_now]; exact hdad
        have hns_s3 : discovery.Link.ready_ns Mem s3 s3.now = ok ns := by rw [hs3_now]; exact hns
        have hrs_s3 : discovery.Link.ready_rs Mem s3 s3.now = ok rs := by rw [hs3_now]; exact hrs
        have hemit_lt : ∀ out s'' out', linkLayer.emit s3 now out = ok (s'', out') →
            LinkLayerWakeProgress.linkBurst s'' < LinkLayerWakeProgress.linkBurst s := by
          intro out s'' out' hemit
          change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s3 now out = _ at hemit
          unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at hemit
          rw [hadv3, Std.bind_ok, hready, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hreq_eq)] at hemit
          obtain ⟨⟨b_nd, s_nd, o_nd⟩, hwnr, hemit⟩ := bind_ok_elim hemit
          unfold discovery.Link.write_nd_ready at hwnr
          rw [hdad_s3, Std.bind_ok] at hwnr
          obtain ⟨dad', ready_dad_post⟩ := LinkLayerNdWire.ready_dad_spec s3 s3.now inv3.own_len_le
          have hdad' := ready_dad_post.run
          have hdad_le := ready_dad_post.le
          have hdad_found := ready_dad_post.found
          rw [hdad_s3, ok.injEq] at hdad'; subst hdad'
          obtain ⟨ns', src', ready_ns_post⟩ := LinkLayerNdWire.ready_ns_spec s3 s3.now inv3.own_len_le
          have hsrc' := ready_ns_post.assigned
          have hns' := ready_ns_post.run
          have hns_le := ready_ns_post.idx_le
          have hns_found := ready_ns_post.found
          rw [hsrc, ok.injEq] at hsrc'; subst hsrc'; rw [hns_s3, ok.injEq] at hns'; subst hns'
          obtain ⟨rs', hrs', hrs_iff⟩ := LinkLayerNdWire.ready_rs_spec s3 s3.now
          rw [hrs_s3, ok.injEq] at hrs'; subst hrs'
          by_cases h1 : dad < s3.nd.own_len
          · have h1v : dad.val < s3.nd.own_len.val := h1
            rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hwnr
            obtain ⟨⟨s1', o1'⟩, hem, hwnr⟩ := bind_ok_elim hwnr
            simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hwnr
            obtain ⟨rfl, rfl, rfl⟩ := hwnr
            simp only [uncurry_apply_pair, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hemit
            obtain ⟨rfl, rfl⟩ := hemit
            obtain ⟨o, ho, hst, hsent, -⟩ := hdad_found h1v
            have hlt := emit_dad_burst_lt inv3 dad out o1' h1v o ho hst hsent hem
            omega
          · have h1v : dad.val = s3.nd.own_len.val := by
              have : ¬ dad.val < s3.nd.own_len.val := fun h => h1 h; omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false h1), hns_s3, Std.bind_ok,
              LinkLayerNdWire.nd_cache_len_spec, Std.bind_ok] at hwnr
            by_cases h2 : ns < 8#usize
            · have h2v : ns.val < 8 := h2
              rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hwnr
              obtain ⟨⟨s1', o1'⟩, hem, hwnr⟩ := bind_ok_elim hwnr
              simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hwnr
              obtain ⟨rfl, rfl, rfl⟩ := hwnr
              simp only [uncurry_apply_pair, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hemit
              obtain ⟨rfl, rfl⟩ := hemit
              obtain ⟨-, n, hn, hns_p⟩ := hns_found h2v
              have hlt := emit_ns_burst_lt inv3 ns out o1' h2v n hn hns_p hem
              omega
            · have h2v : ns.val = 8 := by have : ¬ ns.val < 8 := fun h => h2 h; omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false h2), hrs_s3, Std.bind_ok] at hwnr
              cases hrs_val : rs with
              | false => exfalso; have h0v := h0_l h1v h2v hrs_val; have : 0 < len.val := hpos; omega
              | true =>
                rw [hrs_val] at hwnr; simp only [↓reduceIte] at hwnr
                obtain ⟨⟨s1', o1'⟩, hem, hwnr⟩ := bind_ok_elim hwnr
                simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hwnr
                obtain ⟨rfl, rfl, rfl⟩ := hwnr
                simp only [uncurry_apply_pair, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hemit
                obtain ⟨rfl, rfl⟩ := hemit
                have hlt := emit_rs_burst_lt out o1' (hrs_iff.mp hrs_val) hem
                omega
        refine ⟨fun out s'' out' _ hemit => hemit_lt out s'' out' hemit, fun f s'' huns => ?_⟩
        change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem s3 now f = _ at huns
        unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent at huns
        rw [hadv3, Std.bind_ok, hready, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hreq_eq),
          hdad_s3, Std.bind_ok] at huns
        by_cases h1d : dad < s3.nd.own_len
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1d)] at huns
          have h1v : dad.val < s3.nd.own_len.val := h1d
          obtain ⟨dad', ready_dad_post⟩ := LinkLayerNdWire.ready_dad_spec s3 s3.now inv3.own_len_le
          have hdad' := ready_dad_post.run
          have hfound := ready_dad_post.found
          rw [hdad_s3, ok.injEq] at hdad'; subst hdad'
          obtain ⟨o, ho, hst, hsent, -, hpass⟩ := hfound h1v
          obtain ⟨hlb, hrr⟩ := dad_refused_burst inv3 dad h1v o ho hst hsent hpass huns
          exact Or.inr ⟨by omega, by omega⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1d)] at huns
        unfold fictionet_layer_link.Link.drop_unsent at huns
        rw [ite_eq_left_of_eq_true _ _ (eq_true hreq_eq),
          hlen_s3, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hpos)] at huns
        have hle_scr : len ≤ Slice.len (Array.repeat 96#usize 0#u8).to_slice := by
          have : (Slice.len (Array.repeat 96#usize 0#u8).to_slice).val = 96 := by
            simp [Slice.len, Slice.length, Array.val_to_slice, Array.repeat_val]
          scalar_tac
        obtain ⟨s_scr, back, hscr, -⟩ := scratch_slice_ok len (by omega)
        simp only [lift, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hle_scr)] at huns
        rw [hscr, Std.bind_ok] at huns
        simp only [uncurry_apply_pair] at huns
        obtain ⟨⟨s2', out2'⟩, hem, huns⟩ := bind_ok_elim huns
        simp only [uncurry_apply_pair, ok.injEq] at huns; subst huns
        have hem' : linkLayer.emit s3 now s_scr = ok (s2', out2') := by
          rw [← emit_eq_at_now s3 now (by rw [hs3_now]; exact hnow_le_now1)]; exact hem
        exact Or.inl (hemit_lt s_scr s2' out2' hem')
      · -- Branch A2: `len = 0`, `due := next_due`, ARP request
        rw [ite_eq_right_of_eq_false _ _ (eq_false hpos)] at hprep
        obtain ⟨d, hd_ok, hd_bound, -⟩ := LinkLayerNdCore.next_due_spec s3 inv3.own_len_le
        rw [hd_ok, Std.bind_ok] at hprep
        let s3d : ArrayLink := { s3 with due := d }
        have inv3d : StateInv c s3d q3 := inv3.with_due hd_bound
        have hb3d : LinkLayerWakeProgress.linkBurst s3d = LinkLayerWakeProgress.linkBurst s3 :=
          LinkLayerWakeProgress.linkBurst_with_due_eq s3 d
        by_cases hlt_arp : s1.now < s3.arp_due
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt_arp), ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt_arp)] at hprep
          obtain ⟨o_r, s4, _, _, request_header_post⟩ := request_header_spec inv3d
          have hreq := request_header_post.run
          have hfields4 := request_header_post.frame
          have inv4 := request_header_post.inv
          have hsome_r := request_header_post.some_header
          rw [hreq, ok.injEq, Prod.mk.injEq] at hprep
          obtain ⟨ho_eq, hs4_eq⟩ := hprep; subst hs4_eq
          obtain ⟨rfl, idx, hwanted, hidx_lt⟩ := hsome_r hd ho_eq
          obtain ⟨hreq4, failed4, hscan4⟩ := request_header_some_post inv3d (ho_eq ▸ hreq)
          have hb4 : LinkLayerWakeProgress.linkBurst s4 ≤ LinkLayerWakeProgress.linkBurst s3d := by
            have hscan_le : ∀ {now0 : U64} {k0 : Nat} {sa sf : ArrayLink} {fl : List U32},
                ArpFailureScan now0 k0 sa sf fl →
                LinkLayerWakeProgress.linkBurst sf ≤ LinkLayerWakeProgress.linkBurst sa := by
              intro now0 k0 sa sf fl hsc
              induction hsc with
              | done _ => exact le_refl _
              | skip _ _ _ ih => exact ih
              | @expire j sb su sf' rw0 _ st _ ih =>
                have hcore : LinkLayerWakeProgress.coreWakeRank su = LinkLayerWakeProgress.coreWakeRank sb := by
                  unfold LinkLayerWakeProgress.coreWakeRank LinkLayerProgress.unresolvedNoCacheCount
                    LinkLayerWakeProgress.knownNdCount
                  rw [st.fields]
                have howed : su.owed_len = sb.owed_len := by rw [st.fields]
                have hdad : LinkLayerWakeProgress.dadUnsentCount su = LinkLayerWakeProgress.dadUnsentCount sb := by
                  unfold LinkLayerWakeProgress.dadUnsentCount; rw [st.fields]
                have hrs : LinkLayerWakeProgress.rsBurst su = LinkLayerWakeProgress.rsBurst sb := by
                  unfold LinkLayerWakeProgress.rsBurst; rw [st.fields]
                have harp : LinkLayerWakeProgress.arpBurst su ≤ LinkLayerWakeProgress.arpBurst sb := by
                  unfold LinkLayerWakeProgress.arpBurst
                  rw [st.neighbours]
                  have hj : j < sb.neighbours.val.length := (List.getElem?_eq_some_iff.mp st.entry).1
                  have hsum_set : ∀ (l : List Neighbour) (m : Nat) (x : Neighbour) (hm : m < l.length),
                      ((l.set m x).map LinkLayerWakeProgress.arpSlotBurst).sum +
                        LinkLayerWakeProgress.arpSlotBurst (l[m]'hm) =
                      (l.map LinkLayerWakeProgress.arpSlotBurst).sum +
                        LinkLayerWakeProgress.arpSlotBurst x := by
                    intro l; induction l with
                    | nil => intro _ _ hm; simp at hm
                    | cons a tl iht =>
                      intro m x hm
                      cases m with
                      | zero => simp; omega
                      | succ m' =>
                        have hm' : m' < tl.length := Nat.lt_of_succ_lt_succ hm
                        have := iht m' x hm'
                        simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
                        omega
                  have hset := hsum_set sb.neighbours.val j
                    { rw0 with kept := .Empty, «until» := core.num.U64.saturating_add now0 UNREACHABLE_MS, want := .No } hj
                  have h0 : LinkLayerWakeProgress.arpSlotBurst
                      { rw0 with kept := .Empty, «until» := core.num.U64.saturating_add now0 UNREACHABLE_MS, want := .No } = 0 := rfl
                  omega
                have hle : LinkLayerWakeProgress.linkBurst su ≤ LinkLayerWakeProgress.linkBurst sb := by
                  unfold LinkLayerWakeProgress.linkBurst; rw [hcore, howed, hdad, hrs]; omega
                exact ih.trans hle
            exact hscan_le hscan4
          have hs4_nd : s4.nd = s3d.nd := by rw [hfields4]
          have hs4_now : s4.now = s3d.now := by rw [hfields4]
          have hs4_ow : s4.owed = s3d.owed ∧ s4.owed_start = s3d.owed_start ∧ s4.owed_len = s3d.owed_len := by
            rw [hfields4]; exact ⟨rfl, rfl, rfl⟩
          have hlen0 : len.val = 0 := by have : ¬ 0 < len.val := fun h => hpos h; omega
          have hrl_d0 : discovery.Link.nd_ready_len Mem s4 s4.now = ok 0#usize := by
            have h0 : discovery.Link.nd_ready_len Mem s3 s3.now = ok 0#usize := by
              rw [hs3_now, hrl]; congr 1; exact UScalar.eq_of_val_eq hlen0
            obtain ⟨len4, dad4, ns4, src4, rs4, nd_ready_len_post⟩ :=
              LinkLayerNdWire.nd_ready_len_spec s4 s4.now inv4.own_len_le
            have hdad4 := nd_ready_len_post.dad_run
            have hns4 := nd_ready_len_post.ns_run
            have hsrc4 := nd_ready_len_post.assigned
            have hrs4 := nd_ready_len_post.rs_run
            have hrl4 := nd_ready_len_post.len_run
            have h0_4 := nd_ready_len_post.len_idle
            obtain ⟨len3, dad3, ns3, src3, rs3, nd_ready_len_post⟩ :=
              LinkLayerNdWire.nd_ready_len_spec s3 s3.now inv3.own_len_le
            have hdad3 := nd_ready_len_post.dad_run
            have hns3 := nd_ready_len_post.ns_run
            have hsrc3 := nd_ready_len_post.assigned
            have hrs3 := nd_ready_len_post.rs_run
            have hrl3 := nd_ready_len_post.len_run
            have hiff3 := nd_ready_len_post.len_zero_iff
            rw [h0, ok.injEq] at hrl3; subst hrl3
            obtain ⟨hd3, hns3_eq, hrs3_eq⟩ := hiff3.mp rfl
            have hs4_nd3 : s4.nd = s3.nd := hs4_nd
            have hs4_now3 : s4.now = s3.now := hs4_now
            have hdad4_eq : dad4.val = s4.nd.own_len.val := by
              obtain ⟨d4', ready_dad_post⟩ := LinkLayerNdWire.ready_dad_spec s4 s4.now inv4.own_len_le
              have hd4' := ready_dad_post.run
              have hd4'_le := ready_dad_post.le
              have hd4'_f := ready_dad_post.found
              rw [hdad4, ok.injEq] at hd4'; subst hd4'
              obtain ⟨d3', ready_dad_post⟩ := LinkLayerNdWire.ready_dad_spec s3 s3.now inv3.own_len_le
              have hd3' := ready_dad_post.run
              have hd3'_p := ready_dad_post.before
              rw [hdad3, ok.injEq] at hd3'; subst hd3'
              by_contra hne
              have hlt4 : dad4.val < s4.nd.own_len.val := by omega
              obtain ⟨o, ho, hst, hs1, hs2, hpass⟩ := hd4'_f hlt4
              rw [hs4_nd3] at hlt4 ho hs1 hs2 hpass; rw [hs4_now3] at hs2 hpass
              exact hd3'_p dad4.val (by omega) o ho ⟨hst, hs1, hs2, hpass⟩
            have hns4_eq : ns4.val = 8 := by
              obtain ⟨n4', s4', ready_ns_post⟩ := LinkLayerNdWire.ready_ns_spec s4 s4.now inv4.own_len_le
              have hs4' := ready_ns_post.assigned
              have hn4' := ready_ns_post.run
              have hn4'_le := ready_ns_post.idx_le
              have hn4'_f := ready_ns_post.found
              rw [hns4, ok.injEq] at hn4'; subst hn4'; rw [hsrc4, ok.injEq] at hs4'; subst hs4'
              obtain ⟨n3', s3', ready_ns_post⟩ := LinkLayerNdWire.ready_ns_spec s3 s3.now inv3.own_len_le
              have hs3' := ready_ns_post.assigned
              have hn3' := ready_ns_post.run
              have hn3'_n := ready_ns_post.none
              rw [hns3, ok.injEq] at hn3'; subst hn3'; rw [hsrc3, ok.injEq] at hs3'; subst hs3'
              by_contra hne
              have hlt4 : ns4.val < 8 := by omega
              obtain ⟨hsrc_nz, nb, hnb, hpred⟩ := hn4'_f hlt4
              unfold LinkLayerNdWire.nsReadyPred at hpred
              rw [hs4_nd3] at hsrc4 hnb hpred; rw [hs4_now3] at hpred
              rw [hsrc3, ok.injEq] at hsrc4; subst hsrc4
              rcases hn3'_n hns3_eq with h0s | hnone_ns
              · exact hsrc_nz h0s
              · exact hnone_ns ns4.val hlt4 nb hnb hpred
            have hrs4_eq : rs4 = false := by
              obtain ⟨r4', hr4', hr4'_iff⟩ := LinkLayerNdWire.ready_rs_spec s4 s4.now
              rw [hrs4, ok.injEq] at hr4'; subst hr4'
              obtain ⟨r3', hr3', hr3'_iff⟩ := LinkLayerNdWire.ready_rs_spec s3 s3.now
              rw [hrs3, ok.injEq] at hr3'; subst hr3'
              cases hrv : rs4 with
              | false => rfl
              | true =>
                have hcond := hr4'_iff.mp hrv
                unfold LinkLayerNdWire.rsReadyPred at hcond
                rw [hs4_nd3, hs4_now3] at hcond
                have := hr3'_iff.mpr hcond
                rw [hrs3_eq] at this; cases this
            have hlen4_0 : len4 = 0#usize := UScalar.eq_of_val_eq (h0_4 hdad4_eq hns4_eq hrs4_eq)
            rw [← hlen4_0]; exact hrl4
          have hadv4 : fictionet_layer_link.Link.advance Mem s4 now = ok s4 := by
            rw [advance_spec]
            have hnot : ¬ (callNow now > s4.now) := by intro h; have : s4.now.val < (callNow now).val := h; rw [hs4_now] at this; change s3.now.val < (callNow now).val at this; rw [hs3_now, callNow_val] at this; omega
            simp only [hnot, ↓reduceIte]
          obtain ⟨ready_d, ready_owed_offset_post⟩ :=
            LinkLayerProgress.ready_owed_offset_spec s4 inv4.owed_start_lt inv4.owed_len_le
          have hready_d := ready_owed_offset_post.off_run
          have hready_d_le := ready_owed_offset_post.le
          have hready_d_at := ready_owed_offset_post.at_off
          have hready_d_eq : ready_d = s4.owed_len := by
            by_contra hne
            have h3d_ow : s3d.owed_len = s3.owed_len := rfl
            have hlt_d : ready_d.val < s3.owed_len.val := by
              have : ready_d.val ≠ s4.owed_len.val := fun e => hne (UScalar.eq_of_val_eq e)
              rw [hs4_ow.2.2, h3d_ow] at this hready_d_le
              omega
            obtain ⟨out_p, hget_p, hres_p⟩ := hready_prev ready_d.val (by rw [hreq_eq]; exact hlt_d)
            have hat := hready_d_at (by rw [hs4_ow.2.2, h3d_ow]; exact hlt_d)
            rw [hs4_ow.1, hs4_ow.2.1, hs4_ow.2.2] at hat
            change (match (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8)[ready_d.val]? with
              | some (Owed.Arp _) => True | some (Owed.Nd out) => out.target_link = .Known | none => False) at hat
            rw [hget_p] at hat; dsimp only at hat; rw [hres_p] at hat; cases hat
          have hwnr_f : ∀ out : Slice U8, discovery.Link.write_nd_ready Mem s4 s4.now out = ok (false, s4, out) := by
            intro out
            obtain ⟨len', dad', ns', src', rs', nd_ready_len_post⟩ :=
              LinkLayerNdWire.nd_ready_len_spec s4 s4.now inv4.own_len_le
            have hdad' := nd_ready_len_post.dad_run
            have hns' := nd_ready_len_post.ns_run
            have hsrc' := nd_ready_len_post.assigned
            have hrs' := nd_ready_len_post.rs_run
            have hrl' := nd_ready_len_post.len_run
            have hiff0' := nd_ready_len_post.len_zero_iff
            rw [hrl_d0, ok.injEq] at hrl'; subst hrl'
            obtain ⟨hdad_eq, hns_eq, hrs_f⟩ := hiff0'.mp rfl
            unfold discovery.Link.write_nd_ready
            rw [hdad', Std.bind_ok]
            have h1 : ¬ (dad' < s4.nd.own_len) := fun h => by have : dad'.val < s4.nd.own_len.val := h; omega
            have h2 : ¬ (ns' < 8#usize) := fun h => by have : ns'.val < 8 := h; omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false h1), hns', Std.bind_ok,
              LinkLayerNdWire.nd_cache_len_spec, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false h2),
              hrs', Std.bind_ok, hrs_f]; simp
          have hemit_lt : ∀ out s'' out', linkLayer.emit s4 now out = ok (s'', out') →
              LinkLayerWakeProgress.linkBurst s'' < LinkLayerWakeProgress.linkBurst s := by
            intro out s'' out' hemit
            change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s4 now out = _ at hemit
            unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at hemit
            rw [hadv4, Std.bind_ok, hready_d, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hready_d_eq),
              hwnr_f out, Std.bind_ok] at hemit
            simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hemit
            have hlt := write_request_burst_lt idx out out' hwanted hidx_lt hemit
            omega
          refine ⟨fun out s'' out' _ hemit => hemit_lt out s'' out' hemit, fun f s'' huns => ?_⟩
          have hnot_gt0 : ¬ (0#usize > 0#usize) := by intro h; have : (0 : Nat) < 0 := h; omega
          have h60 : MIN_FRAME.val = 60 := by simp [MIN_FRAME]
          change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem s4 now f = _ at huns
          unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent at huns
          rw [hadv4, Std.bind_ok, hready_d, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hready_d_eq)] at huns
          obtain ⟨lenx, dadx, _, _, _, nd_ready_len_post⟩ :=
            LinkLayerNdWire.nd_ready_len_spec s4 s4.now inv4.own_len_le
          have hdadx := nd_ready_len_post.dad_run
          have hlenx := nd_ready_len_post.len_run
          have hiffx := nd_ready_len_post.len_zero_iff
          have hl0 : lenx.val = 0 := by rw [hrl_d0, ok.injEq] at hlenx; rw [← hlenx]; rfl
          have hdx : dadx.val = s4.nd.own_len.val := (Iff.mp hiffx hl0).1
          have hnx : ¬ (dadx < s4.nd.own_len) := by
            intro h; have : dadx.val < s4.nd.own_len.val := h; omega
          rw [hdadx, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hnx)] at huns
          unfold fictionet_layer_link.Link.drop_unsent at huns
          rw [ite_eq_left_of_eq_true _ _ (eq_true hready_d_eq),
            hrl_d0, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hnot_gt0), hreq4, Std.bind_ok] at huns
          have hle_scr : MIN_FRAME ≤ Slice.len (Array.repeat 96#usize 0#u8).to_slice := by
            have size : (Slice.len (Array.repeat 96#usize 0#u8).to_slice).val = 96 := by
              simp [Slice.len, Slice.length, Array.val_to_slice, Array.repeat_val]
            change MIN_FRAME.val ≤ _
            rw [size, h60]; decide
          obtain ⟨s_scr, back, hscr, -⟩ := scratch_slice_ok MIN_FRAME (by omega)
          simp only [uncurry_apply_pair, core.option.Option.is_some, Option.isSome_some,
            ↓reduceIte, lift, Std.bind_ok] at huns
          rw [ite_eq_left_of_eq_true _ _ (eq_true hle_scr), hscr, Std.bind_ok] at huns
          simp only [uncurry_apply_pair] at huns
          obtain ⟨⟨s2', out2'⟩, hem, huns⟩ := bind_ok_elim huns
          simp only [uncurry_apply_pair, ok.injEq] at huns; subst huns
          have hem' : linkLayer.emit s4 now s_scr = ok (s2', out2') := by
            rw [← emit_eq_at_now s4 now (by rw [hs4_now]; change min now.val (U64.max - 1) ≤ s3.now.val; rw [hs3_now]; exact hnow_le_now1)]; exact hem
          exact Or.inl (hemit_lt s_scr s2' out2' hem')
    · -- Branch A3: `s1.now < s3.due`, ARP request
      rw [ite_eq_right_of_eq_false _ _ (eq_false hge_due)] at hprep
      by_cases hlt_arp : s1.now < s3.arp_due
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt_arp), ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt_arp)] at hprep
        obtain ⟨o_r, s4, _, _, request_header_post⟩ := request_header_spec inv3
        have hreq := request_header_post.run
        have hfields4 := request_header_post.frame
        have inv4 := request_header_post.inv
        have hsome_r := request_header_post.some_header
        rw [hreq, ok.injEq, Prod.mk.injEq] at hprep
        obtain ⟨ho_eq, hs4_eq⟩ := hprep; subst hs4_eq
        obtain ⟨rfl, idx, hwanted, hidx_lt⟩ := hsome_r hd ho_eq
        obtain ⟨hreq4, failed4, hscan4⟩ := request_header_some_post inv3 (ho_eq ▸ hreq)
        have hb4 : LinkLayerWakeProgress.linkBurst s4 ≤ LinkLayerWakeProgress.linkBurst s3 := by
          have hscan_le : ∀ {now0 : U64} {k0 : Nat} {sa sf : ArrayLink} {fl : List U32},
              ArpFailureScan now0 k0 sa sf fl →
              LinkLayerWakeProgress.linkBurst sf ≤ LinkLayerWakeProgress.linkBurst sa := by
            intro now0 k0 sa sf fl hsc
            induction hsc with
            | done _ => exact le_refl _
            | skip _ _ _ ih => exact ih
            | @expire j sb su sf' rw0 _ st _ ih =>
              have hcore : LinkLayerWakeProgress.coreWakeRank su = LinkLayerWakeProgress.coreWakeRank sb := by
                unfold LinkLayerWakeProgress.coreWakeRank LinkLayerProgress.unresolvedNoCacheCount
                  LinkLayerWakeProgress.knownNdCount
                rw [st.fields]
              have howed : su.owed_len = sb.owed_len := by rw [st.fields]
              have hdad : LinkLayerWakeProgress.dadUnsentCount su = LinkLayerWakeProgress.dadUnsentCount sb := by
                unfold LinkLayerWakeProgress.dadUnsentCount; rw [st.fields]
              have hrs : LinkLayerWakeProgress.rsBurst su = LinkLayerWakeProgress.rsBurst sb := by
                unfold LinkLayerWakeProgress.rsBurst; rw [st.fields]
              have harp : LinkLayerWakeProgress.arpBurst su ≤ LinkLayerWakeProgress.arpBurst sb := by
                unfold LinkLayerWakeProgress.arpBurst
                rw [st.neighbours]
                have hj : j < sb.neighbours.val.length := (List.getElem?_eq_some_iff.mp st.entry).1
                have hsum_set : ∀ (l : List Neighbour) (m : Nat) (x : Neighbour) (hm : m < l.length),
                    ((l.set m x).map LinkLayerWakeProgress.arpSlotBurst).sum +
                      LinkLayerWakeProgress.arpSlotBurst (l[m]'hm) =
                    (l.map LinkLayerWakeProgress.arpSlotBurst).sum +
                      LinkLayerWakeProgress.arpSlotBurst x := by
                  intro l; induction l with
                  | nil => intro _ _ hm; simp at hm
                  | cons a tl iht =>
                    intro m x hm
                    cases m with
                    | zero => simp; omega
                    | succ m' =>
                      have hm' : m' < tl.length := Nat.lt_of_succ_lt_succ hm
                      have := iht m' x hm'
                      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
                      omega
                have hset := hsum_set sb.neighbours.val j
                  { rw0 with kept := .Empty, «until» := core.num.U64.saturating_add now0 UNREACHABLE_MS, want := .No } hj
                have h0 : LinkLayerWakeProgress.arpSlotBurst
                    { rw0 with kept := .Empty, «until» := core.num.U64.saturating_add now0 UNREACHABLE_MS, want := .No } = 0 := rfl
                omega
              have hle : LinkLayerWakeProgress.linkBurst su ≤ LinkLayerWakeProgress.linkBurst sb := by
                unfold LinkLayerWakeProgress.linkBurst; rw [hcore, howed, hdad, hrs]; omega
              exact ih.trans hle
          exact hscan_le hscan4
        have hs4_nd : s4.nd = s3.nd := by rw [hfields4]
        have hs4_now : s4.now = s3.now := by rw [hfields4]
        have hs4_due : s4.due = s3.due := by rw [hfields4]
        have hs4_ow : s4.owed = s3.owed ∧ s4.owed_start = s3.owed_start ∧ s4.owed_len = s3.owed_len := by
          rw [hfields4]; exact ⟨rfl, rfl, rfl⟩
        have hsol4 : SolicitAtInv s4 := by unfold SolicitAtInv; rw [hs4_nd]; exact hsol3
        have hlt_due : s4.now.val < s4.due.val := by
          have : ¬ (s1.now.val ≥ s3.due.val) := fun h => hge_due h
          dsimp only [s1] at this; rw [hs4_now, hs4_due, hs3_now]; omega
        obtain ⟨len', dad', ns', src', rs', nd_ready_len_post⟩ :=
          LinkLayerNdWire.nd_ready_len_spec s4 s4.now inv4.own_len_le
        have hdad' := nd_ready_len_post.dad_run
        have hns' := nd_ready_len_post.ns_run
        have hsrc' := nd_ready_len_post.assigned
        have hrs' := nd_ready_len_post.rs_run
        have hrl' := nd_ready_len_post.len_run
        have hiff0' := nd_ready_len_post.len_zero_iff
        have hlen0 : len'.val = 0 := nd_ready_len_zero_of_lt_due inv4 hsol4 hlt_due len' hrl'
        have hrl_0 : discovery.Link.nd_ready_len Mem s4 s4.now = ok 0#usize := by
          rw [hrl']; congr 1; exact UScalar.eq_of_val_eq hlen0
        obtain ⟨hdad_eq, hns_eq, hrs_f⟩ := hiff0'.mp hlen0
        have hadv4 : fictionet_layer_link.Link.advance Mem s4 now = ok s4 := by
          rw [advance_spec]
          have hnot : ¬ (callNow now > s4.now) := by intro h; have : s4.now.val < (callNow now).val := h; rw [hs4_now, hs3_now, callNow_val] at this; omega
          simp only [hnot, ↓reduceIte]
        obtain ⟨ready4, ready_owed_offset_post⟩ :=
          LinkLayerProgress.ready_owed_offset_spec s4 inv4.owed_start_lt inv4.owed_len_le
        have hready4 := ready_owed_offset_post.off_run
        have hready4_le := ready_owed_offset_post.le
        have hready4_at := ready_owed_offset_post.at_off
        have hready4_eq : ready4 = s4.owed_len := by
          by_contra hne
          have hlt_d : ready4.val < s3.owed_len.val := by
            have : ready4.val ≠ s4.owed_len.val := fun e => hne (UScalar.eq_of_val_eq e)
            rw [hs4_ow.2.2] at this hready4_le; omega
          obtain ⟨out_p, hget_p, hres_p⟩ := hready_prev ready4.val (by rw [hreq_eq]; exact hlt_d)
          have hat := hready4_at (by rw [hs4_ow.2.2]; exact hlt_d)
          rw [hs4_ow.1, hs4_ow.2.1, hs4_ow.2.2] at hat
          rw [hget_p] at hat; dsimp only at hat; rw [hres_p] at hat; cases hat
        have hwnr_f : ∀ out : Slice U8, discovery.Link.write_nd_ready Mem s4 s4.now out = ok (false, s4, out) := by
          intro out
          unfold discovery.Link.write_nd_ready
          rw [hdad', Std.bind_ok]
          have h1 : ¬ (dad' < s4.nd.own_len) := fun h => by have : dad'.val < s4.nd.own_len.val := h; omega
          have h2 : ¬ (ns' < 8#usize) := fun h => by have : ns'.val < 8 := h; omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1), hns', Std.bind_ok,
            LinkLayerNdWire.nd_cache_len_spec, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false h2),
            hrs', Std.bind_ok, hrs_f]; simp
        have hemit_lt : ∀ out s'' out', linkLayer.emit s4 now out = ok (s'', out') →
            LinkLayerWakeProgress.linkBurst s'' < LinkLayerWakeProgress.linkBurst s := by
          intro out s'' out' hemit
          change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s4 now out = _ at hemit
          unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at hemit
          rw [hadv4, Std.bind_ok, hready4, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hready4_eq),
            hwnr_f out, Std.bind_ok] at hemit
          simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hemit
          have hlt := write_request_burst_lt idx out out' hwanted hidx_lt hemit
          omega
        refine ⟨fun out s'' out' _ hemit => hemit_lt out s'' out' hemit, fun f s'' huns => ?_⟩
        have hnot_gt0 : ¬ (0#usize > 0#usize) := by intro h; have : (0 : Nat) < 0 := h; omega
        have h60 : MIN_FRAME.val = 60 := by simp [MIN_FRAME]
        change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem s4 now f = _ at huns
        unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent at huns
        rw [hadv4, Std.bind_ok, hready4, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hready4_eq)] at huns
        obtain ⟨lenx, dadx, _, _, _, nd_ready_len_post⟩ :=
          LinkLayerNdWire.nd_ready_len_spec s4 s4.now inv4.own_len_le
        have hdadx := nd_ready_len_post.dad_run
        have hlenx := nd_ready_len_post.len_run
        have hiffx := nd_ready_len_post.len_zero_iff
        have hl0 : lenx.val = 0 := by rw [hrl_0, ok.injEq] at hlenx; rw [← hlenx]; rfl
        have hdx : dadx.val = s4.nd.own_len.val := (Iff.mp hiffx hl0).1
        have hnx : ¬ (dadx < s4.nd.own_len) := by
          intro h; have : dadx.val < s4.nd.own_len.val := h; omega
        rw [hdadx, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hnx)] at huns
        unfold fictionet_layer_link.Link.drop_unsent at huns
        rw [ite_eq_left_of_eq_true _ _ (eq_true hready4_eq),
          hrl_0, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hnot_gt0), hreq4, Std.bind_ok] at huns
        have hle_scr : MIN_FRAME ≤ Slice.len (Array.repeat 96#usize 0#u8).to_slice := by
          have size : (Slice.len (Array.repeat 96#usize 0#u8).to_slice).val = 96 := by
            simp [Slice.len, Slice.length, Array.val_to_slice, Array.repeat_val]
          change MIN_FRAME.val ≤ _
          rw [size, h60]; decide
        obtain ⟨s_scr, back, hscr, -⟩ := scratch_slice_ok MIN_FRAME (by omega)
        simp only [uncurry_apply_pair, core.option.Option.is_some, Option.isSome_some,
          ↓reduceIte, lift, Std.bind_ok] at huns
        rw [ite_eq_left_of_eq_true _ _ (eq_true hle_scr), hscr, Std.bind_ok] at huns
        simp only [uncurry_apply_pair] at huns
        obtain ⟨⟨s2', out2'⟩, hem, huns⟩ := bind_ok_elim huns
        simp only [uncurry_apply_pair, ok.injEq] at huns; subst huns
        have hem' : linkLayer.emit s4 now s_scr = ok (s2', out2') := by
          rw [← emit_eq_at_now s4 now (by rw [hs4_now, hs3_now]; exact hnow_le_now1)]; exact hem
        exact Or.inl (hemit_lt s_scr s2' out2' hem')
  · -- Branch B: queued `owed` entry popped
    rw [ite_eq_right_of_eq_false _ _ (eq_false hreq_eq), array_as_ref_eq, Std.bind_ok] at hprep
    have hready_lt : ready.val < s3.owed_len.val := by
      have : ready.val ≠ s3.owed_len.val := fun e => hreq_eq (UScalar.eq_of_val_eq e); omega
    have h8 : s3.owed.to_slice.len = 8#usize :=
      UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, s3.owed.property])
    rw [h8] at hprep
    obtain ⟨idx, hidx, hidx_mod, hidx_lt⟩ : ∃ idx : Usize, ring_at s3.owed_start ready 8#usize = ok idx ∧
        idx.val = (s3.owed_start.val + ready.val) % 8 ∧ idx.val < 8 := by
      have h8v : (8#usize).val = 8 := rfl
      obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s3.owed_start ready 8#usize
        (by rw [h8v]; exact inv3.owed_start_lt)
        (by rw [h8v]; have := inv3.owed_len_le; omega) (by decide)
      rw [h8v] at hidxv
      exact ⟨idx, hidx, hidxv, by rw [hidxv]; exact Nat.mod_lt _ (show 0 < 8 by decide)⟩
    rw [hidx, Std.bind_ok] at hprep
    obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s3.owed.to_slice idx
        (by simp [Slice.length, Array.val_to_slice, s3.owed.property]; exact hidx_lt))
    rw [hitem, Std.bind_ok] at hprep
    obtain ⟨n_len, owed_len_of_post⟩ := LinkLayerNdWire.owed_len_of_spec item
    have hn_ok := owed_len_of_post.run
    have hn_arp := owed_len_of_post.arp_len
    rw [hn_ok, Std.bind_ok, ok.injEq, Prod.mk.injEq] at hprep
    obtain ⟨hhd_eq, hs'_eq⟩ := hprep
    cases hhd_eq; subst hs'_eq
    have hring_get : (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8)[ready.val]? = some item := by
      unfold ringElems
      rw [List.getElem?_map, List.getElem?_range hready_lt, Option.map_some]
      congr 1
      rw [← hidx_mod, LinkStationSend.getD_eq _ _ _ (by rw [s3.owed.property]; exact hidx_lt)]
      simpa [Array.val_to_slice] using hitemv.symm
    have hn_le96 : n_len.val ≤ 96 := by
      cases hitem_case : item with
      | Arp arp =>
        have hn60 : n_len = MIN_FRAME := hn_arp arp hitem_case
        rw [hn60]; simp [MIN_FRAME]
      | Nd out_nd =>
        have hmem_nd : Owed.Nd out_nd ∈ ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8 :=
          List.mem_of_getElem? (by rwa [hitem_case] at hring_get)
        obtain ⟨_, live, -, -, hlive⟩ := inv3.owed_nd_rel
        have hout_mem : out_nd ∈ owedNds (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8) :=
          List.mem_filterMap.mpr ⟨.Nd out_nd, hmem_nd, rfl⟩
        obtain ⟨sol, -, hrel_nd⟩ := LinkLayerNdCore.list_forall2_mem_left hlive hout_mem
        obtain ⟨target, -, hhdr, -⟩ := hrel_nd.header_source
        exact nd_na_len_le_96 out_nd n_len ⟨_, _, _, target, hhdr⟩ (by rwa [hitem_case] at hn_ok)
    have hemit_lt : ∀ out s'' out', linkLayer.emit s3 now out = ok (s'', out') →
        LinkLayerWakeProgress.linkBurst s'' < LinkLayerWakeProgress.linkBurst s := by
      intro out s'' out' hemit
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s3 now out = _ at hemit
      unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at hemit
      rw [hadv3, Std.bind_ok, hready, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hreq_eq)] at hemit
      obtain ⟨item', s_pop, pop_owed_post⟩ :=
        pop_owed_spec s3 ready inv3.owed_start_lt inv3.owed_len_le hready_lt
      have hpop := pop_owed_post.run
      have hs_pop_len := pop_owed_post.owed_len_dec
      have hs_pop_eq := pop_owed_post.frame
      have hsplit := pop_owed_post.split
      have hring_pop := pop_owed_post.ring
      rw [hpop, Std.bind_ok] at hemit
      have hs''_pop : s'' = s_pop := by
        cases item' with
        | Arp _ =>
          obtain ⟨_, -, hemit⟩ := bind_ok_elim hemit
          rw [ok.injEq, Prod.mk.injEq] at hemit; exact hemit.1.symm
        | Nd _ =>
          obtain ⟨_, -, hemit⟩ := bind_ok_elim hemit
          obtain ⟨⟨_, _⟩, -, hemit⟩ := bind_ok_elim hemit
          obtain ⟨_, -, hemit⟩ := bind_ok_elim hemit
          rw [ok.injEq, Prod.mk.injEq] at hemit; exact hemit.1.symm
      rw [hs''_pop]
      have hcore_le : LinkLayerWakeProgress.coreWakeRank s_pop ≤ LinkLayerWakeProgress.coreWakeRank s3 := by
        have hnd_eq : s_pop.nd = s3.nd := by rw [hs_pop_eq]
        have hunres_le : LinkLayerProgress.unresolvedNoCacheCount s_pop ≤ LinkLayerProgress.unresolvedNoCacheCount s3 := by
          unfold LinkLayerProgress.unresolvedNoCacheCount
          rw [hring_pop, hnd_eq]
          conv_rhs => rw [hsplit]
          simp only [List.countP_append, List.countP_cons]
          omega
        have hkn_le : LinkLayerWakeProgress.knownNdCount s_pop ≤ LinkLayerWakeProgress.knownNdCount s3 := by
          unfold LinkLayerWakeProgress.knownNdCount
          rw [hring_pop]
          conv_rhs => rw [hsplit]
          simp only [List.countP_append, List.countP_cons]
          omega
        unfold LinkLayerWakeProgress.coreWakeRank
        rw [hnd_eq]; omega
      have hrest_eq : LinkLayerWakeProgress.dadUnsentCount s_pop = LinkLayerWakeProgress.dadUnsentCount s3 ∧
          LinkLayerWakeProgress.rsBurst s_pop = LinkLayerWakeProgress.rsBurst s3 ∧
          LinkLayerWakeProgress.arpBurst s_pop = LinkLayerWakeProgress.arpBurst s3 := by
        unfold LinkLayerWakeProgress.dadUnsentCount LinkLayerWakeProgress.rsBurst LinkLayerWakeProgress.arpBurst
        rw [hs_pop_eq]; exact ⟨rfl, rfl, rfl⟩
      have hlt_s3 : LinkLayerWakeProgress.linkBurst s_pop < LinkLayerWakeProgress.linkBurst s3 := by
        unfold LinkLayerWakeProgress.linkBurst
        rw [hrest_eq.1, hrest_eq.2.1, hrest_eq.2.2, hs_pop_len]; omega
      exact Nat.lt_of_lt_of_le hlt_s3 hb3_le
    refine ⟨fun out s'' out' _ hemit => hemit_lt out s'' out' hemit, fun f s'' huns => ?_⟩
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem s3 now f = _ at huns
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent at huns
    rw [hadv3, Std.bind_ok, hready, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hreq_eq)] at huns
    unfold fictionet_layer_link.Link.drop_unsent at huns
    rw [ite_eq_right_of_eq_false _ _ (eq_false hreq_eq), mem_owed_ref, Std.bind_ok, h8] at huns
    dsimp only at huns
    rw [hidx, Std.bind_ok, hitem, Std.bind_ok, hn_ok, Std.bind_ok] at huns
    have hle_scr : n_len ≤ Slice.len (Array.repeat 96#usize 0#u8).to_slice := by
      have : (Slice.len (Array.repeat 96#usize 0#u8).to_slice).val = 96 := by
        simp [Slice.len, Slice.length, Array.val_to_slice, Array.repeat_val]
      scalar_tac
    obtain ⟨s_scr, back, hscr, -⟩ := scratch_slice_ok n_len hn_le96
    simp only [lift, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hle_scr)] at huns
    rw [hscr, Std.bind_ok] at huns
    simp only [uncurry_apply_pair] at huns
    obtain ⟨⟨s2', out2'⟩, hem, huns⟩ := bind_ok_elim huns
    simp only [uncurry_apply_pair, ok.injEq] at huns; subst huns
    have hem' : linkLayer.emit s3 now s_scr = ok (s2', out2') := by
      rw [← emit_eq_at_now s3 now (by rw [hs3_now]; exact hnow_le_now1)]; exact hem
    exact Or.inl (hemit_lt s_scr s2' out2' hem')

end LinkLayerTop
