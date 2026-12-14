import LinkLayer.Effect.Header
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.Held
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.ResCap.Preserve
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.WakeProgress.PruneOwed
import LinkLayer.Step.Arp.Free
import LinkLayer.Step.Arp.Resolve4
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Deps.NdReady
import LinkLayer.Top.Deps.SolicitAtInv
import LinkLayer.Top.Deps.Takes
import LinkLayer.Top.Deps.TopDeps

/-! # Top-level RFC refinement proof for `Link<Arrays>`

This file: `link_pull_spec`, `link_arrive_spec`, `link_call_spec`, `link_want_spec`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerTop

local macro "memInst!" : term =>
  `(fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32)

local macro "arrayLink!" : term =>
  `(fictionet_layer_link.Link fictionet_layer_link.memory.Arrays
      (Std.Array Std.U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 4#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize) (Std.Array fictionet_layer_link.OwedUp 32#usize))

local macro "arrayArenas!" : term =>
  `(fictionet_layer_link.memory.Arenas fictionet_layer_link.memory.Arrays
      (Std.Array Std.U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 4#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize) (Std.Array fictionet_layer_link.OwedUp 32#usize))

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
    | .TooLarge _ => StackBoundary.SendRefusal.tooLarge
    | .LocalNetwork => StackBoundary.SendRefusal.localNetwork
    | .AddressUnreachable6 => StackBoundary.SendRefusal.addressUnreachable6)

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
    ($config).neighbours6.val ≤ 8 ∧ ($config).routers6.val ≤ 2 ∧ ($config).destinations6.val ≤ 8 ∧ ($config).owed.val ≤ 8)

/-- `MeetsRfc.pull` for `ArrayLink`. -/
theorem link_pull_spec {c : _root_.Link.Calls.Config} (deps : TopDeps c)
    {s l h} (now : U64) (hrel : TopRel c s l h) :
    ∃ p s' es, linkTakes.pull s now = ok (p, s') ∧
      TopRel c s' (l ++ es) (h ++ Machines.Calls.pulled p) ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
      ∀ x, p = .Up x → ∀ why, True → ∃ s'' es', linkTakes.refused s' now why = ok s'' ∧
        TopRel c s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
          ((_root_.Link.Calls.rfc c).clock (l ++ es) now)
          ((_root_.Link.Calls.rfc c).clock (l ++ es) now) := by
  obtain ⟨q, hrun, hkept, inv, hsol, ⟨hcap, hfresh⟩, hquiet, hlate, hqn⟩ := hrel
  by_cases hfast : (s.owed_up_len = 0#usize) && (now < s.due) && (now < s.arp_due)
  · refine ⟨.Nothing, s, [], ?_, ⟨q, by simpa using hrun, by simpa [Machines.Calls.pulled] using hkept, inv, hsol, ⟨hcap, hfresh⟩, hquiet, hlate, hqn⟩,
      by simp [Machines.Rfc.At], fun hrec => by simpa using hrec, fun _ hc => by cases hc⟩
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = _
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
    rw [ite_eq_left_of_eq_true _ _ (eq_true hfast)]
  · obtain ⟨p, s', es, q', pull_owed_post⟩ :=
      pull_owed_spec deps inv hsol now
    have hpo := pull_owed_post.run
    have hp_cases := pull_owed_post.cases
    have hrun_es := pull_owed_post.runs
    have hb := pull_owed_post.below_nil
    have ha := pull_owed_post.above_nil
    have hu := pull_owed_post.up_out
    have hd := pull_owed_post.down_nil
    have htime := pull_owed_post.time_ok
    have inv' := pull_owed_post.inv
    have hsol' := pull_owed_post.solicit_at
    have hs'_now := pull_owed_post.now_eq
    have hclean := pull_owed_post.clean
    have hpull : linkTakes.pull s now = ok (p, s') := by
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = _
      unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      rw [ite_eq_right_of_eq_false _ _ (eq_false hfast)]
      exact hpo
    have hclk_q' : q'.arp.clock = max s.now.val (min now.val (U64.max - 1)) := by
      rw [inv'.clock_eq, hs'_now]
    obtain ⟨es_all, qf, finish_topRel_post⟩ :=
      finish_topRel (quiet := hquiet) (late := hlate) (qnext := hqn) hrun hkept inv hrun_es
        (xs := Machines.Calls.pulled p)
        (by rcases hp_cases with rfl | ⟨x, rfl⟩ <;> simpa [Machines.Calls.pulled, Machines.Calls.tookBelow] using hb)
        (by rcases hp_cases with rfl | ⟨x, rfl⟩ <;> simpa [Machines.Calls.pulled, Machines.Calls.tookAbove] using ha)
        (by rcases hp_cases with rfl | ⟨x, rfl⟩
            · rw [hu]; exact .nil
            · rw [hu]; exact .cons rfl .nil)
        (by rcases hp_cases with rfl | ⟨x, rfl⟩ <;> (rw [hd]; exact .nil))
        htime inv' hsol' (LinkLayerWakeProgress.pull_preserves_resolution_capacity inv hcap hpull)
        hclk_q' hclean
    have hrun_all := finish_topRel_post.runs
    have hrel' := finish_topRel_post.rel
    have hat := finish_topRel_post.at_time
    have hon := finish_topRel_post.on_time
    have invf := finish_topRel_post.inv
    have hsolf := finish_topRel_post.solicit_at
    have hfreshf := finish_topRel_post.table_fresh
    refine ⟨p, s', es_all, hpull, hrel', hat, hon, ?_⟩
    intro x hp_up why _
    subst hp_up
    obtain ⟨q_r, hrun_r, hkept_r, inv_r, hsol_r, ⟨hcap_r, hfresh_r⟩, hquiet_r, hlate_r, hqn_r⟩ := hrel'
    obtain ⟨href, hst_t, hbt, hat', hut, hdt, htt, -⟩ := refused_spec inv_r now why
    have hrun_t : Machines.Rfc.Runs (fun x => x = q_r) (_root_.Link.Calls.Step c) [.station .taken] q_r :=
      runs_single hst_t
    have hkept'' : Machines.Calls.Kept (_root_.Link.Calls.rfc c) linkReading
        (l ++ es_all ++ [.station .taken]) (h ++ [.up (.record x), .above (.refusal why)]) := by
      have hxs : h ++ [.up (.record x), .above (.refusal why)] =
          (h ++ Machines.Calls.pulled (.Up x)) ++ [.above (.refusal why)] := by
        simp [Machines.Calls.pulled, List.append_assoc]
      rw [hxs]
      exact kept_extend hrun_r hrun_t hkept_r (by simp [Machines.Calls.tookBelow, hbt])
        (by simp [Machines.Calls.tookAbove, hat', linkReading])
        (by simp [Machines.Calls.ups, hut]) (by simp [Machines.Calls.downs, hdt])
    have hon' : Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_all) [.station .taken]
        ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) := by
      rw [clock_eq_max hrun_r inv_r now]
      exact onTime_of_cleanAt hrun_r hrun_t inv_r inv_r hquiet_r (le_max_left _ _)
        (by rw [inv_r.clock_eq]; exact le_max_left _ _) id
    exact ⟨s', [.station .taken], href,
      ⟨q_r, runs_append hrun_r hrun_t, hkept'', inv_r, hsol_r, ⟨hcap_r, hfresh_r⟩, hquiet_r, hlate_r, hqn_r⟩,
      at_of_time_eq (by simp [htt]), hon'⟩

/-- `MeetsRfc.arrive` for `ArrayLink`. -/
theorem link_arrive_spec {c : _root_.Link.Calls.Config} (deps : TopDeps c)
    {s l h} (now : U64) (below : fictionet_interface_frames.Wire (Slice U8))
    (hrel : TopRel c s l h) :
    ∃ a s', linkTakes.arrive s now below = ok (a, s') ∧
      Machines.Calls.Hands (fun _ _ => True) below a ∧
      ((∃ es, TopRel c s' (l ++ es) (h ++ .below below :: Machines.Calls.answer a) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
        (a = .Held → Machines.Calls.HeldThen linkTakes (_root_.Link.Calls.rfc c)
          (fun _ _ => True) (TopRel c) s' (l ++ es) (h ++ [.below below]) now) ∧
        ∀ x, a = .Up x → ∀ why, True → ∃ s'' es', linkTakes.refused s' now why = ok s'' ∧
          TopRel c s'' (l ++ es ++ es') (h ++ .below below :: Machines.Calls.answer a ++ [.above (.refusal why)]) ∧
          (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
            ((_root_.Link.Calls.rfc c).clock (l ++ es) now)
            ((_root_.Link.Calls.rfc c).clock (l ++ es) now)) ∨
       (a = .Done ∧ (Machines.Calls.OwesPrepare linkTakes s now ∨ Machines.Calls.HeldBack linkTakes s now) ∧
        (_root_.Link.Calls.rfc c).controlOnly l (linkReading.below (Machines.Calls.downs h) (.record below)) ∧
        ∃ es, TopRel c s' (l ++ es) (h ++ [.offered below]) ∧
          (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
            ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now))) := by
  obtain ⟨q, hrun, hkept, inv, hsol, ⟨hcap, hfresh⟩, hquiet, hlate, hqn⟩ := hrel
  obtain ⟨a, s', es, q', arrive_dispatch_post⟩ :=
    deps.arrive_dispatch_spec inv now below
  have harr := arrive_dispatch_post.run
  have ha_cases := arrive_dispatch_post.cases
  have hrun_es := arrive_dispatch_post.runs
  have ha := arrive_dispatch_post.above_nil
  have hd := arrive_dispatch_post.down_nil
  have htime := arrive_dispatch_post.time_ok
  have inv' := arrive_dispatch_post.inv
  have hnow_eq := arrive_dispatch_post.now_eq
  have hclean := arrive_dispatch_post.clean
  have hbranch := arrive_dispatch_post.below_eq
  have hsol' : SolicitAtInv s' := arrive_preserves_solicitAtInv harr inv.medium hsol
  have hcap' : ResolutionCapacity s' := LinkLayerResCap.arrive_preserves_resolution_capacity inv hcap harr
  have hhands : Machines.Calls.Hands (fun _ _ => True) below a := by cases a <;> trivial
  have hclk_q' : q'.arp.clock = max s.now.val (min now.val (U64.max - 1)) := by
    rw [inv'.clock_eq, hnow_eq]
  refine ⟨a, s', harr, hhands, ?_⟩
  rcases hbranch with ⟨hb, hu⟩ | ⟨rfl, howes, hctrl, hb, hu⟩
  · left
    obtain ⟨es_all, qf, finish_topRel_post⟩ :=
      finish_topRel (quiet := hquiet) (late := hlate) (qnext := hqn) hrun hkept inv hrun_es
        (xs := .below below :: Machines.Calls.answer a)
        (by rcases ha_cases with rfl | ⟨x, rfl⟩ <;> simpa [Machines.Calls.answer, Machines.Calls.tookBelow, linkReading] using hb)
        (by rcases ha_cases with rfl | ⟨x, rfl⟩ <;> simpa [Machines.Calls.answer, Machines.Calls.tookAbove] using ha)
        (by rcases ha_cases with rfl | ⟨x, rfl⟩
            · rw [hu]; exact .nil
            · rw [hu]; exact .cons rfl .nil)
        (by rcases ha_cases with rfl | ⟨x, rfl⟩ <;> (rw [hd]; exact .nil))
        htime inv' hsol' hcap' hclk_q' hclean
    have hrel' := finish_topRel_post.rel
    have hat := finish_topRel_post.at_time
    have hon := finish_topRel_post.on_time
    refine ⟨es_all, hrel', hat, hon, ?_, ?_⟩
    · intro hheld; rcases ha_cases with h | ⟨_, h⟩ <;> rw [h] at hheld <;> cases hheld
    · intro x ha_up why _
      subst ha_up
      obtain ⟨q_r, hrun_r, hkept_r, inv_r, hsol_r, ⟨hcap_r, hfresh_r⟩, hquiet_r, hlate_r, hqn_r⟩ := hrel'
      obtain ⟨href, hst_t, hbt, hat', hut, hdt, htt, -⟩ := refused_spec inv_r now why
      have hrun_t : Machines.Rfc.Runs (fun x => x = q_r) (_root_.Link.Calls.Step c) [.station .taken] q_r :=
        runs_single hst_t
      have hkept'' : Machines.Calls.Kept (_root_.Link.Calls.rfc c) linkReading
          (l ++ es_all ++ [.station .taken])
          (h ++ .below below :: Machines.Calls.answer (.Up x) ++ [.above (.refusal why)]) := by
        have hxs : h ++ .below below :: Machines.Calls.answer (.Up x) ++ [.above (.refusal why)] =
            (h ++ .below below :: Machines.Calls.answer (.Up x)) ++ [.above (.refusal why)] := by
          simp [List.append_assoc]
        rw [hxs]
        exact kept_extend hrun_r hrun_t hkept_r (by simp [Machines.Calls.tookBelow, hbt])
          (by simp [Machines.Calls.tookAbove, hat', linkReading])
          (by simp [Machines.Calls.ups, hut]) (by simp [Machines.Calls.downs, hdt])
      have hon' : Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_all) [.station .taken]
          ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) := by
        rw [clock_eq_max hrun_r inv_r now]
        exact onTime_of_cleanAt hrun_r hrun_t inv_r inv_r hquiet_r (le_max_left _ _)
          (by rw [inv_r.clock_eq]; exact le_max_left _ _) id
      exact ⟨s', [.station .taken], href,
        ⟨q_r, runs_append hrun_r hrun_t, hkept'', inv_r, hsol_r, ⟨hcap_r, hfresh_r⟩, hquiet_r, hlate_r, hqn_r⟩,
        at_of_time_eq (by simp [htt]), hon'⟩
  · right
    obtain ⟨es_all, qf, finish_topRel_post⟩ :=
      finish_topRel (quiet := hquiet) (late := hlate) (qnext := hqn) hrun hkept inv hrun_es
        (xs := [.offered below])
        (by simpa [Machines.Calls.tookBelow] using hb)
        (by simpa [Machines.Calls.tookAbove] using ha)
        (by rw [hu]; exact .nil)
        (by rw [hd]; exact .nil)
        htime inv' hsol' hcap' hclk_q' hclean
    have hrel' := finish_topRel_post.rel
    have hat := finish_topRel_post.at_time
    have hon := finish_topRel_post.on_time
    exact ⟨rfl, howes, hctrl, es_all, hrel', hat, hon⟩

/-- `MeetsRfc.call` for `ArrayLink` (all 5 `LinkCall` constructors). -/
theorem link_call_spec {c : _root_.Link.Calls.Config} (deps : TopDeps c)
    {s l h} (now : U64) (call : fictionet_interface_packets.LinkCall)
    (hadm : linkApi.admits s call) (hrel : TopRel c s l h) :
    ∃ x s' es, linkApi.call s now call = ok (x, s') ∧
      TopRel c s' (l ++ es) (h ++ [.above (.call call), .up (.answer x)]) ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
  obtain ⟨q, hrun, hkept, inv, hsol, ⟨hcap, hfresh⟩, hquiet, hlate, hqn⟩ := hrel
  have hclk := clock_eq_max hrun inv now
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
  have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  -- Step 1: tick to `now1`
  obtain ⟨m_tick, hm_tick⟩ := _root_.Link.Calls.exists_missedAt c q.nd now1.val
  let q1 : _root_.Link.Calls.State := { q.at now1.val with nd := { q.nd with missedDeadline := m_tick } }
  have hstep1 : _root_.Link.Calls.Step c q (.tick now1.val) q1 :=
    ⟨by rw [inv.clock_eq]; exact hle, m_tick, hm_tick, rfl⟩
  have hrun1 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [.tick now1.val] q1 :=
    runs_single hstep1
  have inv1 : StateInv c s1 q1 :=
    (inv.tick now1 hle).with_missedDeadline m_tick (fun hm => hm_tick.mpr (Or.inl hm))
  have hsol1 : SolicitAtInv s1 := solicitAtInv_tick hsol now1
  have hclean1 : CleanAt c s q (max s.now.val (min now.val (U64.max - 1))) → CleanAt c s1 q1 now1.val := by
    intro hcl
    rw [← hnow1_val] at hcl
    have hcl_t := cleanAt_tick inv hle hcl
    have hm_f : m_tick = false := by
      cases hm : m_tick with
      | false => rfl
      | true =>
        exfalso; rcases hm_tick.mp hm with h1 | h2
        · rw [hcl.1] at h1; cases h1
        · exact hcl.2.1 h2
    exact cleanAt_of_nd_eq hcl_t (le_refl _)
      (by change { q.nd with missedDeadline := false } = q.nd; exact nd_with_missed_false hcl.1) hm_f rfl rfl
  cases call with
  | Address4 rq =>
    obtain ⟨s2, q2, address4_post⟩ := address4_spec inv1 rq
    have haddr4 := address4_post.run
    have hstep2 := address4_post.step
    have inv2 := address4_post.inv
    have hcall : linkApi.call s now (.Address4 rq) = ok (.Done, s2) := by
      change fictionet_layer_link.Link.call Mem s now (.Address4 rq) = _
      unfold fictionet_layer_link.Link.call
      rw [advance_spec, Std.bind_ok]
      change (do let s2' ← fictionet_layer_link.Link.address4 Mem s1 rq; ok (fictionet_interface_packets.LinkAnswer.Done, s2')) = _
      rw [haddr4, bind_tc_ok]
    have hs2_fields : s2.nd = s1.nd ∧ s2.now = s1.now ∧ s2.address = s1.address ∧
        s2.owed = s1.owed ∧ s2.owed_start = s1.owed_start ∧ s2.owed_len = s1.owed_len := by
      cases rq with
      | Install a =>
        unfold fictionet_layer_link.Link.address4 at haddr4
        dsimp only at haddr4
        rw [ours_spec s1 a inv1.addrs4_len, Std.bind_ok] at haddr4
        by_cases hm : a ∈ s1.addresses.val.take s1.addresses_len.val
        · simp only [hm, decide_true, ↓reduceIte, ok.injEq] at haddr4; subst haddr4; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, array_as_mut_eq, Std.bind_ok] at haddr4
          change (if s1.addresses_len < s1.addresses.to_slice.len then do let places1 ← s1.addresses.to_slice.update s1.addresses_len a; let i1 ← s1.addresses_len + 1#usize; let i2 ← fictionet_layer_link.Link.next_arp Mem { s1 with addresses := arrayMutBack s1.addresses places1, addresses_len := i1 }; ok { s1 with addresses := arrayMutBack s1.addresses places1, addresses_len := i1, arp_due := i2 } else ok { s1 with addresses := arrayMutBack s1.addresses s1.addresses.to_slice }) = ok s2 at haddr4
          by_cases hlt4 : s1.addresses_len.val < 4
          · have hlt : s1.addresses_len < s1.addresses.to_slice.len := by
              simp [Slice.len, Array.val_to_slice, s1.addresses.property]; scalar_tac
            rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at haddr4
            obtain ⟨pl1, hpl1, -⟩ := LinkStationSend.ok_of_spec
              (Slice.update_spec s1.addresses.to_slice s1.addresses_len a
                (by simp [Slice.length, Array.val_to_slice, s1.addresses.property]; exact hlt4))
            obtain ⟨nl, hnl, -⟩ := LinkStationSend.ok_of_spec
              (Usize.add_spec (x := s1.addresses_len) (y := 1#usize) (by scalar_tac))
            simp only [hpl1, hnl, Std.bind_ok] at haddr4
            let s_tmp : ArrayLink := { s1 with addresses := arrayMutBack s1.addresses pl1, addresses_len := nl }
            obtain ⟨due, hdue, -, -⟩ := next_arp_spec s_tmp
            change (do let due ← fictionet_layer_link.Link.next_arp Mem s_tmp; ok { s_tmp with arp_due := due }) = ok s2 at haddr4
            simp only [hdue, Std.bind_ok, ok.injEq] at haddr4; subst haddr4
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          · have hnot_lt : ¬ (s1.addresses_len < s1.addresses.to_slice.len) := by
              intro h
              have h4 : s1.addresses.to_slice.len.val = 4 := by
                simp [Slice.len, Array.val_to_slice, s1.addresses.property]
              have hlt : s1.addresses_len.val < s1.addresses.to_slice.len.val := h
              omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_lt), ok.injEq] at haddr4; subst haddr4
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | Withdraw a =>
        unfold fictionet_layer_link.Link.address4 fictionet_layer_link.Link.withdraw4 at haddr4
        dsimp only at haddr4
        obtain ⟨at', place4_post⟩ := place4_spec s1 a inv1.addrs4_len
        have hat' := place4_post.run
        have hat'_le := place4_post.le
        rw [hat', Std.bind_ok] at haddr4
        by_cases heq : at' = s1.addresses_len
        · rw [ite_eq_left_of_eq_true _ _ (eq_true heq), ok.injEq] at haddr4; subst haddr4
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · simp only [heq, ↓reduceIte, array_as_mut_eq, Std.bind_ok] at haddr4
          have hat'_lt : at'.val < s1.addresses_len.val := by
            have : at'.val ≠ s1.addresses_len.val := fun e => heq (UScalar.eq_of_val_eq e); omega
          obtain ⟨pl1, hpl1, hpl1_len, -⟩ := withdraw4_loop_spec s1.addresses_len inv1.addrs4_len
            (s1.addresses_len.val - 1 - at'.val) s1.addresses.to_slice at'
            (by simp [Array.val_to_slice, s1.addresses.property]) hat'_lt rfl
          change (do let places1 ← fictionet_layer_link.Link.withdraw4_loop s1.addresses_len at' s1.addresses.to_slice; let i ← s1.addresses_len - 1#usize; let places2 ← places1.update i 0#u32; let i1 ← fictionet_layer_link.Link.next_arp Mem { s1 with addresses := arrayMutBack s1.addresses places2, addresses_len := i }; ok { s1 with addresses := arrayMutBack s1.addresses places2, addresses_len := i, arp_due := i1 }) = ok s2 at haddr4
          simp only [hpl1, Std.bind_ok] at haddr4
          have hpos : 0 < s1.addresses_len.val := by omega
          obtain ⟨nl, hnl, hnlv⟩ := LinkStationSend.ok_of_spec
            (Usize.sub_spec (x := s1.addresses_len) (y := 1#usize) (by scalar_tac))
          simp only [hnl, Std.bind_ok] at haddr4
          obtain ⟨pl2, hpl2, -⟩ := LinkStationSend.ok_of_spec
            (Slice.update_spec pl1 nl 0#u32 (by
              have := inv1.addrs4_len; have h1v : (1#usize).val = 1 := rfl; simp [Slice.length, hpl1_len]; omega))
          simp only [hpl2, Std.bind_ok] at haddr4
          let s_tmp : ArrayLink := { s1 with addresses := arrayMutBack s1.addresses pl2, addresses_len := nl }
          obtain ⟨due, hdue, -, -⟩ := next_arp_spec s_tmp
          change (do let due ← fictionet_layer_link.Link.next_arp Mem s_tmp; ok { s_tmp with arp_due := due }) = ok s2 at haddr4
          simp only [hdue, Std.bind_ok, ok.injEq] at haddr4; subst haddr4
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hq2_nd : q2.nd = q1.nd ∧ q2.arp = q1.arp := by
      cases rq with
      | Install a => simp [_root_.Link.Calls.Step, readAddress4Request] at hstep2; subst hstep2; split <;> exact ⟨rfl, rfl⟩
      | Withdraw a => simp [_root_.Link.Calls.Step, readAddress4Request] at hstep2; subst hstep2; exact ⟨rfl, rfl⟩
    let es : List _root_.Link.Calls.Ev := [.tick now1.val, .address4 (readAddress4Request rq)]
    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q2 :=
      .snoc hrun1 hstep2
    have hsol2 : SolicitAtInv s2 := solicitAtInv_of_rsFields (congrArg rsFields hs2_fields.1) hsol1
    obtain ⟨es_all, _, finish_topRel_post⟩ :=
      finish_topRel (quiet := hquiet) (late := hlate) (qnext := hqn) hrun hkept inv hrun_es (now := now)
        (xs := [.above (.call (.Address4 rq)), .up (.answer .Done)])
        (by simp [es, Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [es, Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkCall])
        (by simp [es, Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkAnswer])
        (by simp [es, Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by intro e he; rcases List.mem_cons.mp he with rfl | he'
            · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
            · simp at he'; subst he'; exact Or.inl rfl)
        inv2 hsol2 (LinkLayerWakeProgress.call_preserves_resolution_capacity inv hcap (show fictionet_layer_link.Link.call Mem s now (.Address4 rq) = ok (.Done, s2) from hcall))
        (by rw [hq2_nd.2]; exact hnow1_val)
        (fun hcl => by
          have hcl1 := hclean1 hcl
          rw [← hnow1_val]
          exact cleanAt_of_nd_eq hcl1 (by rw [hq2_nd.2])
            (by rw [hq2_nd.1]; exact nd_with_missed_false hcl1.1)
            (by rw [hq2_nd.1]; exact hcl1.1) hs2_fields.2.2.1
            (by rw [hs2_fields.2.2.2.1, hs2_fields.2.2.2.2.1, hs2_fields.2.2.2.2.2]))
    have hrel' := finish_topRel_post.rel
    have hat := finish_topRel_post.at_time
    have hon := finish_topRel_post.on_time
    exact ⟨.Done, s2, es_all, hcall, hrel', hat, hon⟩
  | Address rq =>
    obtain ⟨s2, es2, q2, request_post⟩ :=
      deps.request_spec inv1 rq
    have hreq := request_post.run
    have hrun2 := request_post.runs
    have hb2 := request_post.below_nil
    have ha2 := request_post.above_eq
    have hu2 := request_post.up_eq
    have hd2 := request_post.down_nil
    have ht2 := request_post.time_ok
    have inv2 := request_post.inv
    have hcl2 := request_post.clean
    have hsol2 : SolicitAtInv s2 := request_preserves_solicitAtInv hreq hsol1
    have hcall : linkApi.call s now (.Address rq) = ok (.Done, s2) := by
      change fictionet_layer_link.Link.call Mem s now (.Address rq) = _
      unfold fictionet_layer_link.Link.call
      rw [advance_spec, Std.bind_ok]
      change (do let s2' ← discovery.Link.request Mem s1 s1.now rq; ok (fictionet_interface_packets.LinkAnswer.Done, s2')) = _
      rw [hreq, bind_tc_ok]
    let es := [.tick now1.val] ++ es2
    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q2 := runs_append hrun1 hrun2
    have htime_es : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some (max s.now.val (min now.val (U64.max - 1))) := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
      · simpa [s1, hnow1_val] using ht2 e he'
    have hclk_q2 : q2.arp.clock = max s.now.val (min now.val (U64.max - 1)) := by
      have h1 := runs_clock_eq_latest (runs_append hrun hrun_es)
      have hlat := Machines.Calls.latest_le_of_at (r := _root_.Link.Calls.rfc c) (at_of_time_eq htime_es)
      rw [Machines.Calls.latest_append, ← runs_clock_eq_latest hrun, inv.clock_eq] at h1
      have hge : max s.now.val (min now.val (U64.max - 1)) ≤ (_root_.Link.Calls.rfc c).latest es := by
        dsimp only [es]; rw [Machines.Calls.latest_append]
        have ht : (_root_.Link.Calls.rfc c).latest [.tick now1.val] = max s.now.val (min now.val (U64.max - 1)) := by
          simp [Machines.Rfc.latest, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]
        rw [ht]; exact le_max_left _ _
      rcases hlat with h2 | h2
      · omega
      · simp [es] at h2
    obtain ⟨es_all, _, finish_topRel_post⟩ :=
      finish_topRel (quiet := hquiet) (late := hlate) (qnext := hqn) hrun hkept inv hrun_es (now := now)
        (xs := [.above (.call (.Address rq)), .up (.answer .Done)])
        (by simp only [es, List.flatMap_append, List.flatMap_cons, hb2]; rfl)
        (by simp only [es, List.flatMap_append, List.flatMap_cons, ha2]; rfl)
        (by rw [show es = [.tick now1.val] ++ es2 from rfl, List.flatMap_append, hu2]; simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkAnswer])
        (by simp only [es, List.flatMap_append, List.flatMap_cons, hd2, Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown]; exact .nil)
        htime_es inv2 hsol2 (LinkLayerWakeProgress.call_preserves_resolution_capacity inv hcap (show fictionet_layer_link.Link.call Mem s now (.Address rq) = ok (.Done, s2) from hcall))
        hclk_q2
        (fun hcl => by rw [← hnow1_val]; exact hcl2 (hclean1 hcl))
    have hrel' := finish_topRel_post.rel
    have hat := finish_topRel_post.at_time
    have hon := finish_topRel_post.on_time
    exact ⟨.Done, s2, es_all, hcall, hrel', hat, hon⟩
  | Confirm cf =>
    obtain ⟨s2, es2, q2, confirm6_post⟩ :=
      deps.confirm6_spec inv1 cf
    have hcf := confirm6_post.run
    have hrun2 := confirm6_post.runs
    have hb2 := confirm6_post.below_nil
    have ha2 := confirm6_post.above_eq
    have hu2 := confirm6_post.up_eq
    have hd2 := confirm6_post.down_nil
    have ht2 := confirm6_post.time_ok
    have inv2 := confirm6_post.inv
    have hcl2 := confirm6_post.clean
    have hsol2 : SolicitAtInv s2 := solicitAtInv_of_rsFields (confirm6_rs_eq hcf) hsol1
    have hcall : linkApi.call s now (.Confirm cf) = ok (.Done, s2) := by
      change fictionet_layer_link.Link.call Mem s now (.Confirm cf) = _
      unfold fictionet_layer_link.Link.call
      rw [advance_spec, Std.bind_ok]
      change (do let s2' ← discovery.Link.confirm6 Mem s1 s1.now cf; ok (fictionet_interface_packets.LinkAnswer.Done, s2')) = _
      rw [hcf, bind_tc_ok]
    let es := [.tick now1.val] ++ es2
    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q2 := runs_append hrun1 hrun2
    have htime_es : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some (max s.now.val (min now.val (U64.max - 1))) := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
      · simpa [s1, hnow1_val] using ht2 e he'
    have hclk_q2 : q2.arp.clock = max s.now.val (min now.val (U64.max - 1)) := by
      have h1 := runs_clock_eq_latest (runs_append hrun hrun_es)
      have hlat := Machines.Calls.latest_le_of_at (r := _root_.Link.Calls.rfc c) (at_of_time_eq htime_es)
      rw [Machines.Calls.latest_append, ← runs_clock_eq_latest hrun, inv.clock_eq] at h1
      have hge : max s.now.val (min now.val (U64.max - 1)) ≤ (_root_.Link.Calls.rfc c).latest es := by
        dsimp only [es]; rw [Machines.Calls.latest_append]
        have ht : (_root_.Link.Calls.rfc c).latest [.tick now1.val] = max s.now.val (min now.val (U64.max - 1)) := by
          simp [Machines.Rfc.latest, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]
        rw [ht]; exact le_max_left _ _
      rcases hlat with h2 | h2
      · omega
      · simp [es] at h2
    obtain ⟨es_all, _, finish_topRel_post⟩ :=
      finish_topRel (quiet := hquiet) (late := hlate) (qnext := hqn) hrun hkept inv hrun_es (now := now)
        (xs := [.above (.call (.Confirm cf)), .up (.answer .Done)])
        (by simp only [es, List.flatMap_append, List.flatMap_cons, hb2]; rfl)
        (by simp only [es, List.flatMap_append, List.flatMap_cons, ha2]; rfl)
        (by rw [show es = [.tick now1.val] ++ es2 from rfl, List.flatMap_append, hu2]; simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkAnswer])
        (by simp only [es, List.flatMap_append, List.flatMap_cons, hd2, Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown]; exact .nil)
        htime_es inv2 hsol2 (LinkLayerWakeProgress.call_preserves_resolution_capacity inv hcap (show fictionet_layer_link.Link.call Mem s now (.Confirm cf) = ok (.Done, s2) from hcall))
        hclk_q2
        (fun hcl => by rw [← hnow1_val]; exact hcl2 (hclean1 hcl))
    have hrel' := finish_topRel_post.rel
    have hat := finish_topRel_post.at_time
    have hon := finish_topRel_post.on_time
    exact ⟨.Done, s2, es_all, hcall, hrel', hat, hon⟩
  | Report addr =>
    obtain ⟨rep, hrep, hrep_eq⟩ := LinkLayerNdCore.report_spec inv1 addr
    have hstep2 : _root_.Link.Calls.Step c q1 (.queryReport (bytes16 addr) (rep.map readAddressReport)) q1 :=
      ⟨hrep_eq, rfl⟩
    let es : List _root_.Link.Calls.Ev := [.tick now1.val, .queryReport (bytes16 addr) (rep.map readAddressReport)]
    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q1 :=
      .snoc hrun1 hstep2
    have htime_es : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some (max s.now.val (min now.val (U64.max - 1))) := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
      · simp at he'; subst he'; exact Or.inl rfl
    cases hrep_c : rep with
    | none =>
      have hcall : linkApi.call s now (.Report addr) = ok (.Unreported, s1) := by
        change fictionet_layer_link.Link.call Mem s now (.Report addr) = _
        unfold fictionet_layer_link.Link.call
        rw [advance_spec, Std.bind_ok]
        change (do let o ← discovery.Link.report Mem s1 addr; match o with | none => ok (fictionet_interface_packets.LinkAnswer.Unreported, s1) | some r => ok (fictionet_interface_packets.LinkAnswer.Reported r, s1)) = _
        rw [hrep, bind_tc_ok, hrep_c]
      obtain ⟨es_all, _, finish_topRel_post⟩ :=
        finish_topRel (quiet := hquiet) (late := hlate) (qnext := hqn) hrun hkept inv hrun_es (now := now)
          (xs := [.above (.call (.Report addr)), .up (.answer .Unreported)])
          (by simp [es, Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          (by simp [es, Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkCall])
          (by simp [es, Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hrep_c, linkReading, readLinkAnswer])
          (by simp [es, Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          htime_es inv1 hsol1 (LinkLayerWakeProgress.call_preserves_resolution_capacity inv hcap (show fictionet_layer_link.Link.call Mem s now (.Report addr) = ok (.Unreported, s1) from hcall))
          hnow1_val (fun hcl => by rw [← hnow1_val]; exact hclean1 hcl)
      have hrel' := finish_topRel_post.rel
      have hat := finish_topRel_post.at_time
      have hon := finish_topRel_post.on_time
      exact ⟨.Unreported, s1, es_all, hcall, hrel', hat, hon⟩
    | some r =>
      have hcall : linkApi.call s now (.Report addr) = ok (.Reported r, s1) := by
        change fictionet_layer_link.Link.call Mem s now (.Report addr) = _
        unfold fictionet_layer_link.Link.call
        rw [advance_spec, Std.bind_ok]
        change (do let o ← discovery.Link.report Mem s1 addr; match o with | none => ok (fictionet_interface_packets.LinkAnswer.Unreported, s1) | some r => ok (fictionet_interface_packets.LinkAnswer.Reported r, s1)) = _
        rw [hrep, bind_tc_ok, hrep_c]
      obtain ⟨es_all, _, finish_topRel_post⟩ :=
        finish_topRel (quiet := hquiet) (late := hlate) (qnext := hqn) hrun hkept inv hrun_es (now := now)
          (xs := [.above (.call (.Report addr)), .up (.answer (.Reported r))])
          (by simp [es, Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          (by simp [es, Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkCall])
          (by simp [es, Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hrep_c, linkReading, readLinkAnswer])
          (by simp [es, Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          htime_es inv1 hsol1 (LinkLayerWakeProgress.call_preserves_resolution_capacity inv hcap (show fictionet_layer_link.Link.call Mem s now (.Report addr) = ok (.Reported r, s1) from hcall))
          hnow1_val (fun hcl => by rw [← hnow1_val]; exact hclean1 hcl)
      have hrel' := finish_topRel_post.rel
      have hat := finish_topRel_post.at_time
      have hon := finish_topRel_post.on_time
      exact ⟨.Reported r, s1, es_all, hcall, hrel', hat, hon⟩
  | Parameters =>
    obtain ⟨p, hp, hp_eq⟩ := LinkLayerNdCore.parameters_spec inv1
    have hstep2 : _root_.Link.Calls.Step c q1 (.queryParameters (readParameters p)) q1 :=
      ⟨⟨_, LinkLayerNdCore.selectedRouter_default inv1, hp_eq⟩, rfl⟩
    let es : List _root_.Link.Calls.Ev := [.tick now1.val, .queryParameters (readParameters p)]
    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q1 :=
      .snoc hrun1 hstep2
    have hcall : linkApi.call s now .Parameters = ok (.Parameters p, s1) := by
      change fictionet_layer_link.Link.call Mem s now .Parameters = _
      unfold fictionet_layer_link.Link.call
      rw [advance_spec, Std.bind_ok]
      change (do let lp ← discovery.Link.parameters Mem s1; ok (fictionet_interface_packets.LinkAnswer.Parameters lp, s1)) = _
      rw [hp, bind_tc_ok]
    obtain ⟨es_all, _, finish_topRel_post⟩ :=
      finish_topRel (quiet := hquiet) (late := hlate) (qnext := hqn) hrun hkept inv hrun_es (now := now)
        (xs := [.above (.call .Parameters), .up (.answer (.Parameters p))])
        (by simp [es, Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [es, Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkCall])
        (by simp [es, Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkAnswer])
        (by simp [es, Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by intro e he; rcases List.mem_cons.mp he with rfl | he'
            · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
            · simp at he'; subst he'; exact Or.inl rfl)
        inv1 hsol1 (LinkLayerWakeProgress.call_preserves_resolution_capacity inv hcap (show fictionet_layer_link.Link.call Mem s now .Parameters = ok (.Parameters p, s1) from hcall))
        hnow1_val (fun hcl => by rw [← hnow1_val]; exact hclean1 hcl)
    have hrel' := finish_topRel_post.rel
    have hat := finish_topRel_post.at_time
    have hon := finish_topRel_post.on_time
    exact ⟨.Parameters p, s1, es_all, hcall, hrel', hat, hon⟩

/-- `MeetsRfc.want` for `ArrayLink`. -/
theorem link_want_spec {c : _root_.Link.Calls.Config} (deps : TopDeps c)
    {s l h} (now : U64) (rq : fictionet_interface_packets.Frame U32)
    (hrel : TopRel c s l h) :
    ∃ s' es, linkLayer.want s now rq = ok s' ∧
      TopRel c s' (l ++ es) h ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
  obtain ⟨q, hrun, hkept, inv, hsol, ⟨hcap, hfresh⟩, hquiet, hlate, hqn⟩ := hrel
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hcap1 : ResolutionCapacity s1 := hcap.frame rfl rfl (le_refl _)
  have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
  have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  have hs_eth : ({ s with medium := .Ethernet } : ArrayLink) = s := by
    have hm := inv.medium; cases s; simp only at hm; subst hm; rfl
  obtain ⟨m_tick, hm_tick⟩ := _root_.Link.Calls.exists_missedAt c q.nd now1.val
  let q1 : _root_.Link.Calls.State := { q.at now1.val with nd := { q.nd with missedDeadline := m_tick } }
  have hstep1 : _root_.Link.Calls.Step c q (.tick now1.val) q1 :=
    ⟨by rw [inv.clock_eq]; exact hle, m_tick, hm_tick, rfl⟩
  have hrun1 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [.tick now1.val] q1 :=
    runs_single hstep1
  have inv1 : StateInv c s1 q1 :=
    (inv.tick now1 hle).with_missedDeadline m_tick (fun hm => hm_tick.mpr (Or.inl hm))
  have hsol1 : SolicitAtInv s1 := solicitAtInv_tick hsol now1
  have hclean1 : CleanAt c s q (max s.now.val (min now.val (U64.max - 1))) → CleanAt c s1 q1 now1.val := by
    intro hcl
    rw [← hnow1_val] at hcl
    have hcl_t := cleanAt_tick inv hle hcl
    have hm_f : m_tick = false := by
      cases hm : m_tick with
      | false => rfl
      | true =>
        exfalso; rcases hm_tick.mp hm with h1 | h2
        · rw [hcl.1] at h1; cases h1
        · exact hcl.2.1 h2
    exact cleanAt_of_nd_eq hcl_t (le_refl _)
      (by change { q.nd with missedDeadline := false } = q.nd; exact nd_with_missed_false hcl.1) hm_f rfl rfl
  cases hhop : rq.next_hop with
  | V4 a =>
    let addr := core.num.U32.from_be_bytes a
    obtain ⟨s2, resolve4_post⟩ := resolve4_spec inv1 addr
    have hres := resolve4_post.run
    have hs2_f := resolve4_post.frame
    have inv2 := resolve4_post.inv
    have hwant : linkLayer.want s now rq = ok s2 := by
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem s now rq = _
      unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      rw [inv.medium]
      simp only [Std.bind_ok, advance_spec, hhop, lift]
      have hs_m : { s with medium := Medium.Ethernet, now := now1 } = s1 := by
        have hm := inv.medium; cases s; simp only [s1] at *; rw [hm]
      change (if false = true then _ else Link.resolve4 Mem { s with medium := Medium.Ethernet, now := now1 } now1 addr) = ok s2
      simp only [Bool.false_eq_true, ↓reduceIte, hs_m]; exact hres
    have hsol2 : SolicitAtInv s2 := by rw [hs2_f]; exact hsol1
    obtain ⟨es_all, _, finish_topRel_post⟩ :=
      finish_topRel (quiet := hquiet) (late := hlate) (qnext := hqn) hrun hkept inv hrun1 (xs := [])
        (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
        inv2 hsol2 (LinkLayerResCap.resolve4_preserves_resolution_capacity hcap1 hres)
        hnow1_val
        (fun hcl => by rw [← hnow1_val, hs2_f]; exact hclean1 hcl)
    have hrel' := finish_topRel_post.rel
    have hat := finish_topRel_post.at_time
    have hon := finish_topRel_post.on_time
    exact ⟨s2, es_all, hwant, by simpa using hrel', hat, hon⟩
  | V6 a =>
    let addr := core.num.U128.from_be_bytes a
    obtain ⟨s2, es2, q2, resolve6_post⟩ :=
      deps.resolve6_spec inv1 addr
    have hres6 := resolve6_post.run
    have hrun2 := resolve6_post.runs
    have hb2 := resolve6_post.below_nil
    have ha2 := resolve6_post.above_nil
    have hu2 := resolve6_post.up_nil
    have hd2 := resolve6_post.down_nil
    have ht2 := resolve6_post.time_ok
    have inv2 := resolve6_post.inv
    have hcl2 := resolve6_post.clean
    have hs2_now := resolve6_post.now_eq
    have hsol2 : SolicitAtInv s2 := (resolve6_now_solicit hres6).2 hsol1
    have hwant : linkLayer.want s now rq = ok s2 := by
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem s now rq = _
      unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      rw [inv.medium]
      simp only [Std.bind_ok, advance_spec, hhop, lift]
      have hs_m : { s with medium := Medium.Ethernet, now := now1 } = s1 := by
        have hm := inv.medium; cases s; simp only [s1] at *; rw [hm]
      change (if false = true then _ else discovery.Link.resolve6 Mem { s with medium := Medium.Ethernet, now := now1 } now1 addr) = ok s2
      simp only [Bool.false_eq_true, ↓reduceIte, hs_m]; exact hres6
    let es := [.tick now1.val] ++ es2
    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q2 := runs_append hrun1 hrun2
    have htime_es : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some (max s.now.val (min now.val (U64.max - 1))) := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
      · simpa [s1, hnow1_val] using ht2 e he'
    obtain ⟨es_all, _, finish_topRel_post⟩ :=
      finish_topRel (quiet := hquiet) (late := hlate) (qnext := hqn) hrun hkept inv hrun_es (now := now) (xs := [])
        (by simp only [es, List.flatMap_append, List.flatMap_cons, hb2]; rfl)
        (by simp only [es, List.flatMap_append, List.flatMap_cons, ha2]; rfl)
        (by simp only [es, List.flatMap_append, List.flatMap_cons, hu2, Machines.Calls.ups, List.filterMap]; exact .nil)
        (by simp only [es, List.flatMap_append, List.flatMap_cons, hd2, Machines.Calls.downs, List.filterMap]; exact .nil)
        htime_es inv2 hsol2 (LinkLayerResCap.resolve6_preserves_resolution_capacity inv1 hcap1 hres6)
        (by rw [inv2.clock_eq, hs2_now, hnow1_val])
        (fun hcl => by rw [← hnow1_val]; exact hcl2 (hclean1 hcl))
    have hrel' := finish_topRel_post.rel
    have hat := finish_topRel_post.at_time
    have hon := finish_topRel_post.on_time
    exact ⟨s2, es_all, hwant, by simpa using hrel', hat, hon⟩

theorem later_v4_guards {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (rq : fictionet_interface_packets.Frame U32) (a : Std.Array U8 4#usize)
    (hop : rq.next_hop = .V4 a) (later : LinkEffect.headerAnswer Mem s rq = ok .Later) :
    Link.arp_group4 Mem s (core.num.U32.from_be_bytes a) = ok false ∧
      Link.failed4 Mem s s.now (core.num.U32.from_be_bytes a) = ok false := by
  change LinkEffect.headerAnswer Mem s rq = ok .Later at later
  have hused_le : s.neighbours_used.val ≤ s.neighbours.to_slice.length := by
    simp only [Slice.length, Array.val_to_slice, s.neighbours.property]
    exact inv.nb_used_bound.1
  have hhint_ok : s.neighbour_hint.until ≠ 0#u64 →
      ∃ n, s.neighbours.to_slice.val[s.neighbour_hint.at.val]? = some n ∧ n.kept = .Resolved ∧
        n.address = s.neighbour_hint.address ∧ n.link = s.neighbour_hint.link ∧
        n.until = s.neighbour_hint.until := by
    intro hnz
    obtain ⟨_, n, hget, hres, hna, hnl, hnu⟩ := inv.nb_hint_valid hnz
    exact ⟨n, by simpa [Array.val_to_slice] using hget, hres, hna, hnl, hnu⟩
  obtain ⟨dest, read, _⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.destination_v4_spec Mem s s.neighbours.to_slice (by simp [array_as_ref_eq])
      s.ipv4_broadcasts.to_slice rfl hused_le hhint_ok a)
  obtain ⟨failure, failureRead, _⟩ := resolution_failed4_read s a
  obtain ⟨noDestination, notFailed⟩ : Link.destination Mem s (.V4 a) = ok none ∧
      Link.resolution_failed Mem s (.V4 a) = ok false := by
    cases (LinkEffect.header_effect Mem s rq _).mp later with
    | v4 _ _ hop' send =>
      rw [hop] at hop'
      cases hop'
      cases send with
      | waiting dest failed _ => exact ⟨dest, failed⟩
    | v6 _ _ _ hop' _ => rw [hop] at hop'; cases hop'
  rw [noDestination] at read
  cases Result.ok_injective read
  rw [notFailed] at failureRead
  cases Result.ok_injective failureRead
  obtain ⟨-, -, group, -⟩ := destination_v4_none_group_spec s a inv.nb_nodup inv.nb_used_bound inv.nb_hint_valid noDestination
  have failedRead := notFailed
  unfold Link.resolution_failed at failedRead
  exact ⟨group, by simpa only [lift, Std.bind_ok] using failedRead⟩

end LinkLayerTop
