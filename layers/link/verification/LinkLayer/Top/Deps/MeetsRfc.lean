import LinkLayer.Inv.State.Builders
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.BareIp.Inv
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Lemmas.Progress.Encode
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.WakeProgress.Burst
import LinkLayer.Step.BareIp
import LinkLayer.Top.Deps.Calls
import LinkLayer.Top.Deps.Header
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Deps.Prepare
import LinkLayer.Top.Deps.TopDeps
import LinkLayer.Top.Deps.Wake
import LinkLayer.Top.Deps.Wrap

/-! # Top-level RFC refinement proof for `Link<Arrays>`

This file: `link_progress_spec`, `link_meets_rfc_inner`, `link_meets_rfc_of_deps`. -/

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

/-- `MeetsRfc.progress` for `ArrayLink` (all 6 clauses: `rank` + per-instant `burst`). -/
theorem link_progress_spec {c : _root_.Link.Calls.Config} (deps : TopDeps c) :
    ∃ (rank burst : ArrayLink → Nat),
      (∀ {s l h} (now : U64) s', TopRel c s l h → linkTakes.pull s now = ok (.Taken, s') → rank s' < rank s) ∧
      (∀ {s l h} (now : U64) s', TopRel c s l h → linkTakes.pull s now = ok (.Nothing, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s', TopRel c s l h → linkLayer.prepare s now = ok (none, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s' s'' (w : U64),
        TopRel c s l h → linkLayer.prepare s now = ok (none, s') →
        linkTakes.pull s' now = ok (.Nothing, s'') →
        linkLayer.wake s' = ok w → w.val ≠ U64.max →
        (_root_.Link.Calls.rfc c).clock l now < U64.max / 2 →
        (_root_.Link.Calls.rfc c).clock l now < w.val ∧
          ∃ o'' s3, linkLayer.prepare s' w = ok (o'', s3) ∧
            (o''.isSome = true ∨ (∃ x s4, linkTakes.pull s3 w = ok (.Up x, s4)) ∨
              (∃ w'' s4, linkLayer.wake s3 = ok w'' ∧ w''.val = U64.max ∧
                linkTakes.pull s3 w = ok (.Nothing, s4)) ∨
              rank s3 < rank s')) ∧
      (∀ {s l h} (now : U64) hd s' out s'' out',
        TopRel c s l h → linkLayer.prepare s now = ok (some hd, s') →
        out.length = hd.len.val → linkLayer.emit s' now out = ok (s'', out') →
        burst s'' < burst s) ∧
      (∀ {s l h} (now : U64) hd s' f s'',
        TopRel c s l h → linkLayer.prepare s now = ok (some hd, s') →
        linkLayer.unsent s' now f = ok s'' →
        burst s'' < burst s) := by
  refine ⟨deps.rank, fun s => LinkLayerWakeProgress.linkBurst s * 147573952589676412928 +
    LinkLayerWakeProgress.dadRetryRank s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Clause 1: `pull = .Taken` is impossible!
    intro s l h now s' _ hpull
    exact absurd hpull (pull_ne_taken s now s')
  · -- Clause 2: `pull = .Nothing` never increases `rank`
    intro s l h now s' hrel hpull
    obtain ⟨q, -, -, inv, hsol, -, -⟩ := hrel
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = _ at hpull
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at hpull
    by_cases hfast : (s.owed_up_len = 0#usize) && (now < s.due)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hfast), ok.injEq, Prod.mk.injEq] at hpull
      obtain ⟨-, rfl⟩ := hpull; exact le_refl _
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hfast)] at hpull
      obtain ⟨p, s1, _, _, pull_owed_post⟩ :=
        pull_owed_spec deps inv hsol now
      have hpo := pull_owed_post.run
      have hrank := pull_owed_post.rank_le
      rw [hpo, ok.injEq, Prod.mk.injEq] at hpull
      obtain ⟨rfl, rfl⟩ := hpull
      exact hrank rfl
  · -- Clause 3: `prepare = none` never increases `rank`
    intro s l h now s' hrel hprep
    obtain ⟨q, -, -, inv, -, -, -⟩ := hrel
    let now1 : U64 := if callNow now > s.now then callNow now else s.now
    let s1 : ArrayLink := { s with now := now1 }
    have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
    have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
    have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hle
    have hrk1 : deps.rank s1 ≤ deps.rank s := deps.rank_advance_le s now1 hle
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now = _ at hprep
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at hprep
    rw [advance_spec, Std.bind_ok] at hprep
    obtain ⟨s2, q2, htm, inv2, hs2_now, hrk2⟩ : ∃ s2 q2,
        (if s1.now >= s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s2 ∧
        StateInv c s2 q2 ∧ s2.now = now1 ∧ deps.rank s2 ≤ deps.rank s1 := by
      by_cases hge : s1.now >= s1.due
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)]
        obtain ⟨s2, -, q2, htm, -, -, -, -, -, -, inv2, -, hs2n, -, -, -, -, -, -, hrk2⟩ :=
          deps.timers_spec inv1 hge
        exact ⟨s2, q2, htm, inv2, hs2n, hrk2⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]
        exact ⟨s1, q.at now1.val, rfl, inv1, rfl, le_refl _⟩
    change (do let self2 ← (if s1.now >= s1.due then discovery.Link.timers Mem s1 s1.now else ok s1); _) = _ at hprep
    simp only [htm, bind_tc_ok, Std.bind_ok] at hprep
    obtain ⟨s3, q3, hpr, inv3, hrk3_fn⟩ : ∃ s3 q3,
        (if s2.owed_len > 0#usize then discovery.Link.prune_owed Mem s2 s1.now else ok s2) = ok s3 ∧
        StateInv c s3 q3 ∧
        ((∀ out, Owed.Nd out ∈ ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8 →
          out.target_link = .Resolve) → deps.rank s3 ≤ deps.rank s2) := by
      by_cases hpos : s2.owed_len > 0#usize
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hpos)]
        have : s1.now = s2.now := hs2_now.symm; rw [this]
        obtain ⟨s3, -, q3, hpr, -, -, -, -, -, -, inv3, -, -, -, -, -, -, -, -, hrk3, -⟩ :=
          deps.prune_owed_spec inv2
        exact ⟨s3, q3, hpr, inv3, hrk3⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hpos)]
        exact ⟨s2, q2, rfl, inv2, fun _ => le_refl _⟩
    rw [hpr, Std.bind_ok] at hprep
    obtain ⟨ready, ready_owed_offset_post⟩ :=
      LinkLayerProgress.ready_owed_offset_spec s3 inv3.owed_start_lt inv3.owed_len_le
    have hready := ready_owed_offset_post.off_run
    have hready_le := ready_owed_offset_post.le
    have hready_prev := ready_owed_offset_post.ready_all
    rw [hready, Std.bind_ok] at hprep
    have hready_eq_len : ready = s3.owed_len := by
      by_contra hne
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne), array_as_ref_eq, Std.bind_ok] at hprep
      have hlt_r : ready.val < s3.owed_len.val := by
        have : ready.val ≠ s3.owed_len.val := fun e => hne (UScalar.eq_of_val_eq e); omega
      have h8 : s3.owed.to_slice.len = 8#usize :=
        UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, s3.owed.property])
      obtain ⟨idx, hidx, hidx_lt⟩ : ∃ idx : Usize, ring_at s3.owed_start ready s3.owed.to_slice.len = ok idx ∧ idx.val < 8 := by
        unfold ring_at; rw [h8]
        have hlen_le := inv3.owed_len_le; have hst_lt := inv3.owed_start_lt
        obtain ⟨sa, hsa, hsav⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := s3.owed_start) (y := ready) (by scalar_tac))
        rw [hsa, Std.bind_ok]
        by_cases hc : sa >= 8#usize
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
          obtain ⟨d, hd, hdv⟩ := LinkStationSend.ok_of_spec (Usize.sub_spec (x := sa) (y := 8#usize) (by scalar_tac))
          exact ⟨d, hd, by scalar_tac⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact ⟨sa, rfl, by scalar_tac⟩
      rw [hidx, Std.bind_ok] at hprep
      obtain ⟨item, hitem, -⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s3.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, s3.owed.property]; exact hidx_lt))
      rw [hitem, Std.bind_ok] at hprep
      obtain ⟨n, owed_len_of_post⟩ := LinkLayerNdWire.owed_len_of_spec item
      have hn := owed_len_of_post.run
      rw [hn, Std.bind_ok, ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1
    have hall_res : ∀ out, Owed.Nd out ∈ ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8 →
        out.target_link = .Resolve := by
      intro out hout
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hout
      have hj_lt : j < ready.val := by
        rw [hready_eq_len]; simp only [ringElems, List.length_map, List.length_range] at hj; exact hj
      obtain ⟨out', hget', hres'⟩ := hready_prev j hj_lt
      rw [List.getElem?_eq_getElem hj] at hget'
      rw [hget] at hget'; cases hget'; exact hres'
    have hrk3 : deps.rank s3 ≤ deps.rank s2 := hrk3_fn hall_res
    obtain ⟨s3d, inv3d, hrk3d, hreq_branch⟩ : ∃ s3d, StateInv c s3d q3 ∧
        deps.rank s3d ≤ deps.rank s3 ∧
        (if s1.now < s3d.arp_due then ok (none, s3d)
          else fictionet_layer_link.Link.request_header Mem s3d) = ok (none, s') := by
      rw [ite_eq_left_of_eq_true _ _ (eq_true hready_eq_len)] at hprep
      by_cases hge : s1.now >= s3.due
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)] at hprep
        obtain ⟨len, _, _, _, _, nd_ready_len_post⟩ :=
          LinkLayerNdWire.nd_ready_len_spec s3 s1.now inv3.own_len_le
        have hrl := nd_ready_len_post.len_run
        rw [hrl, Std.bind_ok] at hprep
        by_cases hpos : len > 0#usize
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hpos), ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hpos)] at hprep
          obtain ⟨d, hd_ok, hd_bound, -⟩ := LinkLayerNdCore.next_due_spec s3 inv3.own_len_le
          rw [hd_ok, Std.bind_ok] at hprep
          exact ⟨{ s3 with due := d }, inv3.with_due hd_bound,
            deps.rank_next_due_le inv3.own_len_le hd_ok, hprep⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)] at hprep
        exact ⟨s3, inv3, le_refl _, hprep⟩
    by_cases hlt_a : s1.now < s3d.arp_due
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt_a), ok.injEq, Prod.mk.injEq] at hreq_branch
      obtain ⟨-, rfl⟩ := hreq_branch
      exact Nat.le_trans hrk3d (Nat.le_trans hrk3 (Nat.le_trans hrk2 hrk1))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt_a)] at hreq_branch
      exact Nat.le_trans (deps.rank_request_header_none_le inv3d hreq_branch)
        (Nat.le_trans hrk3d (Nat.le_trans hrk3 (Nat.le_trans hrk2 hrk1)))
  · -- Clause 4: polling at finite wake `w` makes progress
    intro s l h now s' s'' w hrel hprep hpull hwake hw_ne hhalf
    obtain ⟨q, hrun, -, inv, hsol, -, -⟩ := hrel
    rw [clock_eq_max hrun inv now] at hhalf ⊢
    exact deps.wake_step_progress now s' s'' w inv hsol hprep hpull hwake hw_ne hhalf
  · -- Clause 5: `emit` strictly decreases `linkBurst`, so the burst
    intro s l h now hd s' out s'' out' hrel hprep hout hemit
    obtain ⟨q, -, -, inv, hsol, -, -⟩ := hrel
    have hlt := (prepare_some_burst_lt deps now hd inv hsol hprep).1 out s'' out' hout hemit
    have hb := LinkLayerWakeProgress.dadRetryRank_lt s''
    rw [show (2 : Nat) ^ 67 = 147573952589676412928 by norm_num] at hb
    dsimp only
    omega
  · -- Clause 6: `unsent` decreases `linkBurst`, or keeps it and lowers `dadRetryRank`
    intro s l h now hd s' f s'' hrel hprep huns
    obtain ⟨q, -, -, inv, hsol, -, -⟩ := hrel
    have hb := LinkLayerWakeProgress.dadRetryRank_lt s''
    rw [show (2 : Nat) ^ 67 = 147573952589676412928 by norm_num] at hb
    dsimp only
    rcases (prepare_some_burst_lt deps now hd inv hsol hprep).2 f s'' huns with hlt | ⟨hle, hrr⟩
    · omega
    · omega

/-- Full `Machines.Calls.MeetsRfc` theorem for `ArrayLink` on `Medium.Ethernet`, parameterized by `TopDeps c`. -/
theorem link_meets_rfc_inner (c : _root_.Link.Calls.Config) (deps : TopDeps c) :
    Machines.Calls.MeetsRfc linkTakes linkApi (_root_.Link.Calls.rfc c)
      _root_.Link.Calls.linkReading _root_.Link.Calls.linkMaxFrame
      (fun _ _ => True) (fun _ _ => True) (TopRel c)
      _root_.Link.Calls.linkSized _root_.Link.Calls.linkSizedDown := by
  rw [← linkReading_eq_core]
  exact
    { kept := fun ⟨_, _, hkept, _, _, _, _⟩ => hkept
      arrive := fun now b hrel => by
        obtain ⟨a, s', ha, hh, hdisj⟩ := link_arrive_spec deps now b hrel
        rcases hdisj with ⟨es, hr, hat, hon, hhe, hrf⟩ | h2
        · exact ⟨a, s', ha, hh, Or.inl ⟨es, fun _ => hr, hat, hon, hhe, hrf⟩⟩
        · exact ⟨a, s', ha, hh, Or.inr h2⟩
      call := fun now call hadm hrel => link_call_spec deps now call hadm hrel
      pull := fun now hrel => link_pull_spec deps now hrel
      header := fun rq hrel => link_header_spec deps rq hrel
      want := fun now rq hrel => link_want_spec deps now rq hrel
      prepare := fun now hrel => link_prepare_spec deps now hrel
      unblocked := fun hrel => ⟨_, rfl, hrel⟩
      wake := fun hrel => link_wake_spec hrel
      progress := link_progress_spec deps }

/-! ## Section 5: `#rfc_acceptance`- and `#stack_shape`-clean top-level theorem -/

/-- Top-level `#stack_shape`-clean refinement theorem for `Link.new`, covering both
`Medium.Ethernet` and `Medium.Ip` pass-through. -/
theorem link_meets_rfc_of_deps
    (config : fictionet_layer_link.memory.Config)
    (arenas : arrayArenas!)
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array Std.U8 6#usize)
    (seed : Std.U64)
    (s₀ : arrayLink!)
    (start : fictionet_layer_link.Link.new memInst! config arenas medium address seed = ok (some s₀))
    (hdeps : ∀ c : _root_.Link.Calls.Config, TopDeps c) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      Machines.Calls.MeetsRfc linkTakes! linkApi!
        (_root_.Link.Calls.rfc
          (_root_.Link.Calls.linkLayerConfig address seed
            (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
            fictionet_layer_link.nd.sample_from
            fictionet_layer_link.KEEP_MS
            fictionet_layer_link.nd.REACHABLE_TIME_MS))
        _root_.Link.Calls.linkReading
        _root_.Link.Calls.linkMaxFrame
        (fun _ _ => True) (fun _ _ => True) Rel
        _root_.Link.Calls.linkSized _root_.Link.Calls.linkSizedDown := by
  cases medium with
  | Ip =>
    rw [linkTakes_macro_eq, linkApi_macro_eq]
    exact ⟨LinkLayerBareIp.BareIpRel _,
      LinkLayerBareIp.new_ok_bare_ip_rel config arenas address seed s₀ start,
      LinkLayerBareIp.bare_ip_meets_rfc _⟩
  | Ethernet =>
    obtain ⟨individual, -, hsol_max, hrm_fn, q₀, hrun₀, hkept₀, inv₀⟩ :=
      new_ok_refines_eth config arenas address seed s₀ start
    obtain ⟨rm, st', hsam, -⟩ := sample_from_spec (seed ||| 1#u64) nd.REACHABLE_TIME_MS
      (by simp [nd.REACHABLE_TIME_MS, U32.max, U32.rMax, U32.numBits, UScalar.max, UScalar.size, UScalarTy.numBits])
    have hrm_eq : s₀.nd.reachable_ms = rm := hrm_fn rm st' hsam
    have hcfg_eq : linkCfg address individual s₀.nd.reachable_ms.val =
        _root_.Link.Calls.linkLayerConfig address seed false nd.sample_from KEEP_MS nd.REACHABLE_TIME_MS := by
      rw [hrm_eq]
      exact linkCfg_eq_linkLayerConfig address seed individual rm st' hsam
    have hq0_eq : q₀ = _root_.Link.Calls.State.initial (linkCfg address individual s₀.nd.reachable_ms.val) := by
      generalize hl : ([] : List _root_.Link.Calls.Ev) = l₀ at hrun₀
      cases hrun₀ with
      | nil h => exact h
      | snoc _ _ => simp at hl
    have hsol₀ : SolicitAtInv s₀ := fun h => absurd hsol_max h
    have hfresh₀ : ∀ ea ∈ q₀.arp.table,
        q₀.arp.clock < ea.2 + (linkCfg address individual s₀.nd.reachable_ms.val).station.timeout := by
      intro ea hea; rw [hq0_eq] at hea; simp [_root_.Link.Calls.State.initial] at hea
    rw [← hcfg_eq, linkTakes_macro_eq, linkApi_macro_eq]
    exact ⟨TopRel (linkCfg address individual s₀.nd.reachable_ms.val),
      ⟨q₀, hrun₀, hkept₀, inv₀, hsol₀,
        new_resolution_capacity config arenas .Ethernet address seed s₀ start, hfresh₀⟩,
      link_meets_rfc_inner _ (hdeps _)⟩

#print axioms link_meets_rfc_inner
#print axioms link_meets_rfc_of_deps

end LinkLayerTop
