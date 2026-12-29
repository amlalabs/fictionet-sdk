import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.ResCap.Preserve
import LinkLayer.Step.Nd.Wire
import LinkLayer.Top.Deps.EmitRun
import LinkLayer.Top.Deps.Clock
import LinkLayer.Top.Deps.NdReady
import LinkLayer.Top.Deps.Takes
import LinkLayer.Top.Deps.TopDeps
import LinkLayer.Effect.Constants

/-! # Top-level RFC refinement proof for a host's link

This file: `a1_emit_core`, `a1_dad_parts`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

theorem emit_eq_at_now (s : lm.State) (now : U64) (hle : min now.val (U64.max - 1) ≤ s.now.val)
    (out : Slice U8) :
    lm.layer.emit s s.now out = lm.layer.emit s now out := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit lm.mem s s.now out =
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit lm.mem s now out
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
  rw [advance_spec, advance_spec]
  have h1 : ¬ (callNow now > s.now) := not_callNow_gt hle
  have h2 : ¬ (callNow s.now > s.now) := not_callNow_gt (Nat.min_le_left _ _)
  simp only [h1, h2, ↓reduceIte]

/-- `emit` of the ready Neighbor Discovery frame at `s3` (`prepare`'s branch
A1), as one event of the reading; when no Duplicate Address Detection
solicitation is ready, that event is not one. -/
theorem a1_emit_core {c : _root_.Link.Calls.Config} {s3 : lm.State} {q_r : _root_.Link.Calls.State}
    {now : U64} {len : Usize} (inv_r : StateInv c s3 q_r) (hsol_r : SolicitAtInv s3)
    (hadv3 : fictionet_layer_link.Link.advance lm.mem s3 now = ok s3)
    (hreq_eq : s3.owed_len = 0#usize)
    (hlen_s3 : discovery.Link.nd_ready_len lm.mem s3 s3.now = ok len) (hlen_pos : len > 0#usize)
    (out : Slice U8) (hout_len : out.length = len.val) :
    ∃ s'' out' es q'', EmitRun c s3 now q_r out s'' out' es q'' ∧
      ((¬ ∃ dad, discovery.Link.ready_dad lm.mem s3 s3.now = ok dad ∧ dad.val < s3.nd.own_len.val) →
        FramesNotDad c es) := by
  have hpos_v : 0 < len.val := hlen_pos
  obtain ⟨s'', out', ev, q'', write_nd_ready_post⟩ :=
    LinkLayerNdWire.write_nd_ready_spec inv_r out len hlen_s3 hpos_v hout_len
  have hwnr := write_nd_ready_post.run
  have hout'_len := write_nd_ready_post.out_len
  have hstep_nd := write_nd_ready_post.step
  have hbe := write_nd_ready_post.below_out
  have hae := write_nd_ready_post.above_out
  have hue := write_nd_ready_post.up_out
  have hde := write_nd_ready_post.down_out
  have hte := write_nd_ready_post.time
  have inv'' := write_nd_ready_post.inv
  have hsol'' : SolicitAtInv s'' := write_nd_ready_preserves_solicitAtInv hwnr hsol_r
  have hcl'' : CleanAt c s3 q_r s3.now.val → CleanAt c s'' q'' s3.now.val :=
    emit_frame_step_preserves_cleanAt hstep_nd hbe hae hue hde hte inv''
  have hemit : lm.layer.emit s3 now out = ok (s'', out') := by
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit lm.mem s3 now out = _
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
    rw [hadv3, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hreq_eq),
      hwnr, Std.bind_ok]
    simp
  refine ⟨s'', out', [ev], q'',
    { run := hemit
      out_len := hout'_len.trans hout_len.symm
      runs := runs_single hstep_nd
      below_nil := by simp [hbe]
      above_nil := by simp [hae]
      up_nil := by simp [hue]
      down_eq := by simp [hde]
      time_ok := by simp [hte]
      plain := by simpa using write_nd_ready_post.plain
      inv := inv''
      solicit_at := hsol''
      clean := hcl'' }, ?_⟩
  intro hndr e he _ t a opts ip icmp r w heq
  simp only [List.mem_singleton] at he
  subst he; subst heq
  have ht : t = s3.now.val := by
    simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hte; exact hte
  subst ht
  exact hndr (dad_ready_of_step inv_r hstep_nd)

/-- `prepare`'s branch A1 when a Duplicate Address Detection solicitation is
ready: `emit` sends it, and `unsent` refuses it without counting it. -/
theorem a1_dad_parts {c : _root_.Link.Calls.Config} {s3 : lm.State}
    {l es_all : List _root_.Link.Calls.Ev}
    {h : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)}
    {now : U64} {len dad : Usize}
    (hrel_h : TopRel c s3 (l ++ es_all) h)
    (hadv3 : fictionet_layer_link.Link.advance lm.mem s3 now = ok s3)
    (hreq_eq : s3.owed_len = 0#usize)
    (hlen_s3 : discovery.Link.nd_ready_len lm.mem s3 s3.now = ok len) (hlen_pos : len > 0#usize)
    (hnow_le : min now.val (U64.max - 1) ≤ s3.now.val)
    (hdad : discovery.Link.ready_dad lm.mem s3 s3.now = ok dad) (hdlt : dad.val < s3.nd.own_len.val) :
    (∀ out : Slice U8, out.length = len.val →
      ∃ s'' out' es', lm.layer.emit s3 now out = ok (s'', out') ∧ out'.length = len.val ∧
        TopRel c s'' (l ++ es_all ++ es') (h ++ [Machines.Calls.Ev.down (.unit () out'.val)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) es' ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_all) es'
          ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now)
          ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now)) ∧
    (∀ f : fictionet_interface_datagrams.SendRefusal,
      ∃ s'' es', lm.layer.unsent s3 now f = ok s'' ∧
        TopRel c s'' (l ++ es_all ++ es')
          (h ++ [Machines.Calls.Ev.down (.request ()), Machines.Calls.Ev.unsent f]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) es' ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_all) es'
          ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now)
          ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now)) := by
  obtain ⟨q, rel⟩ := hrel_h
  obtain ⟨q1, es1, start⟩ := call_start rel.inv (le_refl _)
  constructor
  · intro out hout_len
    obtain ⟨s'', out', es, q'', ran, -⟩ := a1_emit_core start.inv rel.solicit_at hadv3 hreq_eq hlen_s3 hlen_pos out hout_len
    obtain ⟨es', kept⟩ := ran.finish rel hnow_le start ()
    exact ⟨s'', out', es', ran.run, ran.out_len.trans hout_len, kept⟩
  · intro f
    obtain ⟨s'', es, q'', ran⟩ := dad_unsent_spec start.inv rel.solicit_at now hnow_le hreq_eq dad hdad hdlt f
    obtain ⟨es', kept⟩ := finish_unsent
      { runs := ran.runs, below_eq := ran.below_eq, above_nil := ran.above_nil, up_nil := ran.up_nil
        down_eq := ran.down_eq, time_ok := fun e member => .inr (ran.times e member) }
      rel hnow_le start () ran.inv ran.solicit_at
      (LinkLayerResCap.unsent_preserves_resolution_capacity (f := f) rel.inv rel.cap_fresh.1 ran.run) ran.clean
    exact ⟨s'', es', ran.run, kept⟩

theorem arp_output_at {emission : lm.State} (ownLen : emission.nd.own_len.val ≤ 4)
    (now : U64) (heldClock : min now.val (U64.max - 1) ≤ emission.now.val)
    (ready : emission.owed_len = 0#usize)
    (noNd : discovery.Link.nd_ready_len lm.mem emission emission.now = ok 0#usize)
    (recheck : Link.request_header lm.mem emission = ok (some ⟨MIN_FRAME, (), 0#usize⟩, emission)) :
    (∀ out, lm.layer.emit emission now out = Link.write_request lm.mem emission out) ∧
    (∀ (refusal : fictionet_interface_datagrams.SendRefusal) (scratch : Slice U8) back,
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
        (Array.repeat 96#usize 0#u8) { «end» := MIN_FRAME } = ok (scratch, back) →
      lm.layer.unsent emission now refusal =
        (do let (next, _) ← lm.layer.emit emission now scratch; ok next)) := by
  have noAdvance : Link.advance lm.mem emission now = ok emission := by
    rw [advance_spec, ite_eq_right (not_callNow_gt heldClock)]
  obtain ⟨length, dad, ns, _, rs, nd_ready_len_post⟩ :=
    LinkLayerNdWire.nd_ready_len_spec emission emission.now ownLen
  have dadRead := nd_ready_len_post.dad_run
  have nsRead := nd_ready_len_post.ns_run
  have rsRead := nd_ready_len_post.rs_run
  have lengthRead := nd_ready_len_post.len_run
  have readyIff := nd_ready_len_post.len_zero_iff
  rw [noNd, ok.injEq] at lengthRead
  subst length
  obtain ⟨noDad, noNs, noRs⟩ := readyIff.mp rfl
  have dadNone : ¬ dad < emission.nd.own_len := by
    intro h
    have below : dad.val < emission.nd.own_len.val := h
    omega
  have ndNoOutput (out : Slice U8) :
      discovery.Link.write_nd_ready lm.mem emission emission.now out = ok (false, emission, out) := by
    unfold discovery.Link.write_nd_ready
    rw [dadRead, Std.bind_ok, ite_eq_right dadNone, nsRead, Std.bind_ok]
    have cacheCount : nd.Nd.cache_len lm.mem emission.nd = ok emission.nd.cache.to_slice.len := LinkLayerNdCore.cache_len_eq _
    have nsNone : ¬ ns < emission.nd.cache.to_slice.len := by
      intro h
      have below : ns.val < emission.nd.cache.val.length := by simpa using h
      omega
    rw [cacheCount, Std.bind_ok, ite_eq_right nsNone, rsRead, Std.bind_ok, noRs]
    rfl
  constructor
  · intro out
    change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit lm.mem emission now out = _
    unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
    rw [noAdvance, Std.bind_ok, ite_eq_left ready, ndNoOutput, Std.bind_ok]
    rfl
  · intro refusal scratch back scratchRead
    change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent lm.mem emission now refusal = _
    unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent
    rw [noAdvance, Std.bind_ok, ite_eq_left ready, dadRead, Std.bind_ok, ite_eq_right dadNone]
    unfold Link.drop_unsent
    rw [ite_eq_left ready, noNd, Std.bind_ok, ite_eq_right (by decide : ¬ 0#usize > 0#usize),
      recheck, Std.bind_ok]
    have fits : MIN_FRAME ≤ Slice.len (Array.repeat 96#usize 0#u8).to_slice := by
      have size : (Slice.len (Array.repeat 96#usize 0#u8).to_slice).val = 96 := by
        simp [Slice.len, Array.val_to_slice, Array.repeat_val]
      have frameSize : MIN_FRAME.val = 60 := by simp [LinkEffect.min_frame_eq]
      change MIN_FRAME.val ≤ _
      rw [size, frameSize]
      decide
    simp only [uncurry_apply_pair, core.option.Option.is_some, Option.isSome_some,
      ↓reduceIte, lift, Std.bind_ok, ite_eq_left fits]
    rw [scratchRead, Std.bind_ok]
    simp only [uncurry_apply_pair]
    have clock := emit_eq_at_now emission now heldClock scratch
    change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit lm.mem emission emission.now scratch =
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit lm.mem emission now scratch at clock
    rw [clock]

theorem build_emit_unsent {c : _root_.Link.Calls.Config}
    {l : List _root_.Link.Calls.Ev} {h} {now : U64}
    {s' : lm.State} {es_all : List _root_.Link.Calls.Ev}
    (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
    (hrel' : TopRel c s' (l ++ es_all) h) (held : min now.val (U64.max - 1) ≤ s'.now.val)
    (hle96 : hd.len.val ≤ 96)
    (hunsent_via_emit : ∀ (f : fictionet_interface_datagrams.SendRefusal) (s_scr : Slice U8) (back : _),
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
        (Array.repeat 96#usize 0#u8) { «end» := hd.len } = ok (s_scr, back) →
      ∀ s'' out', lm.layer.emit s' now s_scr = ok (s'', out') → lm.layer.unsent s' now f = ok s'')
    (hcore : ∀ q, StateInv c s' q → ∀ out : Slice U8, out.length = hd.len.val →
      ∃ s'' out' es q'', EmitRun c s' now q out s'' out' es q'' ∧ FramesNotDad c es) :
    (∀ out : Slice U8, out.length = hd.len.val →
      ∃ s'' out' es', lm.layer.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
        TopRel c s'' (l ++ es_all ++ es') (h ++ [Machines.Calls.Ev.down (.unit hd.requested out'.val)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) es' ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_all) es'
          ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now)
          ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now)) ∧
    (∀ f : fictionet_interface_datagrams.SendRefusal,
      ∃ s'' es', lm.layer.unsent s' now f = ok s'' ∧
        TopRel c s'' (l ++ es_all ++ es') (h ++ [Machines.Calls.Ev.down (.request hd.requested), Machines.Calls.Ev.unsent f]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) es' ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_all) es'
          ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now)
          ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now)) := by
  obtain ⟨q, rel⟩ := hrel'
  obtain ⟨q1, es1, start⟩ := call_start rel.inv (le_refl _)
  constructor
  · intro out hout_len
    obtain ⟨s'', out', es, q'', ran, -⟩ := hcore q1 start.inv out hout_len
    obtain ⟨es', kept⟩ := ran.finish rel held start hd.requested
    exact ⟨s'', out', es', ran.run, ran.out_len.trans hout_len, kept⟩
  · intro f
    obtain ⟨scratch, back, read, length⟩ := scratch_slice_ok hd.len hle96
    obtain ⟨s'', out', es, q'', ran, notDad⟩ := hcore q1 start.inv scratch length
    obtain ⟨es', refused⟩ := unsent_run_of_emit_run ran.runs ran.below_nil ran.above_nil ran.up_nil ran.down_eq
      ran.time_ok notDad f
    obtain ⟨es'', kept⟩ := finish_unsent refused rel held start hd.requested ran.inv ran.solicit_at
      (LinkLayerResCap.emit_preserves_resolution_capacity rel.cap_fresh.1 ran.run) ran.clean
    exact ⟨s'', es'', hunsent_via_emit f scratch back read s'' out' ran.run, kept⟩

end LinkLayerTop
