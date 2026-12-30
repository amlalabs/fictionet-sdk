import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Effect.Spaced
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Receive.Feed
import LinkLayer.Lemmas.Receive.Octets
import LinkLayer.Lemmas.Receive.View
import LinkLayer.Lemmas.StationSend
import CodecMeaning.DriverWork
import LinkNdControl
import LinkLayer.Record.Clause.Calls
import Library
import LinkLayer.Lemmas.U64
import LinkLayer.Effect.Constants

/-! # Link layer receive: Ethernet framing, `ndwire.envelope`, and `ndwire.read`

This file: `ndp_feed_loop_drive`, `read_loop_eq_drive`, `read_spec`, `arpFailureUpdate_step`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerReceive

variable {lm : _root_.Link.Calls.LinkMemory}

local notation "wire " p => List.map _root_.Link.ofWire (Slice.val p)

/-- What `ndp_feed_loop_drive` gives about `s1`, `input1`, `did1`. -/
structure NdpFeedLoopDrivePost (R : Type) (inst : fictionet_proto_link.ndp.ReceiverView R) (v : R) (s : fictionet_proto_link.ndp.Message R) (input : fictionet_core.piece.Piece fictionet_codec.parse.Borrowed) (did : Bool) (more : Bool) (s1 : fictionet_proto_link.ndp.Message R) (input1 : fictionet_core.piece.Piece fictionet_codec.parse.Borrowed) (did1 : Bool) : Prop where
  run : fictionet_codec.parse.Feed.Blanket.feed_loop
      (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise inst)
      fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8
      s input did more = ok (did1, s1, input1)
  valid : CodecMeaning.pieceValid id input1
  receiver : s1.receiver = some v
  consumed : ∃ consumed,
      CodecMeaning.pieceHeld id input = consumed ++ CodecMeaning.pieceHeld id input1 ∧
      LinkNdRun.feed inst s consumed = ok s1 ∧
      s1.total.val = s.total.val + consumed.length ∧
      (CodecMeaning.pieceHeld id input1 = [] ∨ LinkNdRun.Full s1) ∧
      (CodecMeaning.pieceHeld id input ≠ [] → 0 < consumed.length)

theorem ndp_feed_loop_drive {R : Type} (inst : fictionet_proto_link.ndp.ReceiverView R)
    (rx : _root_.Link.Nd.Receiver) (v : R)
    (hcalls : LinkNdHeader.ReceiverCalls inst v rx)
    (hans : LinkNdRun.Answers inst (some v)) :
    ∀ (k : Nat) (s : fictionet_proto_link.ndp.Message R)
      (input : fictionet_core.piece.Piece fictionet_codec.parse.Borrowed)
      (did more : Bool) (evs : List fictionet_proto_link.ndp.Event)
      (final : Except fictionet_proto_link.ndp.Error (List fictionet_proto_link.ndp.Event × fictionet_proto_link.ndp.Message R)),
      (CodecMeaning.pieceHeld id input).length ≤ k →
      CodecMeaning.pieceValid id input →
      s.receiver = some v →
      s.done = false →
      s.out = none →
      more = true →
      s.total.val + (CodecMeaning.pieceHeld id input).length ≤ 65535 →
      (CodecMeaning.pieceHeld id input).foldl (LinkNdDrive.step inst) (ok (.ok (evs, s))) = ok final →
      ∃ s1 input1 did1, NdpFeedLoopDrivePost R inst v s input did more s1 input1 did1 := by
  have hfifo := CodecMeaning.piece_fifo (view := id)
    fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 CodecMeaning.borrowed_as_ref
  have hrx_of : ∀ s : fictionet_proto_link.ndp.Message R, s.receiver = some v →
      ∀ v', s.receiver = some v' → LinkNdHeader.ReceiverCalls inst v' rx := by
    intro s hs v' hv'; rw [hs] at hv'; cases hv'; exact hcalls
  intro k
  induction k with
  | zero =>
    intro s input did more evs final hk hv hrec hsd hso hmore hmax _
    have hemp : CodecMeaning.pieceHeld id input = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hk)
    obtain ⟨r, hr, hrv⟩ := CodecMeaning.piece_ready id
      fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 CodecMeaning.borrowed_as_ref input hv
    have hrnil : r.val = [] := hrv.trans hemp
    have hnext_m := hfifo.next_eq input hv
    rw [hemp] at hnext_m
    obtain ⟨j, hnext, hvj, hhj⟩ := hnext_m
    have hfull_s : (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise inst).full s = ok false := by
      simpa [hsd, hso] using LinkNdRun.full_spec inst s
    have hise : core.slice.Slice.is_empty r = ok true := by
      simp [core.slice.Slice.is_empty, Slice.length, hrnil]
    refine ⟨s, j, did, ?_, hvj, hrec, [], by simp [hemp, hhj], rfl, by simp,
      Or.inl hhj, fun h => absurd hemp h⟩
    have hchunk : CodecMeaning.Work.Chunk
        (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise inst)
        fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8
        s input s input false := .empty hr hrnil
    rw [hmore]
    simpa using CodecMeaning.Work.feedRounds_refines (.empty hchunk hfull_s hnext)
  | succ k ih =>
    intro s input did more evs final hk hv hrec hsd hso hmore hmax hfold
    obtain ⟨r, hr, hrv⟩ := CodecMeaning.piece_ready id
      fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 CodecMeaning.borrowed_as_ref input hv
    by_cases hre : r.val = []
    · have hemp : CodecMeaning.pieceHeld id input = [] := hrv.symm.trans hre
      have hnext_m := hfifo.next_eq input hv
      rw [hemp] at hnext_m
      obtain ⟨j, hnext, hvj, hhj⟩ := hnext_m
      have hfull_s : (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise inst).full s = ok false := by
        simpa [hsd, hso] using LinkNdRun.full_spec inst s
      refine ⟨s, j, did, ?_, hvj, hrec, [], by simp [hemp, hhj], rfl, by simp,
        Or.inl hhj, fun h => absurd hemp h⟩
      have hchunk : CodecMeaning.Work.Chunk
          (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise inst)
          fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8
          s input s input false := .empty hr hre
      rw [hmore]
      simpa using CodecMeaning.Work.feedRounds_refines (.empty hchunk hfull_s hnext)
    · have hne : CodecMeaning.pieceHeld id input ≠ [] := by rwa [← hrv]
      obtain ⟨n, s2, run_loop_total_post⟩ :=
        run_loop_total inst rx r r.val.length s 0#usize rfl (Nat.zero_le _)
          (hrx_of s hrec) (hrec ▸ hans)
      have hrun := run_loop_total_post.run
      have hn_le := run_loop_total_post.le
      have hfeed2 := run_loop_total_post.feed
      have htot2 := run_loop_total_post.total_eq
      have hrec2 := run_loop_total_post.receiver_eq
      simp only [show (0#usize).val = 0 from rfl, Nat.sub_zero, List.drop_zero] at hfeed2 htot2
      obtain ⟨i2, hskip, hv2, hh2⟩ := hfifo.skip_eq input hv r hr n hn_le
      have hchunk : CodecMeaning.Work.Chunk
          (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise inst)
          fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8
          s input s2 i2 (n != 0#usize) := .taken hr hre hrun hn_le hskip
      have hfull2 : (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise inst).full s2 =
          ok (s2.done || s2.out.isSome) := LinkNdRun.full_spec inst s2
      have hsplit1 : CodecMeaning.pieceHeld id input =
          r.val.take n.val ++ CodecMeaning.pieceHeld id i2 := by
        rw [hh2, ← hrv, List.take_append_drop]
      by_cases hf2 : (s2.done || s2.out.isSome) = true
      · have hn_pos : 0 < n.val := by
          by_contra h0
          have hz : n.val = 0 := by omega
          rw [hz, List.take_zero] at hfeed2
          simp only [LinkNdRun.feed, ok.injEq] at hfeed2; subst hfeed2
          simp [hsd, hso] at hf2
        have hfull_s2 : LinkNdRun.Full s2 := by
          unfold LinkNdRun.Full; simp at hf2; exact hf2
        refine ⟨s2, i2, did || (n != 0#usize), ?_, hv2, hrec2.trans hrec,
          r.val.take n.val, hsplit1, hfeed2, by rw [List.length_take, Nat.min_eq_left hn_le]; exact htot2,
          Or.inr hfull_s2, fun _ => by rw [List.length_take, Nat.min_eq_left hn_le]; exact hn_pos⟩
        rw [hmore, CodecMeaning.Work.chunk_refines hchunk did]
        unfold CodecMeaning.Work.afterChunk
        rw [hfull2, hf2, Std.bind_ok]
        simp only [↓reduceIte]
        exact CodecInputProofs.feed_loop_stop _ _ s2 i2 (did || (n != 0#usize))
      · have hf2' : (s2.done || s2.out.isSome) = false := by
          cases h : (s2.done || s2.out.isSome) with | false => rfl | true => exact absurd h hf2
        have hs2d : s2.done = false := by simp at hf2'; exact hf2'.1
        have hs2o : s2.out = none := by
          simp at hf2'; cases h : s2.out with | none => rfl | some _ => simp [h] at hf2'
        have hnext_m := hfifo.next_eq i2 hv2
        cases hh2_cases : CodecMeaning.pieceHeld id i2 with
        | nil =>
          rw [hh2_cases] at hnext_m
          obtain ⟨j, hnext, hvj, hhj⟩ := hnext_m
          have hn_pos : 0 < n.val := by
            have hl := congrArg List.length hsplit1
            rw [hh2_cases, List.append_nil, List.length_take, Nat.min_eq_left hn_le, ← hrv] at hl
            have : 0 < r.val.length := List.length_pos_iff.mpr hre
            omega
          refine ⟨s2, j, did || (n != 0#usize), ?_, hvj, hrec2.trans hrec,
            r.val.take n.val, by rw [hsplit1, hh2_cases, hhj], hfeed2,
            by rw [List.length_take, Nat.min_eq_left hn_le]; exact htot2,
            Or.inl hhj, fun _ => by rw [List.length_take, Nat.min_eq_left hn_le]; exact hn_pos⟩
          rw [hmore]
          exact CodecMeaning.Work.feedRounds_refines (.empty hchunk (by rw [hfull2, hf2']) hnext)
        | cons b rest =>
          rw [hh2_cases] at hnext_m
          obtain ⟨i3, hnext, hv3, hh3⟩ := hnext_m
          have hs2_lt : s2.total.val < LinkNdRun.MAX := by
            have hl := congrArg List.length hsplit1
            rw [hh2_cases, List.length_append, List.length_take, Nat.min_eq_left hn_le, List.length_cons] at hl
            unfold LinkNdRun.MAX; omega
          -- Extract `mbyte inst s2 b = ok s3` directly from `hfold`!
          have hfold_pre : (r.val.take n.val).foldl (LinkNdDrive.step inst) (ok (.ok (evs, s))) =
              ok (.ok (evs, s2)) := LinkNdDrive.fold_feed inst (r.val.take n.val) evs s s2 hfeed2 hs2d hs2o
          rw [hsplit1, hh2_cases, List.foldl_append, hfold_pre, List.foldl_cons] at hfold
          -- From `rest.foldl (step inst) (step inst (ok (.ok (evs, s2))) b) = ok final`,
          -- `step inst (ok (.ok (evs, s2))) b` must be `ok _`!
          have hstep_ok : ∃ a, LinkNdDrive.step inst (ok (.ok (evs, s2))) b = ok a ∧
              rest.foldl (LinkNdDrive.step inst) (ok a) = ok final := by
            have hgen : ∀ (xs : List U8) (acc : Result (Except fictionet_proto_link.ndp.Error
                (List fictionet_proto_link.ndp.Event × fictionet_proto_link.ndp.Message R))),
                xs.foldl (LinkNdDrive.step inst) acc = ok final →
                ∃ a, acc = ok a ∧ xs.foldl (LinkNdDrive.step inst) (ok a) = ok final := by
              intro xs
              induction xs with
              | nil => intro acc h; exact ⟨final, h, rfl⟩
              | cons y ys ihy =>
                intro acc h
                simp only [List.foldl_cons] at h
                obtain ⟨a1, ha1, hys⟩ := ihy _ h
                unfold LinkNdDrive.step at ha1
                obtain ⟨a0, ha0, hst⟩ := bind_eq_ok_iff ha1
                refine ⟨a0, ha0, ?_⟩
                simp only [List.foldl_cons]
                have : LinkNdDrive.step inst (ok a0) y = ok a1 := by
                  unfold LinkNdDrive.step; rw [Std.bind_ok]; exact hst
                rw [this]; exact hys
            exact hgen rest _ hfold
          obtain ⟨a_step, hstep_eq, hrest_fold⟩ := hstep_ok
          unfold LinkNdDrive.step at hstep_eq
          rw [Std.bind_ok] at hstep_eq
          obtain ⟨s3, hs3_eq, hstep_tail⟩ := bind_eq_ok_iff hstep_eq
          have hs3_tot : s3.total.val = s2.total.val + 1 := mbyte_total_eq inst s2 s3 b hs3_eq hs2d hs2o hs2_lt
          have hp3 := mbyte_props inst s2 s3 b hs3_eq
          have hrec3 : s3.receiver = some v := hp3.2.1.trans (hrec2.trans hrec)
          have hfull3 : fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.full inst s3 =
              ok (s3.done || s3.out.isSome) := LinkNdRun.full_spec inst s3
          have hsplit2 : CodecMeaning.pieceHeld id input =
              (r.val.take n.val ++ [b]) ++ CodecMeaning.pieceHeld id i3 := by
            rw [hsplit1, hh2_cases, hh3]; simp
          have hfeed3 : LinkNdRun.feed inst s (r.val.take n.val ++ [b]) = ok s3 := by
            have hm3 : LinkNdRun.mbyte inst s2 b = ok s3 := hs3_eq
            rw [LinkNdRun.feed_append, hfeed2, bind_ok, LinkNdRun.feed_cons, hm3, bind_ok, LinkNdRun.feed_nil]
          have htot3 : s3.total.val = s.total.val + (r.val.take n.val ++ [b]).length := by
            simp only [List.length_append, List.length_take, Nat.min_eq_left hn_le, List.length_singleton]
            omega
          by_cases hf3 : (s3.done || s3.out.isSome) = true
          · have hfull_s3 : LinkNdRun.Full s3 := by
              unfold LinkNdRun.Full; simp at hf3; exact hf3
            refine ⟨s3, i3, true, ?_, hv3, hrec3, r.val.take n.val ++ [b], hsplit2, hfeed3, htot3,
              Or.inr hfull_s3, fun _ => by simp⟩
            have hstep_b : (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise inst).byte s2 b = ok s3 := hs3_eq
            have hstep_f : (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise inst).full s3 = ok true := by
              change fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.full inst s3 = ok true
              rw [hfull3, hf3]
            rw [hmore]
            exact CodecMeaning.Work.feedRounds_refines
              (.byte hchunk (by rw [hfull2, hf2']) hnext hstep_b hstep_f (.stop _ _ _))
          · have hf3' : (s3.done || s3.out.isSome) = false := by
              cases h : (s3.done || s3.out.isSome) with | false => rfl | true => exact absurd h hf3
            have hs3d : s3.done = false := by simp at hf3'; exact hf3'.1
            have hs3o : s3.out = none := by
              simp at hf3'; cases h : s3.out with | none => rfl | some _ => simp [h] at hf3'
            have ha_step_eq : a_step = .ok (evs, s3) := by
              rw [hfull3, Std.bind_ok, hf3'] at hstep_tail
              exact (ok_inj hstep_tail).symm
            subst ha_step_eq
            have hlen3 : (CodecMeaning.pieceHeld id i3).length ≤ k := by
              have hl := congrArg List.length hsplit2
              simp only [List.length_append, List.length_singleton] at hl
              omega
            have hmax3 : s3.total.val + (CodecMeaning.pieceHeld id i3).length ≤ 65535 := by
              have hl := congrArg List.length hsplit2
              rw [List.length_append] at hl
              omega
            obtain ⟨s4, i4, did4, hloop4, hv4, hrec4, cons4, hsp4, hfeed4, htot4, hstop4, _⟩ :=
              ih s3 i3 true true evs final hlen3 hv3 hrec3 hs3d hs3o rfl hmax3 (hh3.symm ▸ hrest_fold)
            refine ⟨s4, i4, did4, ?_, hv4, hrec4, (r.val.take n.val ++ [b]) ++ cons4, ?_, ?_, ?_, hstop4,
              fun _ => by simp⟩
            · have hafter : ∀ (t : Bool),
                  CodecMeaning.Work.afterChunk
                    (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise inst)
                    fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8
                    s2 i2 t =
                  fictionet_codec.parse.Feed.Blanket.feed_loop
                    (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise inst)
                    fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8
                    s3 i3 true true := by
                intro t
                have hnext' : fictionet_core.piece.Piece.take_byte
                    fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 i2 = ok (some b, i3) := hnext
                simp [CodecMeaning.Work.afterChunk, LinkNdRun.full_spec, hf2', hnext', hs3_eq, hs3d, hs3o]
              rw [hmore, CodecMeaning.Work.chunk_refines hchunk did, hafter]
              exact hloop4
            · rw [hsplit2, hsp4]; simp [List.append_assoc]
            · rw [LinkNdRun.feed_append, hfeed3, bind_ok, hfeed4]
            · simp only [List.length_append] at htot3 ⊢; omega

/-- `ndwire.read_as_loop` produces the exact same outcome as `LinkNdDrive.step` folded over
the remaining bytes, with `got` equal to `gatherOne` folded over the emitted events. -/
theorem read_loop_eq_drive (rx : _root_.Link.Nd.Receiver) (v : ndwire.View)
    (hcalls : LinkNdHeader.ReceiverCalls ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView v rx)
    (hans : LinkNdRun.Answers ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView (some v)) :
    ∀ (k : Nat) (parser : fictionet_proto_link.ndp.Message ndwire.View)
      (input : fictionet_core.piece.Piece fictionet_codec.parse.Borrowed)
      (got : ndwire.Gathered) (evs : List fictionet_proto_link.ndp.Event)
      (final : Except fictionet_proto_link.ndp.Error
        (List fictionet_proto_link.ndp.Event × fictionet_proto_link.ndp.Message ndwire.View)),
      (CodecMeaning.pieceHeld id input).length ≤ k →
      CodecMeaning.pieceValid id input →
      parser.receiver = some v →
      parser.done = false →
      parser.out = none →
      parser.ended = false →
      parser.total.val + (CodecMeaning.pieceHeld id input).length ≤ 65535 →
      got = evs.foldl gatherOne { header := none, slla := none, tlla := none, mtu := 0#u32, nonce_start := 0#usize, nonce_end := 0#usize } →
      (CodecMeaning.pieceHeld id input).foldl
        (LinkNdDrive.step ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView)
        (ok (.ok (evs, parser))) = ok final →
      ∃ res, ndwire.read_as_loop parser input got true = ok res ∧
        let (e, o, i1, i2, h, f, b, no, i3, i4, i5, f1, o1, b1, b2, b3, got', valid') := res
        let p' : fictionet_proto_link.ndp.Message ndwire.View :=
          ⟨e, o, i1, i2, h, f, b, no, i3, i4, i5, f1, o1, b1, b2, b3⟩
        match final with
        | .error _ => valid' = false
        | .ok (evs', pf) =>
          valid' = true ∧ p' = pf ∧
          got' = evs'.foldl gatherOne { header := none, slla := none, tlla := none, mtu := 0#u32, nonce_start := 0#usize, nonce_end := 0#usize } := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro parser input got evs final hk hv hrec hsd hso hse hmax hgot hfold
  have his_empty : fictionet_core.piece.Piece.is_empty
      fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 input =
      ok (decide (CodecMeaning.pieceHeld id input = [])) := by
    obtain ⟨h1, h2⟩ := hv
    unfold fictionet_core.piece.Piece.is_empty CodecMeaning.pieceHeld
    by_cases hlt : input.start.val < input.end.val
    · have hge : ¬ (input.start ≥ input.end) := by intro h; have := (UScalar.le_equiv _ _).mp h; omega
      have hne : (input.bytes.val.slice input.start.val input.end.val) ≠ [] := by
        intro hemp
        have hl := congrArg List.length hemp
        simp only [List.slice, List.length_take, List.length_drop, List.length_nil] at hl
        have : input.end.val ≤ input.bytes.val.length := h2
        omega
      simp [hge, hne]
    · have he : input.start.val = input.end.val := by omega
      have hge : input.start ≥ input.end := (UScalar.le_equiv _ _).mpr (by omega)
      simp [hge, List.slice, he]
  rw [ndwire.read_as_loop, his_empty, Std.bind_ok]
  by_cases hemp : CodecMeaning.pieceHeld id input = []
  · simp only [hemp, decide_true]
    rw [hemp] at hfold
    simp only [List.foldl_nil, ok.injEq] at hfold
    subst hfold
    exact ⟨_, rfl, rfl, rfl, hgot⟩
  · simp only [hemp, decide_false]
    -- Run one `ndwire.parse_step`
    obtain ⟨s1, i1, did1, hloop, hv1, hrec1, consumed, hsplit, hfeed1, htot1, hstop1, hpos1⟩ :=
      ndp_feed_loop_drive ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView rx v hcalls hans
        (CodecMeaning.pieceHeld id input).length parser input false true evs final
        (le_refl _) hv hrec hsd hso rfl hmax hfold
    have hstep_feed : fictionet_codec.parse.Feed.Blanket.feed
        (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise
          ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView)
        fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8
        parser input = ok (did1, s1, i1) := by
      unfold fictionet_codec.parse.Feed.Blanket.feed
      have hfull_p : fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.full
          ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView parser = ok false := by
        simpa [hsd, hso] using LinkNdRun.full_spec ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView parser
      simp [hfull_p, hloop]
    have hfeed_props : ((s1.done = false ∧ (s1.out = none ∨ ∃ ev, s1.out = some (.Ok (.More ev)))) ∨
        (s1.done = true ∧ ∃ e, s1.out = some (.Err e))) ∧ s1.ended = false := by
      have hgen : ∀ (xs : List U8) (u w : fictionet_proto_link.ndp.Message ndwire.View),
          LinkNdRun.feed ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView u xs = ok w →
          u.done = false → u.out = none → u.ended = false →
          ((w.done = false ∧ (w.out = none ∨ ∃ ev, w.out = some (.Ok (.More ev)))) ∨
           (w.done = true ∧ ∃ e, w.out = some (.Err e))) ∧ w.ended = false := by
        intro xs
        induction xs with
        | nil =>
          intro u w hf hud huo hue
          simp only [LinkNdRun.feed, ok.injEq] at hf; subst hf
          exact ⟨Or.inl ⟨hud, Or.inl huo⟩, hue⟩
        | cons b ys ihys =>
          intro u w hf hud huo hue
          rw [LinkNdRun.feed_cons] at hf
          obtain ⟨m, hm, hrest⟩ := bind_eq_ok_iff hf
          obtain ⟨hpm, hme⟩ := (mbyte_props _ u m b hm).2.2.2 hud huo
          have hme' : m.ended = false := hme.trans hue
          rcases hpm with ⟨hmd, hmo | ⟨ev, hmo⟩⟩ | ⟨hmd, e, hmo⟩
          · exact ihys m w hrest hmd hmo hme'
          · rw [LinkNdRun.feed_full _ m ys (Or.inr (by simp [hmo]))] at hrest
            have he := (ok_inj hrest).symm; subst he
            exact ⟨Or.inl ⟨hmd, Or.inr ⟨ev, hmo⟩⟩, hme'⟩
          · rw [LinkNdRun.feed_full _ m ys (Or.inl hmd)] at hrest
            have he := (ok_inj hrest).symm; subst he
            exact ⟨Or.inr ⟨hmd, e, hmo⟩, hme'⟩
      exact hgen consumed parser s1 hfeed1 hsd hso hse
    obtain ⟨hfeed_props, hs1e⟩ := hfeed_props
    have hnext_eq : fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseParseEventError.next
        ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView s1 =
        ok (s1.out, { s1 with out := none }) := by
      rw [LinkNdControl.next_spec]
      unfold LinkNdControl.takeOutput
      cases s1.out <;> simp [hs1e]
    have hdrive1 := feed_exact_drive ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView
      consumed evs parser s1 hfeed1 hsd hso htot1
    rw [hsplit, List.foldl_append, hdrive1] at hfold
    have hlen1 : (CodecMeaning.pieceHeld id i1).length < k := by
      have hl := congrArg List.length hsplit
      rw [List.length_append] at hl
      have := hpos1 hemp
      omega
    have hmax1 : s1.total.val + (CodecMeaning.pieceHeld id i1).length ≤ 65535 := by
      have hl := congrArg List.length hsplit
      rw [List.length_append] at hl
      omega
    rcases hfeed_props with ⟨hs1d, hs1o | ⟨ev, hs1o⟩⟩ | ⟨hs1d, e, hs1o⟩
    · -- `s1.done = false`, `s1.out = none` → `i1` must be empty!
      have hi1_emp : CodecMeaning.pieceHeld id i1 = [] := by
        rcases hstop1 with h | h
        · exact h
        · rcases h with h | h
          · rw [hs1d] at h; cases h
          · rw [hs1o] at h; cases h
      have hpstep : ndwire.parse_step parser input got = ok (true, { s1 with out := none }, i1, got) := by
        simp [ndwire.parse_step, hstep_feed, hnext_eq, hs1o]
      rw [hpstep, Std.bind_ok]
      have hs1_eq : { s1 with out := none } = s1 := by cases s1; simp_all
      rw [hs1_eq]
      rw [hs1o] at hfold
      exact ih (CodecMeaning.pieceHeld id i1).length hlen1 s1 i1 got evs final (le_refl _)
        hv1 hrec1 hs1d hs1o hs1e hmax1 hgot hfold
    · -- `s1.done = false`, `s1.out = some (.Ok (.More ev))`
      have hpstep : ndwire.parse_step parser input got =
          ok (true, { s1 with out := none }, i1, gatherOne got ev) := by
        simp [ndwire.parse_step, hstep_feed, hnext_eq, hs1o, gather_eq]
      rw [hpstep, Std.bind_ok]
      rw [hs1o] at hfold
      have hgot' : gatherOne got ev =
          (evs ++ [ev]).foldl gatherOne { header := none, slla := none, tlla := none, mtu := 0#u32, nonce_start := 0#usize, nonce_end := 0#usize } := by
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hgot]
      exact ih (CodecMeaning.pieceHeld id i1).length hlen1 { s1 with out := none } i1
        (gatherOne got ev) (evs ++ [ev]) final (le_refl _) hv1 hrec1 hs1d rfl hs1e hmax1 hgot' hfold
    · -- `s1.done = true`, `s1.out = some (.Err e)`
      have hpstep : ndwire.parse_step parser input got =
          ok (false, { s1 with out := none }, i1, got) := by
        simp [ndwire.parse_step, hstep_feed, hnext_eq, hs1o]
      rw [hpstep, Std.bind_ok]
      rw [hs1o, LinkNdDrive.fold_error] at hfold
      have hfin : final = .error e := (ok_inj hfold).symm
      subst hfin
      obtain ⟨b, hb⟩ : ∃ b, fictionet_core.piece.Piece.is_empty
          fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 i1 = ok b :=
        ⟨_, rfl⟩
      refine ⟨(s1.envelope, s1.receiver, s1.sum, s1.total, s1.header, s1.fixed, s1.header_done,
        s1.option, s1.option_have, s1.option_size, s1.option_start, s1.option_fields, none,
        s1.done, s1.ended, s1.sending, got, false), ?_, rfl⟩
      simp
      rw [ndwire.read_as_loop, hb]
      simp

/-- `ndwire.read` refines the configured MTU and Nonce delivery profiles
against `q.nd.rx c`, reading the exact header, link addresses, accepted MTU,
and first six-octet Nonce. -/
theorem read_spec {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (p : Slice U8) (env : ndwire.Envelope)
    (hstart : 40 ≤ env.start.val) (hlt : env.start.val < env.end.val)
    (hend : env.end.val ≤ p.val.length) (hsize : env.end.val - env.start.val ≤ 65535)
    (ownSl : Slice nd.Own) (hownSl : ownSl.val = s.nd.own.val.take s.nd.own_len.val)
    (hlive : ∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val) :
    let ip : _root_.Link.Nd.IpFields :=
      { src := ip6Of env.source, dst := ip6Of env.destination,
        hopLimit := env.hop_limit.val,
        extensionHeaders := wireSlice p 40 env.start.val,
        securityOverhead := 0, checksumDestination := none }
    let icmp := wireSlice p env.start.val env.end.val
    ∃ res, ndwire.read p env ownSl s.nd.dests.to_slice s.nd.cache.to_slice s.nd.routers.to_slice s.device_mtu = ok res ∧
      match res with
      | none => _root_.Link.Nd.ReceivesConfiguredFor true (q.nd.rx c s.now.val) ip icmp .discard
      | some rd => ∃ os,
          _root_.Link.Nd.ReceivesConfiguredFor true (q.nd.rx c s.now.val) ip icmp (.accept (LinkNdValidate.bodyView rd.header) os) ∧
          rd.slla.map macOf = _root_.Link.Calls.slla os ∧
          rd.tlla.map macOf = _root_.Link.Calls.tlla os ∧
          (rd.mtu ≠ 0#u32 → 1280 ≤ rd.mtu.val ∧ rd.mtu.val ≤ c.station.deviceMtu) ∧
          (∀ cur : Nat,
            (_root_.Link.Calls.mtus os).foldl (fun m x => if 1280 ≤ x ∧ x ≤ c.station.deviceMtu then x else m) cur =
              if rd.mtu = 0#u32 then cur else rd.mtu.val) ∧
          (if rd.nonce = 0#u64 then none else some rd.nonce.val) =
            _root_.Link.Nd.Host.firstNonceSix os := by
  intro ip icmp
  obtain ⟨hcalls, hmtu_v, hmtu_rx, hwf⟩ := view_receiver_calls inv ownSl hownSl hlive
  let v : ndwire.View :=
    { role := .Host, max_mtu := s.device_mtu, own := ownSl, dests := s.nd.dests.to_slice,
      cache := s.nd.cache.to_slice, routers := s.nd.routers.to_slice }
  obtain ⟨ext_len, hext_ok, hext_v⟩ := LinkStationSend.ok_of_spec
    (Usize.sub_spec (x := env.start) (y := 40#usize) (by scalar_tac))
  let codec : fictionet_proto_link.ndp.Envelope :=
    { source := env.source, destination := env.destination, hop_limit := env.hop_limit,
      extension_length := ext_len, security_overhead := 0#usize, checksum_destination := none }
  let icmpU8 : List U8 := (p.val.drop env.start.val).take (env.end.val - env.start.val)
  have hicmp_map : icmpU8.map _root_.Link.ofWire = icmp := by
    simp [icmp, icmpU8, wireSlice, List.map_take, List.map_drop]
  have hicmp_len : icmpU8.length = env.end.val - env.start.val := by
    simp [icmpU8]; omega
  have hmax_len : icmpU8.length ≤ LinkNdRun.MAX := by unfold LinkNdRun.MAX; omega
  have hsrc : ip.src = LinkWire.ip6 codec.source.val := by
    simp [ip, codec, ip6Of, bytes16, ← LinkRfc.ip6At_beBytes]
  have hdst : ip.dst = LinkWire.ip6 codec.destination.val := by
    simp [ip, codec, ip6Of, bytes16, ← LinkRfc.ip6At_beBytes]
  have hsource : Wire.beBytes 16 codec.source.val = ip.src.toList.map _root_.Link.toWire := by
    rw [hsrc, LinkWire.ip6_bytes]
  have hdestination : Wire.beBytes 16 (LinkNdChecksum.destination codec).val =
      ip.pseudoDestination.toList.map _root_.Link.toWire := by
    have hext_eq : ip.extensionHeaders.length = codec.extension_length.val := by
      have h40v : (40#usize).val = 40 := rfl
      simp [ip, codec, wireSlice_length p 40 env.start.val hstart (by omega)]; omega
    have hcd : ip.checksumDestination = codec.checksum_destination.map (fun x => _root_.Link.Nd.ip6At ((Wire.beBytes 16 x.val).map _root_.Link.ofWire) 0) := rfl
    exact (LinkRfc.envelope_fields codec ip rfl rfl hext_eq hcd).2.2.2
  have hmtu_pair : ∃ m, ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView.configured_mtu v = ok m ∧
      m.map (fun x => x.val) = (q.nd.rx c s.now.val).configuredMtu :=
    ⟨some s.device_mtu, hmtu_v, by rw [hmtu_rx]; rfl⟩
  obtain ⟨r, hr_drive, hrec⟩ := LinkNdReceive.received_receives_spans
    ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView (q.nd.rx c s.now.val) hwf v hcalls hmtu_pair
    codec ip hsrc hdst rfl hsource hdestination icmpU8 hmax_len
  rw [hicmp_map] at hrec
  have hans : LinkNdRun.Answers ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView (some v) := by
    intro v' hv'; cases hv'; exact ⟨⟨_, hcalls.role⟩, ⟨_, hmtu_v⟩⟩
  unfold LinkNdDrive.received at hr_drive
  obtain ⟨r0, hr0, hr_after⟩ := bind_eq_ok_iff hr_drive
  unfold ndwire.read ndwire.read_as
  simp only [LinkEffect.ipv6_header_eq, hext_ok, Std.bind_ok]
  change ∃ res, (do
    let r' ← fictionet_proto_link.ndp.Message.receiving
      ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView codec v
    match r' with
    | .Ok m => _
    | .Err _ => ok none) = ok res ∧ _
  rw [hr0, Std.bind_ok]
  cases r0 with
  | Err e =>
    have hr_err : r = .error e := (ok_inj hr_after).symm
    subst hr_err
    exact ⟨none, rfl, hrec⟩
  | Ok m =>
    dsimp only
    -- Obtain `m` initial properties from `ndp.Message.receiving`
    have hm_props : m.receiver = some v ∧ m.done = false ∧ m.out = none ∧ m.ended = false ∧ m.total = 0#usize := by
      obtain ⟨sum0, _, hrecv_eq⟩ := LinkNdDriveHeader.receiving_spec
        ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView codec v
      rw [hrecv_eq] at hr0
      by_cases hop : codec.hop_limit.val = 255
      · simp only [hop, ↓reduceIte, ok.injEq, core.result.Result.Ok.injEq] at hr0
        subst hr0; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · simp only [hop, ↓reduceIte, ok.injEq] at hr0; cases hr0
    obtain ⟨hm_rec, hm_done, hm_out, hm_end, hm_tot⟩ := hm_props
    obtain ⟨final, hfold, hclose⟩ := bind_eq_ok_iff hr_after
    -- Slice `p[env.start..env.end]`
    have hrange : env.start ≤ env.end ∧ env.end ≤ p.length := ⟨by scalar_tac, by scalar_tac⟩
    let sl : Slice U8 := Slice.from icmpU8 (by have := p.property; simp [icmpU8]; omega)
    have hsl_idx : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
        { start := env.start, «end» := env.end } = ok sl := by
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
        hrange, and_self, ↓reduceIte, ok.injEq]
      apply Slice.ext
      simp [sl, icmpU8, List.slice]
    have hpnew : fictionet_core.piece.Piece.new
        fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 sl =
        ok ⟨sl, 0#usize, Slice.len sl⟩ :=
      CodecMeaning.piece_new fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 sl sl rfl
    let inp : fictionet_core.piece.Piece fictionet_codec.parse.Borrowed := ⟨sl, 0#usize, Slice.len sl⟩
    have hinp_held : CodecMeaning.pieceHeld id inp = icmpU8 := by
      simp [CodecMeaning.pieceHeld, inp, List.slice, sl]
    have hinp_valid : CodecMeaning.pieceValid id inp := ⟨Nat.zero_le _, le_refl _⟩
    obtain ⟨res_loop, hloop_eq, hloop_prop⟩ :=
      read_loop_eq_drive (q.nd.rx c s.now.val) v hcalls hans icmpU8.length m inp
        { header := none, slla := none, tlla := none, mtu := 0#u32, nonce_start := 0#usize, nonce_end := 0#usize } [] final
        (by rw [hinp_held]) hinp_valid hm_rec hm_done hm_out hm_end
        (by rw [hinp_held, hm_tot]; simp; omega) rfl (hinp_held.symm ▸ hfold)
    rw [hsl_idx, Std.bind_ok, hpnew, Std.bind_ok, hloop_eq, Std.bind_ok]
    rcases res_loop with ⟨e, o, i1, i2, h, f, b, no, i3, i4, i5, f1, o1, b1, b2, b3, got', valid'⟩
    dsimp only at hloop_prop
    cases final with
    | error err =>
      subst hloop_prop
      simp only [LinkNdDrive.close, ok.injEq] at hclose
      subst hclose
      refine ⟨none, ?_, hrec⟩
      simp
    | ok pair =>
      rcases pair with ⟨evs', pf⟩
      obtain ⟨rfl, hp_eq, hgot'⟩ := hloop_prop
      have hp_mk : (⟨e, o, i1, i2, h, f, b, no, i3, i4, i5, f1, o1, b1, b2, b3⟩ :
          fictionet_proto_link.ndp.Message ndwire.View) = pf := hp_eq
      unfold LinkNdDrive.close at hclose
      obtain ⟨⟨r1, parser'⟩, hend_eq, hclose2⟩ := bind_eq_ok_iff hclose
      cases r1 with
      | Err err =>
        have hr_err : r = .error err := (ok_inj hclose2).symm
        subst hr_err
        refine ⟨none, ?_, hrec⟩
        simp [hp_mk, hend_eq]
      | Ok _ =>
        obtain ⟨⟨o2, parser2⟩, hnext2, hclose3⟩ := bind_eq_ok_iff hclose2
        have hpf_out_done : pf.done = false ∧ pf.out = none ∧ pf.ended = false := by
          have hgen_ok : ∀ (xs : List U8) (ev0 : List fictionet_proto_link.ndp.Event)
              (u : fictionet_proto_link.ndp.Message ndwire.View)
              (ev1 : List fictionet_proto_link.ndp.Event)
              (w : fictionet_proto_link.ndp.Message ndwire.View),
              xs.foldl (LinkNdDrive.step ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView)
                (ok (.ok (ev0, u))) = ok (.ok (ev1, w)) →
              u.done = false → u.out = none → u.ended = false →
              w.done = false ∧ w.out = none ∧ w.ended = false := by
            intro xs
            induction xs with
            | nil =>
              intro ev0 u ev1 w hf hud huo hue
              simp only [List.foldl_nil, ok.injEq, Except.ok.injEq, Prod.mk.injEq] at hf
              obtain ⟨-, rfl⟩ := hf; exact ⟨hud, huo, hue⟩
            | cons b ys ihys =>
              intro ev0 u ev1 w hf hud huo hue
              simp only [List.foldl_cons] at hf
              have hstep_ok' : ∃ a, LinkNdDrive.step ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView
                  (ok (.ok (ev0, u))) b = ok a ∧
                  ys.foldl (LinkNdDrive.step ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView) (ok a) =
                    ok (.ok (ev1, w)) := by
                cases h1 : LinkNdDrive.step ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView (ok (.ok (ev0, u))) b with
                | ret a => exact ⟨a, rfl, by rwa [h1] at hf⟩
                | vis _ _ =>
                  rw [h1] at hf
                  exfalso
                  have hprop : ∀ (zs : List U8) (e1 : Result _), (∀ x, e1 ≠ ok x) →
                      ∀ x, zs.foldl (LinkNdDrive.step ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView) e1 ≠ ok x := by
                    intro zs; induction zs with
                    | nil => intro e1 hne x; exact hne x
                    | cons _ zt ihz =>
                      intro e1 hne x
                      apply ihz
                      intro y hst
                      unfold LinkNdDrive.step at hst
                      obtain ⟨_, hok, _⟩ := bind_eq_ok_iff hst
                      exact hne _ hok
                  exact hprop ys _ (fun x h => by simp at h) _ hf
                | div =>
                  rw [h1] at hf
                  exfalso
                  have hprop : ∀ (zs : List U8) (e1 : Result _), (∀ x, e1 ≠ ok x) →
                      ∀ x, zs.foldl (LinkNdDrive.step ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView) e1 ≠ ok x := by
                    intro zs; induction zs with
                    | nil => intro e1 hne x; exact hne x
                    | cons _ zt ihz =>
                      intro e1 hne x
                      apply ihz
                      intro y hst
                      unfold LinkNdDrive.step at hst
                      obtain ⟨_, hok, _⟩ := bind_eq_ok_iff hst
                      exact hne _ hok
                  exact hprop ys _ (fun x h => by simp at h) _ hf
              obtain ⟨a, hst, hys⟩ := hstep_ok'
              unfold LinkNdDrive.step at hst
              rw [Std.bind_ok] at hst
              obtain ⟨m1, hm1, hst⟩ := bind_eq_ok_iff hst
              obtain ⟨hpm, hme⟩ := (mbyte_props _ u m1 b hm1).2.2.2 hud huo
              have hme' : m1.ended = false := hme.trans hue
              rw [LinkNdRun.full_spec, Std.bind_ok] at hst
              rcases hpm with ⟨hmd, hmo | ⟨ev, hmo⟩⟩ | ⟨hmd, e, hmo⟩
              · simp only [hmd, hmo, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hst
                subst hst
                exact ihys ev0 m1 ev1 w hys hmd hmo hme'
              · simp only [hmd, hmo, Option.isSome_some, Bool.or_true, ↓reduceIte] at hst
                rw [LinkNdControl.next_spec, Std.bind_ok] at hst
                simp only [LinkNdControl.takeOutput, hmo, ok.injEq] at hst
                subst hst
                exact ihys (ev0 ++ [ev]) { m1 with out := none } ev1 w hys hmd rfl hme'
              · simp only [hmd, hmo, Option.isSome_some, Bool.or_true, ↓reduceIte] at hst
                rw [LinkNdControl.next_spec, Std.bind_ok] at hst
                simp only [LinkNdControl.takeOutput, hmo, ok.injEq] at hst
                subst hst
                rw [LinkNdDrive.fold_error] at hys
                simp only [ok.injEq] at hys; cases hys
          exact hgen_ok icmpU8 [] m evs' pf hfold hm_done hm_out hm_end
        have hend_call := hend_eq
        obtain ⟨v_cs, _, hend_spec⟩ := LinkNdControl.end_spec ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView pf
        rw [hend_spec] at hend_eq
        unfold LinkNdControl.finish at hend_eq
        simp only [hpf_out_done.1, Bool.false_eq_true, ↓reduceIte] at hend_eq
        have hparser'_eq : parser' = { pf with done := true, ended := true } := by
          cases hhd : pf.header_done
          · simp [hhd] at hend_eq
          · simp only [hhd, ↓reduceIte] at hend_eq
            by_cases hoh : (pf.option_have != 0#usize) = true
            · simp [hoh] at hend_eq
            · simp only [hoh, Bool.false_eq_true, ↓reduceIte] at hend_eq
              by_cases hcs : (pf.sending || (v_cs == 0#u16)) = true
              · simp only [hcs, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hend_eq
                exact hend_eq.2.symm
              · simp [hcs] at hend_eq
        rw [LinkNdControl.next_spec] at hnext2
        obtain ⟨ho2_eq, -⟩ := ok_prod_inj hnext2
        rw [hparser'_eq, hpf_out_done.2.1] at ho2_eq
        simp only [↓reduceIte] at ho2_eq
        subst ho2_eq
        have hr_ok : r = .ok (evs' ++ [.End]) := (ok_inj hclose3).symm
        subst hr_ok
        obtain ⟨H, os, hevs_eq, hrec_acc, hsp⟩ := hrec
        have hevs' : evs' = .Header H :: os.map .Option := by
          have := List.append_cancel_right hevs_eq
          simpa using this
        rw [hevs'] at hgot'
        simp only [List.foldl_cons, gatherOne] at hgot'
        have hmtus_ok : ∀ o ∈ os, ∀ m, o = .Mtu m → 1280 ≤ m.val ∧ m.val ≤ c.station.deviceMtu := by
          intro o ho m hmo
          subst hmo
          have hmem : _root_.Link.Nd.Option'.mtu m.val ∈ os.map (LinkNdOptionRead.meaning icmpU8) :=
            List.mem_map.mpr ⟨.Mtu m, ho, rfl⟩
          unfold _root_.Link.Nd.ReceivesConfiguredFor at hrec_acc
          simp only [_root_.Link.Calls.NdState.rx, reduceCtorEq, false_and, ↓reduceIte] at hrec_acc
          rcases hrec_acc.2 with ⟨_, hdisc⟩ | ⟨msg, _, hbranch⟩
          · cases hdisc
          · rcases hbranch with ⟨ign, _, hacc⟩ | ⟨_, hdisc⟩
            · injection hacc with _ hopts
              rw [hopts, List.mem_filter] at hmem
              have hnot_ign : _root_.Link.Nd.mustIgnoreConfigured (q.nd.rx c s.now.val) (.mtu m.val) = false := by
                have h2 := hmem.2
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
                exact h2.1.2
              unfold _root_.Link.Nd.mustIgnoreConfigured _root_.Link.Calls.NdState.rx at hnot_ign
              simp only [inv.configured_mtu_bound, _root_.Link.Nd.minLinkMtu, ↓reduceIte,
                beq_self_eq_true, Bool.true_and, Bool.or_eq_false_iff,
                decide_eq_false_iff_not, Nat.not_lt] at hnot_ign
              exact ⟨by have := of_decide_eq_false hnot_ign.1; omega,
                by have h2 := hnot_ign.2; rw [inv.device_mtu_eq, ← inv.station_device_mtu_eq] at h2; exact h2⟩
            · cases hdisc
        have hfold_opt := gatherOne_fold_options os icmpU8 c.station.deviceMtu hmtus_ok hsp
          { header := some H, slla := none, tlla := none, mtu := 0#u32, nonce_start := 0#usize, nonce_end := 0#usize }
        rw [← hgot'] at hfold_opt
        obtain ⟨hgh, hgs, hgt, hgm, hgn⟩ := hfold_opt
        simp only [↓reduceIte] at hgn
        have hnonce_eval : ∃ nonce : U64,
            ndwire.nonce_at sl got'.nonce_start got'.nonce_end = ok nonce ∧
            (if nonce = 0#u64 then none else some nonce.val) =
              _root_.Link.Nd.Host.firstNonceSix (os.map (LinkNdOptionRead.meaning icmpU8)) := by
          unfold _root_.Link.Nd.Host.firstNonceSix
          rw [firstNonceSpan_meaning]
          cases hfn : firstNonceSpan os with
          | none =>
            rw [hfn] at hgn
            refine ⟨0#u64, ?_, by simp⟩
            rw [hgn.1]
            exact nonce_at_zero sl got'.nonce_end
          | some sp =>
            rw [hfn] at hgn
            have hmem := firstNonceSpan_mem hfn
            have hbounds := hsp _ hmem fictionet_proto_link.ndp.option.NONCE sp rfl
            obtain ⟨nonce, hnonce_ok, hnonce_eq⟩ :=
              nonce_at_spec sl sp.start sp.end hbounds.1 hbounds.2.1 (by simpa [sl] using hbounds.2.2)
            refine ⟨nonce, ?_, ?_⟩
            · rw [hgn.1, hgn.2]; exact hnonce_ok
            · simpa [sl] using hnonce_eq
        obtain ⟨nonce, hnonce_ok, hnonce_eq⟩ := hnonce_eval
        have hmtu_bound : got'.mtu ≠ 0#u32 → 1280 ≤ got'.mtu.val ∧ got'.mtu.val ≤ c.station.deviceMtu := by
          intro hnz
          have hsome : (if got'.mtu = 0#u32 then none else some got'.mtu.val) = some got'.mtu.val := by
            simp [hnz]
          rw [hgm] at hsome
          have hfold_bound : ∀ (ms : List Nat) (acc : Option Nat),
              (∀ y, acc = some y → 1280 ≤ y ∧ y ≤ c.station.deviceMtu) →
              ∀ y, ms.foldl (fun m x => if 1280 ≤ x ∧ x ≤ c.station.deviceMtu then some x else m) acc = some y →
                1280 ≤ y ∧ y ≤ c.station.deviceMtu := by
            intro ms
            induction ms with
            | nil => intro acc hacc y hy; exact hacc y hy
            | cons x xs ihx =>
              intro acc hacc y hy
              simp only [List.foldl_cons] at hy
              split at hy
              · rename_i hx; exact ihx (some x) (fun _ h => by injection h with h; subst h; exact hx) y hy
              · exact ihx acc hacc y hy
          exact hfold_bound _ none (fun _ h => by cases h) got'.mtu.val hsome
        refine ⟨some ⟨H, got'.slla, got'.tlla, got'.mtu, nonce⟩, ?_,
          os.map (LinkNdOptionRead.meaning icmpU8), hrec_acc, ?_, ?_, hmtu_bound, ?_, hnonce_eq⟩
        · simp [hp_mk, hend_call, LinkNdControl.next_spec, hparser'_eq, LinkNdControl.takeOutput,
            hpf_out_done.2.1, hnonce_ok, hgh]
        · simpa using hgs
        · simpa using hgt
        · intro cur
          have hfold_mtu : ∀ (ms : List Nat) (acc : Option Nat) (base : Nat),
              ms.foldl (fun m x => if 1280 ≤ x ∧ x ≤ c.station.deviceMtu then x else m) (acc.getD base) =
              (ms.foldl (fun m x => if 1280 ≤ x ∧ x ≤ c.station.deviceMtu then some x else m) acc).getD base := by
            intro ms
            induction ms with
            | nil => intro acc base; rfl
            | cons x xs ihx =>
              intro acc base
              simp only [List.foldl_cons]
              split
              · exact ihx (some x) base
              · exact ihx acc base
          have h1 := hfold_mtu (_root_.Link.Calls.mtus (os.map (LinkNdOptionRead.meaning icmpU8))) none cur
          simp only [Option.getD_none] at h1
          rw [h1]
          have hgm' : (_root_.Link.Calls.mtus (os.map (LinkNdOptionRead.meaning icmpU8))).foldl
              (fun m x => if 1280 ≤ x ∧ x ≤ c.station.deviceMtu then some x else m) none =
              (if got'.mtu = 0#u32 then none else some got'.mtu.val) := by
            simpa using hgm.symm
          rw [hgm']
          split <;> rfl


end LinkLayerReceive
