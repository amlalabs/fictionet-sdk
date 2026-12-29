import RouterProofs.Effect.Interface.PlacesInv
import RouterProofs.Work.Interface.PlacesCallWork
import RouterProofs.Work.Interface.PlacesOps
import RouterProofs.Work.Message.NdpWork
import FictionetLayerLinkCounted.Link_write_request
import FictionetLayerLinkCounted.Link_write_arp
import FictionetLayerLinkCounted.ndwire_write
import FictionetProtoLinkCounted.ndp_fixed_Solicitation_pz_write
import FictionetProtoLinkCounted.ndp_fixed_Advertisement_pz_write
import FictionetProtoLinkCounted.ndp_fixed_Neighbor_pz_write
import FictionetProtoLinkCounted.ndp_PutMessage_Insts_Fictionet_codecEmitEmit_emit
import LinkLayer.Effect.FrameType
import LinkWork.Capacity

/-! # Router `RouterLink` wire encoding work bounds for NDP and ARP frames

Concrete constant counted step bounds on buffers of length `≤ 102` for
`ndp.PutMessage.{new,emit}`, `ndwire::write`, `Link::write_arp`, and
`Link::write_request`. -/

open Aeneas Aeneas.Std Result _root_.Counted fictionet_router fictionet_layer_link

open RouterProofs.Effect.Places (PLink)

set_option autoImplicit false

namespace RouterProofs.Top

theorem write_header_out_len {out out1 : Slice U8} {dst src : Std.Array U8 6#usize}
    {kind : U16} {c : Nat}
    (h : (fictionet_layer_link.Counted.write_header out dst src kind).run = ok (out1, c)) :
    out1.length = out.length := by
  have hnat := (fictionet_layer_link.Counted.write_header.erase out dst src kind out1).mpr ⟨c, h⟩
  exact (LinkEffect.write_header_framed hnat).length

theorem slice_mut_from_len_le {sl s1 : Slice U8} {back : Slice U8 → Slice U8}
    {r : core.ops.range.RangeFrom Usize}
    (h : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeFromUsizeSlice U8) sl r = ok (s1, back)) :
    s1.length ≤ sl.length := by
  change core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut r sl = ok (s1, back) at h
  unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut at h
  split at h
  · obtain ⟨rfl, _⟩ := Library.ok_pair_inj h
    simp [Slice.length, Slice.drop]
  · simp at h

theorem slice_mut_range_back_len {sl s1 : Slice U8} {back : Slice U8 → Slice U8}
    {r : core.ops.range.Range Usize}
    (h : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice U8) sl r = ok (s1, back)) :
    s1.length ≤ r.end.val - r.start.val ∧ ∀ w, (back w).length = sl.length := by
  change core.slice.index.SliceIndexRangeUsizeSlice.index_mut r sl = ok (s1, back) at h
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
    refine ⟨?_, fun w => by simp [Slice.length]⟩
    simp only [Slice.length, Slice.from_val, List.slice_length]; omega
  · simp at h

private theorem ndp_fixed_emit_any_work (hdr : fictionet_proto_link.ndp.Header)
    (cs : U16) (room : Slice U8) :
    Bounded (fictionet_proto_link.Counted.ndp.fixed.emit hdr cs room) 128 := by
  have h8 : ∀ (a : Array U8 8#usize) s,
      (Std.lift (Array.to_slice a) : Result (Slice U8)) = ok s → s.length = 8 :=
    fun a _ h => fictionet_proto_ip.Counted.lifted_array_slice_length a h
  have h16 : ∀ (a : Array U8 16#usize) s,
      (Std.lift (Array.to_slice a) : Result (Slice U8)) = ok s → s.length = 16 :=
    fun a _ h => fictionet_proto_ip.Counted.lifted_array_slice_length a h
  have h24 : ∀ (a : Array U8 24#usize) s,
      (Std.lift (Array.to_slice a) : Result (Slice U8)) = ok s → s.length = 24 :=
    fun a _ h => fictionet_proto_ip.Counted.lifted_array_slice_length a h
  have h40 : ∀ (a : Array U8 40#usize) s,
      (Std.lift (Array.to_slice a) : Result (Slice U8)) = ok s → s.length = 40 :=
    fun a _ h => fictionet_proto_ip.Counted.lifted_array_slice_length a h
  have hw8 : ∀ r, Bounded
      (fictionet_proto_link.Counted.ndp.fixed.Solicitation.Insts.Fictionet_pzIntoBytesArrayU88.write_to_prefix
        r room) (fictionet_proto_link.Counted.ndp.fixed.Solicitation.pz_write.cost + 16) := by
    intro r
    unfold fictionet_proto_link.Counted.ndp.fixed.Solicitation.Insts.Fictionet_pzIntoBytesArrayU88.write_to_prefix
    bound_done_split
  have hw16 : ∀ r, Bounded
      (fictionet_proto_link.Counted.ndp.fixed.Advertisement.Insts.Fictionet_pzIntoBytesArrayU816.write_to_prefix
        r room) (fictionet_proto_link.Counted.ndp.fixed.Advertisement.pz_write.cost + 24) := by
    intro r
    unfold fictionet_proto_link.Counted.ndp.fixed.Advertisement.Insts.Fictionet_pzIntoBytesArrayU816.write_to_prefix
    bound_done_split
  have hw24 : ∀ r, Bounded
      (fictionet_proto_link.Counted.ndp.fixed.Neighbor.Insts.Fictionet_pzIntoBytesArrayU824.write_to_prefix
        r room) (fictionet_proto_link.Counted.ndp.fixed.Neighbor.pz_write.cost + 32) := by
    intro r
    unfold fictionet_proto_link.Counted.ndp.fixed.Neighbor.Insts.Fictionet_pzIntoBytesArrayU824.write_to_prefix
    bound_done_split
  have hw40 : ∀ r, Bounded
      (fictionet_proto_link.Counted.ndp.fixed.Redirect.Insts.Fictionet_pzIntoBytesArrayU840.write_to_prefix
        r room) (fictionet_proto_link.Counted.ndp.fixed.Redirect.pz_write.cost + 50) := by
    intro r
    unfold fictionet_proto_link.Counted.ndp.fixed.Redirect.Insts.Fictionet_pzIntoBytesArrayU840.write_to_prefix
    bound_done_split
  have h128 :
      1 + 2 * fictionet_pz.Counted.byteorder.U16.new.cost +
      3 * fictionet_pz.Counted.byteorder.U32.new.cost +
      fictionet_proto_link.Counted.ndp.fixed.written.cost +
      max (max (fictionet_proto_link.Counted.ndp.fixed.Solicitation.pz_write.cost + 16)
               (fictionet_proto_link.Counted.ndp.fixed.Advertisement.pz_write.cost + 24))
          (max (fictionet_proto_link.Counted.ndp.fixed.Neighbor.pz_write.cost + 32)
               (fictionet_proto_link.Counted.ndp.fixed.Redirect.pz_write.cost + 50)) ≤ 128 := by
    cost_norm; omega
  refine Bounded.mono ?_ h128
  unfold fictionet_proto_link.Counted.ndp.fixed.emit
  cases hdr <;> bound_done_split

private theorem ndp_put_message_new_any_work (env : fictionet_proto_link.ndp.Envelope)
    (hdr : fictionet_proto_link.ndp.Header) (options : Slice U8) (hopt : options.length ≤ 8) :
    Bounded (fictionet_proto_link.Counted.ndp.PutMessage.new env hdr options) 2100 := by
  have hget_to : ∀ (s : Slice U8) (o : Option (Slice U8)) (r : core.ops.range.RangeTo Usize),
      core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) s r = ok o →
      Option.elim o 0 Slice.length ≤ s.length := by
    intro s o r h
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get] at h
    split at h <;> (simp only [ok.injEq] at h; rw [← h]; simp [Slice.length])
  have hok_or : ∀ (o : Option (Slice U8)) (e : fictionet_proto_link.ndp.Error)
      (r : core.result.Result (Slice U8) fictionet_proto_link.ndp.Error),
      core.option.Option.ok_or o e = ok r →
      (match r with | .Ok v => v.length | .Err _ => 0) = Option.elim o 0 Slice.length := by
    intro o e r h
    cases o <;> simp only [core.option.Option.ok_or, ok.injEq] at h <;> rw [← h] <;> rfl
  have hbranch : ∀ (r : core.result.Result (Slice U8) fictionet_proto_link.ndp.Error) (v : Slice U8),
      core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v) →
      v.length = (match r with | .Ok w => w.length | .Err _ => 0) := by
    intro r v h
    cases r with
    | Ok w =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq,
        core.ops.control_flow.ControlFlow.Continue.injEq] at h; rw [h]
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at h
  let vrCost : Nat :=
    1 + fictionet_codec.Counted.parse.rest.cost + fictionet_core.Counted.piece.Piece.new.cost +
    options.length * (Work.Message.feedStepCost + Work.Message.viewIterCost) +
    4 * Work.Message.viewIterCost + 21
  let bodyCost : Nat :=
    128 + (fictionet_proto_link.Counted.ndp.MAX_MESSAGE.cost +
      (460 + (175 + (470 + (vrCost + (290 + (128 + (fictionet_codec.Counted.emit.PutBytes.new.cost + 0))))))))
  unfold fictionet_proto_link.Counted.ndp.PutMessage.new
  refine (Bounded.bind_tick (K := fictionet_proto_link.Counted.ndp.validate_header.cost +
    (fictionet_proto_link.Counted.ndp.sent_header.cost + bodyCost)) ?_).mono (by
      have hm := Nat.mul_le_mul_right (Work.Message.feedStepCost + Work.Message.viewIterCost) hopt
      dsimp only [bodyCost, vrCost]
      unfold Work.Message.feedStepCost Work.Message.viewIterCost
      cost_norm; omega)
  dsimp only
  refine Bounded.bind (fictionet_proto_link.Counted.ndp.validate_header.bounded hdr env)
    fun _ => Bounded.bind_lift fun cf _ => ?_
  cases cf with
  | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
  | Continue _ =>
    refine Bounded.bind (fictionet_proto_link.Counted.ndp.sent_header.bounded hdr env)
      fun _ => Bounded.bind_lift fun cf1 _ => ?_
    cases cf1 with
    | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
    | Continue _ =>
      apply Bounded.ite_same
      rotate_left
      intro _
      rotate_left
      intro _
      cases hdr
      rotate_left 2
      refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
        Bounded.ite_same (fun _ => Bounded.pure_le _ _) fun _ => ?_
      all_goals
        refine Bounded.bind_lift fun ⟨sl, _⟩ _ =>
          Bounded.bind (ndp_fixed_emit_any_work _ 0#u16 sl) fun ⟨_, _⟩ =>
          Bounded.bind_lift fun cf2 _ => ?_
        cases cf2 with
        | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
        | Continue _ =>
          refine Bounded.bind fictionet_proto_link.Counted.ndp.MAX_MESSAGE.bounded fun _ =>
            Bounded.bind_lift fun _ _ => Bounded.ite_same (fun _ => Bounded.pure_le _ _) fun _ => ?_
          refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun cf3 _ => ?_
          cases cf3 with
          | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
          | Continue val1 =>
            refine Bounded.bind (Work.Message.ndp_checksum_work env) fun sum => ?_
            refine Bounded.bind_lift fun s2 hs2 => Bounded.bind_lift fun _ ho1 =>
              Bounded.bind_lift fun _ hr4 => Bounded.bind_lift fun cf4 hcf4 => ?_
            cases cf4 with
            | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
            | Continue val2 =>
              have hs2_len : s2.length = 40 := fictionet_proto_ip.Counted.lifted_array_slice_length _ hs2
              have ho1_len := hget_to _ _ _ ho1
              have hr4_len := hok_or _ _ _ hr4
              have hval2_len := hbranch _ _ hcf4
              have hval2_le : val2.length ≤ 40 := by rw [hval2_len, hr4_len, ← hs2_len]; exact ho1_len
              refine Bounded.bind ((Work.Header.checksum_internet_run_tight sum val2).mono
                (Nat.add_le_add_right hval2_le 135 : val2.length + 135 ≤ 175)) fun ⟨_, _⟩ =>
                Bounded.bind (Work.Message.ndp_raw_receiver_work env) fun _ => Bounded.bind_lift fun cf5 _ => ?_
              cases cf5 with
              | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
              | Continue _ =>
                refine Bounded.bind (Work.Message.view_read_ndp_work
                  fictionet_proto_link.ndp.RawReceiver.Insts.Fictionet_proto_linkNdpReceiverView
                  fictionet_proto_link.ndp.Ignore.Insts.Fictionet_codecViewView _ options 0#usize ())
                  fun ⟨_, parser, _⟩ => Bounded.bind_lift fun cf6 _ => ?_
                cases cf6 with
                | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
                | Continue _ =>
                  refine Bounded.bind (Work.Message.ndp_checksum_value_work parser.sum val1) fun _ =>
                    Bounded.bind_lift fun cf7 _ => ?_
                  cases cf7 with
                  | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
                  | Continue val4 =>
                    refine Bounded.bind_lift fun ⟨s3, _⟩ _ =>
                      Bounded.bind (ndp_fixed_emit_any_work _ val4 s3) fun ⟨_, _⟩ =>
                      Bounded.bind_lift fun cf8 _ => ?_
                    cases cf8 with
                    | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
                    | Continue _ =>
                      exact Bounded.bind (fictionet_codec.Counted.emit.PutBytes.new.bounded options)
                        fun _ => Bounded.pure _

private theorem put_bytes_emit_work (pb : fictionet_codec.emit.PutBytes) (out : Slice U8) :
    Bounded (fictionet_codec.Counted.emit.PutBytes.Insts.Fictionet_codecEmitEmit.emit pb out)
      (out.length + 3) := by
  unfold fictionet_codec.Counted.emit.PutBytes.Insts.Fictionet_codecEmitEmit.emit
  refine Bounded.bind_tick_sub ?_ (by omega)
  apply Bounded.bind_lift; intro count _
  apply Bounded.bind_lift; intro o _
  cases o with
  | none => apply Bounded.bind_lift; intro _ _; exact Bounded.pure_le _ _
  | some now =>
    apply Bounded.bind_lift; intro o1 _
    cases o1 with
    | none => apply Bounded.bind_lift; intro _ _; exact Bounded.pure_le _ _
    | some later =>
      apply Bounded.bind_lift; rintro ⟨o2, _⟩ ho2
      cases o2 with
      | none =>
        dsimp only
        refine Bounded.bind_sub (Bounded.pure _) (fun pair _ _ => ?_) (by omega)
        rcases pair with ⟨_, _⟩
        dsimp only
        apply Bounded.bind_lift; intro _ _; exact Bounded.pure_le _ _
      | some to_ =>
        have hlen : to_.length ≤ out.length := by
          simp only [core.slice.Slice.get_mut,
            core.slice.index.SliceIndexRangeToUsizeSlice.get_mut] at ho2
          split at ho2
          · obtain ⟨h1, _⟩ := Library.ok_pair_inj ho2
            have h2 := Option.some.inj h1; subst h2
            simp only [Slice.length, Slice.from_val, List.slice_length]; omega
          · obtain ⟨h1, _⟩ := Library.ok_pair_inj ho2; cases h1
        dsimp only
        refine Bounded.bind_sub
          (Bounded.bind ((Bounded.copy_from_slice_dst core.marker.CopyU8 to_ now).mono
            (K' := out.length + 1) (by omega)) fun _ => Bounded.pure _)
          (fun pair _ _ => ?_) (by omega)
        rcases pair with ⟨_, _⟩
        dsimp only
        apply Bounded.bind_lift; intro _ _; exact Bounded.pure_le _ _

private theorem ndp_put_message_emit_work (pm : fictionet_proto_link.ndp.PutMessage)
    (out : Slice U8) (hout : out.length ≤ 102) :
    Bounded (fictionet_proto_link.Counted.ndp.PutMessage.Insts.Fictionet_codecEmitEmit.emit pm out)
      240 := by
  unfold fictionet_proto_link.Counted.ndp.PutMessage.Insts.Fictionet_codecEmitEmit.emit
  have hrc : fictionet_codec.Counted.emit.room.cost ≤ 8 := by cost_norm; omega
  refine Bounded.bind_tick_sub ?_ (by omega)
  apply Bounded.bind_lift; intro _ _
  apply Bounded.bind_lift; intro count _
  apply Bounded.bind_lift; intro _ _
  apply Bounded.bind_lift; intro _ _
  apply Bounded.bind_lift; intro o _
  apply Bounded.bind_lift; rintro ⟨o1, back⟩ ho1
  have hbackLen : ∀ x, (back x).length = out.length := by
    intro x
    simp only [core.slice.Slice.get_mut,
      core.slice.index.SliceIndexRangeToUsizeSlice.get_mut] at ho1
    split at ho1
    · obtain ⟨_, hbk⟩ := Library.ok_pair_inj ho1
      rw [← hbk]
      cases x with
      | none => rfl
      | some w => dsimp only; split <;> simp [Slice.length, List.length_setSlice!]
    · obtain ⟨_, hbk⟩ := Library.ok_pair_inj ho1
      rw [← hbk]
  cases o
  dsimp only
  refine Bounded.bind_sub (Bounded.pure _) (fun out1 _ hr1 => ?_) (by omega)
  have ho1len : out1.length ≤ 102 := by
    obtain ⟨rfl, _⟩ := _root_.Counted.run_pure_value_ok hr1; rw [hbackLen]; exact hout
  rotate_left
  cases o1
  dsimp only
  refine Bounded.bind_sub (Bounded.pure _) (fun out1 _ hr1 => ?_) (by omega)
  have ho1len : out1.length ≤ 102 := by
    obtain ⟨rfl, _⟩ := _root_.Counted.run_pure_value_ok hr1; rw [hbackLen]; exact hout
  rotate_left
  rename_i to_
  have hlen : to_.length ≤ out.length := by
    simp only [core.slice.Slice.get_mut,
      core.slice.index.SliceIndexRangeToUsizeSlice.get_mut] at ho1
    split at ho1
    · obtain ⟨h1, _⟩ := Library.ok_pair_inj ho1
      have h2 := Option.some.inj h1; subst h2
      simp only [Slice.length, Slice.from_val, List.slice_length]; omega
    · obtain ⟨h1, _⟩ := Library.ok_pair_inj ho1; cases h1
  dsimp only
  refine Bounded.bind_sub
    (Bounded.bind ((Bounded.copy_from_slice_dst core.marker.CopyU8 to_ _).mono
      (K' := 103) (by omega)) fun _ => Bounded.pure _)
    (fun out1 _ hr1 => ?_) (by omega)
  have ho1len : out1.length ≤ 102 := by
    obtain ⟨_, _, _, _, hpure, _⟩ := _root_.Counted.run_bind_inv_explicit hr1
    obtain ⟨rfl, _⟩ := _root_.Counted.run_pure_value_ok hpure
    rw [hbackLen]; exact hout
  all_goals
    bound_ite
    · exact Bounded.pure_le _ _
    · refine Bounded.bind_sub (fictionet_codec.Counted.emit.room.bounded out1 count)
        (fun pair c2 hr2 => ?_) (by omega)
      rcases pair with ⟨s1, _⟩
      dsimp only
      have hs1len : s1.length ≤ 102 := by
        have hnat := (fictionet_codec.Counted.emit.room.erase out1 count (s1, _)).mpr ⟨c2, hr2⟩
        have hu : (core.cmp.impls.OrdUsize.min count (Slice.len out1)).val ≤ out1.length := by
          simp only [core.cmp.impls.OrdUsize.min]; split <;> scalar_tac
        simp only [fictionet_codec.emit.room, Std.lift, Std.bind_ok, core.slice.Slice.split_at_mut,
          hu, ↓reduceDIte, Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hnat
        rw [← hnat.1]
        simp only [Slice.length, Slice.from_val, List.splitAt_eq, List.length_drop]
        have ho1v : out1.val.length ≤ 102 := ho1len
        omega
      refine Bounded.bind_sub ((put_bytes_emit_work pm.options s1).mono (K' := 105) (by omega))
        (fun res _ _ => ?_) (by omega)
      rcases res with ⟨⟨_, _⟩, _, _⟩
      dsimp only
      apply Bounded.bind_lift; intro _ _; exact Bounded.pure_le _ _

/-- Constant work bound for `ndwire::write` on buffers of length `≤ 102`. -/
theorem ndwire_write_places_work (out : ndwire.NdOut) (data : Std.Array U8 6#usize)
    (p : Slice U8) (hp : p.length ≤ 102) :
    Bounded (fictionet_layer_link.Counted.ndwire.write out data p) 2450 := by
  have hoptC : fictionet_layer_link.Counted.ndwire.option_octets.cost +
      fictionet_layer_link.Counted.ndwire.sent_envelope.cost ≤ 32 := by cost_norm; omega
  unfold fictionet_layer_link.Counted.ndwire.write
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (fictionet_layer_link.Counted.ndwire.option_octets.bounded out data)
    (fun pair _ _ => ?_) (by omega)
  rcases pair with ⟨option, _⟩
  refine Bounded.bind_sub (fictionet_layer_link.Counted.ndwire.sent_envelope.bounded out)
    (fun e _ _ => ?_) (by omega)
  apply Bounded.bind_lift; intro s hs
  have hslen : s.length ≤ 8 := by
    simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeToUsizeSlice,
      core.slice.index.SliceIndexRangeToUsizeSlice.index] at hs
    split at hs
    · obtain rfl := Result.ok_injective hs
      simp only [Slice.length, Slice.from_val, List.slice_length, Array.val_to_slice, option.property]
      scalar_tac
    · simp at hs
  refine Bounded.bind_sub (ndp_put_message_new_any_work e out.header s hslen)
    (fun r _ _ => ?_) (by omega)
  cases r with
  | Err _ => exact (Bounded.fill core.clone.CloneU8 p 0#u8).mono (by omega)
  | Ok pm =>
    apply Bounded.bind_lift; intro _ _
    apply Bounded.bind_lift; intro _ _
    apply Bounded.bind_lift; rintro ⟨s1, b1⟩ hs1
    obtain ⟨hs1len, hb1len⟩ := slice_mut_range_back_len hs1
    apply Bounded.bind_lift; intro _ _
    apply Bounded.bind_lift; intro s2 _
    refine Bounded.bind_sub (Bounded.copy_from_slice_le core.marker.CopyU8 s1 s2 (X := 4) (by scalar_tac))
      (fun s3 _ _ => ?_) (by omega)
    apply Bounded.bind_lift; rintro ⟨s4, b2⟩ hs4
    obtain ⟨hs4len, hb2len⟩ := slice_mut_range_back_len hs4
    apply Bounded.bind_lift; intro _ _
    apply Bounded.bind_lift; intro s5 _
    refine Bounded.bind_sub (Bounded.copy_from_slice_le core.marker.CopyU8 s4 s5 (X := 2) (by scalar_tac))
      (fun s6 _ _ => ?_) (by omega)
    apply Bounded.bind_lift; intro p3 hp3
    have hp3len : p3.length = (b2 s6).length := by
      unfold Slice.update at hp3
      split at hp3
      · simp at hp3
      · obtain rfl := Library.ok_inj hp3; simp [Slice.length]
    apply Bounded.bind_lift; intro p4 hp4
    have hp4len : p4.length = p3.length := by
      unfold Slice.update at hp4
      split at hp4
      · simp at hp4
      · obtain rfl := Library.ok_inj hp4; simp [Slice.length]
    apply Bounded.bind_lift; rintro ⟨s7, b3⟩ hs7
    obtain ⟨hs7len, hb3len⟩ := slice_mut_range_back_len hs7
    apply Bounded.bind_lift; intro _ _
    apply Bounded.bind_lift; intro s8 _
    refine Bounded.bind_sub (Bounded.copy_from_slice_le core.marker.CopyU8 s7 s8 (X := 16) (by scalar_tac))
      (fun s9 _ _ => ?_) (by omega)
    apply Bounded.bind_lift; rintro ⟨s10, b4⟩ hs10
    obtain ⟨hs10len, hb4len⟩ := slice_mut_range_back_len hs10
    apply Bounded.bind_lift; intro _ _
    apply Bounded.bind_lift; intro s11 _
    refine Bounded.bind_sub (Bounded.copy_from_slice_le core.marker.CopyU8 s10 s11 (X := 16) (by scalar_tac))
      (fun s12 _ _ => ?_) (by omega)
    apply Bounded.bind_lift; rintro ⟨s13, _⟩ hs13
    have hs13len : s13.length ≤ 102 := by
      have h1 := slice_mut_from_len_le hs13
      rw [hb4len, hb3len, hp4len, hp3len, hb2len, hb1len] at h1
      omega
    exact (Bounded.bind (ndp_put_message_emit_work pm s13 hs13len) fun _ => Bounded.pure _).mono
      (by omega)

/-- Constant work bound for `Link::write_arp` on buffers of length `≤ 102`. -/
theorem places_write_arp_work (s : PLink) (arp : ArpOut) (out : Slice U8) (hout : out.length ≤ 102) :
    Bounded (fictionet_layer_link.Counted.Link.write_arp Effect.Places.placesMem s arp out) 160 := by
  have hwh := Work.Interface.places_write_header_work out
  have hcost : fictionet_proto_link.Counted.arp.encode.cost +
      fictionet_codec.Counted.parse.Seq.Insts.Fictionet_codecEmitEmit.emit.cost ≤ 24 := by
    cost_norm; omega
  unfold fictionet_layer_link.Counted.Link.write_arp
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (by split <;> exact Bounded.pure_le _ 0) (fun to_ _ _ => ?_) (by omega)
  refine Bounded.bind_sub (hwh to_ s.address ARP) (fun out1 c1 h1 => ?_) (by omega)
  have ho1len : out1.length ≤ 102 := by rw [write_header_out_len h1]; exact hout
  apply Bounded.bind_lift; intro _ _
  apply Bounded.bind_lift; intro _ _
  apply Bounded.bind_lift; intro _ _
  apply Bounded.bind_lift; intro _ _
  apply Bounded.bind_lift; intro _ _
  apply Bounded.bind_lift; intro _ _
  refine Bounded.bind_sub (fictionet_proto_link.Counted.arp.encode.bounded _)
    (fun o _ _ => ?_) (by omega)
  have hmid : Bounded (match o with
      | none => C.pure out1
      | some s4 => counted_do
          let i ← _root_.Counted.lift (HEADER + ARP_LEN)
          let (s5, back) ← _root_.Counted.lift (core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeUsizeSlice U8) out1 { start := HEADER, «end» := i })
          let (_, _, s6) ← fictionet_codec.Counted.parse.Seq.Insts.Fictionet_codecEmitEmit.emit
            (fictionet_codec.emit.PutArray.Insts.Fictionet_codecEmitEmit 8#usize)
            (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
              fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
              (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
                fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
                (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
                  fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
                  fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit))) s4 s5
          C.pure (back s6))
      fictionet_codec.Counted.parse.Seq.Insts.Fictionet_codecEmitEmit.emit.cost := by
    cases o with
    | none => exact Bounded.pure_le _ _
    | some s4 =>
      apply Bounded.bind_lift; intro _ _
      apply Bounded.bind_lift; rintro ⟨_, _⟩ _
      exact Bounded.bind (fictionet_codec.Counted.parse.Seq.Insts.Fictionet_codecEmitEmit.emit.bounded
        _ _ s4 _) fun _ => Bounded.pure _
  have hmidLen : ∀ out2 c2, (match o with
      | none => C.pure out1
      | some s4 => counted_do
          let i ← _root_.Counted.lift (HEADER + ARP_LEN)
          let (s5, back) ← _root_.Counted.lift (core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeUsizeSlice U8) out1 { start := HEADER, «end» := i })
          let (_, _, s6) ← fictionet_codec.Counted.parse.Seq.Insts.Fictionet_codecEmitEmit.emit
            (fictionet_codec.emit.PutArray.Insts.Fictionet_codecEmitEmit 8#usize)
            (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
              fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
              (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
                fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
                (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
                  fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
                  fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit))) s4 s5
          C.pure (back s6)).run = ok (out2, c2) → out2.length ≤ 102 := by
    intro out2 c2 hm
    cases o with
    | none => obtain ⟨rfl, _⟩ := _root_.Counted.run_pure_value_ok hm; exact ho1len
    | some _ =>
      obtain ⟨_, _, _, _, hm, _⟩ := _root_.Counted.run_bind_inv_explicit hm
      obtain ⟨⟨_, bk⟩, _, _, hmut, hm, _⟩ := _root_.Counted.run_bind_inv_explicit hm
      obtain ⟨⟨_, _, s6⟩, _, _, _, hpure, _⟩ := _root_.Counted.run_bind_inv_explicit hm
      obtain ⟨rfl, _⟩ := _root_.Counted.run_pure_value_ok hpure
      rw [(slice_mut_range_back_len (_root_.Counted.run_lift_ok hmut)).2 s6]
      exact ho1len
  refine Bounded.bind_sub hmid (fun out2 c2 h2 => ?_) (by omega)
  have ho2len := hmidLen out2 c2 h2
  apply Bounded.bind_lift; intro _ _
  apply Bounded.bind_lift; rintro ⟨s4, _⟩ hs4
  have hs4len : s4.length ≤ 102 := (slice_mut_from_len_le hs4).trans ho2len
  exact (Bounded.bind ((Bounded.fill core.clone.CloneU8 s4 0#u8).mono (K' := 103) (by omega))
    fun _ => Bounded.pure _).mono (by omega)

/-- Constant work bound for `Link::write_request` on `RouterLink` (`out.length ≤ 102`). -/
theorem places_write_request_work (s : PLink) (out : Slice U8) (hout : out.length ≤ 102) :
    Bounded (fictionet_layer_link.Counted.Link.write_request Effect.Places.placesMem s out) 345 := by
  have hw := fictionet_layer_link.Counted.Link.wanted.work (N := 8) Effect.Places.placesMem s s.now
    (fun cnt h => by rw [Effect.Interface.places_neighbours_len_eq] at h; obtain rfl := Library.ok_inj h; decide)
  have hra := Work.Interface.places_rearm_arp_work
  have hwa := fun l arp => places_write_arp_work l arp out hout
  have hcost :
      1 + (1 + (fictionet_layer_link.Counted.Link.neighbours_len.cost +
        8 * (2 + fictionet_layer_link.Counted.pending.cost +
          fictionet_layer_link.Counted.spaced.cost))) +
      fictionet_layer_link.Counted.Link.neighbours_len.cost + 3 + 160 +
      fictionet_layer_link.Counted.Link.rearmWork 8 ≤ 345 := by
    unfold fictionet_layer_link.Counted.Link.rearmWork; cost_norm; omega
  unfold fictionet_layer_link.Counted.Link.write_request
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub hw (fun _ _ _ => ?_) (by omega)
  refine Bounded.bind_sub (fictionet_layer_link.Counted.Link.neighbours_len.bounded Effect.Places.placesMem s)
    (fun _ _ _ => ?_) (by omega)
  bound_ite
  · exact Bounded.pure_le _ _
  · refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
    apply Bounded.bind_lift; intro _ _
    refine Bounded.bind_storage_sub (fun pair _ => ?_) (by omega)
    rcases pair with ⟨_, _⟩
    apply Bounded.bind_lift; rintro ⟨_, _⟩ _
    apply Bounded.bind_lift; intro _ _
    refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
    apply Bounded.bind_lift; intro _ _
    refine Bounded.bind_sub (hwa _ _) (fun _ _ _ => ?_) (by omega)
    exact (Bounded.bind (hra _) fun _ => Bounded.pure _).mono (by omega)

end RouterProofs.Top
