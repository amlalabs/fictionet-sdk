import RouterProofs.Work.Common
import RouterProofs.Work.Message.NdpFeed
import RouterProofs.Work.Header.ProtoWork

import LinkNdEncode.CheckWork
import FictionetProtoLinkCounted.ndp_PutMessage

/-! # Work of writing a Neighbor Discovery message

The option check and the checksum both walk the option octets. A router
uses the same encoder for Redirects, Solicitations and Advertisements. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace RouterProofs.Work.Message

open RouterProofs.Work.Common

theorem ndp_checksum_work (env : fictionet_proto_link.ndp.Envelope) :
    Bounded (fictionet_proto_link.Counted.ndp.checksum env) 460 := by
  have hconst :
      1 + (0 + (fictionet_codec.Counted.checksum.Internet.new.cost + (151 + (151 + (137 + 0))))) ≤ 460 := by decide
  unfold fictionet_proto_link.Counted.ndp.checksum
  refine (Bounded.bind_tick
    (K := 0 + (fictionet_codec.Counted.checksum.Internet.new.cost + (151 + (151 + (137 + 0))))) ?_).mono (by omega)
  refine Bounded.bind (K₁ := 0)
    (K₂ := fictionet_codec.Counted.checksum.Internet.new.cost + (151 + (151 + (137 + 0)))) ?_ ?_
  · exact Bounded.ite_same (fun _ => Bounded.pure _)
      (fun _ => by cases env.checksum_destination <;> exact Bounded.pure _)
  · intro _
    refine Bounded.bind fictionet_codec.Counted.checksum.Internet.new.bounded fun sum =>
      Bounded.bind_lift fun a _ => Bounded.bind_lift fun s hs => ?_
    have hs16 : s.length = 16 := fictionet_proto_ip.Counted.lifted_array_slice_length a hs
    refine Bounded.bind ((RouterProofs.Work.Header.checksum_internet_run_tight sum s).mono
      (by rw [hs16] : s.length + 135 ≤ 151)) fun ⟨_, sum1⟩ =>
      Bounded.bind_lift fun a1 _ => Bounded.bind_lift fun s1 hs1 => ?_
    have hs1_16 : s1.length = 16 := fictionet_proto_ip.Counted.lifted_array_slice_length a1 hs1
    refine Bounded.bind ((RouterProofs.Work.Header.checksum_internet_run_tight sum1 s1).mono
      (by rw [hs1_16] : s1.length + 135 ≤ 151)) fun ⟨_, sum2⟩ => Bounded.bind_lift fun s2 hs2 => ?_
    have hs2_2 : s2.length = 2 :=
      fictionet_proto_ip.Counted.lifted_array_slice_length (Array.make 2#usize [ 0#u8, 58#u8 ]) hs2
    exact Bounded.bind ((RouterProofs.Work.Header.checksum_internet_run_tight sum2 s2).mono
      (by rw [hs2_2] : s2.length + 135 ≤ 137)) fun ⟨_, sum3⟩ => Bounded.pure sum3

theorem ndp_checksum_value_work (sum : fictionet_codec.checksum.Internet) (len : Usize) :
    Bounded (fictionet_proto_link.Counted.ndp.checksum_value sum len) 290 := by
  have hconst : 1 + (136 + (139 + (fictionet_codec.Counted.checksum.Internet.value.cost + 0))) ≤ 290 := by decide
  unfold fictionet_proto_link.Counted.ndp.checksum_value
  refine (Bounded.bind_tick (K := 136 + (139 + (fictionet_codec.Counted.checksum.Internet.value.cost + 0)))
    ?_).mono (by omega)
  refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
    Bounded.bind (K₁ := 136) (K₂ := 139 + (fictionet_codec.Counted.checksum.Internet.value.cost + 0)) ?_ ?_
  · apply Bounded.ite_same
    · intro _; refine Bounded.bind_lift fun s hs => ?_
      have hs1 : s.length = 1 :=
        fictionet_proto_ip.Counted.lifted_array_slice_length (Array.make 1#usize [ 0#u8 ]) hs
      exact (Bounded.bind (K₁ := 136) (K₂ := 0) ((RouterProofs.Work.Header.checksum_internet_run_tight sum s).mono
        (by rw [hs1] : s.length + 135 ≤ 136)) fun ⟨_, sum2⟩ => Bounded.pure sum2).mono (Nat.le_refl 136)
    · intro _; exact Bounded.pure_le _ _
  · intro sum1
    refine Bounded.bind_lift fun a _ => Bounded.bind_lift fun s hs => ?_
    have hs4 : s.length = 4 := fictionet_proto_ip.Counted.lifted_array_slice_length a hs
    exact Bounded.bind ((RouterProofs.Work.Header.checksum_internet_run_tight sum1 s).mono
      (by rw [hs4] : s.length + 135 ≤ 139)) fun ⟨_, sum2⟩ =>
      Bounded.bind (fictionet_codec.Counted.checksum.Internet.value.bounded sum2) fun _ => Bounded.pure _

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

/-- Four steps per option octet for validation and one for the checksum. -/
def ndpPutBound (optLen : Nat) : Nat := 5 * optLen + 1500

theorem ndp_put_message_new_work (env : fictionet_proto_link.ndp.Envelope)
    (hdr : fictionet_proto_link.ndp.Header) (options : Slice U8) :
    Bounded (fictionet_proto_link.Counted.ndp.PutMessage.new env hdr options) (ndpPutBound options.length) := by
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
  let bodyCost : Nat :=
    128 + (fictionet_proto_link.Counted.ndp.MAX_MESSAGE.cost +
      (460 + (175 + ((4 * options.length + 33) + ((options.length + 135) +
        (290 + (128 + (fictionet_codec.Counted.emit.PutBytes.new.cost + 0))))))))
  unfold fictionet_proto_link.Counted.ndp.PutMessage.new
  refine (Bounded.bind_tick (K := fictionet_proto_link.Counted.ndp.validate_header.cost +
    (fictionet_proto_link.Counted.ndp.sent_header.cost + bodyCost)) ?_).mono (by
      dsimp only [bodyCost, ndpPutBound]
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
            refine Bounded.bind (ndp_checksum_work env) fun sum => ?_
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
              refine Bounded.bind ((RouterProofs.Work.Header.checksum_internet_run_tight sum val2).mono
                (Nat.add_le_add_right hval2_le 135 : val2.length + 135 ≤ 175)) fun ⟨_, sum1⟩ =>
                Bounded.bind (LinkNdEncode.check_options_work env _ val1 options) fun _ =>
                Bounded.bind_lift fun cf5 _ => ?_
              cases cf5 with
              | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
              | Continue _ =>
                refine Bounded.bind (RouterProofs.Work.Header.checksum_internet_run_tight sum1 options) fun ⟨_, sum2⟩ =>
                  Bounded.bind (ndp_checksum_value_work sum2 val1) fun _ =>
                  Bounded.bind_lift fun cf6 _ => ?_
                cases cf6 with
                | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
                | Continue val3 =>
                  refine Bounded.bind_lift fun ⟨s3, _⟩ _ =>
                    Bounded.bind (ndp_fixed_emit_any_work _ val3 s3) fun ⟨_, _⟩ =>
                    Bounded.bind_lift fun cf7 _ => ?_
                  cases cf7 with
                  | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
                  | Continue _ =>
                    exact Bounded.bind (fictionet_codec.Counted.emit.PutBytes.new.bounded options)
                      fun _ => Bounded.pure _

end RouterProofs.Work.Message
