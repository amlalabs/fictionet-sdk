import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.Admissible
import Library
import CodecWork.Blocks
import IpWork.FixedWrites
import IpWork.ChecksumV6
import FictionetCoreCounted.piece_Piece_Insts_CoreConvertAsRefSliceU8_as_ref
import FictionetCoreCounted.piece_Piece_skip
import FictionetCoreCounted.piece_Piece_take_byte
import FictionetCoreCounted.piece_Piece_is_empty
import FictionetCoreCounted.piece_Piece_impl_start
import FictionetCoreCounted.piece_Piece_new
import FictionetCodecCounted.parse_Feed_Blanket_feed_loop
import FictionetCodecCounted.parse_Fed_found
import FictionetCodecCounted.parse_Fed_is_last
import FictionetCodecCounted.parse_rest
import FictionetCodecCounted.view_read_loop
import FictionetCodecCounted.emit_PutBytes_new
import FictionetProtoLinkCounted.ndp_MAX_MESSAGE
import FictionetProtoLinkCounted.ndp_validate_header
import FictionetProtoLinkCounted.ndp_sent_header
import FictionetProtoLinkCounted.ndp_checksum
import FictionetProtoLinkCounted.ndp_checksum_value
import FictionetProtoLinkCounted.ndp_Message
import FictionetProtoLinkCounted.ndp_MessageRawReceiver_raw
import FictionetProtoLinkCounted.ndp_fixed_emit
import FictionetProtoLinkCounted.ndp_fixed_written
import FictionetProtoLinkCounted.ndp_fixed_Redirect_pz_write
import FictionetProtoLinkCounted.ndp_fixed_Redirect_Insts_Fictionet_pzIntoBytesArrayU840_write_to_prefix
import FictionetProtoLinkCounted.ndp_PutMessage
import FictionetProtoLink.Groups.ndp_Message_Insts_Fictionet_codecParseBytewise_run_loop
import FictionetProtoLink.Groups.ndp_Message_Insts_Fictionet_codecParseParseEventError_next
import FictionetProtoLink.Groups.ndp_Message_Insts_Fictionet_codecParseParseEventError_end
import FictionetProtoLink.Groups.ndp_fixed_whole

/-! # Work bounds for NDP Redirect encoding (`ndp.PutMessage.new`)

Counted step bounds for `parse.Feed.Blanket.feed`, `view.read` on `ndp.Message`,
and `ndp.PutMessage.new` on `ndp.Header.Redirect`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace RouterProofs.Work.Message

private theorem piece_skip_ok {B : Type} (inst : core.convert.AsRef B (Slice U8))
    (input p' : fictionet_core.piece.Piece B) (n : Usize)
    (hok : fictionet_core.piece.Piece.skip inst input n = ok p') :
    p'.end = input.end ∧ input.start.val ≤ p'.start.val ∧
    (n ≠ 0#usize → input.start.val < input.end.val → input.start.val < p'.start.val) := by
  unfold fictionet_core.piece.Piece.skip fictionet_core.piece.Piece.len at hok
  obtain ⟨len, hlen, hok⟩ := Library.bind_ok_inv hok
  simp only [Std.lift, bind_ok, ok.injEq] at hok
  subst hok
  have hlen_val : len.val = input.end.val - input.start.val := by
    simp only [ok.injEq] at hlen
    rw [← hlen]
    exact Library.usize_saturating_sub_val input.end input.start
  refine ⟨rfl, ?_, fun hn0 hlt => ?_⟩
  · rw [Library.usize_sat_add_val]
    scalar_tac
  · have hn_pos : n.val ≠ 0 := fun hz => hn0 (UScalar.eq_of_val_eq hz)
    rw [Library.usize_sat_add_val, core.cmp.impls.OrdUsize.min_val, hlen_val]
    scalar_tac

private theorem piece_take_byte_ok {B : Type} (inst : core.convert.AsRef B (Slice U8))
    (input p' : fictionet_core.piece.Piece B) (o : Option U8)
    (hok : fictionet_core.piece.Piece.take_byte inst input = ok (o, p')) :
    p'.end = input.end ∧
    (o = none → p' = input) ∧
    (∀ b, o = some b → p'.start.val = input.start.val + 1 ∧ input.start.val < input.end.val) := by
  unfold fictionet_core.piece.Piece.take_byte fictionet_core.piece.Piece.is_empty at hok
  obtain ⟨emp, hemp, hok⟩ := Library.bind_ok_inv hok
  cases emp with
  | true =>
    simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    exact ⟨rfl, fun _ => rfl, fun _ h => by cases h⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hok
    have hlt : input.start.val < input.end.val := by
      simp only [ok.injEq, decide_eq_false_iff_not] at hemp
      scalar_tac
    obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
    obtain ⟨og, _, hok⟩ := Library.bind_ok_inv hok
    cases og with
    | none =>
      simp only [ok.injEq, Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      exact ⟨rfl, fun _ => rfl, fun _ h => by cases h⟩
    | some b =>
      simp only [Std.lift, bind_ok] at hok
      cases hca : Usize.checked_add input.start 1#usize with
      | none =>
        rw [hca] at hok
        simp only [ok.injEq, Prod.mk.injEq] at hok
        obtain ⟨rfl, rfl⟩ := hok
        exact ⟨rfl, fun _ => rfl, fun _ h => by cases h⟩
      | some st =>
        rw [hca] at hok
        simp only [ok.injEq, Prod.mk.injEq] at hok
        obtain ⟨rfl, rfl⟩ := hok
        have hst : st.val = input.start.val + 1 := by
          have hc := Usize.checked_add_bv_spec input.start 1#usize
          rw [hca] at hc
          obtain ⟨-, hst', -⟩ := hc
          simp at hst' ⊢
          omega
        exact ⟨rfl, (fun h => by cases h), fun _ _ => ⟨hst, hlt⟩⟩

private theorem piece_as_ref_empty {B : Type} (inst : core.convert.AsRef B (Slice U8))
    (input : fictionet_core.piece.Piece B) (ready : Slice U8)
    (hok : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref inst input = ok ready)
    (hne : core.slice.Slice.is_empty ready = ok false) :
    input.start.val < input.end.val := by
  unfold fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref at hok
  obtain ⟨s, _, hok⟩ := Library.bind_ok_inv hok
  obtain ⟨o, ho, hok⟩ := Library.bind_ok_inv hok
  cases o with
  | none =>
    simp only [ok.injEq] at hok
    subst hok
    simp [core.slice.Slice.is_empty, Array.to_slice] at hne
  | some sl =>
    simp only [ok.injEq] at hok
    subst hok
    have hpos : 0 < sl.length := by
      simp [core.slice.Slice.is_empty] at hne
      exact List.length_pos_of_ne_nil hne
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get] at ho
    split at ho
    · simp only [ok.injEq, Option.some.injEq] at ho
      subst ho
      simp only [Slice.length, Slice.from_val, List.slice_length] at hpos
      scalar_tac
    · simp [ok.injEq] at ho

/-- Step cost per iteration of `parse.Feed.Blanket.feed_loop`. -/
noncomputable abbrev feedStepCost : Nat :=
  fictionet_core.Counted.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref.cost +
  fictionet_core.Counted.piece.Piece.skip.cost +
  fictionet_core.Counted.piece.Piece.take_byte.cost + 5

theorem feed_loop_work {T B : Type} (bw : fictionet_codec.parse.Bytewise T)
    (inst : core.convert.AsRef B (Slice U8))
    (self : T) (input : fictionet_core.piece.Piece B) (did going : Bool) :
    Bounded (fictionet_codec.Counted.parse.Feed.Blanket.feed_loop bw inst self input did going)
      ((if going then input.end.val - input.start.val + 1 else 0) * feedStepCost) := by
  generalize hk : (if going then input.end.val - input.start.val + 1 else 0) = k
  induction k using Nat.strong_induction_on generalizing self input did going with
  | _ k ih =>
    subst hk
    rw [fictionet_codec.Counted.parse.Feed.Blanket.feed_loop]
    cases going with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Bounded.pure_le _ _
    | true =>
      simp only [↓reduceIte] at ih ⊢
      have hmul : (input.end.val - input.start.val + 1) * feedStepCost =
          (input.end.val - input.start.val) * feedStepCost + feedStepCost := by
        rw [Nat.add_mul, Nat.one_mul]
      refine (Bounded.bind_tick
        (K := fictionet_core.Counted.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref.cost +
          (1 + fictionet_core.Counted.piece.Piece.skip.cost) +
          (1 + fictionet_core.Counted.piece.Piece.take_byte.cost + 2 +
            (input.end.val - input.start.val) * feedStepCost)) ?_).mono
        (by rw [hmul]; unfold feedStepCost; omega)
      refine (Bounded.bind
        (K₂ := (1 + fictionet_core.Counted.piece.Piece.skip.cost) +
          (1 + fictionet_core.Counted.piece.Piece.take_byte.cost + 2 +
            (input.end.val - input.start.val) * feedStepCost))
        (fictionet_core.Counted.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref.bounded inst input)
        fun ready => ?_).mono (by omega)
      apply Bounded.bind_lift; intro b _
      have hmid_bound : Bounded (if b then C.pure (self, input, did)
          else counted_do
            let (taken, self2) ← Counted.storage (bw.run self ready)
            let input2 ← fictionet_core.Counted.piece.Piece.skip inst input taken
            let b1 ← if did then C.pure true else C.pure (taken != 0#usize)
            C.pure (self2, input2, b1))
          (1 + fictionet_core.Counted.piece.Piece.skip.cost) := by
        cases b with
        | true => simp only [↓reduceIte]; exact Bounded.pure_le _ _
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine (Bounded.bind_storage (K := fictionet_core.Counted.piece.Piece.skip.cost)
            fun p _ => ?_).mono (by omega)
          rcases p with ⟨taken, self2⟩
          refine (Bounded.bind (K₂ := 0)
            (fictionet_core.Counted.piece.Piece.skip.bounded inst input taken)
            fun input2 => ?_).mono (by omega)
          have hb1 : Bounded (if did then C.pure true else C.pure (taken != 0#usize)) 0 := by
            cases did <;> simp only [↓reduceIte, Bool.false_eq_true] <;> exact Bounded.pure _
          refine (Bounded.bind hb1 fun _ => Bounded.pure _).mono (by omega)
      have hmid_prop : ∀ triple c,
          (if b then C.pure (self, input, did)
            else counted_do
              let (taken, self2) ← Counted.storage (bw.run self ready)
              let input2 ← fictionet_core.Counted.piece.Piece.skip inst input taken
              let b1 ← if did then C.pure true else C.pure (taken != 0#usize)
              C.pure (self2, input2, b1)).run = ok (triple, c) →
          triple.2.1.end = input.end ∧ input.start.val ≤ triple.2.1.start.val := by
        intro triple c hrun
        cases b with
        | true =>
          simp only [↓reduceIte] at hrun
          rw [(Counted.run_pure_value_ok hrun).1]
          exact ⟨rfl, Nat.le_refl _⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hrun
          obtain ⟨⟨taken, self2⟩, _, _, _, hrun, _⟩ := Counted.run_bind_inv_explicit hrun
          obtain ⟨input2, c2, _, hsk, hrun, _⟩ := Counted.run_bind_inv_explicit hrun
          obtain ⟨_, _, _, _, hrun, _⟩ := Counted.run_bind_inv_explicit hrun
          rw [(Counted.run_pure_value_ok hrun).1]
          have he := (fictionet_core.Counted.piece.Piece.skip.erase inst input taken input2).2 ⟨c2, hsk⟩
          have hs := piece_skip_ok inst input input2 taken he
          exact ⟨hs.1, hs.2.1⟩
      refine (Bounded.bind_dep
        (K₂ := 1 + fictionet_core.Counted.piece.Piece.take_byte.cost + 2 +
          (input.end.val - input.start.val) * feedStepCost)
        hmid_bound fun triple c hrun => ?_).mono (by omega)
      have hm := hmid_prop triple c hrun
      rcases triple with ⟨self1, input1, did1⟩
      dsimp only at hm
      refine (Bounded.bind_storage
        (K := fictionet_core.Counted.piece.Piece.take_byte.cost + 2 +
          (input.end.val - input.start.val) * feedStepCost)
        fun b1 _ => ?_).mono (by omega)
      cases b1 with
      | true =>
        simp only [↓reduceIte]
        have h0 : Bounded (fictionet_codec.Counted.parse.Feed.Blanket.feed_loop bw inst self1 input1 did1 false) 0 := by
          simpa using ih 0 (by omega) self1 input1 did1 false rfl
        exact h0.mono (Nat.zero_le _)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine (Bounded.bind_dep
          (K₂ := 2 + (input.end.val - input.start.val) * feedStepCost)
          (fictionet_core.Counted.piece.Piece.take_byte.bounded inst input1)
          fun pair ct htk => ?_).mono (by omega)
        rcases pair with ⟨o, input2⟩
        cases o with
        | none =>
          have h0 : Bounded (fictionet_codec.Counted.parse.Feed.Blanket.feed_loop bw inst self1 input2 did1 false) 0 := by
            simpa using ih 0 (by omega) self1 input2 did1 false rfl
          exact h0.mono (Nat.zero_le _)
        | some byte =>
          have hte := (fictionet_core.Counted.piece.Piece.take_byte.erase inst input1 (some byte, input2)).2 ⟨ct, htk⟩
          have htp := piece_take_byte_ok inst input1 input2 (some byte) hte
          have hinc := htp.2.2 byte rfl
          refine (Bounded.bind_storage
            (K := 1 + (input.end.val - input.start.val) * feedStepCost)
            fun self2 _ =>
            Bounded.bind_storage
              (K := (input.end.val - input.start.val) * feedStepCost)
              fun b2 _ => ?_).mono (by omega)
          cases b2 with
          | true =>
            have h0 : Bounded (fictionet_codec.Counted.parse.Feed.Blanket.feed_loop bw inst self2 input2 true false) 0 := by
              simpa using ih 0 (by omega) self2 input2 true false rfl
            exact h0.mono (Nat.zero_le _)
          | false =>
            have hsub : input2.end.val - input2.start.val + 1 < input.end.val - input.start.val + 1 := by
              rw [htp.1, hm.1]; rw [hm.1] at hinc; omega
            refine (ih _ hsub self2 input2 true true rfl).mono ?_
            apply Nat.mul_le_mul_right
            rw [htp.1, hm.1]; rw [hm.1] at hinc; omega

theorem feed_work {T B : Type} (bw : fictionet_codec.parse.Bytewise T)
    (inst : core.convert.AsRef B (Slice U8))
    (self : T) (input : fictionet_core.piece.Piece B) :
    Bounded (fictionet_codec.Counted.parse.Feed.Blanket.feed bw inst self input)
      (2 + (input.end.val - input.start.val + 1) * feedStepCost) := by
  unfold fictionet_codec.Counted.parse.Feed.Blanket.feed
  refine (Bounded.bind_tick
    (K := 1 + (input.end.val - input.start.val + 1) * feedStepCost) ?_).mono (by omega)
  refine (Bounded.bind_storage
    (K := (input.end.val - input.start.val + 1) * feedStepCost)
    fun b _ => ?_).mono (by omega)
  refine (feed_loop_work bw inst self input false (!b)).mono
    (K' := (input.end.val - input.start.val + 1) * feedStepCost) ?_
  cases b <;> simp

private theorem ndp_fixed_whole_pos (bytes : Slice U8)
    (r : core.result.Result (Option fictionet_proto_link.ndp.Header) fictionet_proto_link.ndp.Error)
    (sz : Usize) (hok : fictionet_proto_link.ndp.fixed.whole bytes = ok (some (r, sz))) :
    0 < sz.val := by
  unfold fictionet_proto_link.ndp.fixed.whole at hok
  obtain ⟨emp, _, hok⟩ := Library.bind_ok_inv hok
  split at hok
  · simp [ok.injEq] at hok
  · obtain ⟨b0, _, hok⟩ := Library.bind_ok_inv hok
    split at hok
    · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
      split at hok
      · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
        simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at hok
        rw [← hok.2]; decide
      · simp [ok.injEq] at hok
    · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
      split at hok
      · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
        simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at hok
        rw [← hok.2]; decide
      · simp [ok.injEq] at hok
    · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
      split at hok
      · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
        simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at hok
        rw [← hok.2]; decide
      · simp [ok.injEq] at hok
    · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
      split at hok
      · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
        simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at hok
        rw [← hok.2]; decide
      · simp [ok.injEq] at hok
    · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
      split at hok
      · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
        simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at hok
        rw [← hok.2]; unfold fictionet_proto_link.ndp.fixed.FIXED_MAX; decide
      · simp [ok.injEq] at hok
    · simp [ok.injEq] at hok

private theorem ndp_run_option_step {R : Type} (inst : fictionet_proto_link.ndp.ReceiverView R)
    (s s' : fictionet_proto_link.ndp.Message R) (bytes : Slice U8) (o : Option Usize)
    (hok : fictionet_proto_link.ndp.Message.run_option inst s bytes = ok (o, s')) :
    (o = none → s' = s) ∧ (∀ sz, o = some sz → 8 ≤ sz.val) := by
  unfold fictionet_proto_link.ndp.Message.run_option at hok
  dsimp only at hok
  split at hok
  · simp only [ok.injEq, Prod.mk.injEq] at hok; obtain ⟨rfl, rfl⟩ := hok
    exact ⟨fun _ => rfl, fun _ h => by cases h⟩
  · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
    obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
    obtain ⟨r, _, hok⟩ := Library.bind_ok_inv hok
    cases r with
    | Err _ =>
      simp only [ok.injEq, Prod.mk.injEq] at hok; obtain ⟨rfl, rfl⟩ := hok
      exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    | Ok _ =>
      obtain ⟨r1, _, hok⟩ := Library.bind_ok_inv hok
      cases r1 with
      | Err _ =>
        simp only [ok.injEq, Prod.mk.injEq] at hok; obtain ⟨rfl, rfl⟩ := hok
        exact ⟨fun _ => rfl, fun _ h => by cases h⟩
      | Ok p =>
        rcases p with ⟨sized, sz⟩
        simp only [uncurry_apply_pair] at hok
        split at hok
        · simp only [ok.injEq, Prod.mk.injEq] at hok; obtain ⟨rfl, rfl⟩ := hok
          exact ⟨fun _ => rfl, fun _ h => by cases h⟩
        · rename_i hge
          have h8 : 8 ≤ sz.val := by scalar_tac
          obtain ⟨o0, _, hok⟩ := Library.bind_ok_inv hok
          cases o0 with
          | none =>
            simp only [ok.injEq, Prod.mk.injEq] at hok; obtain ⟨rfl, rfl⟩ := hok
            exact ⟨fun _ => rfl, fun _ h => by cases h⟩
          | some _ =>
            obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
            split at hok
            · simp only [ok.injEq, Prod.mk.injEq] at hok; obtain ⟨rfl, rfl⟩ := hok
              exact ⟨fun _ => rfl, fun _ h => by cases h⟩
            · obtain ⟨o1, _, hok⟩ := Library.bind_ok_inv hok
              cases o1 with
              | none =>
                simp only [ok.injEq, Prod.mk.injEq] at hok; obtain ⟨rfl, rfl⟩ := hok
                exact ⟨fun _ => rfl, fun _ h => by cases h⟩
              | some _ =>
                obtain ⟨o2, _, hok⟩ := Library.bind_ok_inv hok
                cases o2 with
                | none =>
                  simp only [ok.injEq, Prod.mk.injEq] at hok; obtain ⟨rfl, rfl⟩ := hok
                  exact ⟨fun _ => rfl, fun _ h => by cases h⟩
                | some _ =>
                  obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
                  obtain ⟨o3, _, hok⟩ := Library.bind_ok_inv hok
                  cases o3 with
                  | none =>
                    simp only [ok.injEq, Prod.mk.injEq] at hok; obtain ⟨rfl, rfl⟩ := hok
                    exact ⟨fun _ => rfl, fun _ h => by cases h⟩
                  | some _ =>
                    obtain ⟨o4, _, hok⟩ := Library.bind_ok_inv hok
                    cases o4 with
                    | none =>
                      simp only [ok.injEq, Prod.mk.injEq] at hok; obtain ⟨rfl, rfl⟩ := hok
                      exact ⟨fun _ => rfl, fun _ h => by cases h⟩
                    | some r2 =>
                      cases r2 with
                      | Err _ =>
                        simp only [ok.injEq, Prod.mk.injEq] at hok; obtain ⟨rfl, rfl⟩ := hok
                        exact ⟨fun _ => rfl, fun _ h => by cases h⟩
                      | Ok _ =>
                        obtain ⟨r3, _, hok⟩ := Library.bind_ok_inv hok
                        cases r3 with
                        | Err _ =>
                          simp only [ok.injEq, Prod.mk.injEq] at hok; obtain ⟨rfl, rfl⟩ := hok
                          exact ⟨fun _ => rfl, fun _ h => by cases h⟩
                        | Ok p1 =>
                          rcases p1 with ⟨option, deliver⟩
                          simp only [uncurry_apply_pair] at hok
                          obtain ⟨⟨_, _⟩, _, hok⟩ := Library.bind_ok_inv hok
                          simp only [uncurry_apply_pair] at hok
                          split at hok <;>
                            (simp only [ok.injEq, Prod.mk.injEq] at hok; obtain ⟨rfl, rfl⟩ := hok;
                             exact ⟨(fun h => by cases h), (fun _ h => by cases h; exact h8)⟩)

private theorem ndp_run_header_step {R : Type} (inst : fictionet_proto_link.ndp.ReceiverView R)
    (s s' : fictionet_proto_link.ndp.Message R) (bytes : Slice U8) (o : Option Usize)
    (hok : fictionet_proto_link.ndp.Message.run_header inst s bytes = ok (o, s')) :
    (o = none → s' = s) ∧ (∀ sz, o = some sz → 0 < sz.val) := by
  unfold fictionet_proto_link.ndp.Message.run_header at hok
  obtain ⟨ow, how, hok⟩ := Library.bind_ok_inv hok
  cases ow with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at hok; obtain ⟨rfl, rfl⟩ := hok
    exact ⟨fun _ => rfl, fun _ h => by cases h⟩
  | some p =>
    rcases p with ⟨r, sz⟩
    simp only [uncurry_apply_pair] at hok
    have hpos := ndp_fixed_whole_pos bytes r sz how
    cases r with
    | Err _ =>
      simp only [ok.injEq, Prod.mk.injEq] at hok; obtain ⟨rfl, rfl⟩ := hok
      exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    | Ok o1 =>
      cases o1 with
      | none =>
        simp only [ok.injEq, Prod.mk.injEq] at hok; obtain ⟨rfl, rfl⟩ := hok
        exact ⟨fun _ => rfl, fun _ h => by cases h⟩
      | some _ =>
        obtain ⟨r1, _, hok⟩ := Library.bind_ok_inv hok
        cases r1 with
        | Err _ =>
          simp only [ok.injEq, Prod.mk.injEq] at hok; obtain ⟨rfl, rfl⟩ := hok
          exact ⟨fun _ => rfl, fun _ h => by cases h⟩
        | Ok _ =>
          obtain ⟨o2, _, hok⟩ := Library.bind_ok_inv hok
          cases o2 with
          | none =>
            simp only [ok.injEq, Prod.mk.injEq] at hok; obtain ⟨rfl, rfl⟩ := hok
            exact ⟨fun _ => rfl, fun _ h => by cases h⟩
          | some _ =>
            obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
            split at hok
            · simp only [ok.injEq, Prod.mk.injEq] at hok; obtain ⟨rfl, rfl⟩ := hok
              exact ⟨fun _ => rfl, fun _ h => by cases h⟩
            · obtain ⟨o3, _, hok⟩ := Library.bind_ok_inv hok
              cases o3 with
              | none =>
                simp only [ok.injEq, Prod.mk.injEq] at hok; obtain ⟨rfl, rfl⟩ := hok
                exact ⟨fun _ => rfl, fun _ h => by cases h⟩
              | some _ =>
                obtain ⟨⟨_, _⟩, _, hok⟩ := Library.bind_ok_inv hok
                simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hok
                obtain ⟨rfl, rfl⟩ := hok
                exact ⟨(fun h => by cases h), (fun _ h => by cases h; exact hpos)⟩

private theorem ndp_run_loop_mono {R : Type} (inst : fictionet_proto_link.ndp.ReceiverView R)
    (bytes : Slice U8) :
    ∀ s taken res,
      fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.run_loop
        inst s bytes taken = ok res →
      taken.val ≤ res.1.val ∧ (res.1 = taken → res.2 = s) := by
  apply fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.run_loop.fixpoint_induct
    (motive := fun f => ∀ s taken res, f s taken = ok res →
      taken.val ≤ res.1.val ∧ (res.1 = taken → res.2 = s))
  · exact Loop.answers_admissible2 _
  · intro recF ih s taken res hrun
    obtain ⟨b, _, hrun⟩ := Library.bind_ok_inv hrun
    split at hrun
    · simp only [ok.injEq] at hrun; subst hrun
      exact ⟨Nat.le_refl _, fun _ => rfl⟩
    · obtain ⟨o, _, hrun⟩ := Library.bind_ok_inv hrun
      cases o with
      | none =>
        simp only [ok.injEq] at hrun; subst hrun
        exact ⟨Nat.le_refl _, fun _ => rfl⟩
      | some rest =>
        obtain ⟨⟨s1, stp⟩, hstp, hrun⟩ := Library.bind_ok_inv hrun
        simp only [uncurry_apply_pair] at hrun
        have hstp_prop : (stp = none → s1 = s) ∧ (∀ sz, stp = some sz → 0 < sz.val) := by
          split at hstp
          · split at hstp
            · obtain ⟨⟨stp1, s2⟩, hro, heq⟩ := Library.bind_ok_inv hstp
              simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at heq
              obtain ⟨rfl, rfl⟩ := heq
              have h := ndp_run_option_step inst s s2 rest stp1 hro
              exact ⟨h.1, fun sz hs => by have := h.2 sz hs; omega⟩
            · simp only [ok.injEq, Prod.mk.injEq] at hstp; obtain ⟨rfl, rfl⟩ := hstp
              exact ⟨fun _ => rfl, fun _ h => by cases h⟩
          · obtain ⟨b1, _, hstp⟩ := Library.bind_ok_inv hstp
            split at hstp
            · obtain ⟨⟨stp1, s2⟩, hrh, heq⟩ := Library.bind_ok_inv hstp
              simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at heq
              obtain ⟨rfl, rfl⟩ := heq
              exact ndp_run_header_step inst s s2 rest stp1 hrh
            · simp only [ok.injEq, Prod.mk.injEq] at hstp; obtain ⟨rfl, rfl⟩ := hstp
              exact ⟨fun _ => rfl, fun _ h => by cases h⟩
        cases stp with
        | none =>
          simp only [ok.injEq] at hrun; subst hrun
          exact ⟨Nat.le_refl _, fun _ => hstp_prop.1 rfl⟩
        | some sz =>
          obtain ⟨taken1, ht1, hrun⟩ := Library.bind_ok_inv hrun
          have hpos := hstp_prop.2 sz rfl
          have hlt : taken.val < taken1.val := by
            have := Library.add_val ht1
            omega
          obtain ⟨hle', _⟩ := ih s1 taken1 res hrun
          exact ⟨by omega, fun heq => by rw [heq] at hle'; omega⟩

theorem feed_ndp_step {R B : Type}
    (rinst : fictionet_proto_link.ndp.ReceiverView R)
    (ainst : core.convert.AsRef B (Slice U8)) :
    ∀ s input did going res,
      fictionet_codec.parse.Feed.Blanket.feed_loop
        (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise rinst)
        ainst s input did going = ok res →
      res.2.2.end = input.end ∧
      input.start.val ≤ res.2.2.start.val ∧
      (res.1 = true → did = true ∨ (input.start.val < res.2.2.start.val ∧ input.start.val < input.end.val)) ∧
      (res.1 = false → did = false ∧ res.2.1 = s) := by
  apply fictionet_codec.parse.Feed.Blanket.feed_loop.fixpoint_induct
    (motive := fun f => ∀ s input did going res, f s input did going = ok res →
      res.2.2.end = input.end ∧ input.start.val ≤ res.2.2.start.val ∧
      (res.1 = true → did = true ∨ (input.start.val < res.2.2.start.val ∧ input.start.val < input.end.val)) ∧
      (res.1 = false → did = false ∧ res.2.1 = s))
  · exact Loop.answers_admissible4 _
  · intro recF ih s input did going res hrun
    cases going with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hrun
      subst hrun
      exact ⟨rfl, Nat.le_refl _, fun h => Or.inl h, fun h => ⟨h, rfl⟩⟩
    | true =>
      simp only [↓reduceIte] at hrun
      obtain ⟨ready, hready, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨emp, hemp, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨⟨s1, input1, did1⟩, hmid, hrun⟩ := Library.bind_ok_inv hrun
      simp only [uncurry_apply_pair] at hrun
      have hmid_prop : input1.end = input.end ∧ input.start.val ≤ input1.start.val ∧
          (did1 = true → did = true ∨ (input.start.val < input1.start.val ∧ input.start.val < input.end.val)) ∧
          (did1 = false → did = false ∧ s1 = s) := by
        cases emp with
        | true =>
          simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at hmid
          obtain ⟨rfl, rfl, rfl⟩ := hmid
          exact ⟨rfl, Nat.le_refl _, fun h => Or.inl h, fun h => ⟨h, rfl⟩⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hmid
          obtain ⟨⟨taken, s2⟩, htr, hmid⟩ := Library.bind_ok_inv hmid
          simp only [uncurry_apply_pair] at hmid
          obtain ⟨in2, hin2, hmid⟩ := Library.bind_ok_inv hmid
          obtain ⟨b1, hb1, hmid⟩ := Library.bind_ok_inv hmid
          simp only [ok.injEq, Prod.mk.injEq] at hmid
          obtain ⟨rfl, rfl, rfl⟩ := hmid
          have hsk := piece_skip_ok ainst input in2 taken hin2
          have hlt_in := piece_as_ref_empty ainst input ready hready hemp
          have hrm := ndp_run_loop_mono rinst ready s 0#usize (taken, s2) htr
          refine ⟨hsk.1, hsk.2.1, fun hd1 => ?_, fun hd1 => ?_⟩
          · cases did with
            | true => exact Or.inl rfl
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hb1
              subst hb1
              have hn0 : taken ≠ 0#usize := by simpa using hd1
              exact Or.inr ⟨hsk.2.2 hn0 hlt_in, hlt_in⟩
          · cases did with
            | true =>
              simp only [↓reduceIte, ok.injEq] at hb1
              rw [← hb1] at hd1; cases hd1
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hb1
              subst hb1
              have h0 : taken = 0#usize := by simpa using hd1
              exact ⟨rfl, hrm.2 h0⟩
      obtain ⟨full1, _, hrun⟩ := Library.bind_ok_inv hrun
      cases full1 with
      | true =>
        simp only [↓reduceIte] at hrun
        obtain ⟨he, hst, htr, hfa⟩ := ih s1 input1 did1 false res hrun
        refine ⟨he.trans hmid_prop.1, Nat.le_trans hmid_prop.2.1 hst, fun h => ?_, fun h => ?_⟩
        · rcases htr h with hd1 | ⟨hlt1, hlt1_e⟩
          · rcases hmid_prop.2.2.1 hd1 with hd | ⟨hlt0, hlt0_e⟩
            · exact Or.inl hd
            · exact Or.inr ⟨by omega, hlt0_e⟩
          · exact Or.inr ⟨by omega, by rw [← hmid_prop.1]; omega⟩
        · obtain ⟨hd1, hs_eq⟩ := hfa h
          obtain ⟨hd0, hs1_eq⟩ := hmid_prop.2.2.2 hd1
          exact ⟨hd0, hs_eq.trans hs1_eq⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun
        obtain ⟨⟨ot, in2⟩, htk, hrun⟩ := Library.bind_ok_inv hrun
        simp only [uncurry_apply_pair] at hrun
        have htk_prop := piece_take_byte_ok ainst input1 in2 ot htk
        cases ot with
        | none =>
          obtain ⟨he, hst, htr, hfa⟩ := ih s1 in2 did1 false res hrun
          have hin2_eq := htk_prop.2.1 rfl
          rw [hin2_eq] at he hst htr
          refine ⟨he.trans hmid_prop.1, Nat.le_trans hmid_prop.2.1 hst, fun h => ?_, fun h => ?_⟩
          · rcases htr h with hd1 | ⟨hlt1, hlt1_e⟩
            · rcases hmid_prop.2.2.1 hd1 with hd | ⟨hlt0, hlt0_e⟩
              · exact Or.inl hd
              · exact Or.inr ⟨by omega, hlt0_e⟩
            · exact Or.inr ⟨by omega, by rw [← hmid_prop.1]; omega⟩
          · obtain ⟨hd1, hs_eq⟩ := hfa h
            obtain ⟨hd0, hs1_eq⟩ := hmid_prop.2.2.2 hd1
            exact ⟨hd0, hs_eq.trans hs1_eq⟩
        | some byte =>
          obtain ⟨s2, _, hrun⟩ := Library.bind_ok_inv hrun
          obtain ⟨b2, _, hrun⟩ := Library.bind_ok_inv hrun
          obtain ⟨he, hst, _, hfa⟩ := ih s2 in2 true (!b2) res hrun
          have hinc := htk_prop.2.2 byte rfl
          refine ⟨he.trans (htk_prop.1.trans hmid_prop.1), by omega,
            fun _ => Or.inr ⟨by omega, by rw [← hmid_prop.1]; omega⟩,
            fun h => by have := (hfa h).1; cases this⟩

private theorem piece_borrowed_as_ref_empty_inv
    (input : fictionet_core.piece.Piece (Slice U8)) (ready : Slice U8)
    (hinv : input.end.val ≤ input.bytes.length)
    (hok : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref
      fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 input = ok ready)
    (hemp : core.slice.Slice.is_empty ready = ok true) :
    ¬ (input.start.val < input.end.val) := by
  intro hlt
  unfold fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref at hok
  unfold fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 at hok
  unfold fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8.as_ref at hok
  simp only [bind_ok] at hok
  obtain ⟨o, ho, hok⟩ := Library.bind_ok_inv hok
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get] at ho
  have hcond : input.start ≤ input.end ∧ input.end.val ≤ input.bytes.length := ⟨by scalar_tac, hinv⟩
  simp only [hcond.1, hcond.2, and_self, ↓reduceIte, ok.injEq] at ho
  subst ho
  simp only [ok.injEq] at hok
  subst hok
  simp only [core.slice.Slice.is_empty, ok.injEq, decide_eq_true_eq, Slice.length, Slice.from_val,
    List.slice_length] at hemp
  have hbl : input.bytes.val.length = input.bytes.length := rfl
  omega

private theorem piece_borrowed_take_byte_none_inv
    (input input' : fictionet_core.piece.Piece (Slice U8))
    (hinv : input.end.val ≤ input.bytes.length)
    (hok : fictionet_core.piece.Piece.take_byte
      fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 input = ok (none, input')) :
    ¬ (input.start.val < input.end.val) := by
  intro hlt
  unfold fictionet_core.piece.Piece.take_byte fictionet_core.piece.Piece.is_empty at hok
  have hne : ¬ (input.start >= input.end) := by scalar_tac
  simp only [bind_ok, hne, decide_false, Bool.false_eq_true, ↓reduceIte] at hok
  unfold fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8.as_ref at hok
  simp only [bind_ok] at hok
  obtain ⟨og, hog, hok⟩ := Library.bind_ok_inv hok
  have hslt : input.start.val < input.bytes.val.length := by
    show input.start.val < input.bytes.length; omega
  have hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8)
      input.bytes input.start = ok input.bytes.val[input.start.val]? := by
    simp [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq]
  rw [hget, List.getElem?_eq_getElem hslt, ok.injEq] at hog
  subst hog
  simp only [Std.lift, bind_ok] at hok
  cases hca : Usize.checked_add input.start 1#usize with
  | none =>
    have hc := Usize.checked_add_bv_spec input.start 1#usize
    rw [hca] at hc
    scalar_tac
  | some st =>
    rw [hca] at hok
    simp only [ok.injEq, Prod.mk.injEq] at hok
    cases hok.1

private theorem feed_loop_work_consumed {R : Type}
    (rinst : fictionet_proto_link.ndp.ReceiverView R)
    (self : fictionet_proto_link.ndp.Message R)
    (input : fictionet_core.piece.Piece (Slice U8)) (did going : Bool)
    (hinv : input.end.val ≤ input.bytes.length)
    (hfull : going = true →
      fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.full rinst self = ok false)
    (res : Bool × fictionet_proto_link.ndp.Message R × fictionet_core.piece.Piece (Slice U8))
    (c : Nat)
    (hrun : (fictionet_codec.Counted.parse.Feed.Blanket.feed_loop
      (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise rinst)
      fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8
      self input did going).run = ok (res, c)) :
    res.2.2.end = input.end ∧ res.2.2.bytes = input.bytes ∧ input.start.val ≤ res.2.2.start.val ∧
    c ≤ (res.2.2.start.val - input.start.val) * feedStepCost +
      (if res.2.2.start.val < input.end.val then 0 else if res.2.1.out.isNone then 7 else 0) := by
  generalize hk : (if going then input.end.val - input.start.val + 1 else 0) = k
  induction k using Nat.strong_induction_on generalizing self input did going res c with
  | _ k ih =>
    subst hk
    rw [fictionet_codec.Counted.parse.Feed.Blanket.feed_loop.eq_def] at hrun
    cases going with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrun
      obtain ⟨hres, hc⟩ := Counted.run_pure_value_ok hrun
      rw [hres]
      refine ⟨rfl, rfl, Nat.le_refl _, by omega⟩
    | true =>
      simp only [↓reduceIte] at ih hrun
      have hfull0 := hfull rfl
      have hout0 : self.out = none := by
        unfold fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.full at hfull0
        split at hfull0
        · simp [ok.injEq] at hfull0
        · simp only [ok.injEq, core.option.Option.is_some] at hfull0
          cases ho : self.out <;> simp [ho] at hfull0 ⊢
      obtain ⟨_, c0, c1, h0, hrun, hc⟩ := Counted.run_bind_inv_explicit hrun
      have hc0 : c0 ≤ 1 := Bounded.tick.run_le h0
      obtain ⟨ready, c2, c3, h2, hrun, hc1⟩ := Counted.run_bind_inv_explicit hrun
      have hc2 : c2 ≤ fictionet_core.Counted.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref.cost :=
        (fictionet_core.Counted.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref.bounded
          fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 input).run_le h2
      have hready_ok :=
        (fictionet_core.Counted.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref.erase
          fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 input ready).2 ⟨c2, h2⟩
      obtain ⟨b, c4, c5, h4, hrun, hc3⟩ := Counted.run_bind_inv_explicit hrun
      have hc4 : c4 ≤ 0 := (Bounded.lift _).run_le h4
      have hb_ok := Counted.run_lift_ok h4
      obtain ⟨⟨self1, input1, did1⟩, c6, c7, h6, hrun, hc5⟩ := Counted.run_bind_inv_explicit hrun
      dsimp only at hrun
      obtain ⟨b1, c8, c9, h8, hrun, hc7⟩ := Counted.run_bind_inv_explicit hrun
      have hc8 : c8 ≤ 1 := (Bounded.storage _).run_le h8
      have hb1_ok := Counted.run_storage_ok h8
      cases b with
      | true =>
        simp only [↓reduceIte] at h6
        obtain ⟨hmid, hc6⟩ := Counted.run_pure_value_ok h6
        simp only [Prod.mk.injEq] at hmid
        obtain ⟨hs1, hi1, hd1⟩ := hmid
        subst self1; subst input1; subst did1
        have hnotlt : ¬ (input.start.val < input.end.val) :=
          piece_borrowed_as_ref_empty_inv input ready hinv hready_ok hb_ok
        have hb1_false : b1 = false := by
          rw [hfull0] at hb1_ok; simp only [ok.injEq] at hb1_ok; exact hb1_ok.symm
        subst hb1_false
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun
        obtain ⟨⟨o, input2⟩, c10, c11, h10, hrun1, hc9⟩ := Counted.run_bind_inv_explicit hrun
        dsimp only at hrun1
        have hc10 : c10 ≤ fictionet_core.Counted.piece.Piece.take_byte.cost :=
          (fictionet_core.Counted.piece.Piece.take_byte.bounded
            fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 input).run_le h10
        have htk_ok := (fictionet_core.Counted.piece.Piece.take_byte.erase
          fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 input (o, input2)).2 ⟨c10, h10⟩
        have htk_p := piece_take_byte_ok
          fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 input input2 o htk_ok
        cases o with
        | some byte =>
          exact absurd (htk_p.2.2 byte rfl).2 hnotlt
        | none =>
          have hin2 : input2 = input := htk_p.2.1 rfl
          subst hin2
          rw [fictionet_codec.Counted.parse.Feed.Blanket.feed_loop.eq_def] at hrun1
          simp only [Bool.false_eq_true, ↓reduceIte] at hrun1
          obtain ⟨hres, hc11⟩ := Counted.run_pure_value_ok hrun1
          rw [hres]; dsimp only
          refine ⟨rfl, rfl, Nat.le_refl _, ?_⟩
          simp only [hnotlt, ↓reduceIte, hout0, Option.isNone_none]
          have hcosts :
              fictionet_core.Counted.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref.cost +
              fictionet_core.Counted.piece.Piece.take_byte.cost ≤ 5 := by
            cost_norm; omega
          omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h6
        have hlt_in : input.start.val < input.end.val :=
          piece_as_ref_empty fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8
            input ready hready_ok hb_ok
        obtain ⟨⟨taken, self2⟩, c6a, c6b, h6a, h6b, hc6⟩ := Counted.run_bind_inv_explicit h6
        dsimp only at h6b
        have hc6a : c6a ≤ 1 := (Bounded.storage _).run_le h6a
        have htr_ok := Counted.run_storage_ok h6a
        obtain ⟨in2, c6c, c6d, h6c, h6d, hc6b⟩ := Counted.run_bind_inv_explicit h6b
        have hc6c : c6c ≤ fictionet_core.Counted.piece.Piece.skip.cost :=
          (fictionet_core.Counted.piece.Piece.skip.bounded
            fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 input taken).run_le h6c
        have hsk_ok := (fictionet_core.Counted.piece.Piece.skip.erase
          fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 input taken in2).2 ⟨c6c, h6c⟩
        have hsk := piece_skip_ok fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8
          input in2 taken hsk_ok
        have hin2_bytes : in2.bytes = input.bytes := by
          unfold fictionet_core.piece.Piece.skip fictionet_core.piece.Piece.len at hsk_ok
          simp only [Std.lift, bind_ok, ok.injEq] at hsk_ok
          rw [← hsk_ok]
        obtain ⟨_, c6e, c6f, h6e, h6f, hc6d⟩ := Counted.run_bind_inv_explicit h6d
        have hc6e : c6e ≤ 0 := by
          cases did <;> simp only [↓reduceIte, Bool.false_eq_true] at h6e <;>
            exact (Bounded.pure _).run_le h6e
        obtain ⟨hmid, hc6f⟩ := Counted.run_pure_value_ok h6f
        simp only [Prod.mk.injEq] at hmid
        obtain ⟨rfl, rfl, rfl⟩ := hmid
        have hrm := ndp_run_loop_mono rinst ready self 0#usize (taken, self1) htr_ok
        cases b1 with
        | true =>
          simp only [↓reduceIte] at hrun
          rw [fictionet_codec.Counted.parse.Feed.Blanket.feed_loop.eq_def] at hrun
          simp only [Bool.false_eq_true, ↓reduceIte] at hrun
          obtain ⟨hres, hc9⟩ := Counted.run_pure_value_ok hrun
          have hn0 : taken ≠ 0#usize := by
            intro h0
            have hs_eq : self1 = self := hrm.2 h0
            rw [hs_eq, hfull0] at hb1_ok
            simp [ok.injEq] at hb1_ok
          have hinc := hsk.2.2 hn0 hlt_in
          rw [hres]; dsimp only
          refine ⟨hsk.1, hin2_bytes, hsk.2.1, ?_⟩
          have hge1 : feedStepCost ≤ (input1.start.val - input.start.val) * feedStepCost := by
            simpa only [Nat.one_mul] using Nat.mul_le_mul_right feedStepCost (show 1 ≤ input1.start.val - input.start.val by omega)
          unfold feedStepCost at hge1 ⊢
          omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hrun
          obtain ⟨⟨o, input2⟩, c10, c11, h10, hrun1, hc9⟩ := Counted.run_bind_inv_explicit hrun
          dsimp only at hrun1
          have hc10 : c10 ≤ fictionet_core.Counted.piece.Piece.take_byte.cost :=
            (fictionet_core.Counted.piece.Piece.take_byte.bounded
              fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 input1).run_le h10
          have htk_ok := (fictionet_core.Counted.piece.Piece.take_byte.erase
            fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 input1 (o, input2)).2 ⟨c10, h10⟩
          have htk_p := piece_take_byte_ok
            fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 input1 input2 o htk_ok
          have hin2_bytes2 : input2.bytes = input1.bytes := by
            unfold fictionet_core.piece.Piece.take_byte fictionet_core.piece.Piece.is_empty at htk_ok
            simp only [bind_ok] at htk_ok
            split at htk_ok
            · simp only [ok.injEq, Prod.mk.injEq] at htk_ok; rw [← htk_ok.2]
            · obtain ⟨_, _, htk_ok⟩ := Library.bind_ok_inv htk_ok
              obtain ⟨og, _, htk_ok⟩ := Library.bind_ok_inv htk_ok
              cases og with
              | none => simp only [ok.injEq, Prod.mk.injEq] at htk_ok; rw [← htk_ok.2]
              | some _ =>
                simp only [Std.lift, bind_ok] at htk_ok
                cases hca : Usize.checked_add input1.start 1#usize <;>
                  (rw [hca] at htk_ok; simp only [ok.injEq, Prod.mk.injEq] at htk_ok; rw [← htk_ok.2])
          have hinv1 : input1.end.val ≤ input1.bytes.length := by
            rw [hsk.1, hin2_bytes]; exact hinv
          cases o with
          | none =>
            have hnotlt1 := piece_borrowed_take_byte_none_inv input1 input2 hinv1 htk_ok
            have hin2_eq := htk_p.2.1 rfl
            rw [hin2_eq] at hrun1
            rw [fictionet_codec.Counted.parse.Feed.Blanket.feed_loop.eq_def] at hrun1
            simp only [Bool.false_eq_true, ↓reduceIte] at hrun1
            obtain ⟨hres, hc11⟩ := Counted.run_pure_value_ok hrun1
            have hinc : input.start.val < input1.start.val := by
              rw [hsk.1] at hnotlt1; omega
            rw [hres]; dsimp only
            refine ⟨hsk.1, hin2_bytes, hsk.2.1, ?_⟩
            have hge1 : feedStepCost ≤ (input1.start.val - input.start.val) * feedStepCost := by
              simpa only [Nat.one_mul] using Nat.mul_le_mul_right feedStepCost (show 1 ≤ input1.start.val - input.start.val by omega)
            unfold feedStepCost at hge1 ⊢
            omega
          | some byte =>
            obtain ⟨self3, c12, c13, h12, hrun2, hc11⟩ := Counted.run_bind_inv_explicit hrun1
            have hc12 : c12 ≤ 1 := (Bounded.storage _).run_le h12
            obtain ⟨b2, c14, c15, h14, hrun, hc13⟩ := Counted.run_bind_inv_explicit hrun2
            have hc14 : c14 ≤ 1 := (Bounded.storage _).run_le h14
            have hb2_ok := Counted.run_storage_ok h14
            have hinc := htk_p.2.2 byte rfl
            have hinv2 : input2.end.val ≤ input2.bytes.length := by
              rw [htk_p.1, hin2_bytes2]; exact hinv1
            have hfull_next : (!b2) = true →
                fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.full rinst self3 = ok false := by
              intro hnb2
              cases b2 with
              | true => cases hnb2
              | false => exact hb2_ok
            have hsub : (if (!b2) then input2.end.val - input2.start.val + 1 else 0) <
                input.end.val - input.start.val + 1 := by
              cases b2 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
              · rw [htk_p.1, hsk.1]; rw [hsk.1] at hinc; omega
              · omega
            obtain ⟨he_r, hb_r, hst_r, hc_r⟩ :=
              ih _ hsub self3 input2 true (!b2) hinv2 hfull_next res c15 hrun rfl
            refine ⟨he_r.trans (htk_p.1.trans hsk.1), hb_r.trans (hin2_bytes2.trans hin2_bytes),
              by omega, ?_⟩
            rw [htk_p.1, hsk.1] at hc_r
            have hmul : (res.2.2.start.val - input.start.val) * feedStepCost ≥
                feedStepCost + (res.2.2.start.val - input2.start.val) * feedStepCost := by
              have hle_diff : 1 + (res.2.2.start.val - input2.start.val) ≤
                  res.2.2.start.val - input.start.val := by omega
              have := Nat.mul_le_mul_right feedStepCost hle_diff
              rw [Nat.add_mul, Nat.one_mul] at this
              exact this
            unfold feedStepCost at hmul hc_r ⊢
            omega

theorem feed_work_consumed {R : Type}
    (rinst : fictionet_proto_link.ndp.ReceiverView R)
    (self : fictionet_proto_link.ndp.Message R)
    (input : fictionet_core.piece.Piece (Slice U8))
    (hinv : input.end.val ≤ input.bytes.length)
    (res : Bool × fictionet_proto_link.ndp.Message R × fictionet_core.piece.Piece (Slice U8))
    (c : Nat)
    (hrun : (fictionet_codec.Counted.parse.Feed.Blanket.feed
      (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise rinst)
      fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8
      self input).run = ok (res, c)) :
    res.2.2.end = input.end ∧ res.2.2.bytes = input.bytes ∧ input.start.val ≤ res.2.2.start.val ∧
    c ≤ 2 + (res.2.2.start.val - input.start.val) * feedStepCost +
      (if res.2.2.start.val < input.end.val then 0 else if res.2.1.out.isNone then 7 else 0) := by
  unfold fictionet_codec.Counted.parse.Feed.Blanket.feed at hrun
  obtain ⟨_, c0, c1, h0, hrun, hc⟩ := Counted.run_bind_inv_explicit hrun
  have hc0 : c0 ≤ 1 := Bounded.tick.run_le h0
  obtain ⟨b, c2, c3, h2, hrun, hc1⟩ := Counted.run_bind_inv_explicit hrun
  have hc2 : c2 ≤ 1 := (Bounded.storage _).run_le h2
  have hb_ok := Counted.run_storage_ok h2
  have hfull : (!b) = true →
      fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.full rinst self = ok false := by
    intro hnb
    cases b with
    | true => cases hnb
    | false => exact hb_ok
  obtain ⟨he, hb, hst, hc3⟩ := feed_loop_work_consumed rinst self input false (!b) hinv hfull res c3 hrun
  exact ⟨he, hb, hst, by omega⟩


end RouterProofs.Work.Message
