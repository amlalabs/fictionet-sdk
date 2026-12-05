module

public import JsonProofs.Lemmas.Base64Encode
public import JsonProofs.Lemmas.Base64SimdContract
public import JsonProofs.Lemmas.Base64SimdStore
public import SimdSpec.Transfer
public import FictionetProtoJson.Groups.base64_repeated_word

public section

open Aeneas Aeneas.Std Result fictionet_proto_json

namespace JsonProtoSpec.Base64

/-- The number of encoded groups and the full contents of the destination. -/
@[expose] def EncodePrefix (input output : Slice U8) (groups group : Usize)
    (next : Usize) (result : Slice U8) : Prop :=
  group.val ≤ next.val ∧ next.val ≤ groups.val ∧ (next.val - group.val) % 4 = 0 ∧
    result.val.length = output.val.length ∧ result.val.map UScalar.val =
      encodeFullGroups input.val (output.val.map UScalar.val) group.val (next.val - group.val)

private theorem encodePrefix_empty (input output : Slice U8) (groups group : Usize)
    (bound : group.val ≤ groups.val) :
    EncodePrefix input output groups group group output := by
  simp [EncodePrefix, bound, encodeFullGroups]

/-- Every completed vector block has the effect of four scalar groups.
The recursion measure is the number of groups left. -/
theorem encode_blocks_loop_refines (blockSpec : EncodeBlockRefines) (input output : Slice U8)
    (groups group : Usize) (groupsVal : groups.val = input.val.length / 3)
    (groupBound : group.val ≤ groups.val) (outputRoom : groups.val * 4 ≤ output.val.length) :
    base64.encode_blocks_loop input output groups group ⦃ (next : Usize) (result : Slice U8) =>
      EncodePrefix input output groups group next result ⦄ := by
  rw [base64.encode_blocks_loop]
  by_cases active : group.val < groups.val
  · rw [ite_eq_left (show group < groups from active)]
    have inputBound := input.length_ineq
    have outputBound := output.length_ineq
    step as ⟨read, readVal⟩
    apply WP.spec_bind (SimdSpec.load_spec 16#usize input read)
    intro loaded loadSpec
    by_cases fit : read.val + 16 ≤ input.val.length
    · have someBlock : ∃ block, loaded = some block ∧
          block.val = input.val.slice read.val (read.val + 16) := by simpa [fit] using loadSpec
      obtain ⟨block, rfl, blockBytes⟩ := someBlock
      apply WP.spec_bind (blockSpec block)
      intro symbols symbolsBytes
      step as ⟨write, writeVal⟩
      have fourGroups : group.val + 4 ≤ groups.val := by omega
      have writeRoom : write.val + 16 ≤ output.val.length := by omega
      apply WP.spec_bind (SimdSpec.store_spec output write symbols)
      rintro ⟨stored, current⟩ storeSpec
      obtain ⟨rfl, currentBytes⟩ : stored = some () ∧
          current.val = output.val.setSlice! write.val symbols.val := by
        simpa [writeRoom] using storeSpec
      have currentLength : current.val.length = output.val.length := by simp [currentBytes]
      have sourceBytes : block.val.take 12 =
          (input.val.drop (group.val * 3)).take 12 := by
        rw [blockBytes, List.slice]
        simp [List.take_take, readVal]
      have currentModel :
          current.val.map UScalar.val = encodeFullGroups input.val (output.val.map UScalar.val) group.val 4 := by
        rw [currentBytes, List.map_setSlice!, symbolsBytes, sourceBytes, writeVal,
          encode_full_groups_payload _ _ _ _ (by omega), writeOctets_setSlice]
      step as ⟨advanced, advancedVal⟩
      have advancedGroup : advanced.val = group.val + 4 := advancedVal
      apply WP.spec_mono (encode_blocks_loop_refines blockSpec input current groups advanced
        groupsVal (by omega) (by omega))
      rintro ⟨next, result⟩ post
      obtain ⟨lo, hi, multiple, length, bytes⟩ := post
      refine ⟨by omega, hi, by omega, length.trans currentLength, ?_⟩
      rw [bytes, currentModel, show next.val - group.val = 4 + (next.val - advanced.val) by omega,
        encodeFullGroups_append, advancedGroup]
    · have noBlock : loaded = none := by simpa [fit] using loadSpec
      simp [noBlock, encodePrefix_empty input output groups group groupBound]
  · rw [ite_eq_right (show ¬ group < groups from active)]
    simp [encodePrefix_empty input output groups group groupBound]
termination_by groups.val - group.val
decreasing_by omega

/-- Both build choices supply a prefix of the same scalar group sequence. -/
theorem encode_start_refines (blockSpec : EncodeBlockRefines) (input output : Slice U8)
    (groups : Usize) (groupsVal : groups.val = input.val.length / 3)
    (outputRoom : groups.val * 4 ≤ output.val.length) :
    base64.encode_start input output groups ⦃ (next : Usize) (result : Slice U8) =>
      EncodePrefix input output groups 0#usize next result ⦄ := by
  rw [base64.encode_start]
  split
  · exact encode_blocks_loop_refines blockSpec input output groups 0#usize groupsVal (by simp) outputRoom
  · simp [encodePrefix_empty input output groups 0#usize (by simp)]

end JsonProtoSpec.Base64
