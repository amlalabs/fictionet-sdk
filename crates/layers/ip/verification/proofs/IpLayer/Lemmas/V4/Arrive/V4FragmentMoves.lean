import IpLayer.Effect.Reasm.PlaceIpv4
import IpLayer.Effect.V4.Reassembled
import IpLayer.Lemmas.Arrive.Answers
import IpLayer.Lemmas.Arrive.FragmentSlot
import IpLayer.Lemmas.Reassemble.PlaceWriteStep
import IpLayer.Lemmas.Reassemble.ReasmPlaceExc
import IpLayer.Lemmas.Reassemble.SlotCalls
import Library

/-! # What the arrival of an IPv4 fragment may do to IP

`v4_fragment_moves`: whatever `v4.fragment` does, the host and the reassembly slots move only as a
call at its time may move them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble
set_option autoImplicit false

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

theorem v4_fragment_moves (laws : MemLaws mem) {link : fictionet_interface_packets.LinkCast}
    {p : Slice U8} {out} (ran : v4.fragment mem ip now link p = ok out) :
    IpMoves mem now ip out.2 (out.1 = .Done) True := by
  unfold v4.fragment at ran
  obtain ⟨o, _, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · cases Library.ok_inj ran; exact .refl _
  iterate 4 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  rcases ite_inv ran with ⟨_, ran⟩ | ⟨_, ran⟩
  · cases Library.ok_inj ran; exact .refl _
  rcases ite_inv ran with ⟨_, ran⟩ | ⟨_, ran⟩
  · cases Library.ok_inj ran; exact .refl _
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  rcases ite_inv ran with ⟨_, ran⟩ | ⟨_, ran⟩
  · cases Library.ok_inj ran; exact .refl _
  obtain ⟨eff, pick, ran⟩ := Library.bind_ok_inv ran
  iterate 4 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨ip1, expire, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  rcases ite_inv ran with ⟨_, ran⟩ | ⟨_, ran⟩
  · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    rcases ite_inv ran with ⟨_, ran⟩ | ⟨_, ran⟩
    · obtain ⟨_, free, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran
      exact (fragment_kept laws pick expire).2 (reasm_free_slots laws free).1
    · cases Library.ok_inj ran
      exact (fragment_kept laws pick expire).1
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  rcases ite_inv ran with ⟨_, ran⟩ | ⟨_, ran⟩
  · cases Library.ok_inj ran
    exact (fragment_kept laws pick expire).1
  obtain ⟨⟨i, r⟩, slot, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨later, count, within, used, moved⟩ := fragment_slot laws pick expire rfl slot fun _ => trivial
  rcases ite_inv ran with ⟨none_, ran⟩ | ⟨some_, ran⟩
  · cases Library.ok_inj ran
    exact moved (.refl _)
  have whole : ∀ {r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {out},
      SlotsEdited mem r.slots r'.slots →
      v4.reassembled mem { ip1 with host := { ip1.host with now := eff }, reasm := r' } eff i = ok out →
      IpMoves mem now ip out.2 (out.1 = .Done) True := fun edits ran =>
    (moved edits.kept).trans (((v4_reassembled_moves laws (edits.slotOf (used some_)) ran).at_time
      (Nat.le_max_left _ _)).imp id False.elim)
  have zero_quote : ∀ {slots : Sl} {table : Slice reasm.Slot} {back : Slice reasm.Slot → Sl}
      {old : reasm.Slot} {put : reasm.Slot → Slice reasm.Slot} {zero : Usize} {quote : Array U8 8#usize},
      mem.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut slots = ok (table, back) →
      Slice.index_mut_usize table i = ok (old, put) →
      SlotsEdited mem slots (back (put { old with zero, cast := link, zero_quote := quote })) :=
    fun taken index => slot_edited laws taken index ⟨rfl, rfl, rfl, rfl⟩ rfl
  clear pick expire slot
  refine (?_ : ∀ r, _ = Result.ok r → IpMoves mem now ip r.2 (r.1 = .Done) True) _ ran
  answer_steps
  all_goals first
    | (intro _ ran
       refine whole ?_ ran
       moves_back [reasm_ends_slots laws (by assumption), reasm_mark_ecn_slots laws (by assumption),
         reasm_place_ipv4_slots laws (by assumption),
         reasm_keep_headers_slots laws (by assumption), zero_quote (by assumption) (by assumption)])
    | (refine moved (SlotsEdited.kept ?_)
       moves_back [reasm_ends_slots laws (by assumption), reasm_mark_ecn_slots laws (by assumption),
         reasm_place_ipv4_slots laws (by assumption),
         reasm_keep_headers_slots laws (by assumption), zero_quote (by assumption) (by assumption)]
       done)
    | (refine moved (SlotsKept.trans (SlotsEdited.kept ?_) (reasm_free_slots laws (by assumption)).1)
       moves_back [reasm_ends_slots laws (by assumption), reasm_mark_ecn_slots laws (by assumption),
         reasm_place_ipv4_slots laws (by assumption)])

end IpLayerMoves
