import LinkLayer.Effect.Pending
import FictionetLayerLink
import Library
import LinkLayer.Lemmas.Arp.Rearm
import LinkLayer.Record.SameTactic

/-! # `Link::write_request`: what it changes

`write_request` writes the ARP request for the place `wanted` answers: with
no place wanted it changes nothing; otherwise it counts the request and
stamps the time on that place's row, sets the ARP timer, and keeps every
other part of the link. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type}

/-- The row `write_request` writes back at the wanted place. -/
structure WriteRequestRow (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s s' : Link M A N O N6 R6 D6 Ow OU) (at' : Usize) : Prop where
  counted_rows : ∃ s1 back, mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours =
      ok (s1, back) ∧
    ∃ n1 put sent, Slice.index_mut_usize s1 at' = ok (n1, put) ∧
      s'.neighbours = back (put { n1 with kept := .Unresolved, sent := sent, asked := .At s.now }) ∧
      sent.val = n1.sent.val + 1
  rearmed : Link.rearm_arp mem { s with neighbours := s'.neighbours } = ok s'
  keeps : LinkRecord.Keeps [.neighbours, .arpDue] s s'

theorem WriteRequestRow.rows {mem : memory.Memory M A N O N6 R6 D6 Ow OU}
    {s s' : Link M A N O N6 R6 D6 Ow OU} {at' : Usize} (written : WriteRequestRow mem s s' at') :
    ∃ s1 back, mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours = ok (s1, back) ∧
    ∃ n1 put sent, Slice.index_mut_usize s1 at' = ok (n1, put) ∧
      s'.neighbours = back (put { n1 with kept := .Unresolved, sent := sent, asked := .At s.now }) := by
  obtain ⟨s1, back, borrow, n1, put, sent, index, rows, _⟩ := written.counted_rows
  exact ⟨s1, back, borrow, n1, put, sent, index, rows⟩

/-- **What `write_request` does**: with the place `at'` `wanted` answers,
nothing when it is the count of places, else `WriteRequestRow`. -/
theorem write_request_effect (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {wrote : Bool} {out out' : Slice U8}
    (run : Link.write_request mem s out = ok (wrote, s', out')) :
    ∃ at' count, Link.wanted mem s s.now = ok at' ∧ Link.neighbours_len mem s = ok count ∧
      (at' = count → s' = s) ∧ (at' ≠ count → WriteRequestRow mem s s' at') := by
  unfold Link.write_request at run
  obtain ⟨at', wanted, run⟩ := Library.bind_ok_inv run
  obtain ⟨count, len, run⟩ := Library.bind_ok_inv run
  refine Exists.intro at' (Exists.intro count ⟨wanted, len, fun same => ?_, fun other => ?_⟩)
  · rw [ite_eq_left same] at run
    cases Library.ok_inj run; rfl
  · rw [ite_eq_right other] at run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨s1, back⟩, asMut, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨⟨n1, put⟩, index, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨sent, countRun, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rearmed, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, is⟩ := LinkLayerArp.rearm_arp_frame mem rearmed
    cases Library.ok_inj run
    exact {
      counted_rows := ⟨s1, back, asMut, n1, put, sent, index, congrArg (·.neighbours) is, Library.add_val countRun⟩
      rearmed := by rw [congrArg (·.neighbours) is]; exact rearmed
      keeps := by rw [is]; frame_same }

end LinkEffect
