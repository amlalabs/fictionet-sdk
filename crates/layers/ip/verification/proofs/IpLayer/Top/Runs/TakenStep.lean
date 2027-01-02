import IpLayer.Lemmas.Runs
import IpLayer.Top.Form.TakenSelf

/-! What a step with an address only taken in does to the reassemblies: what every step of
the RFC host does. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace IpLayerTop

variable {wide cfg : HostConfig} {ch : Whole.Choices}

private theorem pairwise_key_unique {l : List (Key × Reassembly)} {k : Key} {a b : Reassembly}
    (distinct : l.Pairwise (fun a b => a.1 ≠ b.1)) (first : (k, a) ∈ l) (second : (k, b) ∈ l) :
    a = b := by
  induction l with
  | nil => cases first
  | cons head tail ih =>
    obtain ⟨apart, rest⟩ := List.pairwise_cons.mp distinct
    rcases List.mem_cons.mp first with rfl | first' <;> rcases List.mem_cons.mp second with same | second'
    · exact (Prod.mk.inj same).2.symm
    · exact absurd rfl (apart (k, b) second')
    · subst same; exact absurd rfl (apart (k, a) first')
    · exact ih rest first' second'

/-- The events for which `TakenStep` has a rule of its own: an ICMPv6 error is sent from the addresses held, and a message can be
lost. -/
def hasTakenRule : Whole.Ev → Bool
  | .reject6 .. | .handBack6 .. | .completeReasmReject6 .. | .refused .. => true
  | _ => false

/-- Every other event is the host's step with the address as its own. -/
theorem takenStep_plain {q q' : Whole.State} {e : Whole.Ev} (plain : hasTakenRule e = false)
    (hs : TakenStep wide cfg ch q e q') : Whole.Step wide ch q e q' := by
  cases e <;> first | exact hs | cases plain

theorem takenStep_of_plain {q q' : Whole.State} {e : Whole.Ev} (plain : hasTakenRule e = false)
    (step : Whole.Step wide ch q e q') : TakenStep wide cfg ch q e q' := by
  cases e <;> first | exact step | cases plain

/-- The message that leaves is the first one owed, and the others stay. -/
theorem takenStep_out_owed {q q' : Whole.State} {now : Nat} {f : StackBoundary.Frame}
    (step : TakenStep wide cfg ch q (.out now f) q') : q.owed = f :: q'.owed := by
  obtain ⟨_, _, queue, _, _, _, _, _, after⟩ := takenStep_plain rfl step
  split at after
  · subst after; exact queue
  · obtain ⟨_, _, _, rfl⟩ := after; exact queue

/-- It is one datagram, or a later fragment of one. -/
theorem takenStep_out_sent {q q' : Whole.State} {now : Nat} {f : StackBoundary.Frame}
    (step : TakenStep wide cfg ch { q with sent4 := [] } (.out now f) q') : q'.sent4.length ≤ 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, after⟩ := takenStep_plain rfl step
  split at after
  · subst after; simp
  · obtain ⟨_, _, _, rfl⟩ := after
    dsimp only
    split <;> simp

/-- An event with an ICMPv6 error opens no reassembly. -/
theorem takenStep_error_reasm {q q' : Whole.State} {e : Whole.Ev} (error : hasTakenRule e = true)
    (hs : TakenStep wide cfg ch q e q') : ∀ entry ∈ q'.reasm, entry ∈ q.reasm := by
  cases e with
  | reject6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := hs; cases owe <;> exact fun _ held => held
  | handBack6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := hs; cases owe <;> exact fun _ held => held
  | completeReasmReject6 _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs
    exact fun _ held => (List.mem_filter.mp held).1
  | refused => exact fun _ held => IpLayerRuns.loses_reasm hs held
  | _ => cases error

theorem takenStep_specInv {q q' : Whole.State} {e : Whole.Ev} (hinv : IpLayerRuns.SpecInv q)
    (hs : TakenStep wide cfg ch q e q') : IpLayerRuns.SpecInv q' := by
  cases e with
  | reject6 _ _ _ _ owe =>
    obtain ⟨_, rfl⟩ := hs; exact IpLayerRuns.specInv_frame hinv (by cases owe <;> rfl) (by cases owe <;> rfl)
  | handBack6 _ _ _ _ owe =>
    obtain ⟨_, rfl⟩ := hs; exact IpLayerRuns.specInv_frame hinv (by cases owe <;> rfl) (by cases owe <;> rfl)
  | completeReasmReject6 _ k _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs
    exact IpLayerRuns.specInv_remove hinv k rfl rfl
  | refused => exact IpLayerRuns.specInv_loses hinv hs
  | _ => exact IpLayerRuns.specInv_step hinv (takenStep_plain rfl hs)

theorem step_slots {q q' : Whole.State} {e : Whole.Ev}
    (step : Whole.Step wide ch q e q') : q'.slots = q.slots := by
  cases e
  all_goals
    simp only [Whole.Step, Whole.State.owe, Whole.Aged] at step
    repeat' (first | subst q' | (obtain ⟨_, step⟩ := step) | split at step |
      (rcases step with step | step))
    all_goals first | rfl | (rename_i branch; rw [branch.2])

theorem takenStep_slots {q q' : Whole.State} {e : Whole.Ev}
    (hs : TakenStep wide cfg ch q e q') : q'.slots = q.slots := by
  cases e with
  | reject6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := hs; cases owe <;> rfl
  | handBack6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := hs; cases owe <;> rfl
  | completeReasmReject6 _ _ _ _ _ owe =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs; cases owe <;> rfl
  | refused => rw [Whole.Loses.frame hs]
  | _ => exact step_slots (takenStep_plain rfl hs)

theorem takenStep_det {wide' cfg' : HostConfig} {q1 q2 q1' q2' : Whole.State} {e : Whole.Ev}
    (same : IpLayerRuns.TouchesReasm e → wide = wide') (hpw : q1.reasm.Pairwise (fun a b => a.1 ≠ b.1))
    (hreasm : q1.reasm = q2.reasm) (hheld : q1.held = q2.held) (hslots : q1.slots = q2.slots)
    (h1 : TakenStep wide cfg ch q1 e q1') (h2 : TakenStep wide' cfg' ch q2 e q2') :
    q1'.reasm = q2'.reasm ∧ q1'.held = q2'.held := by
  cases e with
  | reject6 _ _ _ _ owe =>
    obtain ⟨_, rfl⟩ := h1; obtain ⟨_, rfl⟩ := h2; cases owe <;> exact ⟨hreasm, hheld⟩
  | handBack6 _ _ _ _ owe =>
    obtain ⟨_, rfl⟩ := h1; obtain ⟨_, rfl⟩ := h2; cases owe <;> exact ⟨hreasm, hheld⟩
  | completeReasmReject6 _ k _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h2
    exact ⟨by simp only [hreasm], by simp only [hheld]⟩
  | refused => exact IpLayerRuns.loses_det hreasm hheld h1 h2
  | _ => exact IpLayerRuns.step_det same hpw hreasm hheld hslots (takenStep_plain rfl h1) (takenStep_plain rfl h2)

theorem takenStep_overdue {q q' : Whole.State} {e : Whole.Ev} {t : Nat}
    (hs : TakenStep wide cfg ch q e q')
    (ht : (Whole.whole (.fixed wide) ch).time e = none ∨ (Whole.whole (.fixed wide) ch).time e = some t) :
    q'.Overdue t → q.Overdue t := by
  cases e with
  | reject6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := hs; cases owe <;> exact id
  | handBack6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := hs; cases owe <;> exact id
  | completeReasmReject6 _ k _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs
    rintro ⟨k', r, inside, open_, late⟩
    exact ⟨k', r, (List.mem_filter.mp inside).1, open_, late⟩
  | refused =>
    rintro ⟨k', r, inside, open_, late⟩
    exact ⟨k', r, IpLayerRuns.loses_reasm hs inside, open_, late⟩
  | _ => exact IpLayerRuns.overdue_mono (takenStep_plain rfl hs) ht

theorem takenStep_keeps_entry {q q' : Whole.State} {e : Whole.Ev} {k : Key} {r : Reassembly}
    {t : Nat} (hinv : IpLayerRuns.SpecInv q) (hs : TakenStep wide cfg ch q e q')
    (hmem : (k, r) ∈ q.reasm) (hun : ¬ ∃ n z, Finished r n z) (hsound : IpLayerRuns.Sound r)
    (hlate : r.deadline < t)
    (hfrom : ∀ te, (Whole.whole (.fixed wide) ch).time e = some te → t ≤ te)
    (hnot : ∀ te, (Whole.whole (.fixed wide) ch).time e = some te → ¬ q.Overdue te) :
    (k, r) ∈ q'.reasm := by
  cases e with
  | reject6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := hs; cases owe <;> exact hmem
  | handBack6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := hs; cases owe <;> exact hmem
  | completeReasmReject6 _ k' _ _ _ _ =>
    obtain ⟨r', n, z, _, _, inside, _, _, _, done, _, _, _, _, _, rfl⟩ := hs
    refine List.mem_filter.mpr ⟨hmem, decide_eq_true fun same => hun ⟨n, z, ?_⟩⟩
    have key : k = k' := same
    subst key
    have one := pairwise_key_unique hinv.1 hmem inside
    rw [one]; exact done
  | refused lost _ =>
    exact IpLayerRuns.loses_keeps_entry hinv hs hmem hun fun now _ is => by
      subst is
      exact hnot now rfl ⟨k, r, hmem, hun, hlate.trans_le (hfrom now rfl)⟩
  | _ => exact IpLayerRuns.step_keeps_entry hinv (takenStep_plain rfl hs) hmem hun hsound hlate hfrom hnot

#print axioms takenStep_det
#print axioms takenStep_overdue
#print axioms takenStep_keeps_entry

end IpLayerTop
