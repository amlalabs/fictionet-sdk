import StackProofs.Top.Glue.PollEntryIpTaken
import IpLayer.Lemmas.Runs

/-! What a step with an address only taken in does to the reassemblies: what every step of
the RFC host does. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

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

/-- The events whose ICMPv6 error is sent from the addresses held. -/
def sendsError6 : Whole.Ev → Bool
  | .reject6 .. | .handBack6 .. | .completeReasmReject6 .. => true
  | _ => false

/-- Every other event is the host's step with the address as its own. -/
theorem takenStep_plain {q q' : Whole.State} {e : Whole.Ev} (plain : sendsError6 e = false)
    (hs : TakenStep wide cfg ch q e q') : Whole.Step wide ch q e q' := by
  cases e <;> first | exact hs | cases plain

/-- An event with an ICMPv6 error opens no reassembly. -/
theorem takenStep_error_reasm {q q' : Whole.State} {e : Whole.Ev} (error : sendsError6 e = true)
    (hs : TakenStep wide cfg ch q e q') : ∀ entry ∈ q'.reasm, entry ∈ q.reasm := by
  cases e with
  | reject6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := hs; cases owe <;> exact fun _ held => held
  | handBack6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := hs; cases owe <;> exact fun _ held => held
  | completeReasmReject6 _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs
    exact fun _ held => (List.mem_filter.mp held).1
  | _ => cases error

theorem takenStep_six {q q' : Whole.State} {e : Whole.Ev} (hs : TakenStep wide cfg ch q e q') :
    q'.six = q.six := by
  cases e with
  | reject6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := hs; cases owe <;> rfl
  | handBack6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := hs; cases owe <;> rfl
  | completeReasmReject6 _ _ _ _ _ owe =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs; cases owe <;> rfl
  | _ => exact Whole.step_six (takenStep_plain rfl hs)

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
  | _ => exact IpLayerRuns.specInv_step hinv (takenStep_plain rfl hs)

theorem takenStep_det {wide' cfg' : HostConfig} {q1 q2 q1' q2' : Whole.State} {e : Whole.Ev}
    (same : wide = wide') (hpw : q1.reasm.Pairwise (fun a b => a.1 ≠ b.1))
    (hreasm : q1.reasm = q2.reasm) (hheld : q1.held = q2.held)
    (h1 : TakenStep wide cfg ch q1 e q1') (h2 : TakenStep wide' cfg' ch q2 e q2') :
    q1'.reasm = q2'.reasm ∧ q1'.held = q2'.held := by
  subst same
  cases e with
  | reject6 _ _ _ _ owe =>
    obtain ⟨_, rfl⟩ := h1; obtain ⟨_, rfl⟩ := h2; cases owe <;> exact ⟨hreasm, hheld⟩
  | handBack6 _ _ _ _ owe =>
    obtain ⟨_, rfl⟩ := h1; obtain ⟨_, rfl⟩ := h2; cases owe <;> exact ⟨hreasm, hheld⟩
  | completeReasmReject6 _ k _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h2
    exact ⟨by simp only [hreasm], by simp only [hheld]⟩
  | _ => exact IpLayerRuns.step_det hpw hreasm hheld (takenStep_plain rfl h1) (takenStep_plain rfl h2)

theorem takenStep_overdue {q q' : Whole.State} {e : Whole.Ev} {t : Nat}
    (hs : TakenStep wide cfg ch q e q')
    (ht : (Whole.whole (.fixed wide) ch).time e = none ∨ (Whole.whole (.fixed wide) ch).time e = some t) :
    q'.Overdue wide t → q.Overdue wide t := by
  cases e with
  | reject6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := hs; cases owe <;> exact id
  | handBack6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := hs; cases owe <;> exact id
  | completeReasmReject6 _ k _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs
    rintro ⟨k', r, inside, open_, late⟩
    exact ⟨k', r, (List.mem_filter.mp inside).1, open_, late⟩
  | _ => exact IpLayerRuns.overdue_mono (takenStep_plain rfl hs) ht

theorem takenStep_keeps_entry {q q' : Whole.State} {e : Whole.Ev} {k : Key} {r : Reassembly}
    {t : Nat} (hinv : IpLayerRuns.SpecInv q) (hs : TakenStep wide cfg ch q e q')
    (hmem : (k, r) ∈ q.reasm) (hun : ¬ ∃ n z, Finished r n z) (hsound : IpLayerRuns.Sound r)
    (hlate : r.first + FictionetSpec.Ip.Host.timeout wide k < t)
    (hfrom : ∀ te, (Whole.whole (.fixed wide) ch).time e = some te → t ≤ te)
    (hnot : ∀ te, (Whole.whole (.fixed wide) ch).time e = some te → ¬ q.Overdue wide te) :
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
  | _ => exact IpLayerRuns.step_keeps_entry hinv (takenStep_plain rfl hs) hmem hun hsound hlate hfrom hnot

#print axioms takenStep_det
#print axioms takenStep_overdue
#print axioms takenStep_keeps_entry

end StackGlue.Poll
