import LinkLayer.Effect.Advance
import LinkLayer.Effect.Arrive
import LinkLayer.Effect.Prepare
import LinkLayer.Effect.Wake

/-! # A link that was not told the time does what it would do told

`told s now` is the link `s` after `Link::advance` to `now`. `arrive` and `prepare` at `now` tell the link
the time first, so they do the same on both. `pull` does when it has work, and else says there is nothing
and leaves the link as it was. The `wake` of the link not told is at most `now`, or the other's. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- The link once it was told the time `now`. -/
def told (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) : Link M A N O N6 R6 D6 Ow OU :=
  { s with now := Machines.callNow now }

variable {s : Link M A N O N6 R6 D6 Ow OU} {now : U64}

theorem advance_told (behind : s.now.val ≤ (Machines.callNow now).val) :
    Link.advance mem s now = ok (told s now) := by
  have clock : advancedNow s.now now = Machines.callNow now := UScalar.eq_of_val_eq (by
    rw [advancedNow_val, ← Machines.callNow_val]; omega)
  rw [advance_eq, advancedLink, clock, told]

/-- A time not past the link's own changes nothing. -/
theorem advance_past (past : (Machines.callNow now).val ≤ s.now.val) : Link.advance mem s now = ok s := by
  have clock : advancedNow s.now now = s.now := UScalar.eq_of_val_eq (by
    rw [advancedNow_val, ← Machines.callNow_val]; omega)
  rw [advance_eq, advancedLink, clock]

private theorem advance_same (behind : s.now.val ≤ (Machines.callNow now).val) :
    Link.advance mem s now = Link.advance mem (told s now) now :=
  (advance_told mem behind).trans (advance_past mem (s := told s now) (Nat.le_refl _)).symm

theorem arrive_told (ethernet : s.medium = .Ethernet) (behind : s.now.val ≤ (Machines.callNow now).val)
    {below : fictionet_interface_frames.Wire (Slice U8)} {res : ArriveOut M A N O N6 R6 D6 Ow OU}
    (ran : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      mem (told s now) now below = ok res) :
    Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      mem s now below = ok res := by
  have same {clock : U64} (time : fictionet_core.layer.call_time now = ok clock) :
      Link.advance mem { s with medium := .Ethernet } clock =
        Link.advance mem { told s now with medium := .Ethernet } clock := by
    rw [Machines.call_time_eq, ok.injEq] at time
    subst time
    have := advance_same mem (s := { s with medium := .Ethernet }) (now := Machines.callNow now)
      (by rw [Machines.callNow_callNow]; exact behind)
    simpa only [told, Machines.callNow_callNow] using this
  have other (bare : (told s now).medium = .Ip) : False := by
    rw [show (told s now).medium = s.medium from rfl, ethernet] at bare
    cases bare
  apply (arrive_effect mem s now below res).mpr
  cases (arrive_effect mem (told s now) now below res).mp ran with
  | overLimitIp _ bare _ => exact (other bare).elim
  | ip _ bare _ _ => exact (other bare).elim
  | overLimitEth time _ moved over => exact .overLimitEth time ethernet ((same time).trans moved) over
  | fast4 time _ moved fits fast data => exact .fast4 time ethernet ((same time).trans moved) fits fast data
  | short time _ moved fits fast short run =>
    exact .short time ethernet ((same time).trans moved) fits fast short run
  | eth time _ moved fits run fast long => exact .eth time ethernet ((same time).trans moved) fits run fast long

theorem prepare_told (behind : s.now.val ≤ (Machines.callNow now).val) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare mem s now =
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare mem (told s now) now := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
  rw [advance_same mem behind]

theorem pull_told (behind : s.now.val ≤ (Machines.callNow now).val) :
    let pull := Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull mem
    pull s now = pull (told s now) now ∨
      pull s now = ok (.Nothing, s) ∧ pull (told s now) now = ok (.Nothing, told s now) := by
  dsimp only
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
  have same : ((told s now).owed_up_len = 0#usize && now < (told s now).due && now < (told s now).arp_due) =
    (s.owed_up_len = 0#usize && now < s.due && now < s.arp_due) := rfl
  rw [same]
  cases (s.owed_up_len = 0#usize && now < s.due && now < s.arp_due) with
  | true => exact .inr ⟨rfl, rfl⟩
  | false =>
    refine .inl ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold Link.pull_owed
    rw [advance_same mem behind]

/-- What `wake` answers is the first timer, or a time that has come. -/
private theorem wake_first {t : Link M A N O N6 R6 D6 Ow OU} {w w' : U64} (plain : WakeRun t w')
    (up : ¬ s.owed_up_len > 0#usize) (len : ¬ s.owed_len > 0#usize) (same_up : t.owed_up_len = s.owed_up_len)
    (same_len : t.owed_len = s.owed_len) (same_arp : t.arp_due = s.arp_due) (same_due : t.due = s.due)
    (first : w = if s.arp_due < s.due then s.arp_due else s.due) : w.val ≤ max w'.val t.now.val := by
  have least : w.val ≤ s.arp_due.val ∧ w.val ≤ s.due.val := by
    rw [first]; split <;> scalar_tac
  cases plain with
  | plain =>
    have eq : plainWake t = w := by
      rw [plainWake, same_up, same_len, same_arp, same_due, first]; simp [up, len]
    rw [eq]; exact Nat.le_max_left _ _
  | held _ run =>
    cases run with
    | up owed => rw [same_up] at owed; exact absurd owed up
    | next _ owed _ =>
      rcases owed with owed | due | due
      · rw [same_len] at owed; exact absurd owed len
      · rw [same_arp] at due; have : s.arp_due.val ≤ t.now.val := due; omega
      · rw [same_due] at due; have : s.due.val ≤ t.now.val := due; omega
    | timer => rw [same_arp, same_due, ← first]; exact Nat.le_max_left _ _

theorem wake_told (behind : s.now.val ≤ (Machines.callNow now).val) :
    ∃ wake wake', Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake mem s = ok wake ∧
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake mem (told s now) = ok wake' ∧
      wake.val ≤ max wake'.val now.val := by
  obtain ⟨w, wakes, run⟩ := wake_effect mem s
  obtain ⟨w', wakes', run'⟩ := wake_effect mem (told s now)
  refine ⟨w, w', wakes, wakes', ?_⟩
  have reached : (told s now).now.val ≤ now.val := by
    show (Machines.callNow now).val ≤ now.val
    rw [Machines.callNow_val]; omega
  suffices bound : w.val ≤ max w'.val (told s now).now.val by omega
  have first (up : ¬ s.owed_up_len > 0#usize) (len : ¬ s.owed_len > 0#usize)
      (is : w = if s.arp_due < s.due then s.arp_due else s.due) : w.val ≤ max w'.val (told s now).now.val :=
    wake_first (t := told s now) run' up len rfl rfl rfl rfl is
  cases run with
  | plain =>
    by_cases owed : s.owed_len > 0#usize ∨ s.owed_up_len > 0#usize
    · have zero : plainWake s = 0#u64 := by simpa [plainWake] using fun a b => absurd owed (by simp [a, b])
      rw [zero]; exact Nat.zero_le _
    · obtain ⟨len, up⟩ := not_or.mp owed
      exact first up len (by simp [plainWake, len, up])
  | held _ run =>
    cases run with
    | up => exact Nat.zero_le _
    | timer up owed => exact first up (fun len => owed (.inl len)) rfl
    | next up owed value =>
      rcases Nat.lt_or_ge s.now.val (Machines.callNow now).val with moved | same
      · show w.val ≤ max w'.val (Machines.callNow now).val
        omega
      · have still : told s now = s := by
          rw [told, UScalar.eq_of_val_eq (Nat.le_antisymm same behind)]
        rw [still, wakes, ok.injEq] at wakes'
        subst wakes'
        exact Nat.le_max_left _ _

end LinkEffect
