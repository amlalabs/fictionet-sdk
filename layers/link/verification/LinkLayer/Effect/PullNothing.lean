import LinkLayer.Effect.Pull
import LinkLayer.Effect.Advance

/-! # `Link::pull` that finds nothing

A `pull` that answers `Nothing` either took the fast path (nothing owed up,
no timer due: the link is kept) or ran `Link::pull_owed`, whose passes left
the owed-up ring empty: the clock moved to the call's (`advancedLink`), the
timers ran when due, the ARP failure pass ran when due, and the link is
what the passes left (`pull_nothing_read`, `pull_owed_nothing`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type _} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- **`pull_owed` that finds nothing** is its passes, which left nothing
owed up. -/
theorem pull_owed_nothing (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    {s' : Link M A N O N6 R6 D6 Ow OU}
    (h : Link.pull_owed mem s now = ok (.Nothing, s')) :
    ∃ s2,
      (if (advancedLink s now).now ≥ (advancedLink s now).due then
          discovery.Link.timers mem (advancedLink s now) (advancedLink s now).now
        else ok (advancedLink s now)) = ok s2 ∧
      (if (advancedLink s now).now ≥ s2.arp_due then
          Link.fail_due_arp mem s2 (advancedLink s now).now else ok s2) = ok s' ∧
      s'.owed_up_len = 0#usize := by
  unfold Link.pull_owed at h
  obtain ⟨s1, h1, h⟩ := Library.bind_ok_inv h
  rw [advance_eq, ok.injEq] at h1
  subst h1
  obtain ⟨s2, h2, h⟩ := Library.bind_ok_inv h
  obtain ⟨s3, h3, h⟩ := Library.bind_ok_inv h
  split at h
  · rename_i empty
    have e := (Library.ok_pair_inj h).2
    subst e
    exact ⟨s2, h2, h3, empty⟩
  · exfalso
    obtain ⟨sl, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨item, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨i, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨i1, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨i2, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨afterPop, -, h⟩ := Library.bind_ok_inv h
    split at h
    · cases (Library.ok_pair_inj h).1
    · cases (Library.ok_pair_inj h).1
    · obtain ⟨a, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨s4, -, h⟩ := Library.bind_ok_inv h
      cases (Library.ok_pair_inj h).1
    · obtain ⟨a, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨s4, -, h⟩ := Library.bind_ok_inv h
      cases (Library.ok_pair_inj h).1

/-- **`pull` that finds nothing** took the fast path or ran `pull_owed`. -/
theorem pull_nothing_read (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    {s' : Link M A N O N6 R6 D6 Ow OU}
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      mem s now = ok (.Nothing, s')) :
    (s.owed_up_len = 0#usize ∧ now < s.due ∧ s' = s) ∨
      Link.pull_owed mem s now = ok (.Nothing, s') := by
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at h
  split at h
  · rename_i fast
    simp only [Bool.and_eq_true, decide_eq_true_eq] at fast
    exact .inl ⟨fast.1.1, fast.1.2, (Library.ok_pair_inj h).2.symm⟩
  · exact .inr h

/-- With nothing owed up and no timer due, `pull` keeps the link. -/
theorem pull_fast (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    (up : s.owed_up_len = 0#usize) (early : now < s.due) (arpEarly : now < s.arp_due) :
    Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      mem s now = ok (.Nothing, s) := by
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
  simp [up, early, arpEarly]

end LinkEffect
