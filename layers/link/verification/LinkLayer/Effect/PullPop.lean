import LinkLayer.Effect.Pull
import LinkLayer.Effect.Advance

/-! # `Link::pull` that hands a notice up pops one

A `pull` that hands a notice up ran `Link::pull_owed`: the clock moved to
the call's (`advancedLink`), the timers ran when due, the ARP failure pass
ran when due, and then the head of the owed-up ring was popped: the ring is
one shorter than the passes left it, and nothing else changed
(`pull_pops`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type _} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- **`pull_owed` that hands a notice up pops one** after its passes. -/
theorem pull_owed_pops (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    {x : fictionet_interface_packets.ToIp (Slice U8)} {s' : Link M A N O N6 R6 D6 Ow OU}
    (h : Link.pull_owed mem s now = ok (.Up x, s')) :
    ∃ s2 s3,
      (if (advancedLink s now).now ≥ (advancedLink s now).due then
          discovery.Link.timers mem (advancedLink s now) (advancedLink s now).now
        else ok (advancedLink s now)) = ok s2 ∧
      (if (advancedLink s now).now ≥ s2.arp_due then
          Link.fail_due_arp mem s2 (advancedLink s now).now else ok s2) = ok s3 ∧
      s'.owed_up_len.val + 1 = s3.owed_up_len.val ∧
      s' = { s3 with owed_up_start := s'.owed_up_start, owed_up_len := s'.owed_up_len } := by
  unfold Link.pull_owed at h
  obtain ⟨s1, h1, h⟩ := Library.bind_ok_inv h
  rw [advance_eq, ok.injEq] at h1
  subst h1
  obtain ⟨s2, h2, h⟩ := Library.bind_ok_inv h
  obtain ⟨s3, h3, h⟩ := Library.bind_ok_inv h
  refine ⟨s2, s3, h2, h3, ?_⟩
  split at h
  · cases (Library.ok_pair_inj h).1
  · obtain ⟨sl, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨item, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨i, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨i1, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨i2, rem, h⟩ := Library.bind_ok_inv h
    obtain ⟨le, hv⟩ := Library.sub_ok_val rem
    have one : (1#usize : Usize).val = 1 := rfl
    have done : s' = { s3 with owed_up_start := i1, owed_up_len := i2 } →
        s'.owed_up_len.val + 1 = s3.owed_up_len.val ∧
          s' = { s3 with owed_up_start := s'.owed_up_start, owed_up_len := s'.owed_up_len } := by
      intro e
      subst e
      exact ⟨by dsimp only; omega, rfl⟩
    split at h
    · exact done (Library.ok_pair_inj h).2.symm
    · exact done (Library.ok_pair_inj h).2.symm
    · obtain ⟨a, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨s4, -, h⟩ := Library.bind_ok_inv h
      exact done (Library.ok_pair_inj h).2.symm
    · obtain ⟨a, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨s4, -, h⟩ := Library.bind_ok_inv h
      exact done (Library.ok_pair_inj h).2.symm

/-- **`pull` that hands a notice up ran `pull_owed`.** -/
theorem pull_up_owed (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    {x : fictionet_interface_packets.ToIp (Slice U8)} {s' : Link M A N O N6 R6 D6 Ow OU}
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      mem s now = ok (.Up x, s')) : Link.pull_owed mem s now = ok (.Up x, s') := by
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at h
  split at h
  · cases (Library.ok_pair_inj h).1
  · exact h

end LinkEffect
