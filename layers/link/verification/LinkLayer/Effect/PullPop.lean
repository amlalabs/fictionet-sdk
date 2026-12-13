import LinkLayer.Effect.Pull
import LinkLayer.Effect.Advance
import LinkLayer.Effect.QueueUpFrame

/-! # `Link::pull` that hands a notice up pops one

A `pull` that hands a notice up ran `Link::pull_owed`: the clock moved to
the call's (`advancedLink`), the timers ran when due, the ARP failure pass
ran when due, and then the head of the owed-up ring was popped. If the pop
made room under the ordinary notice limit, the link retries the router
report when the selected router differs from the one last reported. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type _} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- The native router report retry after a notice pop. -/
def retryAfterPop (before popped : Link M A N O N6 R6 D6 Ow OU) :
    Result (Link M A N O N6 R6 D6 Ow OU) :=
  if before.owed_up_len = before.upward_notices then do
    let (medium, ethernet) ← match before.medium with
      | .Ethernet => ok (Medium.Ethernet, true)
      | .Ip => ok (Medium.Ip, false)
    if ethernet then
      let router ← nd.Nd.default_router mem before.nd
      if router != before.nd.router_told then
        discovery.Link.owe_parameters mem { popped with medium := medium }
      else ok { popped with medium := medium }
    else ok { popped with medium := medium }
  else ok popped

theorem retryAfterPop_ethernet {before popped : Link M A N O N6 R6 D6 Ow OU}
    (media : before.medium = .Ethernet) (kept : popped.medium = before.medium) :
    retryAfterPop mem before popped =
      (if before.owed_up_len = before.upward_notices then
        do
          let router ← nd.Nd.default_router mem before.nd
          if router != before.nd.router_told then discovery.Link.owe_parameters mem popped
          else ok popped
        else ok popped) := by
  have same : { popped with medium := Medium.Ethernet } = popped := by
    rw [← media, ← kept]
  simp [retryAfterPop, media, same]

theorem retryAfterPop_bare {before popped : Link M A N O N6 R6 D6 Ow OU}
    (media : before.medium = .Ip) (kept : popped.medium = before.medium) :
    retryAfterPop mem before popped = ok popped := by
  have same : { popped with medium := Medium.Ip } = popped := by
    rw [← media, ← kept]
  simp [retryAfterPop, media, same]

/-- A retry touches only the last reported router and the upward queue. -/
theorem retryAfterPop_fields {before popped out : Link M A N O N6 R6 D6 Ow OU}
    (kept : popped.medium = before.medium) (run : retryAfterPop mem before popped = ok out) :
    out = { popped with
      nd := { popped.nd with router_told := out.nd.router_told },
      owed_up := out.owed_up, owed_up_len := out.owed_up_len } := by
  cases media : before.medium with
  | Ip =>
    rw [retryAfterPop_bare mem media kept, ok.injEq] at run
    subst out
    rfl
  | Ethernet =>
    rw [retryAfterPop_ethernet mem media kept] at run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · unfold discovery.Link.owe_parameters at run
        obtain ⟨params, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨accepted, queued⟩, queuedRun, run⟩ := Library.bind_ok_inv run
        unfold Link.owe_up at queuedRun
        have frame := queue_up_frame mem queuedRun
        simp only [uncurry_apply_pair] at run
        cases accepted <;> simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at run <;>
          subst out <;> rw [frame]
      · rw [ok.injEq] at run
        subst out
        rfl
    · rw [ok.injEq] at run
      subst out
      rfl

/-- Read the pop after the timer passes and any retry of the router report. -/
theorem pull_owed_pops (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    {x : fictionet_interface_packets.ToIp (Slice U8)} {s' : Link M A N O N6 R6 D6 Ow OU}
    (h : Link.pull_owed mem s now = ok (.Up x, s')) :
    ∃ s2 s3 popped,
      (if (advancedLink s now).now ≥ (advancedLink s now).due then
          discovery.Link.timers mem (advancedLink s now) (advancedLink s now).now
        else ok (advancedLink s now)) = ok s2 ∧
      (if (advancedLink s now).now ≥ s2.arp_due then
          Link.fail_due_arp mem s2 (advancedLink s now).now else ok s2) = ok s3 ∧
      popped.owed_up_len.val + 1 = s3.owed_up_len.val ∧
      popped = { s3 with owed_up_start := popped.owed_up_start, owed_up_len := popped.owed_up_len } ∧
      retryAfterPop mem s3 popped = ok s' ∧
      ∃ capacity, Link.up_capacity mem s3 = ok capacity ∧
        after s3.owed_up_start capacity = ok popped.owed_up_start := by
  unfold Link.pull_owed at h
  obtain ⟨s1, h1, h⟩ := Library.bind_ok_inv h
  rw [advance_eq, ok.injEq] at h1
  subst h1
  obtain ⟨s2, h2, h⟩ := Library.bind_ok_inv h
  obtain ⟨s3, h3, h⟩ := Library.bind_ok_inv h
  split at h
  · cases (Library.ok_pair_inj h).1
  · obtain ⟨sl, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨item, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨i, capacity, h⟩ := Library.bind_ok_inv h
    obtain ⟨i1, advance, h⟩ := Library.bind_ok_inv h
    obtain ⟨i2, rem, h⟩ := Library.bind_ok_inv h
    obtain ⟨s4, retry, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, hv⟩ := Library.sub_ok_val rem
    have one : (1#usize : Usize).val = 1 := rfl
    refine ⟨s2, s3, { s3 with owed_up_start := i1, owed_up_len := i2 },
      h2, h3, by dsimp only; omega, rfl, ?_, ⟨i, capacity, advance⟩⟩
    suffices s4 = s' by
      subst s'
      cases medium : s3.medium <;>
        simpa [retryAfterPop, medium, Std.bind_ok] using retry
    split at h
    · exact (Library.ok_pair_inj h).2
    · exact (Library.ok_pair_inj h).2
    · obtain ⟨a, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨slice, -, h⟩ := Library.bind_ok_inv h
      exact (Library.ok_pair_inj h).2
    · obtain ⟨a, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨slice, -, h⟩ := Library.bind_ok_inv h
      exact (Library.ok_pair_inj h).2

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
