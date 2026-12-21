import StackProofs.Top.Glue.PollPublicReassemblyTimeoutReachedHost
import StackProofs.Top.Glue.PollPublicReassemblyTimeoutReachedOpen

/-! # A call of IP from its host part and its slots, and expiry -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- A call that writes no identification. -/
theorem IpTimed.of_slots {now : U64} {a b : StackEffect.StackIp R MB} (host : HostTimed now a.host b.host)
    (slots : a.host.now.val ≤ now.val → now.val < U64.max →
      SlotsTimed a.host.config.reassembly_timeout_ms a.host.now b.host.now a.reasm.slots b.reasm.slots) :
    IpTimed now a b := by
  intro early below
  obtain ⟨setting, table, clock, late⟩ := host early below
  exact ⟨{ setting, clock, below := by omega
           slots := slots early below
           rows := fun _ _ read _ => .inl (by rw [← table]; exact read)
           holds := fun _ row read used =>
            ⟨row, by rw [table]; exact read, used, .inr ⟨rfl, Nat.le_refl _⟩⟩ }, late⟩

theorem IpTimed.of_kept {now : U64} {a b : StackEffect.StackIp R MB} (host : HostTimed now a.host b.host)
    (slots : SlotsKept a.reasm.slots b.reasm.slots) : IpTimed now a b :=
  .of_slots host fun _ _ => slots.timed _ _ _

/-- A call of the host alone. -/
theorem IpTimed.of_host {now : U64} {a b : StackEffect.StackIp R MB} (host : HostTimed now a.host b.host)
    (slots : b.reasm.slots = a.reasm.slots) : IpTimed now a b :=
  .of_kept host (slots ▸ .refl _)

theorem ip_end_slot_timed {ip ip' : StackEffect.StackIp R MB} {i : Usize} {now : U64}
    (ran : Ip.end_slot (ipMem R MB) ip i now = ok ip') : IpTimed now ip ip' := by
  unfold Ip.end_slot at ran
  obtain ⟨read, time, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨moved, pick, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨slot, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨h1, host, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, free, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  refine .of_kept (fun early below => ?_) (reassembly_free_slots free)
  have same := call_time_of_lt below time
  subst same
  rw [IpLayerHost.later_clock_of_le early] at pick
  cases Result.ok_injective pick
  have kept : HostKept { ip.host with now := read } h1 := by
    split at host
    · cases version : slot.key.version with
      | V4 => simp only [version] at host; exact v4_timed_out_kept host
      | V6 => simp only [version] at host; exact v6_timed_out_kept host
    · cases Library.ok_inj host; exact HostKept.refl _
  obtain ⟨setting, table, clock⟩ := kept
  exact ⟨setting, table, by rw [clock]; exact early, by rw [clock]⟩

theorem ip_expire_key_timed {ip ip' : StackEffect.StackIp R MB} {key : reasm.Key} {now : U64}
    (ran : Ip.expire_key (ipMem R MB) ip key now = ok ip') : IpTimed now ip ip' := by
  unfold Ip.expire_key at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · obtain ⟨b, _, ran⟩ := Library.bind_ok_inv ran
    cases b with
    | false => cases Library.ok_inj ran; exact .refl _
    | true => exact ip_end_slot_timed ran
  · cases Library.ok_inj ran; exact .refl _

theorem ip_expire_timed {s s' : StackEffect.StackIp R MB} {now : U64}
    (ran : Ip.expire (ipMem R MB) s now = ok s') : IpTimed now s s' := by
  have loop : ∀ (t : U64) (ip : StackEffect.StackIp R MB) (i : Usize) res,
      Ip.expire_loop (ipMem R MB) ip t i = ok res →
      ∀ out : StackEffect.StackIp R MB, out.host = res.1 → out.reasm.slots = res.2.2.1 → IpTimed t ip out := by
    intro t
    apply Ip.expire_loop.fixpoint_induct (ipMem R MB) t
      (motive := fun f => ∀ ip i res, f ip i = ok res →
        ∀ out : StackEffect.StackIp R MB, out.host = res.1 → out.reasm.slots = res.2.2.1 → IpTimed t ip out)
    · exact Loop.answers_admissible2 _
    · intro f ih ip i res run out host slots
      dsimp only at run
      split at run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨ip1, step, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        have first : IpTimed t ip ip1 := by
          split at step
          · exact ip_end_slot_timed step
          · cases Library.ok_inj step; exact .refl _
        exact first.trans (ih ip1 _ res run out host slots)
      · cases Library.ok_inj run
        refine .of_host ?_ slots
        rw [host]; exact HostTimed.refl _
  unfold Ip.expire at ran
  obtain ⟨t, time, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, run, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  cases Library.ok_inj ran
  intro early below
  have same := call_time_of_lt below time
  subst same
  exact loop _ s 0#usize _ run _ rfl rfl early below

end StackGlue.Poll
