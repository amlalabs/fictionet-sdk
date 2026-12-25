import StackProofs.Top.Glue.PollPublicReassemblyTimeoutReachedArrive

/-! # IP's `prepare`, which ends the reassemblies whose time has come -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

theorem ip_prepare_timed {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {now : U64}
    {o : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (h : (ipTakes R MB).LayerInst.prepare s now = ok (o, s')) :
    IpTimed now s s' := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare (ipMem R MB) s now = ok (o, s') at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare at h
  obtain ⟨now1, time, h⟩ := Library.bind_ok_inv h
  suffices timed : IpTimed now1 s s' from fun early below => by
    obtain rfl := call_time_of_lt below time
    exact timed early below
  pop h; pop h
  obtain ⟨h0, hh0, h⟩ := Library.bind_ok_inv h
  have h0Same : HostTimed now1 s.host h0 := by
    split at hh0
    · have hr := host_set_now_timed hh0; exact hr
    · cases Library.ok_inj hh0; exact HostTimed.refl _
  obtain ⟨h1, hpmtu, h⟩ := Library.bind_ok_inv h
  have h1Same : HostTimed now1 s.host h1 := by
    have hr := host_path_mtu_clock_timed hpmtu
    exact h0Same.trans hr
  obtain ⟨h2, hsettle, h⟩ := Library.bind_ok_inv h
  have h2Same : HostTimed now1 s.host h2 := by
    split at hsettle
    · have hr := host_settle_owed_timed hsettle
      exact h1Same.trans hr
    · cases Library.ok_inj hsettle; exact h1Same
  obtain ⟨s1, hexp, h⟩ := Library.bind_ok_inv h
  have hs1Same : IpTimed now1 s s1 := by
    split at hexp
    · obtain ⟨eff, heff, hexp⟩ := Library.bind_ok_inv hexp
      pop hexp
      split at hexp
      · refine .trans (b := { s with host := h2 }) (.of_host h2Same rfl) fun early below => ?_
        have same : eff = now1 := by
          split at heff
          · cases Library.ok_inj heff; rfl
          · rename_i order
            have order : ¬ h2.now.val < now1.val := order
            have early : h2.now.val ≤ now1.val := early
            cases Library.ok_inj heff
            exact UScalar.eq_of_val_eq (by omega)
        exact (same ▸ ip_expire_timed hexp) early below
      · cases Library.ok_inj hexp; exact .of_host h2Same rfl
    · cases Library.ok_inj hexp; exact .of_host h2Same rfl
  obtain ⟨front, -, h⟩ := Library.bind_ok_inv h
  cases front with
  | none => cases (Library.ok_pair_inj h).2; exact hs1Same
  | some _ =>
    pop h
    cases hret : s1.retry with
    | none =>
      rw [hret] at h; dsimp only at h
      split at h <;> (cases (Library.ok_pair_inj h).2; exact hs1Same)
    | some p5 =>
      rw [hret] at h
      rcases p5 with ⟨_, retry⟩
      dsimp only at h
      pop h
      split at h
      · cases retry with
        | At _ =>
          dsimp only at h
          split at h
          · obtain ⟨_, hunb, h⟩ := Library.bind_ok_inv h
            cases (Library.ok_pair_inj h).2
            exact hs1Same.trans (ip_unblocked_timed hunb)
          · cases (Library.ok_pair_inj h).2; exact hs1Same
        | OnLowerProgress => cases (Library.ok_pair_inj h).2; exact hs1Same
      · obtain ⟨_, hunb, h⟩ := Library.bind_ok_inv h
        cases (Library.ok_pair_inj h).2
        exact hs1Same.trans (ip_unblocked_timed hunb)

end StackGlue.Poll
