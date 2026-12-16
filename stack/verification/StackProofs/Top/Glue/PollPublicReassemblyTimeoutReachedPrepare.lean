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

private def unpackTimedHost {R MB : Usize}
    (t : Config × Array Cidr4 4#usize × Usize × Array Cidr6 4#usize × Usize ×
      (U32 × Option U32) × (U128 × U128 × Option U128) × icmp.Limit × icmp.Limit ×
      icmp.Icmp (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
        (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
        (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
        (Array PathMtu4 61#usize) (Array Pmtu6 61#usize) ×
      (U32 × U32) × Usize × Usize ×
      U64 × U64 × U64 × Array routes.Route4 8#usize × Array routes.Route6 8#usize × U64 ×
      U32 × U32 × U8 × Bool × U32 × Usize × Usize × Array U32 8#usize × Array U128 8#usize ×
      Array Pmtu6 61#usize × (Usize × Usize) × Bool × Bool × id4.Identifications × U64 × U32 ×
      Configured6 × Acquiring × Array PathMtu4 61#usize × (Usize × Usize) × (Usize × Usize)) :
    StackIpHost R MB :=
  match t with
  | (c, t0, i, t1, i1, p, t2, l, l1, i2, p1, i3, i4, i5, i6, i7, t3, t4, i8,
     i9, i10, i11, b, i12, i13, i14, a, a1, t5, p2, b1, b2, i15, i16, i17, six,
     a5, t6, p3, p4) =>
    { config := c, v4 := t0, v4_len := i, v6 := t1, v6_len := i1, last4 := p, last6 := t2,
      limit := l, limit4 := l1, icmp := i2, payload_max := p1, routes4_len := i3,
      routes6_len := i4, now := i5, last4_until := i6, last6_until := i7, routes4 := t3,
      routes6 := t4, want_wake := i8, redirect4_src := i9, redirect4_dst := i10,
      redirect4_tos := i11, redirect4_set := b, redirect4_gw := i12, groups4_len := i13,
      groups6_len := i14, groups4 := a, groups6 := a1, pmtu6 := t5, path_mtu_entries := p2,
      has_pmtu4 := b1, has_pmtu6 := b2, ident4 := i15, ident4_wake := i16, link_mtu6 := i17,
      six := six, acquiring4 := a5, pmtu4 := t6, address_limits := p3, route_limits := p4 }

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
  obtain ⟨tup, htup, h⟩ := Library.bind_ok_inv h
  have htupSame : HostTimed now1 s.host (unpackTimedHost tup) := by
    split at htup
    · split at htup
      · obtain ⟨⟨_, _⟩, htick, htup⟩ := Library.bind_ok_inv htup
        simp only [Std.uncurry_apply_pair] at htup
        cases Library.ok_inj htup
        have hr := (host_tick_timed htick).1
        exact h0Same.trans hr
      · split at htup
        · obtain ⟨⟨_, _⟩, htick, htup⟩ := Library.bind_ok_inv htup
          simp only [Std.uncurry_apply_pair] at htup
          cases Library.ok_inj htup
          have hr := (host_tick_timed htick).1
          exact h0Same.trans hr
        · cases Library.ok_inj htup; exact h0Same
    · cases Library.ok_inj htup; exact h0Same
  obtain ⟨h1, hpmtu, h⟩ := Library.bind_ok_inv h
  have h1Same : HostTimed now1 s.host h1 := by
    cases tup
    have hr := host_path_mtu_clock_timed hpmtu
    exact htupSame.trans hr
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
