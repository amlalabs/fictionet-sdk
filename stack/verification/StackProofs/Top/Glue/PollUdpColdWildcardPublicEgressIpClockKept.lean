import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressIpClock

/-! # The last IPv6 route through the small calls a receive makes

Each call keeps the static IPv6 routes, and keeps the last route used or
empties it. `PollEntryIpConfigClockLeaves` follows the same calls for the
clock. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- What native IP keeps about IPv6 routing, apart from the clock. -/
def route6Part (h : StackIpHost R MB) :=
  (h.routes6, h.routes6_len, h.last6, h.last6_until)

/-- From `kept`, the static routes are the same, and the last route is the same
or empty. -/
def Route6Kept (kept h : StackIpHost R MB) : Prop :=
  h.routes6 = kept.routes6 ∧ h.routes6_len = kept.routes6_len ∧
    ((h.last6, h.last6_until) = (kept.last6, kept.last6_until) ∨
      (h.last6, h.last6_until) = noLastRoute6)

theorem Route6Kept.refl (h : StackIpHost R MB) : Route6Kept h h := ⟨rfl, rfl, .inl rfl⟩

theorem Route6Kept.of_same {kept h h' : StackIpHost R MB} (same : route6Part h' = route6Part h)
    (earlier : Route6Kept kept h) : Route6Kept kept h' := by
  simp only [route6Part, Prod.mk.injEq] at same
  obtain ⟨routes, count, entry, until_⟩ := same
  unfold Route6Kept
  rw [routes, count, entry, until_]
  exact earlier

variable {kept : StackIpHost R MB}

theorem host_tick_route6Kept {h h' : StackIpHost R MB} {now t : U64}
    (ht : Host.tick (ipMem R MB) h now = ok (t, h')) (hcur : Route6Kept kept h) :
    Route6Kept kept h' := by
  unfold Host.tick at ht
  obtain ⟨now1, hct, ht⟩ := Library.bind_ok_inv ht
  split at ht <;> (cases (Library.ok_pair_inj ht).2; exact hcur)

theorem host_set_now_route6Kept {h h' : StackIpHost R MB} {now : U64}
    (hs : Host.set_now (ipMem R MB) h now = ok h') (hcur : Route6Kept kept h) :
    Route6Kept kept h' := by
  rw [IpLayerHost.set_now_route_cache_eq] at hs
  cases Library.ok_inj hs
  refine ⟨hcur.1, hcur.2.1, ?_⟩
  by_cases ended : h.last6_until ≤ now
  · exact .inr (by simp [ended, noLastRoute6])
  · simpa [ended] using hcur.2.2

theorem host_settle_owed_route6Kept
    {h h' : StackIpHost R MB} {now : U64}
    (hs : Host.settle_owed (ipMem R MB) h now = ok h')
    (hcur : Route6Kept kept h) :
    Route6Kept kept h' := by
  unfold Host.settle_owed at hs
  obtain ⟨⟨_, _⟩, -, hs⟩ := Library.bind_ok_inv hs
  simp only [Std.uncurry_apply_pair] at hs
  iterate 3 obtain ⟨_, -, hs⟩ := Library.bind_ok_inv hs
  obtain ⟨⟨_, _⟩, -, hs⟩ := Library.bind_ok_inv hs
  simp only [Std.uncurry_apply_pair] at hs
  split at hs
  · obtain ⟨⟨_, h1⟩, htick, hs⟩ := Library.bind_ok_inv hs
    cases Library.ok_inj hs
    exact (host_tick_route6Kept htick hcur)
  · cases Library.ok_inj hs; exact hcur


private theorem host_add6_keeps_routes {h h' : StackIpHost R MB} {cidr : Cidr6} {b : Bool}
    (ha : Host.add6 (ipMem R MB) h cidr = ok (b, h')) :
    h'.routes6 = h.routes6 ∧ h'.routes6_len = h.routes6_len := by
  rw [IpEffect.add6_eq] at ha
  obtain ⟨_, -, ha⟩ := Library.bind_ok_inv ha
  split at ha
  · obtain ⟨⟨_, _⟩, -, ha⟩ := Library.bind_ok_inv ha
    simp only [Std.uncurry_apply_pair] at ha
    split at ha
    · cases (Library.ok_pair_inj ha).2; exact ⟨rfl, rfl⟩
    · iterate 2 obtain ⟨_, -, ha⟩ := Library.bind_ok_inv ha
      cases (Library.ok_pair_inj ha).2; exact ⟨rfl, rfl⟩
  · cases (Library.ok_pair_inj ha).2; exact ⟨rfl, rfl⟩

private theorem host_hold6_keeps_routes {h h' : StackIpHost R MB} {dep : Bool}
    (hh : Host.hold6 (ipMem R MB) h dep = ok h') :
    h'.routes6 = h.routes6 ∧ h'.routes6_len = h.routes6_len := by
  have loop : ∀ (h : StackIpHost R MB) at_ res, Host.hold6_loop (ipMem R MB) h dep at_ = ok res →
      res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = h.routes6 ∧
        res.2.2.2.2.2.2.2.2.2.2.2.2.1 = h.routes6_len := by
    apply Host.hold6_loop.fixpoint_induct
      (motive := fun f => ∀ (h : StackIpHost R MB) at_ res, f h at_ = ok res →
        res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = h.routes6 ∧
          res.2.2.2.2.2.2.2.2.2.2.2.2.1 = h.routes6_len)
    · exact Loop.answers_admissible2 _
    · intro f ih h at_ res hl
      dsimp only at hl
      split at hl
      · iterate 2 obtain ⟨_, -, hl⟩ := Library.bind_ok_inv hl
        obtain ⟨h1, hh1, hl⟩ := Library.bind_ok_inv hl
        have same : h1.routes6 = h.routes6 ∧ h1.routes6_len = h.routes6_len := by
          split at hh1
          · obtain ⟨_, -, hh1⟩ := Library.bind_ok_inv hh1
            obtain ⟨⟨_, h2⟩, hadd, hh1⟩ := Library.bind_ok_inv hh1
            cases Library.ok_inj hh1
            exact host_add6_keeps_routes hadd
          · cases Library.ok_inj hh1; exact ⟨rfl, rfl⟩
        obtain ⟨at1, -, hl⟩ := Library.bind_ok_inv hl
        have rest := ih h1 at1 res hl
        exact ⟨rest.1.trans same.1, rest.2.trans same.2⟩
      · cases Library.ok_inj hl; exact ⟨rfl, rfl⟩
  unfold Host.hold6 at hh
  obtain ⟨res, hloop, hh⟩ := Library.bind_ok_inv hh
  cases Library.ok_inj hh
  exact loop _ _ _ hloop

private theorem host_revalidate_owed_keeps_route6 {h h' : StackIpHost R MB} {now : U64}
    {family : reasm.Version} (hr : Host.revalidate_owed (ipMem R MB) h now family = ok h') : route6Part h' = route6Part h := by
  unfold Host.revalidate_owed at hr
  obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨⟨_, _, _, _, _, _⟩, -, hr⟩ := Library.bind_ok_inv hr
  cases Library.ok_inj hr; rfl

/-- A change of the IPv6 addresses or router empties the entry. -/
theorem ip_apply6_route6Kept {ip ip' : StackDriven.IpState R MB} {now : U64}
    (ha : Ip.apply6 (ipMem R MB) ip now = ok ip') (hcur : Route6Kept kept ip.host) :
    Route6Kept kept ip'.host := by
  unfold Ip.apply6 at ha
  obtain ⟨h1, hh1, ha⟩ := Library.bind_ok_inv ha
  obtain ⟨h2, hh2, ha⟩ := Library.bind_ok_inv ha
  obtain ⟨_, -, ha⟩ := Library.bind_ok_inv ha
  obtain ⟨h3, hh3, ha⟩ := Library.bind_ok_inv ha
  obtain ⟨_, -, ha⟩ := Library.bind_ok_inv ha
  cases Library.ok_inj ha
  have r1 := host_hold6_keeps_routes hh1
  have r2 := host_hold6_keeps_routes hh2
  have emptied : Route6Kept kept
      { h2 with last6 := (0#u128, 0#u128, none), last6_until := core.num.U64.MAX } :=
    ⟨(r2.1.trans r1.1).trans hcur.1, (r2.2.trans r1.2).trans hcur.2.1, .inr rfl⟩
  split at hh3
  · have same := host_revalidate_owed_keeps_route6 hh3
    exact Route6Kept.of_same same emptied
  · cases Library.ok_inj hh3; exact emptied

theorem ip_lower_progress_keeps_route6 {s s' : StackDriven.IpState R MB}
    (h : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
      (ipMem R MB) s = ok s') : route6Part s'.host = route6Part s.host := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress at h
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  split at h
  · unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked at h
    cases Library.ok_inj h; rfl
  · cases Library.ok_inj h; rfl

theorem owed_only_keeps_route6
    {h h' : StackIpHost R MB} {x : Result (StackIpHost R MB)}
    (hf : x = Std.bind x (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))))
    (hx : x = ok h') : route6Part h' = route6Part h := by
  rw [hx, Std.bind_ok, ok.injEq] at hf
  have same := congrArg route6Part hf
  exact same

theorem paths_only_keeps_route6
    {h h' : StackIpHost R MB} {x : Result (StackIpHost R MB)}
    (hf : x = Std.bind x (fun r => ok (IpLayerTop.withPaths h (IpLayerTop.hostPaths r))))
    (hx : x = ok h') : route6Part h' = route6Part h := by
  rw [hx, Std.bind_ok, ok.injEq] at hf
  have same := congrArg route6Part hf
  exact same

theorem ip_refused_route6Kept
    {ip ip' : StackEffect.StackIp R MB} {now : U64} {why}
    (hr : (StackDriven.Prepare.ipTakes R MB).refused ip now why = ok ip')
    (hcur : Route6Kept kept ip.host) :
    Route6Kept kept ip'.host := by
  dsimp only [StackDriven.Prepare.ipTakes] at hr
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused at hr
  obtain ⟨o, -, hr⟩ := Library.bind_ok_inv hr
  cases o with
  | none => cases Library.ok_inj hr; exact hcur
  | some p =>
    rcases p with ⟨d, which⟩
    obtain ⟨⟨now1, h1⟩, htick, hr⟩ := Library.bind_ok_inv hr
    simp only [Std.uncurry_apply_pair] at hr
    have h1le := (host_tick_route6Kept htick hcur)
    iterate 2 obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
    split at hr
    · obtain ⟨h2, href, hr⟩ := Library.bind_ok_inv hr
      cases Library.ok_inj hr
      exact .of_same (owed_only_keeps_route6 (IpLayerTop.v6_refused_owed (ipMem R MB) h1 now1 d.link d.packet which) href) h1le
    · obtain ⟨h2, href, hr⟩ := Library.bind_ok_inv hr
      cases Library.ok_inj hr
      exact .of_same (owed_only_keeps_route6 (IpLayerTop.v4_refused_owed (ipMem R MB) h1 now1 d.link d.packet which) href) h1le

theorem ip_path_too_big_route6Kept
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {t : fictionet_interface_datagrams.TooBig}
    (hp : fictionet_layer_ip.Ip.path_too_big (ipMem R MB) ip now t = ok ip')
    (hcur : Route6Kept kept ip.host) :
    Route6Kept kept ip'.host := by
  unfold fictionet_layer_ip.Ip.path_too_big at hp
  obtain ⟨⟨now1, h1⟩, htick, hp⟩ := Library.bind_ok_inv hp
  simp only [Std.uncurry_apply_pair] at hp
  have h1le := (host_tick_route6Kept htick hcur)
  cases hdest : t.destination with
  | V4 d =>
    simp only [hdest] at hp
    obtain ⟨_, -, hp⟩ := Library.bind_ok_inv hp
    obtain ⟨h2, hlp, hp⟩ := Library.bind_ok_inv hp
    cases Library.ok_inj hp
    exact .of_same (paths_only_keeps_route6 (IpLayerTop.lower_path_paths_only (ipMem R MB) h1 _ t) hlp) h1le
  | V6 d =>
    simp only [hdest] at hp
    obtain ⟨_, -, hp⟩ := Library.bind_ok_inv hp
    split at hp
    · obtain ⟨_, -, hp⟩ := Library.bind_ok_inv hp
      obtain ⟨h2, htb, hp⟩ := Library.bind_ok_inv hp
      cases Library.ok_inj hp
      exact .of_same (paths_only_keeps_route6 (IpLayerTop.too_big6_paths_only (ipMem R MB) h1 now1 _ t.mtu) htb) h1le
    · cases Library.ok_inj hp; exact h1le

theorem ip_release_route6Kept
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {refused : Option (Option fictionet_layer_ip.Refused)}
    (hr : (StackDriven.Prepare.ipTakes R MB).HoldsInst.release ip now refused = ok ip')
    (hcur : Route6Kept kept ip.host) :
    Route6Kept kept ip'.host := by
  dsimp only [StackDriven.Prepare.ipTakes] at hr
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release at hr
  obtain ⟨h1, hh1, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
  cases Library.ok_inj hr
  split at hh1
  · obtain ⟨slot, -, hh1⟩ := Library.bind_ok_inv hh1
    obtain ⟨unit, -, hh1⟩ := Library.bind_ok_inv hh1
    cases refused with
    | none => cases Library.ok_inj hh1; exact hcur
    | some o =>
      cases o with
      | none => cases Library.ok_inj hh1; exact hcur
      | some which =>
        obtain ⟨⟨now1, h2⟩, htick, hh1⟩ := Library.bind_ok_inv hh1
        simp only [Std.uncurry_apply_pair] at hh1
        have h2le := (host_tick_route6Kept htick hcur)
        cases hver : slot.key.version with
        | V4 =>
          simp only [hver] at hh1
          exact .of_same (owed_only_keeps_route6 (IpLayerTop.v4_refused_owed (ipMem R MB) h2 now1 slot.cast unit which) hh1) h2le
        | V6 =>
          simp only [hver] at hh1
          exact .of_same (owed_only_keeps_route6 (IpLayerTop.v6_refused_owed (ipMem R MB) h2 now1 slot.cast unit which) hh1) h2le
  · cases Library.ok_inj hh1; exact hcur

theorem v4_timed_out_keeps_route6
    {h h' : StackIpHost R MB} {rsm} {at_ : Usize} {now : U64}
    (ht : fictionet_layer_ip.v4.timed_out (ipMem R MB) h rsm at_ now = ok h') : route6Part h' = route6Part h := by
  have hEq : fictionet_layer_ip.v4.timed_out (ipMem R MB) h rsm at_ now =
      Std.bind (fictionet_layer_ip.v4.timed_out (ipMem R MB) h rsm at_ now)
        (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))) := by
    unfold fictionet_layer_ip.v4.timed_out
    frame_steps closing (IpLayerTop.v4_send_owed _ _ _ _ _)
  exact owed_only_keeps_route6 hEq ht

theorem v6_timed_out_keeps_route6
    {h h' : StackIpHost R MB} {rsm} {at_ : Usize} {now : U64}
    (ht : fictionet_layer_ip.v6.timed_out (ipMem R MB) h rsm at_ now = ok h') : route6Part h' = route6Part h := by
  have hEq : fictionet_layer_ip.v6.timed_out (ipMem R MB) h rsm at_ now =
      Std.bind (fictionet_layer_ip.v6.timed_out (ipMem R MB) h rsm at_ now)
        (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))) := by
    unfold fictionet_layer_ip.v6.timed_out
    frame_steps closing (IpLayerTop.v6_report_owed _ _ _ _ _ _)
  exact owed_only_keeps_route6 hEq ht

theorem ip_end_slot_keeps_route6 {ip ip' : StackDriven.IpState R MB} {at_ : Usize} {now : U64}
    (ended : Ip.end_slot (ipMem R MB) ip at_ now = ok ip') : route6Part ip'.host = route6Part ip.host := by
  unfold Ip.end_slot at ended
  obtain ⟨_, _, ended⟩ := Library.bind_ok_inv ended
  obtain ⟨_, _, ended⟩ := Library.bind_ok_inv ended
  obtain ⟨slot, _, ended⟩ := Library.bind_ok_inv ended
  obtain ⟨_, _, ended⟩ := Library.bind_ok_inv ended
  obtain ⟨h1, reported, ended⟩ := Library.bind_ok_inv ended
  obtain ⟨_, _, ended⟩ := Library.bind_ok_inv ended
  cases Library.ok_inj ended
  split at reported
  · cases version : slot.key.version with
    | V4 =>
      rw [version] at reported
      have same := v4_timed_out_keeps_route6 reported
      exact same
    | V6 =>
      rw [version] at reported
      have same := v6_timed_out_keeps_route6 reported
      exact same
  · cases Library.ok_inj reported; rfl

theorem ip_expire_keeps_route6 {s s' : StackDriven.IpState R MB} {now : U64}
    (run : Ip.expire (ipMem R MB) s now = ok s') : route6Part s'.host = route6Part s.host := by
  have loop : ∀ (n1 : U64) (ip : StackDriven.IpState R MB) (at_ : Usize) res,
      Ip.expire_loop (ipMem R MB) ip n1 at_ = ok res → route6Part res.1 = route6Part ip.host := by
    intro n1
    apply Ip.expire_loop.fixpoint_induct (ipMem R MB) n1
      (motive := fun loop => ∀ ip at_ res, loop ip at_ = ok res → route6Part res.1 = route6Part ip.host)
    · exact Loop.answers_admissible2 _
    · intro loop ih ip at_ res run
      dsimp only at run
      split at run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨ip1, ended, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        refine (ih ip1 _ res run).trans ?_
        split at ended
        · exact ip_end_slot_keeps_route6 ended
        · cases Library.ok_inj ended; rfl
      · cases Library.ok_inj run; rfl
  unfold Ip.expire at run
  obtain ⟨n1, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨h0, t, t1, i, i1, i2, i3, i4, o, i5⟩, steps, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases Library.ok_inj run
  exact loop n1 s 0#usize _ steps

end StackGlue.Poll
