import StackProofs.Top.Glue.PollNativeEmptyRoutesInductiveOps

/-! # Native route-count preservation for IP layer operations

Proves unconditional `SameRouteLens` preservation across `unblocked`,
`lower_progress`, `deferred`, `set_acquiring4`, `emit`, `unsent`, `want`, `wrap`,
`prepare`, `path_too_big`, `refused`, and `release`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

section LayerOperationRouteLens

theorem ip_unblocked_keeps_route_lens {R MB : Usize}
    {s s' : StackEffect.StackIp R MB}
    (h : (ipTakes R MB).LayerInst.unblocked s = ok s') : SameRouteLens s.host s'.host := by
  have hHost := ip_unblocked_keeps_now h
  rw [hHost]
  exact SameRouteLens.refl _

theorem ip_lower_progress_keeps_route_lens {R MB : Usize}
    {s s' : StackEffect.StackIp R MB}
    (h : (ipTakes R MB).LayerInst.lower_progress s = ok s') : SameRouteLens s.host s'.host := by
  unfold ipTakes at h
  dsimp only at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress at h
  pop2 h
  split at h
  · unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked at h
    cases Library.ok_inj h; exact SameRouteLens.refl _
  · cases Library.ok_inj h; exact SameRouteLens.refl _

theorem ip_deferred_keeps_route_lens {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {now : U64}
    (h : (ipTakes R MB).LayerInst.deferred s now = ok s') : SameRouteLens s.host s'.host := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred (ipMem R MB) s now = ok s' at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred at h
  pop h
  split at h <;> (cases Library.ok_inj h; exact SameRouteLens.refl _)

theorem ip_set_acquiring4_keeps_route_lens {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {enabled : Bool}
    (h : Ip.set_acquiring4 (ipMem R MB) s enabled = ok s') : SameRouteLens s.host s'.host := by
  unfold Ip.set_acquiring4 at h
  cases enabled <;> (cases Library.ok_inj h; exact SameRouteLens.refl _)

theorem ip_emit_keeps_route_lens {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {now : U64} {out out' : Slice U8}
    (h : (ipTakes R MB).LayerInst.emit s now out = ok (s', out')) : SameRouteLens s.host s'.host := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit (ipMem R MB) s now out = ok (s', out') at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit at h
  obtain ⟨⟨_, h1⟩, htick, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  pop2 h
  cases (Library.ok_pair_inj h).1
  have hT := host_tick_keeps_route_lens htick
  exact ⟨hT.1, hT.2⟩

theorem ip_unsent_keeps_route_lens {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {now : U64} {why : fictionet_interface_datagrams.SendRefusal}
    (h : (ipTakes R MB).LayerInst.unsent s now why = ok s') : SameRouteLens s.host s'.host := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent (ipMem R MB) s now why = ok s' at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent at h
  pop h
  cases Library.ok_inj h
  exact SameRouteLens.refl _

theorem ip_want_keeps_route_lens {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {now : U64}
    {rq : fictionet_interface_datagrams.IpSend U32 Unit}
    (h : (ipTakes R MB).LayerInst.want s now rq = ok s') : SameRouteLens s.host s'.host := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want (ipMem R MB) s now rq = ok s' at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want at h
  pop h; pop h; pop h
  split at h
  · pop h
    cases hsrc : rq.source with
    | V4 _ =>
      rw [hsrc] at h
      cases hdst : rq.destination with
      | V4 _ =>
        rw [hdst] at h; pop h; pop h; pop h
        obtain ⟨⟨_, _, _⟩, -, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        split at h
        · cases Library.ok_inj h; exact SameRouteLens.refl _
        · pop h; split at h
          · pop h; cases Library.ok_inj h; exact SameRouteLens.refl _
          · cases Library.ok_inj h; exact SameRouteLens.refl _
      | V6 _ =>
        rw [hdst] at h; pop h
        split at h
        · pop h; cases Library.ok_inj h; exact SameRouteLens.refl _
        · cases Library.ok_inj h; exact SameRouteLens.refl _
    | V6 _ =>
      rw [hsrc] at h; pop h
      split at h
      · pop h; cases Library.ok_inj h; exact SameRouteLens.refl _
      · cases Library.ok_inj h; exact SameRouteLens.refl _
  · cases Library.ok_inj h; exact SameRouteLens.refl _

theorem ip_wrap_keeps_route_lens {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {now : U64}
    {rq : fictionet_interface_datagrams.IpSend U32 Unit} {out out' : Slice U8}
    (h : (ipTakes R MB).LayerInst.wrap s now rq out = ok (s', out')) : SameRouteLens s.host s'.host := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap (ipMem R MB) s now rq out = ok (s', out') at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap at h
  pop h; pop h; pop2 h
  cases hsrc : rq.source with
  | V4 _ =>
    rw [hsrc] at h
    cases hdst : rq.destination with
    | V6 _ => rw [hdst] at h; cases (Library.ok_pair_inj h).1; exact SameRouteLens.refl _
    | V4 _ =>
      rw [hdst] at h; pop h; pop h
      obtain ⟨h1, hh1, h⟩ := Library.bind_ok_inv h
      have h1Same : SameRouteLens s.host h1 := by
        split at hh1
        · unfold Host.cache_hop4 at hh1
          pop2 hh1; pop hh1; pop hh1
          split at hh1
          · pop hh1; cases Library.ok_inj hh1; exact SameRouteLens.refl _
          · cases Library.ok_inj hh1; exact SameRouteLens.refl _
        · cases Library.ok_inj hh1; exact SameRouteLens.refl _
      obtain ⟨df, -, h⟩ := Library.bind_ok_inv h
      cases df with
      | Set => pop2 h; cases (Library.ok_pair_inj h).1; exact h1Same
      | Clear =>
        pop h
        obtain ⟨⟨oid, _⟩, -, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        cases oid with
        | none =>
          pop h; split at h
          · cases (Library.ok_pair_inj h).1; exact h1Same
          · pop h; cases (Library.ok_pair_inj h).1; exact h1Same
        | some _ => pop2 h; cases (Library.ok_pair_inj h).1; exact h1Same
  | V6 _ =>
    rw [hsrc] at h
    cases hdst : rq.destination with
    | V4 _ => rw [hdst] at h; cases (Library.ok_pair_inj h).1; exact SameRouteLens.refl _
    | V6 _ =>
      rw [hdst] at h
      obtain ⟨h1, hh1, h⟩ := Library.bind_ok_inv h
      have h1Same : SameRouteLens s.host h1 := by
        split at hh1
        · have hT := host_set_now_keeps_route_lens hh1
          exact ⟨hT.1, hT.2⟩
        · cases Library.ok_inj hh1; exact SameRouteLens.refl _
      obtain ⟨⟨h2, _⟩, hw6, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      cases (Library.ok_pair_inj h).1
      unfold wrap6 at hw6
      pop hw6; pop hw6; pop hw6; pop2 hw6
      cases (Library.ok_pair_inj hw6).1
      exact h1Same

theorem ip_prepare_keeps_route_lens {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {now : U64}
    {o : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (h : (ipTakes R MB).LayerInst.prepare s now = ok (o, s')) : SameRouteLens s.host s'.host := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare (ipMem R MB) s now = ok (o, s') at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare at h
  pop h; pop h; pop h
  obtain ⟨h0, hh0, h⟩ := Library.bind_ok_inv h
  have h0Same : SameRouteLens s.host h0 := by
    split at hh0
    · have hT := host_set_now_keeps_route_lens hh0
      exact ⟨hT.1, hT.2⟩
    · cases Library.ok_inj hh0; exact SameRouteLens.refl _
  obtain ⟨tup, htup, h⟩ := Library.bind_ok_inv h
  have htupSame : tup.2.2.2.2.2.2.2.2.2.2.2.1 = s.host.routes4_len ∧
      tup.2.2.2.2.2.2.2.2.2.2.2.2.1 = s.host.routes6_len := by
    split at htup
    · split at htup
      · obtain ⟨⟨_, h1⟩, htick, htup⟩ := Library.bind_ok_inv htup
        simp only [Std.uncurry_apply_pair] at htup
        cases Library.ok_inj htup
        exact h0Same.trans (host_tick_keeps_route_lens htick)
      · split at htup
        · obtain ⟨⟨_, h1⟩, htick, htup⟩ := Library.bind_ok_inv htup
          simp only [Std.uncurry_apply_pair] at htup
          cases Library.ok_inj htup
          exact h0Same.trans (host_tick_keeps_route_lens htick)
        · cases Library.ok_inj htup; exact h0Same
    · cases Library.ok_inj htup; exact h0Same
  obtain ⟨h1, hpmtu, h⟩ := Library.bind_ok_inv h
  have h1Same : SameRouteLens s.host h1 :=
    ⟨(host_path_mtu_clock_keeps_route_lens hpmtu).1.trans htupSame.1,
     (host_path_mtu_clock_keeps_route_lens hpmtu).2.trans htupSame.2⟩
  obtain ⟨h2, hsettle, h⟩ := Library.bind_ok_inv h
  have h2Same : SameRouteLens s.host h2 := by
    split at hsettle
    · exact h1Same.trans (host_settle_owed_keeps_route_lens hsettle)
    · cases Library.ok_inj hsettle; exact h1Same
  obtain ⟨s1, hexp, h⟩ := Library.bind_ok_inv h
  have hs1Same : SameRouteLens s.host s1.host := by
    split at hexp
    · pop hexp; pop hexp
      split at hexp
      · exact h2Same.trans (ip_expire_keeps_route_lens hexp)
      · cases Library.ok_inj hexp; exact h2Same
    · cases Library.ok_inj hexp; exact h2Same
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
          · obtain ⟨s2, hunb, h⟩ := Library.bind_ok_inv h
            cases (Library.ok_pair_inj h).2
            exact hs1Same.trans (ip_unblocked_keeps_route_lens hunb)
          · cases (Library.ok_pair_inj h).2; exact hs1Same
        | OnLowerProgress => cases (Library.ok_pair_inj h).2; exact hs1Same
      · obtain ⟨s2, hunb, h⟩ := Library.bind_ok_inv h
        cases (Library.ok_pair_inj h).2
        exact hs1Same.trans (ip_unblocked_keeps_route_lens hunb)

theorem ip_path_too_big_keeps_route_lens {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {t : fictionet_interface_datagrams.TooBig}
    (hp : Ip.path_too_big (ipMem R MB) ip now t = ok ip') : SameRouteLens ip.host ip'.host := by
  unfold Ip.path_too_big at hp
  obtain ⟨⟨now1, h1⟩, htick, hp⟩ := Library.bind_ok_inv hp
  simp only [Std.uncurry_apply_pair] at hp
  have h1Same := host_tick_keeps_route_lens htick
  cases hdest : t.destination with
  | V4 d =>
    simp only [hdest] at hp
    pop hp
    obtain ⟨h2, hlp, hp⟩ := Library.bind_ok_inv hp
    cases Library.ok_inj hp
    exact h1Same.trans (paths_only_keeps_route_lens (IpLayerTop.lower_path_paths_only (ipMem R MB) h1 _ t) hlp)
  | V6 d =>
    simp only [hdest] at hp
    pop hp
    split at hp
    · pop hp
      obtain ⟨h2, htb, hp⟩ := Library.bind_ok_inv hp
      cases Library.ok_inj hp
      exact h1Same.trans (paths_only_keeps_route_lens (IpLayerTop.too_big6_paths_only (ipMem R MB) h1 now1 _ t.mtu) htb)
    · cases Library.ok_inj hp; exact h1Same

theorem ip_refused_keeps_route_lens {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64} {why}
    (hr : (ipTakes R MB).refused ip now why = ok ip') : SameRouteLens ip.host ip'.host := by
  dsimp only [ipTakes] at hr
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused at hr
  obtain ⟨o, -, hr⟩ := Library.bind_ok_inv hr
  cases o with
  | none => cases Library.ok_inj hr; exact SameRouteLens.refl _
  | some p =>
    rcases p with ⟨d, which⟩
    obtain ⟨⟨now1, h1⟩, htick, hr⟩ := Library.bind_ok_inv hr
    simp only [Std.uncurry_apply_pair] at hr
    have h1Same := host_tick_keeps_route_lens htick
    pop hr; pop hr
    split at hr
    · obtain ⟨h2, href, hr⟩ := Library.bind_ok_inv hr
      cases Library.ok_inj hr
      exact h1Same.trans (owed_only_keeps_route_lens (IpLayerTop.v6_refused_owed (ipMem R MB) h1 now1 d.link d.packet which) href)
    · obtain ⟨h2, href, hr⟩ := Library.bind_ok_inv hr
      cases Library.ok_inj hr
      exact h1Same.trans (owed_only_keeps_route_lens (IpLayerTop.v4_refused_owed (ipMem R MB) h1 now1 d.link d.packet which) href)

theorem ip_release_keeps_route_lens {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {refused : Option (Option Refused)}
    (hr : (ipTakes R MB).HoldsInst.release ip now refused = ok ip') : SameRouteLens ip.host ip'.host := by
  dsimp only [ipTakes] at hr
  unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release at hr
  obtain ⟨h1, hh1, hr⟩ := Library.bind_ok_inv hr
  pop hr
  cases Library.ok_inj hr
  split at hh1
  · obtain ⟨slot, -, hh1⟩ := Library.bind_ok_inv hh1
    obtain ⟨unit, -, hh1⟩ := Library.bind_ok_inv hh1
    cases refused with
    | none => cases Library.ok_inj hh1; exact SameRouteLens.refl _
    | some o =>
      cases o with
      | none => cases Library.ok_inj hh1; exact SameRouteLens.refl _
      | some which =>
        obtain ⟨⟨now1, h2⟩, htick, hh1⟩ := Library.bind_ok_inv hh1
        simp only [Std.uncurry_apply_pair] at hh1
        have h2Same := host_tick_keeps_route_lens htick
        cases hver : slot.key.version with
        | V4 =>
          simp only [hver] at hh1
          exact h2Same.trans (owed_only_keeps_route_lens (IpLayerTop.v4_refused_owed (ipMem R MB) h2 now1 slot.cast unit which) hh1)
        | V6 =>
          simp only [hver] at hh1
          exact h2Same.trans (owed_only_keeps_route_lens (IpLayerTop.v6_refused_owed (ipMem R MB) h2 now1 slot.cast unit which) hh1)
  · cases Library.ok_inj hh1; exact SameRouteLens.refl _

end LayerOperationRouteLens

#print axioms ip_unblocked_keeps_route_lens
#print axioms ip_lower_progress_keeps_route_lens
#print axioms ip_deferred_keeps_route_lens
#print axioms ip_set_acquiring4_keeps_route_lens
#print axioms ip_emit_keeps_route_lens
#print axioms ip_unsent_keeps_route_lens
#print axioms ip_want_keeps_route_lens
#print axioms ip_wrap_keeps_route_lens
#print axioms ip_prepare_keeps_route_lens
#print axioms ip_path_too_big_keeps_route_lens
#print axioms ip_refused_keeps_route_lens
#print axioms ip_release_keeps_route_lens

end StackGlue.Poll
