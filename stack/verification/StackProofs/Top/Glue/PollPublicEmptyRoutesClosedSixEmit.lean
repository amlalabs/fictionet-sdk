import StackProofs.Top.Glue.PollNativeSixFitOps

/-! # Non-arrival IP emit/transmit operation leaves for `SameSixFit` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

section NonArrivalSixFitEmit

theorem ip_set_acquiring4_keeps_six_fit {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {enabled : Bool}
    (h : Ip.set_acquiring4 (ipMem R MB) s enabled = ok s') : SameSixFit s.host s'.host := by
  unfold Ip.set_acquiring4 at h
  cases enabled <;> (cases Library.ok_inj h; exact SameSixFit.refl _)

theorem ip_emit_keeps_six_fit {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {now : U64} {out out' : Slice U8}
    (h : (ipTakes R MB).LayerInst.emit s now out = ok (s', out')) : SameSixFit s.host s'.host := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit (ipMem R MB) s now out = ok (s', out') at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit at h
  obtain ⟨⟨_, h1⟩, htick, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  pop2 h
  cases (Library.ok_pair_inj h).1
  have hT := host_tick_keeps_six_fit htick
  exact ⟨hT.1, hT.2.1, hT.2.2⟩

theorem ip_unsent_keeps_six_fit {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {now : U64} {why : fictionet_interface_datagrams.SendRefusal}
    (h : (ipTakes R MB).LayerInst.unsent s now why = ok s') : SameSixFit s.host s'.host := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent (ipMem R MB) s now why = ok s' at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent at h
  pop h; cases Library.ok_inj h; exact SameSixFit.refl _

theorem ip_want_keeps_six_fit {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {now : U64}
    {rq : fictionet_interface_datagrams.IpSend U32 Unit}
    (h : (ipTakes R MB).LayerInst.want s now rq = ok s') : SameSixFit s.host s'.host := by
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
        rw [hdst] at h; pop h; pop h
        obtain ⟨o, -, h⟩ := Library.bind_ok_inv h
        obtain ⟨⟨c, _, _⟩, hc, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        have hCfgEq : c = s.host.config := by
          cases o with
          | none => exact (Prod.mk.inj (Library.ok_inj hc)).1.symm
          | some _ =>
            pop hc
            obtain ⟨⟨c1, _⟩, hc1, hc⟩ := Library.bind_ok_inv hc
            simp only [Std.uncurry_apply_pair] at hc
            have hC1 : c1 = s.host.config := by
              split at hc1
              · split at hc1
                · pop hc1; pop hc1; pop hc1; pop hc1; pop hc1; pop hc1
                  exact (Library.ok_pair_inj hc1).1.symm
                · exact (Library.ok_pair_inj hc1).1.symm
              · exact (Library.ok_pair_inj hc1).1.symm
            split at hc
            · pop hc; exact (Prod.mk.inj (Library.ok_inj hc)).1.symm.trans hC1
            · pop hc; exact (Prod.mk.inj (Library.ok_inj hc)).1.symm.trans hC1
        subst hCfgEq
        split at h
        · cases Library.ok_inj h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · pop h; split at h
          · pop h; cases Library.ok_inj h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          · cases Library.ok_inj h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | V6 _ =>
        rw [hdst] at h; pop h
        split at h
        · pop h; cases Library.ok_inj h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · cases Library.ok_inj h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | V6 _ =>
      rw [hsrc] at h; pop h
      split at h
      · pop h; cases Library.ok_inj h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · cases Library.ok_inj h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases Library.ok_inj h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem ip_wrap_keeps_six_fit {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {now : U64}
    {rq : fictionet_interface_datagrams.IpSend U32 Unit} {out out' : Slice U8}
    (h : (ipTakes R MB).LayerInst.wrap s now rq out = ok (s', out')) : SameSixFit s.host s'.host := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap (ipMem R MB) s now rq out = ok (s', out') at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap at h
  pop h; pop h
  obtain ⟨⟨c, hops⟩, hc, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  have hCfgEq : c = s.host.config := by
    cases hhl : rq.hop_limit with
    | none => rw [hhl] at hc; exact (Library.ok_pair_inj hc).1.symm
    | some _ => rw [hhl] at hc; exact (Library.ok_pair_inj hc).1.symm
  subst hCfgEq
  cases hsrc : rq.source with
  | V4 _ =>
    rw [hsrc] at h
    cases hdst : rq.destination with
    | V6 _ => rw [hdst] at h; cases (Library.ok_pair_inj h).1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | V4 _ =>
      rw [hdst] at h; pop h; pop h
      obtain ⟨h1, hh1, h⟩ := Library.bind_ok_inv h
      have h1Same : SameSixFit s.host h1 := by
        split at hh1
        · unfold Host.cache_hop4 at hh1
          pop2 hh1; pop hh1; pop hh1
          split at hh1
          · pop hh1; cases Library.ok_inj hh1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          · cases Library.ok_inj hh1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · cases Library.ok_inj hh1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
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
    | V4 _ => rw [hdst] at h; cases (Library.ok_pair_inj h).1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | V6 _ =>
      rw [hdst] at h
      obtain ⟨h1, hh1, h⟩ := Library.bind_ok_inv h
      have h1Same : SameSixFit s.host h1 := by
        split at hh1
        · have hT := host_set_now_keeps_six_fit hh1; exact ⟨hT.1, hT.2.1, hT.2.2⟩
        · cases Library.ok_inj hh1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨⟨h2, _⟩, hw6, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      cases (Library.ok_pair_inj h).1
      unfold wrap6 at hw6
      pop hw6; pop hw6; pop hw6; pop2 hw6
      cases (Library.ok_pair_inj hw6).1
      exact h1Same

theorem ip_prepare_keeps_six_fit {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {now : U64}
    {o : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (h : (ipTakes R MB).LayerInst.prepare s now = ok (o, s')) : SameSixFit s.host s'.host := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare (ipMem R MB) s now = ok (o, s') at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare at h
  pop h; pop h; pop h
  obtain ⟨h0, hh0, h⟩ := Library.bind_ok_inv h
  have h0Same : SameSixFit s.host h0 := by
    split at hh0
    · have hT := host_set_now_keeps_six_fit hh0; exact ⟨hT.1, hT.2.1, hT.2.2⟩
    · cases Library.ok_inj hh0; exact SameSixFit.refl _
  obtain ⟨tup, htup, h⟩ := Library.bind_ok_inv h
  have htupSame :
      let (c, _, _, _, _, _, _, _, l1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, len4, len6, groups4, groups6, _, _, _, _, _, _, _, c1, _, _, p3, p4) := tup
      c1.len = s.host.six.len ∧ (p3, p4) = tableLimits s.host ∧ c.mtu = s.host.config.mtu ∧
        (groups4, len4, groups6, len6, c.any_ip) = programSet s.host ∧ l1 = s.host.limit4 := by
    split at htup
    · split at htup
      · obtain ⟨⟨_, h1⟩, htick, htup⟩ := Library.bind_ok_inv htup
        simp only [Std.uncurry_apply_pair] at htup
        cases Library.ok_inj htup
        exact h0Same.trans (host_tick_keeps_six_fit htick)
      · split at htup
        · obtain ⟨⟨_, h1⟩, htick, htup⟩ := Library.bind_ok_inv htup
          simp only [Std.uncurry_apply_pair] at htup
          cases Library.ok_inj htup
          exact h0Same.trans (host_tick_keeps_six_fit htick)
        · cases Library.ok_inj htup; exact h0Same
    · cases Library.ok_inj htup; exact h0Same
  rcases tup with ⟨c, t, i2, t1, i3, p, t2, l, l1, i4, p1, i5, i6, i7, i8, i9, t3, t4, i10,
    i11, i12, i13, b, i14, i15, i16, a, a1, t5, p2, b1, b2, i17, i18, i19, c1, a2, t6, p3, p4⟩
  obtain ⟨h1, hpmtu, h⟩ := Library.bind_ok_inv h
  have h1Same : SameSixFit s.host h1 :=
    ⟨(host_path_mtu_clock_keeps_six_fit hpmtu).1.trans htupSame.1,
     (host_path_mtu_clock_keeps_six_fit hpmtu).2.1.trans htupSame.2.1,
     (host_path_mtu_clock_keeps_six_fit hpmtu).2.2.1.trans htupSame.2.2.1,
     (host_path_mtu_clock_keeps_six_fit hpmtu).2.2.2.1.trans htupSame.2.2.2.1,
     (host_path_mtu_clock_keeps_six_fit hpmtu).2.2.2.2.trans htupSame.2.2.2.2⟩
  obtain ⟨h2, hsettle, h⟩ := Library.bind_ok_inv h
  have h2Same : SameSixFit s.host h2 := by
    split at hsettle
    · exact h1Same.trans (host_settle_owed_keeps_six_fit hsettle)
    · cases Library.ok_inj hsettle; exact h1Same
  obtain ⟨s1, hexp, h⟩ := Library.bind_ok_inv h
  have hs1Same : SameSixFit s.host s1.host := by
    split at hexp
    · pop hexp; pop hexp
      split at hexp
      · exact h2Same.trans (ip_expire_keeps_six_fit hexp)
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
      dsimp only at h; pop h
      split at h
      · cases retry with
        | At _ =>
          dsimp only at h
          split at h
          · obtain ⟨s2, hunb, h⟩ := Library.bind_ok_inv h
            cases (Library.ok_pair_inj h).2
            exact hs1Same.trans (ip_unblocked_keeps_six_fit hunb)
          · cases (Library.ok_pair_inj h).2; exact hs1Same
        | OnLowerProgress => cases (Library.ok_pair_inj h).2; exact hs1Same
      · obtain ⟨s2, hunb, h⟩ := Library.bind_ok_inv h
        cases (Library.ok_pair_inj h).2
        exact hs1Same.trans (ip_unblocked_keeps_six_fit hunb)

theorem ip_path_too_big_keeps_six_fit {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {t : fictionet_interface_datagrams.TooBig}
    (hp : Ip.path_too_big (ipMem R MB) ip now t = ok ip') : SameSixFit ip.host ip'.host := by
  unfold Ip.path_too_big at hp
  obtain ⟨⟨now1, h1⟩, htick, hp⟩ := Library.bind_ok_inv hp
  simp only [Std.uncurry_apply_pair] at hp
  have h1Same := host_tick_keeps_six_fit htick
  cases hdest : t.destination with
  | V4 d =>
    simp only [hdest] at hp; pop hp
    obtain ⟨h2, hlp, hp⟩ := Library.bind_ok_inv hp
    cases Library.ok_inj hp
    exact h1Same.trans (paths_only_keeps_six_fit (IpLayerTop.lower_path_paths_only (ipMem R MB) h1 _ t) hlp)
  | V6 d =>
    simp only [hdest] at hp; pop hp
    split at hp
    · pop hp
      obtain ⟨h2, htb, hp⟩ := Library.bind_ok_inv hp
      cases Library.ok_inj hp
      exact h1Same.trans (paths_only_keeps_six_fit (IpLayerTop.too_big6_paths_only (ipMem R MB) h1 now1 _ t.mtu) htb)
    · cases Library.ok_inj hp; exact h1Same

theorem ip_refused_keeps_six_room {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64} {why}
    (hr : (ipTakes R MB).refused ip now why = ok ip') : SameSixRoom ip.host ip'.host := by
  dsimp only [ipTakes] at hr
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused at hr
  obtain ⟨o, -, hr⟩ := Library.bind_ok_inv hr
  cases o with
  | none => cases Library.ok_inj hr; exact SameSixRoom.refl _
  | some p =>
    rcases p with ⟨d, which⟩
    obtain ⟨⟨now1, h1⟩, htick, hr⟩ := Library.bind_ok_inv hr
    simp only [Std.uncurry_apply_pair] at hr
    have h1Same := host_tick_keeps_six_fit htick
    pop hr; pop hr
    split at hr
    · obtain ⟨h2, href, hr⟩ := Library.bind_ok_inv hr
      cases Library.ok_inj hr
      exact h1Same.room.trans (owed_only_keeps_six_room (IpLayerTop.v6_refused_owed (ipMem R MB) h1 now1 d.link d.packet which) href)
    · obtain ⟨h2, href, hr⟩ := Library.bind_ok_inv hr
      cases Library.ok_inj hr
      exact h1Same.room.trans (owed_only_keeps_six_room (IpLayerTop.v4_refused_owed (ipMem R MB) h1 now1 d.link d.packet which) href)

theorem ip_release_keeps_six_room {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {refused : Option (Option Refused)}
    (hr : (ipTakes R MB).HoldsInst.release ip now refused = ok ip') : SameSixRoom ip.host ip'.host := by
  dsimp only [ipTakes] at hr
  unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release at hr
  obtain ⟨h1, hh1, hr⟩ := Library.bind_ok_inv hr
  pop hr; cases Library.ok_inj hr
  split at hh1
  · obtain ⟨slot, -, hh1⟩ := Library.bind_ok_inv hh1
    obtain ⟨unit, -, hh1⟩ := Library.bind_ok_inv hh1
    cases refused with
    | none => cases Library.ok_inj hh1; exact SameSixRoom.refl _
    | some o =>
      cases o with
      | none => cases Library.ok_inj hh1; exact SameSixRoom.refl _
      | some which =>
        obtain ⟨⟨now1, h2⟩, htick, hh1⟩ := Library.bind_ok_inv hh1
        simp only [Std.uncurry_apply_pair] at hh1
        have h2Same := host_tick_keeps_six_fit htick
        cases hver : slot.key.version with
        | V4 =>
          simp only [hver] at hh1
          exact h2Same.room.trans (owed_only_keeps_six_room (IpLayerTop.v4_refused_owed (ipMem R MB) h2 now1 slot.cast unit which) hh1)
        | V6 =>
          simp only [hver] at hh1
          exact h2Same.room.trans (owed_only_keeps_six_room (IpLayerTop.v6_refused_owed (ipMem R MB) h2 now1 slot.cast unit which) hh1)
  · cases Library.ok_inj hh1; exact SameSixRoom.refl _


end NonArrivalSixFitEmit

#print axioms ip_apply6_keeps_six_fit
#print axioms ip_expire_keeps_six_fit
#print axioms ip_prepare_keeps_six_fit
#print axioms ip_wrap_keeps_six_fit
#print axioms ip_want_keeps_six_fit
#print axioms ip_path_too_big_keeps_six_fit
#print axioms ip_refused_keeps_six_room
#print axioms ip_release_keeps_six_room

end StackGlue.Poll
