import StackProofs.Top.Glue.PollPublicReassemblyTimeoutReachedArrive

/-! # The IP calls that write no identification, but for an arrival and `prepare` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

theorem ip_deferred_timed {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {now : U64}
    (h : (ipTakes R MB).LayerInst.deferred s now = ok s') : IpTimed now s s' := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred (ipMem R MB) s now = ok s' at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred at h
  pop h
  split at h <;> (cases Library.ok_inj h; exact .of_host (HostTimed.refl _) rfl)

theorem ip_deferred_for_timed {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {now : U64} {retry : layer.Retry}
    (h : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
      (ipMem R MB) s now retry = ok s') : IpTimed now s s' := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for at h
  obtain ⟨s1, hdef, h⟩ := Library.bind_ok_inv h
  have h1 := ip_deferred_timed (by exact hdef)
  obtain ⟨o, -, h⟩ := Library.bind_ok_inv h
  cases o <;> (cases Library.ok_inj h; exact .trans h1 (.of_host (HostTimed.refl _) rfl))

theorem ip_set_acquiring4_timed {R MB : Usize} {now : U64}
    {s s' : StackEffect.StackIp R MB} {enabled : Bool}
    (h : Ip.set_acquiring4 (ipMem R MB) s enabled = ok s') : IpTimed now s s' := by
  unfold Ip.set_acquiring4 at h
  cases enabled <;> (cases Library.ok_inj h; exact .of_host (HostTimed.refl _) rfl)

theorem ip_emit_timed {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {now : U64} {out out' : Slice U8}
    (h : (ipTakes R MB).LayerInst.emit s now out = ok (s', out')) : IpTimed now s s' := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit (ipMem R MB) s now out = ok (s', out') at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit at h
  obtain ⟨⟨_, _⟩, htick, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  pop2 h
  cases (Library.ok_pair_inj h).1
  exact .of_host (host_tick_timed htick).1 rfl

theorem ip_unsent_timed {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {now : U64} {why : fictionet_interface_datagrams.SendRefusal}
    (h : (ipTakes R MB).LayerInst.unsent s now why = ok s') : IpTimed now s s' := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent (ipMem R MB) s now why = ok s' at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent at h
  pop h
  cases Library.ok_inj h
  exact .of_host (HostTimed.refl _) rfl

theorem ip_want_timed {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {now : U64}
    {rq : fictionet_interface_datagrams.IpSend U32 Unit}
    (h : (ipTakes R MB).LayerInst.want s now rq = ok s') : IpTimed now s s' := by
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
        obtain ⟨⟨c, _, _⟩, pick, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        obtain rfl : c = s.host.config := by
          split at pick
          · cases Library.ok_inj pick; rfl
          · pop pick
            obtain ⟨⟨_, _⟩, inner, pick⟩ := Library.bind_ok_inv pick
            simp only [Std.uncurry_apply_pair] at pick
            pop pick
            cases Library.ok_inj pick
            split at inner
            · split at inner
              · iterate 6 pop inner
                cases (Library.ok_pair_inj inner).1; rfl
              · cases (Library.ok_pair_inj inner).1; rfl
            · cases (Library.ok_pair_inj inner).1; rfl
        split at h
        · cases Library.ok_inj h; exact .of_host (HostTimed.refl _) rfl
        · pop h; split at h
          · pop h; cases Library.ok_inj h; exact .of_host (HostTimed.refl _) rfl
          · cases Library.ok_inj h; exact .of_host (HostTimed.refl _) rfl
      | V6 _ =>
        rw [hdst] at h; pop h
        split at h
        · pop h; cases Library.ok_inj h; exact .of_host (HostTimed.refl _) rfl
        · cases Library.ok_inj h; exact .of_host (HostTimed.refl _) rfl
    | V6 _ =>
      rw [hsrc] at h; pop h
      split at h
      · pop h; cases Library.ok_inj h; exact .of_host (HostTimed.refl _) rfl
      · cases Library.ok_inj h; exact .of_host (HostTimed.refl _) rfl
  · cases Library.ok_inj h; exact .of_host (HostTimed.refl _) rfl

theorem ip_path_too_big_timed {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {t : fictionet_interface_datagrams.TooBig}
    (hp : Ip.path_too_big (ipMem R MB) ip now t = ok ip') :
    IpTimed now ip ip' := by
  unfold Ip.path_too_big at hp
  obtain ⟨⟨now1, h1⟩, htick, hp⟩ := Library.bind_ok_inv hp
  simp only [Std.uncurry_apply_pair] at hp
  cases hdest : t.destination with
  | V4 _ =>
    simp only [hdest] at hp
    pop hp
    obtain ⟨_, hlp, hp⟩ := Library.bind_ok_inv hp
    cases Library.ok_inj hp
    exact .of_host (host_tick_then htick (paths_only_kept (IpLayerTop.lower_path_paths_only (ipMem R MB) h1 _ t) hlp).timed) rfl
  | V6 _ =>
    simp only [hdest] at hp
    pop hp
    split at hp
    · pop hp
      obtain ⟨_, htb, hp⟩ := Library.bind_ok_inv hp
      cases Library.ok_inj hp
      exact .of_host (host_tick_then htick (paths_only_kept (IpLayerTop.too_big6_paths_only (ipMem R MB) h1 now1 _ t.mtu) htb).timed) rfl
    · cases Library.ok_inj hp; exact .of_host (host_tick_timed htick).1 rfl

theorem ip_refused_timed {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64} {why}
    (hr : (ipTakes R MB).refused ip now why = ok ip') :
    IpTimed now ip ip' := by
  dsimp only [ipTakes] at hr
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused at hr
  obtain ⟨o, -, hr⟩ := Library.bind_ok_inv hr
  cases o with
  | none => cases Library.ok_inj hr; exact .of_host (HostTimed.refl _) rfl
  | some p =>
    rcases p with ⟨d, which⟩
    obtain ⟨⟨now1, h1⟩, htick, hr⟩ := Library.bind_ok_inv hr
    simp only [Std.uncurry_apply_pair] at hr
    pop hr; pop hr
    split at hr
    · obtain ⟨_, href, hr⟩ := Library.bind_ok_inv hr
      cases Library.ok_inj hr
      exact .of_host (host_tick_then htick (owed_only_kept (IpLayerTop.v6_refused_owed (ipMem R MB) h1 now1 d.link d.packet which) href).timed) rfl
    · obtain ⟨_, href, hr⟩ := Library.bind_ok_inv hr
      cases Library.ok_inj hr
      exact .of_host (host_tick_then htick (owed_only_kept (IpLayerTop.v4_refused_owed (ipMem R MB) h1 now1 d.link d.packet which) href).timed) rfl

theorem ip_release_timed {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {refused : Option (Option Refused)}
    (hr : (ipTakes R MB).HoldsInst.release ip now refused = ok ip') :
    IpTimed now ip ip' := by
  dsimp only [ipTakes] at hr
  unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release at hr
  obtain ⟨h1, hh1, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨_, let_go, hr⟩ := Library.bind_ok_inv hr
  cases Library.ok_inj hr
  refine .of_kept ?_ (reassembly_release_slots let_go)
  split at hh1
  · obtain ⟨slot, -, hh1⟩ := Library.bind_ok_inv hh1
    obtain ⟨unit, -, hh1⟩ := Library.bind_ok_inv hh1
    cases refused with
    | none => cases Library.ok_inj hh1; exact HostTimed.refl _
    | some o =>
      cases o with
      | none => cases Library.ok_inj hh1; exact HostTimed.refl _
      | some which =>
        obtain ⟨⟨now1, h2⟩, htick, hh1⟩ := Library.bind_ok_inv hh1
        simp only [Std.uncurry_apply_pair] at hh1
        cases hver : slot.key.version with
        | V4 =>
          simp only [hver] at hh1
          exact host_tick_then htick (owed_only_kept (IpLayerTop.v4_refused_owed (ipMem R MB) h2 now1 slot.cast unit which) hh1).timed
        | V6 =>
          simp only [hver] at hh1
          exact host_tick_then htick (owed_only_kept (IpLayerTop.v6_refused_owed (ipMem R MB) h2 now1 slot.cast unit which) hh1).timed
  · cases Library.ok_inj hh1; exact HostTimed.refl _

end StackGlue.Poll
