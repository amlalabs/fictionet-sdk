import LinkLayer.Step.Driven.Plan.Keeps
import LinkLayer.Top.Nd.Bridge
import LinkLayer.Step.DisabledV6Eth

/-! # The Ethernet links keep the frame they planned

For both Ethernet relations the link's `prepare` plans a frame that a
`pull` at the same time keeps: after the plan and a pull that hands up what
is owed up, `prepare` answers the same header and changes nothing
(`*_first`); and a pull from a link where it already does keeps it so
(`*_pulled`). `TopRel` gives the plan's facts directly. `DisabledV6EthRel`
reads the link through its shadow, the same link with a 1500-octet MTU
(`shadowLink`): `prepare` and `pull` commute with the shadow, the facts
hold there, and the shadow determines the link back. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerTop LinkLayerNdWire LinkLayerDisabledV6Eth

set_option autoImplicit false

namespace LinkDriven

variable {h : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)}

/-- Router Solicitations are timed as `SolicitAtInv` keeps them: one ready
has its time past. -/
theorem solicit_due_of_inv {s : ArrayLink} (inv : SolicitAtInv s) (r : rsReadyPred s s.now) :
    s.nd.solicit_at.val ≤ s.now.val := by
  obtain ⟨ne, -, ready⟩ := r
  rcases inv ne with ⟨z, e⟩ | ⟨pos, -, l, hl, e⟩
  · rcases ready with ⟨-, d, -⟩ | ⟨nz, -⟩
    · rw [e]; unfold activeAt; omega
    · exact absurd z nz
  · rcases ready with ⟨z, -⟩ | ⟨-, m⟩
    · rw [z] at pos; simp at pos
    · rw [hl] at m; simp only at m; rw [e]; unfold activeAt; omega

/-! ## `TopRel` -/

theorem top_ground {c : _root_.Link.Calls.Config} {s : ArrayLink} {l : List _root_.Link.Calls.Ev}
    (rel : TopRel c s l h) : PlanGround s := by
  obtain ⟨q, body⟩ := rel
  exact ⟨⟨c, q, body.inv⟩, body.cap_fresh.1, solicit_due_of_inv body.solicit_at⟩

theorem top_prepare_rel {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {l : List _root_.Link.Calls.Ev} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (rel : TopRel c s l h) (run : linkLayer.prepare s now = ok (o, s')) :
    ∃ l' h', TopRel c s' l' h' := by
  obtain ⟨o', t, es, e, rel', -⟩ :=
    (link_meets_rfc_inner_but_arrive c (LinkLayerNdBridge.topDeps c)).prepare now rel
  have e' : linkLayer.prepare s now = ok (o', t) := e
  rw [run] at e'
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj e'
  exact ⟨_, _, rel'⟩

theorem top_pull_rel {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {l : List _root_.Link.Calls.Ev} {now : U64}
    {p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))}
    (rel : TopRel c s l h) (run : linkTakes.pull s now = ok (p, s')) :
    ∃ l' h', TopRel c s' l' h' := by
  obtain ⟨p', t, es, e, rel', -⟩ :=
    (link_meets_rfc_inner_but_arrive c (LinkLayerNdBridge.topDeps c)).pull now rel
  rw [run] at e
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj e
  exact ⟨_, _, rel'⟩

/-- The links related by `TopRel`, at some logs. -/
def TopLinks (s : ArrayLink) : Prop :=
  ∃ c l h', TopRel c s l h'

theorem topLinks_ground {s : ArrayLink} (g : TopLinks s) : PlanGround s := by
  obtain ⟨c, l, h', rel⟩ := g; exact top_ground rel

theorem topLinks_prepare {s : ArrayLink} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)} {s' : ArrayLink}
    (g : TopLinks s) (run : linkLayer.prepare s now = ok (o, s')) : TopLinks s' := by
  obtain ⟨c, l, h', rel⟩ := g
  obtain ⟨l', h'', rel'⟩ := top_prepare_rel rel run
  exact ⟨c, l', h'', rel'⟩

theorem topLinks_pull {s : ArrayLink} {now : U64}
    {p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))} {s' : ArrayLink}
    (g : TopLinks s) (run : linkTakes.pull s now = ok (p, s')) : TopLinks s' := by
  obtain ⟨c, l, h', rel⟩ := g
  obtain ⟨l', h'', rel'⟩ := top_pull_rel rel run
  exact ⟨c, l', h'', rel'⟩

/-- **Ethernet (`TopRel`): after the plan and a pull that hands up, the plan
is settled.** -/
theorem top_first {c : _root_.Link.Calls.Config} {s s' s'' : ArrayLink}
    {l : List _root_.Link.Calls.Ev} {now : U64}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    {p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))}
    (rel : TopRel c s l h) (run : linkLayer.prepare s now = ok (some hd, s'))
    (owes : 0 < s'.owed_up_len.val) (pull : linkTakes.pull s' now = ok (p, s'')) :
    linkLayer.prepare s'' now = ok (some hd, s'') :=
  keeps_first topLinks_ground topLinks_prepare topLinks_pull ⟨c, l, h, rel⟩ run owes pull

/-- **Ethernet (`TopRel`): a pull keeps a settled plan settled.** -/
theorem top_pulled {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {l : List _root_.Link.Calls.Ev} {now : U64}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    {p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))}
    (rel : TopRel c s l h) (run : linkLayer.prepare s now = ok (some hd, s))
    (pull : linkTakes.pull s now = ok (p, s')) :
    linkLayer.prepare s' now = ok (some hd, s') :=
  keeps_pulled topLinks_ground topLinks_pull ⟨c, l, h, rel⟩ run pull

/-! ## `DisabledV6EthRel`, through the shadow -/

/-- The shadows of the links related by `DisabledV6EthRel`. -/
def ShadowLinks (x : ArrayLink) : Prop :=
  ∃ c s l h', DisabledV6EthRel c s l h' ∧ x = shadowLink s

theorem shadowLinks_ground {x : ArrayLink} (g : ShadowLinks x) : PlanGround x := by
  obtain ⟨c, s, l, h', ⟨q, -, -, inv⟩, rfl⟩ := g
  refine ⟨⟨_, _, inv.shadow⟩, inv.cap, fun r => ?_⟩
  exact absurd inv.nd_empty.solicit_at_max r.1

theorem disabled_prepare_rel {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {l : List _root_.Link.Calls.Ev} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (rel : DisabledV6EthRel c s l h) (run : linkLayer.prepare s now = ok (o, s')) :
    ∃ l' h', DisabledV6EthRel c s' l' h' := by
  obtain ⟨o', t, es, e, rel', -⟩ :=
    (disabled_v6_eth_meets_rfc_but_arrive c (LinkLayerNdBridge.topDeps (shadowCfg c))).prepare now rel
  have e' : linkLayer.prepare s now = ok (o', t) := e
  rw [run] at e'
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj e'
  exact ⟨_, _, rel'⟩

theorem disabled_pull_rel {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {l : List _root_.Link.Calls.Ev} {now : U64}
    {p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))}
    (rel : DisabledV6EthRel c s l h) (run : linkTakes.pull s now = ok (p, s')) :
    ∃ l' h', DisabledV6EthRel c s' l' h' := by
  obtain ⟨p', t, es, e, rel', -⟩ :=
    (disabled_v6_eth_meets_rfc_but_arrive c (LinkLayerNdBridge.topDeps (shadowCfg c))).pull now rel
  rw [run] at e
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj e
  exact ⟨_, _, rel'⟩

theorem shadowLinks_prepare {x : ArrayLink} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)} {x' : ArrayLink}
    (g : ShadowLinks x) (run : linkLayer.prepare x now = ok (o, x')) : ShadowLinks x' := by
  obtain ⟨c, s, l, h', rel, rfl⟩ := g
  obtain ⟨o', t, es, e, rel', -⟩ :=
    (disabled_v6_eth_meets_rfc_but_arrive c (LinkLayerNdBridge.topDeps (shadowCfg c))).prepare now rel
  obtain ⟨q, -, -, inv⟩ := rel
  have sh := (prepare_shadow_comm inv now o' t e).1
  rw [run] at sh
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj sh
  exact ⟨c, t, _, _, rel', rfl⟩

theorem shadowLinks_pull {x : ArrayLink} {now : U64}
    {p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))} {x' : ArrayLink}
    (g : ShadowLinks x) (run : linkTakes.pull x now = ok (p, x')) : ShadowLinks x' := by
  obtain ⟨c, s, l, h', rel, rfl⟩ := g
  obtain ⟨p', t, es, e, rel', -⟩ :=
    (disabled_v6_eth_meets_rfc_but_arrive c (LinkLayerNdBridge.topDeps (shadowCfg c))).pull now rel
  obtain ⟨q, -, -, inv⟩ := rel
  have sh := (pull_shadow_comm inv now p' t e).1
  rw [run] at sh
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj sh
  exact ⟨c, t, _, _, rel', rfl⟩

/-- Two links whose link MTU is their device MTU, with the same device MTU,
are the same when their shadows are. -/
theorem shadow_back {s t : ArrayLink} (h' : shadowLink t = shadowLink s)
    (dev : t.device_mtu = s.device_mtu) (ht : t.nd.link_mtu = t.device_mtu)
    (hs : s.nd.link_mtu = s.device_mtu) : t = s :=
  calc t = withMtu t.device_mtu t := (withMtu_self ht).symm
    _ = withMtu t.device_mtu (shadowLink t) := (withMtu_withMtu _ _ _).symm
    _ = withMtu s.device_mtu (shadowLink s) := by rw [h', dev]
    _ = withMtu s.device_mtu s := withMtu_withMtu _ _ _
    _ = s := withMtu_self hs

/-- A related link's `prepare` answers what its shadow's does. -/
theorem prepare_of_shadow {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {l : List _root_.Link.Calls.Ev} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (rel : DisabledV6EthRel c s l h)
    (sh : linkLayer.prepare (shadowLink s) now = ok (o, shadowLink s)) :
    linkLayer.prepare s now = ok (o, s) := by
  obtain ⟨o', t, es, e, rel', -⟩ :=
    (disabled_v6_eth_meets_rfc_but_arrive c (LinkLayerNdBridge.topDeps (shadowCfg c))).prepare now rel
  obtain ⟨q, -, -, inv⟩ := rel
  obtain ⟨comm, dev, nd, -⟩ := prepare_shadow_comm inv now o' t e
  rw [sh] at comm
  obtain ⟨eo, et⟩ := Library.ok_pair_inj comm
  have ht : t.nd.link_mtu = t.device_mtu := by rw [nd, dev]; exact inv.s_link_mtu
  have ts : t = s := shadow_back et.symm dev ht inv.s_link_mtu
  have e' : linkLayer.prepare s now = ok (o', t) := e
  rw [e', eo, ts]

/-- **Ethernet with IPv6 disabled: after the plan and a pull that hands up,
the plan is settled.** -/
theorem disabled_first {c : _root_.Link.Calls.Config} {s s' s'' : ArrayLink}
    {l : List _root_.Link.Calls.Ev} {now : U64}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    {p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))}
    (rel : DisabledV6EthRel c s l h) (run : linkLayer.prepare s now = ok (some hd, s'))
    (owes : 0 < s'.owed_up_len.val) (pull : linkTakes.pull s' now = ok (p, s'')) :
    linkLayer.prepare s'' now = ok (some hd, s'') := by
  obtain ⟨l', h', rel'⟩ := disabled_prepare_rel rel run
  obtain ⟨l'', h'', rel''⟩ := disabled_pull_rel rel' pull
  obtain ⟨q, -, -, inv⟩ := id rel
  obtain ⟨q', -, -, inv'⟩ := id rel'
  have runSh := (prepare_shadow_comm inv now _ _ run).1
  have pullSh := (pull_shadow_comm inv' now _ _ pull).1
  exact prepare_of_shadow rel''
    (keeps_first shadowLinks_ground shadowLinks_prepare shadowLinks_pull ⟨c, s, l, h, rel, rfl⟩
      runSh owes pullSh)

/-- **Ethernet with IPv6 disabled: a pull keeps a settled plan settled.** -/
theorem disabled_pulled {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {l : List _root_.Link.Calls.Ev} {now : U64}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    {p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))}
    (rel : DisabledV6EthRel c s l h) (run : linkLayer.prepare s now = ok (some hd, s))
    (pull : linkTakes.pull s now = ok (p, s')) :
    linkLayer.prepare s' now = ok (some hd, s') := by
  obtain ⟨l', h', rel'⟩ := disabled_pull_rel rel pull
  obtain ⟨q, -, -, inv⟩ := id rel
  have runSh := (prepare_shadow_comm inv now _ _ run).1
  have pullSh := (pull_shadow_comm inv now _ _ pull).1
  exact prepare_of_shadow rel'
    (keeps_pulled shadowLinks_ground shadowLinks_pull ⟨c, s, l, h, rel, rfl⟩
      runSh pullSh)

end LinkDriven
