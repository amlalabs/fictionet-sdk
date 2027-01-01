import LinkLayer.Top.Nd.Bridge
import LinkLayer.Step.Driven.Advance.Top
import LinkLayer.Step.Driven.Advance.BareIp
import LinkLayer.Step.Driven.Advance.DisabledV6
import LinkLayer.Step.Driven.Broadcasts.Top
import LinkLayer.Step.Driven.Broadcasts.BareIp
import LinkLayer.Step.Driven.Broadcasts.DisabledV6
import LinkLayer.Step.Driven.Own
import LinkLayer.Top.Driven.Plan
import LinkLayer.Top.Driven.PullsEnd
import LinkLayer.Effect.ReceiveLimitRead

/-! # The link as the fused stack drives it

`link_meets_rfc` gives a relation `Rel` with `Link.new`'s state related to
the empty logs and the link meeting `rfc/link`. The fused stack also calls
two things that are not `Takes`, `Layer` or API calls, and the driven
theorem needs them for the same relation:

* `Link::advance` keeps the relation, the log grown by events at the
  call's clock that take nothing, and stays as finishable;
* `Link::set_ipv4_broadcasts` moves the link to the spec at the
  configuration with the directed broadcasts set, when the link was only
  configured so far (only API calls crossed, no IPv4 neighbour row in use).

So the relation here is a family over the directed broadcasts the spec's
configuration carries (`withBroadcasts`); `Link.new` starts it at none.
A related link's clock is its log's latest time, its medium the one it was
built for, and on the bare IP medium its device MTU and Neighbor
Discovery's link MTU the device MTU it was built with: the native fields
the fused stack's own facts read.
`address4`, `request` and `report` are `Link::call` (`Step/Driven/Calls`),
kept by any relation that meets the spec; the bare IP medium's facts
(`Step/Driven/BareIp`) need no relation. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerTop

open LinkReceiveLimit (Unlimited meets_unlimited)

set_option autoImplicit false

namespace LinkDriven

variable {lm : _root_.Link.Calls.LinkMemory}

/-- What crossed the link's sides. -/
abbrev Crossed := List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
  (fictionet_interface_packets.ToIp (Slice U8))
  (fictionet_interface_packets.Frame U32)
  fictionet_interface_packets.Taken
  fictionet_interface_frames.Device
  fictionet_interface_frames.Device
  fictionet_interface_packets.LinkCall
  fictionet_interface_packets.LinkAnswer
  fictionet_interface_datagrams.SendRefusal)

/-- **The link as the fused stack drives it.** For every medium and every
configuration `Link.new` builds, one family of relations, by the directed
broadcasts its spec's configuration carries: `Link.new`'s state is related
at none to the empty logs; at every list the link meets `rfc/link` at that
list; `Link::advance` keeps it; `Link::set_ipv4_broadcasts` on a link
only configured so far moves it to the list the call set; a related
link's clock is its log's latest time, its medium `medium`, and on the IP
medium its device MTU and link MTU `deviceMtu`; on the IP medium a
related link's `prepare` plans no frame; and the frame a related link's
`prepare` plans stays planned through the pulls at its time: after a pull
that hands up what is owed up, `prepare` answers the same header and
changes nothing, and so after every further pull; and the notices a
related link hands up at one time come to an end: one measure falls on
every `pull` that hands one up. -/
theorem link_driven_meets_rfc
    (config : memory.Config) (arenas : lm.Arenas) (medium : Medium)
    (address : Std.Array U8 6#usize) (sources : Sources) (deviceMtu : U32) (s₀ : lm.State)
    (start : Link.new lm.mem config arenas medium address sources deviceMtu = ok (some s₀)) :
    let cfg := _root_.Link.Calls.linkLayerConfig address sources.nd
      (Medium.casesOn (motive := fun _ => Bool) medium false true)
      nd.sample_from KEEP_MS config.unreachable_ms config.upward_notices nd.REACHABLE_TIME_MS
      (_root_.Link.Calls.linkRouterPlaces lm.mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst
        arenas.routers6)
      arenas.owed_up.val.length deviceMtu
    ∃ Rel : List _root_.Link.Bytes → lm.State → List _root_.Link.Calls.Ev → Crossed → Prop,
      Rel [] s₀ [] [] ∧
      (∀ bc, Machines.Calls.MeetsRfc lm.takes linkApi
        (_root_.Link.Calls.rfc (withBroadcasts cfg bc))
        _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
        (fun _ _ => True) (fun _ _ => True) (Rel bc)
        _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu)) ∧
      (∀ bc {s l h} (now : U64), Rel bc s l h →
        ∃ es, Rel bc (LinkEffect.advancedLink s now) (l ++ es) h ∧
          (_root_.Link.Calls.rfc (withBroadcasts cfg bc)).At
            ((_root_.Link.Calls.rfc (withBroadcasts cfg bc)).clock l now) es ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc (withBroadcasts cfg bc)) l es
            ((_root_.Link.Calls.rfc (withBroadcasts cfg bc)).clock l now)
            ((_root_.Link.Calls.rfc (withBroadcasts cfg bc)).clock l now)) ∧
      (∀ bc {s s' l h} (bs : Slice U32), Rel bc s l h → CallsOnly h →
        s.neighbours_used = 0#usize → Link.set_ipv4_broadcasts lm.mem s bs = ok s' →
        Rel ((bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4) s' l h) ∧
      (∀ bc {s l h}, Rel bc s l h →
        s.now.val = (_root_.Link.Calls.rfc (withBroadcasts cfg bc)).latest l ∧ s.medium = medium ∧
          (medium = .Ip → s.device_mtu = deviceMtu ∧ s.nd.link_mtu = deviceMtu)) ∧
      (medium = .Ip → ∀ bc {s l h} (now : U64), Rel bc s l h →
        ∃ s', lm.layer.prepare s now = ok (none, s')) ∧
      (∀ bc {s l h} (now : U64) {hd s' p s''}, Rel bc s l h →
        lm.layer.prepare s now = ok (some hd, s') → 0 < s'.owed_up_len.val →
        lm.takes.pull s' now = ok (p, s'') → lm.layer.prepare s'' now = ok (some hd, s'')) ∧
      (∀ bc {s l h} (now : U64) {hd p s'}, Rel bc s l h →
        lm.layer.prepare s now = ok (some hd, s) → lm.takes.pull s now = ok (p, s') →
        lm.layer.prepare s' now = ok (some hd, s')) ∧
      (∃ μ : U64 → lm.State → Nat, ∀ bc {s l h} (now : U64) {x s'}, Rel bc s l h →
        lm.takes.pull s now = ok (.Up x, s') → μ now s' < μ now s) := by
  intro cfg
  cases medium with
  | Ip =>
    refine ⟨fun bc => Unlimited (LinkLayerBareIp.BareIpRel (withBroadcasts cfg bc)),
      ⟨LinkLayerBareIp.new_ok_bare_ip_rel config arenas address sources deviceMtu s₀ _ _ start,
        LinkEffect.new_receive_limit start⟩,
      fun bc => meets_unlimited (LinkLayerBareIp.bare_ip_meets_rfc _),
      fun bc _ _ _ now rel => let ⟨es, after, rest⟩ := advance_keeps_bare now rel.1; ⟨es, ⟨after, rel.2⟩, rest⟩,
      fun bc _ _ _ _ bs rel calls unused run =>
        ⟨set_broadcasts_keeps_bare (c := withBroadcasts cfg bc) bs rel.1 calls unused run,
          (LinkReceiveLimit.set_ipv4_broadcasts_keeps run).trans rel.2⟩,
      fun bc _ _ _ rel => by
        obtain ⟨n, m, d, k⟩ := bare_ip_own rel.1
        have dev : _ = deviceMtu := UScalar.eq_of_val_eq d
        exact ⟨n, m, fun _ => ⟨dev, k.trans dev⟩⟩,
      fun _ bc _ _ _ now rel => bare_ip_plans_none rel.1 now,
      (fun bc _ _ _ now _ _ _ _ rel run _ _ => by
        obtain ⟨s', e⟩ := bare_ip_plans_none rel.1 now
        cases (Library.ok_pair_inj (run.symm.trans e)).1),
      (fun bc _ _ _ now _ _ _ rel run _ => by
        obtain ⟨s', e⟩ := bare_ip_plans_none rel.1 now
        cases (Library.ok_pair_inj (run.symm.trans e)).1),
      ⟨fun _ s => s.owed_up_len.val, fun bc _ _ _ now _ _ rel run => bare_pulls_end rel.1 run⟩⟩
  | Ethernet =>
    have hrouters_eq : max 2
        (_root_.Link.Calls.linkRouterPlaces
          lm.mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6) = 2 := by
      change max 2 (max 2 arenas.routers6.to_slice.val.length) = 2
      simp [Array.val_to_slice, arenas.routers6.property]
    by_cases h1280 : 1280 ≤ deviceMtu.val
    · obtain ⟨individual, -, hsol_max, hrm_fn, q₀, hrun₀, hkept₀, inv₀⟩ :=
        new_ok_refines_eth config arenas address sources deviceMtu h1280 s₀ start
      obtain ⟨rm, st', hsam, -⟩ := LinkEffect.Nd.first_sample_spec sources.nd
      have hrm_eq : s₀.nd.reachable_ms = rm := hrm_fn rm st' hsam
      have hcfg_eq : linkCfg address individual s₀.nd.reachable_ms.val s₀.unreachable_ms.val
          s₀.upward_notices.val s₀.owed_up.val.length deviceMtu.val = cfg := by
        show _ = _root_.Link.Calls.linkLayerConfig address sources.nd false nd.sample_from KEEP_MS
          config.unreachable_ms config.upward_notices nd.REACHABLE_TIME_MS
          (_root_.Link.Calls.linkRouterPlaces lm.mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst
            arenas.routers6) arenas.owed_up.val.length deviceMtu
        rw [hrm_eq, ← LinkEffect.link_new_unreachable_ms _ config arenas _ address sources
            deviceMtu s₀ start,
          ← LinkEffect.link_new_upward_notices _ config arenas _ address sources deviceMtu s₀ start,
          (new_places start).notices]
        exact linkCfg_eq_linkLayerConfig address sources.nd individual rm s₀.unreachable_ms
          s₀.upward_notices _ _ hrouters_eq deviceMtu st' hsam
      have hq0_eq : q₀ = _root_.Link.Calls.State.initial (linkCfg address individual
          s₀.nd.reachable_ms.val s₀.unreachable_ms.val s₀.upward_notices.val s₀.owed_up.val.length deviceMtu.val) := by
        generalize hl : ([] : List _) = l₀ at hrun₀
        cases hrun₀ with
        | nil h => exact h
        | snoc _ _ => simp at hl
      have hsol₀ : SolicitAtInv s₀ := fun h => absurd hsol_max h
      have hfresh₀ : ∀ ea ∈ q₀.arp.table,
          q₀.arp.clock < ea.2.merged + (linkCfg address individual s₀.nd.reachable_ms.val
            s₀.unreachable_ms.val s₀.upward_notices.val s₀.owed_up.val.length deviceMtu.val).station.timeout := by
        intro ea hea; rw [hq0_eq] at hea; simp [_root_.Link.Calls.State.initial] at hea
      rw [← hcfg_eq]
      refine ⟨fun bc => Unlimited (TopRel (withBroadcasts (linkCfg address individual s₀.nd.reachable_ms.val
          s₀.unreachable_ms.val s₀.upward_notices.val s₀.owed_up.val.length deviceMtu.val) bc)),
        ⟨⟨q₀, hrun₀, hkept₀, inv₀, hsol₀,
          ⟨new_resolution_capacity config arenas .Ethernet address sources deviceMtu s₀ start,
          hfresh₀⟩, quiet_of_no_deferral (by rw [hq0_eq]; rfl),
          nsLate_of_no_deferral (by rw [hq0_eq]; rfl),
          quietNext_of_no_deferral (by rw [hq0_eq]; rfl)⟩,
          LinkEffect.new_receive_limit start⟩,
        fun bc => meets_unlimited (link_meets_rfc_inner _ (LinkLayerNdBridge.topDeps _)),
        fun bc _ _ _ now rel => let ⟨es, after, rest⟩ := advance_keeps_top now rel.1; ⟨es, ⟨after, rel.2⟩, rest⟩,
        fun bc _ _ _ _ bs rel calls unused run =>
          ⟨set_broadcasts_keeps_top (c := withBroadcasts (linkCfg address individual
            s₀.nd.reachable_ms.val s₀.unreachable_ms.val s₀.upward_notices.val s₀.owed_up.val.length deviceMtu.val) bc)
            bs rel.1 calls unused run, (LinkReceiveLimit.set_ipv4_broadcasts_keeps run).trans rel.2⟩,
        fun bc _ _ _ rel => ⟨(top_own rel.1).1, (top_own rel.1).2, fun h => by cases h⟩,
        (fun h => by cases h),
        fun bc _ _ _ now _ _ _ _ rel run owes pull => top_first rel.1 run owes pull,
        fun bc _ _ _ now _ _ _ rel run pull => top_pulled rel.1 run pull,
        ⟨pullsLeft, fun bc _ _ _ now _ _ rel run => top_pulls_end rel.1 run⟩⟩
    · refine ⟨fun bc => Unlimited (LinkLayerDisabledV6Eth.DisabledV6EthRel (withBroadcasts cfg bc)),
        ⟨LinkLayerDisabledV6Eth.new_ok_disabled_v6_eth_rel config arenas address sources _
          hrouters_eq deviceMtu s₀ start (by omega),
          LinkEffect.new_receive_limit start⟩,
        fun bc => meets_unlimited (LinkLayerDisabledV6Eth.disabled_v6_eth_meets_rfc _ (LinkLayerNdBridge.topDeps _)),
        fun bc _ _ _ now rel => let ⟨es, after, rest⟩ := advance_keeps_disabled_v6 now rel.1; ⟨es, ⟨after, rel.2⟩, rest⟩,
        fun bc _ _ _ _ bs rel calls unused run =>
          ⟨set_broadcasts_keeps_disabled_v6 (c := withBroadcasts cfg bc) bs rel.1 calls unused run,
            (LinkReceiveLimit.set_ipv4_broadcasts_keeps run).trans rel.2⟩,
        fun bc _ _ _ rel => ⟨(disabled_v6_own rel.1).1, (disabled_v6_own rel.1).2, fun h => by cases h⟩,
        (fun h => by cases h),
        fun bc _ _ _ now _ _ _ _ rel run owes pull => disabled_first rel.1 run owes pull,
        fun bc _ _ _ now _ _ _ rel run pull => disabled_pulled rel.1 run pull,
        ⟨fun now s => pullsLeft now (LinkLayerDisabledV6Eth.shadowLink s),
          fun bc _ _ _ now _ _ rel run => disabled_pulls_end rel.1 run⟩⟩

end LinkDriven
