import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Effect.ArpFrame
import LinkLayer.Effect.ArpKept
import LinkLayer.Effect.Arrive
import LinkLayer.Effect.Arp
import LinkLayer.Effect.FailDueArp
import LinkLayer.Effect.Resolve4
import LinkLayer.Effect.Merge
import LinkLayer.Effect.WriteRequest
import LinkLayer.Effect.ForgetNeighbourHint
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Request
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.ResCap.Helpers
import LinkLayer.Lemmas.ResCap.Nd
import LinkLayer.Lemmas.PlacesKeeper
import LinkLayer.Effect.Constants
import LinkLayer.Effect.Nd.NudStep
import LinkLayer.Effect.Discovery.RouterAdvertised
import LinkLayer.Effect.Nd.SampleFrom
import LinkLayer.Effect.Discovery.Host

/-! # Pure `ResolutionCapacity` Preservation Across Native `Link` Operations

This file: `resolve4_preserves_resolution_capacity`, `resolve6_preserves_resolution_capacity`, `wrap_preserves_resolution_capacity`, `emit_preserves_resolution_capacity`, `unsent_preserves_resolution_capacity`, `arrive_preserves_resolution_capacity`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdWire LinkLayerNdCore

set_option autoImplicit false

namespace LinkLayerResCap

variable {lm : _root_.Link.Calls.LinkMemory}

/-- An entry `ra_learn` leaves INCOMPLETE was INCOMPLETE before. -/
private theorem ra_learn_incomplete {slla : Option (Std.Array U8 6#usize)} {bef aft : Option nd.Entry}
    (haft : nd.ra_learn slla bef = ok aft) :
    ∀ en, aft = some en → en.reach = .Incomplete → ∃ b, bef = some b ∧ b.reach = .Incomplete := by
  intro en heq hinc
  unfold nd.ra_learn at haft
  cases bef with
  | none =>
    cases hs : slla <;> (simp only [hs, ok.injEq] at haft; rw [← haft] at heq; cases heq; try cases hinc)
  | some b =>
    cases hs : slla with
    | none => simp only [hs, ok.injEq] at haft; rw [← haft] at heq; cases heq; exact ⟨b, rfl, hinc⟩
    | some _ =>
      simp only [hs] at haft
      obtain ⟨_, -, haft⟩ := result_bind_eq_ok haft
      split_ifs at haft
      · rw [ok.injEq] at haft; rw [← haft] at heq; cases heq; exact ⟨b, rfl, hinc⟩
      · rw [ok.injEq] at haft; rw [← haft] at heq; cases heq; cases hinc

/-- The Reachable Time step of a Router Advertisement keeps the cache. -/
private theorem raReachable_cache {n n1 : lm.NdState} {hop : U8} {reachable : U64}
    (h : LinkEffect.RaReachable lm.mem n hop reachable n1) : n1.cache = n.cache := by
  cases h with
  | draw _ sample => rw [LinkEffect.Nd.sample_reachable_keeps lm.mem sample]
  | keep _ => rfl

/-- The parameters report of a Router Advertisement keeps the invariant. -/
private theorem raReport_resCapInv {before after out : lm.State} {told : U128}
    (h : LinkEffect.RaReport lm.mem before told after out) (hr : ResCapInv after) :
    ResCapInv out := by
  cases h with
  | report _ owe => exact owe_parameters_preserves_resCapInv owe hr
  | quiet _ => exact hr

/-- The router solicitations' step keeps the invariant. -/
private theorem raSolicited_resCapInv {s : lm.State} (lifetime : U16) (now : U64)
    (hr : ResCapInv s) : ResCapInv (LinkEffect.raSolicited lifetime now s) := by
  unfold LinkEffect.raSolicited
  split_ifs <;> exact resCapInv_frame hr rfl rfl (le_refl _)

/-- The deadlines step of a Router Advertisement keeps the invariant. -/
private theorem raDeadlines_resCapInv {s s' : lm.State} {timing : Bool} (hr : ResCapInv s)
    (h : LinkEffect.RaDeadlines lm.mem s timing s') : ResCapInv s' := by
  cases h with
  | refresh _ refresh _ => exact resCapInv_frame (refresh_deadlines_resCapInv refresh hr) rfl rfl (le_refl _)
  | keep _ => exact hr

private theorem router_advertised_preserves_resCapInv {s s' : lm.State} {now : U64}
    {env : ndwire.Envelope} {rd : ndwire.Read}
    (hr : ResCapInv s) (h : discovery.Link.router_advertised lm.mem s now env rd = ok s') :
    ResCapInv s' := by
  cases (LinkEffect.router_advertised_effect lm.mem s now env rd s').mp h with
  | other _ => exact hr
  | advertised steps =>
    have hra := ra_learn_incomplete steps.learn
    have hr1 := (apply6_resCapInv hr (by simp [LinkEffect.no_actions_eq]) (Or.inl fun en heq hinc => by
      obtain ⟨b, hb, hbinc⟩ := hra en heq hinc
      exact entry_some_pending (hb ▸ steps.entry) hbinc) steps.apply6).1
    have hcache := raReachable_cache steps.draw
    have hr2 := router_lifetime_preserves_resCapInv steps.lifetime
      (resCapInv_frame hr1 rfl hcache (le_refl _))
    have hr3 := raReport_resCapInv steps.report hr2
    exact raDeadlines_resCapInv (raSolicited_resCapInv _ _ hr3) steps.deadlines

private theorem redirected_preserves_resCapInv {s s' : lm.State} {now : U64}
    {target dst : U128} {tlla : Option (Std.Array U8 6#usize)}
    (hr : ResCapInv s) (h : discovery.Link.redirected lm.mem s now target dst tlla = ok s') :
    ResCapInv s' := by
  unfold discovery.Link.redirected at h
  rw [LinkLayerState.host_does] at h
  obtain ⟨bef, hbef, h⟩ := result_bind_eq_ok h
  obtain ⟨aft, haft, h⟩ := result_bind_eq_ok h
  have hred : ∀ en, aft = some en → en.reach = .Incomplete → ∃ b, bef = some b ∧ b.reach = .Incomplete := by
    intro en heq hinc
    unfold nd.redirect_learn at haft
    cases bef with
    | none =>
      cases tlla with
      | none => rw [ok.injEq] at haft; subst haft; cases heq
      | some _ => split_ifs at haft <;> (rw [ok.injEq] at haft; subst haft; cases heq; cases hinc)
    | some b =>
      dsimp only at haft
      obtain ⟨⟨en1, rtr⟩, hen1, haft1⟩ := result_bind_eq_ok haft
      simp only [uncurry_apply_pair] at haft1
      have hen1_eq : en1 = b := by split_ifs at hen1 <;> (rw [ok.injEq, Prod.mk.injEq] at hen1; exact hen1.1.symm)
      subst en1
      cases tlla with
      | none =>
        dsimp only at haft1
        rw [ok.injEq] at haft1; rw [← haft1] at heq; cases heq; exact ⟨b, rfl, hinc⟩
      | some _ =>
        dsimp only at haft1
        obtain ⟨bh, -, haft1⟩ := result_bind_eq_ok haft1
        cases bh with
        | true => simp only [↓reduceIte, ok.injEq] at haft1; rw [← haft1] at heq; cases heq; exact ⟨b, rfl, hinc⟩
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at haft1; rw [← haft1] at heq; cases heq; cases hinc
  obtain ⟨s1, hap, h⟩ := result_bind_eq_ok h
  have hr1 : ResCapInv s1 := (apply6_resCapInv hr (by simp [LinkEffect.no_actions_eq]) (Or.inl fun en heq hinc => by
    obtain ⟨b, hb, hbinc⟩ := hred en heq hinc
    exact entry_some_pending (hb ▸ hbef) hbinc) hap).1
  obtain ⟨n1, hsd, h⟩ := result_bind_eq_ok h
  rw [ok.injEq] at h; subst h
  exact resCapInv_frame hr1 rfl (set_dest_cache hsd) (le_refl _)

private theorem discovery_preserves_resCapInv {s s' : lm.State} {now : U64}
    {src : Std.Array U8 6#usize} {p : Slice U8} {b : Bool}
    (hr : ResCapInv s) (h : discovery.Link.discovery lm.mem s now src p = ok (b, s')) :
    ResCapInv s' := by
  unfold discovery.Link.discovery at h
  obtain ⟨bdis, -, h⟩ := result_bind_eq_ok h
  cases bdis with
  | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨o, -, h⟩ := result_bind_eq_ok h
    cases o with
    | none => rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr
    | some env =>
      dsimp only at h
      obtain ⟨s1, hs1, h⟩ := result_bind_eq_ok h
      rw [host_bind] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [Library.bind_ok_pair] at h
      simp only [Bool.or_false, Std.bind_ok, ignores_router_solicitation] at h
      have hr1 : ResCapInv s1 := by
        split_ifs at hs1
        · exact timers_preserves_resCapInv hr hs1
        · rw [ok.injEq] at hs1; subst hs1; exact hr
      obtain ⟨bl, -, h⟩ := result_bind_eq_ok h
      obtain ⟨bm, -, h⟩ := result_bind_eq_ok h
      by_cases hskip : ((decide ¬bl = true || decide (env.source = 1#u128)) || bm) = true
      · rw [ite_eq_left hskip, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr1
      · rw [ite_eq_right hskip] at h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨o1, -, h⟩ := result_bind_eq_ok h
        cases o1 with
        | none => rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr1
        | some rd =>
          dsimp only at h
          obtain ⟨s2, hs2, h⟩ := result_bind_eq_ok h
          have hr2 : ResCapInv s2 := by
            split_ifs at hs2
            · have he := expire_anycast_owed_fields hs2
              exact resCapInv_frame hr1 he.1 (congrArg nd.Nd.cache he.2.1) (by rw [he.2.2.1]) he.2.2.2.1 (by rw [he.2.2.2.2])
            · rw [ok.injEq] at hs2; subst hs2; exact hr1
          cases hhdr : rd.header with
          | RouterSolicitation => rw [hhdr, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr2
          | RouterAdvertisement _ _ _ _ _ _ =>
            rw [hhdr] at h; dsimp only at h
            obtain ⟨s3, hs3, h⟩ := result_bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
            exact router_advertised_preserves_resCapInv hr2 hs3
          | NeighborSolicitation tgt =>
            rw [hhdr] at h; dsimp only at h
            obtain ⟨s3, hs3, h⟩ := result_bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
            exact solicited_preserves_resCapInv hr2 hs3
          | NeighborAdvertisement r sol ov tgt =>
            rw [hhdr] at h; dsimp only at h
            obtain ⟨s3, hs3, h⟩ := result_bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
            exact advertised_preserves_resCapInv hr2 hs3
          | Redirect tgt dst =>
            rw [hhdr] at h; dsimp only at h
            obtain ⟨s3, hs3, h⟩ := result_bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
            exact redirected_preserves_resCapInv hr2 hs3

private theorem forgotten_preserves_resCapInv {s s₁ : lm.State} {address : U32} (hr : ResCapInv s)
    (forgotten : FailureForgotten s address s₁) : ResCapInv s₁ := by
  have same : pendingArpCount s₁ = pendingArpCount s := by
    unfold pendingArpCount
    rw [forgotten.rows, List.countP_map]
    rfl
  obtain ⟨cap, nodup, room⟩ := hr
  refine ⟨?_, by rw [forgotten.rest]; exact nodup, room.same ?_ (by rw [forgotten.rest])⟩
  · unfold ResolutionCapacity at cap ⊢
    rw [same, forgotten.rest]
    exact cap
  · exact tablePlaces_eq.mpr ⟨by rw [forgotten.rows, List.length_map], by rw [forgotten.rest], by rw [forgotten.rest]⟩

private theorem merge_preserves_resCapInv {s s' : lm.State} {addr : U32}
    {link : Std.Array U8 6#usize} {now : U64} {ins : Insert} {ann : Heard} {b : Bool}
    (hr : ResCapInv s) (h : Link.merge lm.mem s addr link now ins ann = ok (b, s')) :
    ResCapInv s' := by
  cases (LinkEffect.merge_effect lm.mem s addr link now ins ann b s').mp h with
  | group _ => exact hr
  | @merged _ at_ _ _ _ _ n put _ _ _ _ _ _ _ _ asMut write rem =>
    rw [mem_nb_mut] at asMut
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective asMut)
    obtain ⟨_, hread, hback⟩ := nb_index_mut_bounds s.neighbours at_ n put write
    have hrem := ((LinkEffect.remember_neighbour_effect lm.mem _ _ _).mp rem).frame
    rw [hrem]
    exact ⟨hr.1.replace_arp hread (hback _) rfl (Nat.le_of_eq rfl), hr.2.1,
      hr.2.2.same (tablePlaces_eq.mpr ⟨by rw [hback, List.length_set], rfl, rfl⟩)⟩
  | refused _ _ _ _ _ | locked _ _ _ _ _ _ _ => exact hr
  | full _ _ _ _ _ _ forget _ _ => exact forgotten_preserves_resCapInv hr (.of_run forget)
  | @added count at_ at1 used1 _ before rows back n put s₁ s2 group len place held add _ forget kept taken room
      nextUsed asMut write rem =>
    rw [mem_nb_mut] at asMut
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective asMut)
    obtain ⟨_, here, hset⟩ := nb_index_mut_bounds s₁.neighbours at1 n put write
    have hrem := ((LinkEffect.remember_neighbour_effect lm.mem _ _ _).mp rem).frame
    rw [hrem]
    obtain ⟨cap, nodup, places⟩ := forgotten_preserves_resCapInv hr (.of_run forget)
    exact ⟨cap.replace_arp here (hset _) rfl
      (by simp [isPendingArp, LinkEffect.mergedRow]), nodup,
      places.same (tablePlaces_eq.mpr ⟨by rw [hset, List.length_set], rfl, rfl⟩)⟩

theorem arp_preserves_resCapInv {s s' : lm.State} {now : U64} {p : Slice U8}
    (hr : ResCapInv s) (h : Link.arp lm.mem s now p = ok s') :
    ResCapInv s' := by
  cases (LinkEffect.arp_effect lm.mem s now p s').mp h with
  | undecoded _ => exact hr
  | refused _ _ _ _ => exact hr
  | unaddressed _ _ _ _ _ => exact hr
  | badSender _ _ => exact hr
  | groupSender _ _ _ _ _ => exact hr
  | groupTarget _ _ _ _ _ _ => exact hr
  | elsewhere _ _ _ _ _ _ merge _ => exact merge_preserves_resCapInv hr merge
  | @toUs _ _ _ _ _ _ _ _ s2 _ _ _ _ _ _ _ _ merge _ add answer =>
    have hr1 := merge_preserves_resCapInv hr merge
    have hr2 : ResCapInv s2 := by
      cases add with
      | merged => exact hr1
      | added learn => exact merge_preserves_resCapInv hr1 learn
    cases answer with
    | request _ owe =>
      have ho := owe_fields owe
      exact resCapInv_frame hr2 ho.1 (congrArg nd.Nd.cache ho.2.1) (by rw [ho.2.2.1]) ho.2.2.2.1 (by rw [ho.2.2.2.2])
    | other _ _ => exact hr2

theorem arp_frame_preserves_resCapInv {s s' : lm.State} {p : Slice U8}
    (hr : ResCapInv s) (h : Link.arp_frame lm.mem s p = ok s') :
    ResCapInv s' := by
  exact LinkEffect.arp_frame_preserves hr timers_preserves_resCapInv
    prune_owed_preserves_resCapInv arp_preserves_resCapInv h

/-! ## Section 5: Exported Preservation Theorems (`resolve4`, `resolve6`, `wrap`, `emit`, `unsent`, `arrive`) -/

/-- Ending due ARP lookups preserves `ResolutionCapacity` (each failed row transfers its slot to the notice). -/
theorem fail_due_arp_preserves_resolution_capacity {s s' : lm.State} {now : U64}
    (cap : ResolutionCapacity s) (h : Link.fail_due_arp lm.mem s now = ok s') :
    ResolutionCapacity s' := by
  refine LinkEffect.fail_due_arp_preserves_pair (P := ResolutionCapacity) ?_ cap h
  intro a b at' n limit put hold _ hqu here waits _ hmut capa
  have hkeep := LinkEffect.queue_up_keeps_parts lm.mem hqu
  have hplaces := (tablePlaces_eq.mp (queue_up_places hqu)).2.2
  have hlen : b.owed_up_len.val = a.owed_up_len.val + 1 := by
    cases (LinkEffect.queue_up_effect lm.mem _ _ _ _ _).mp hqu with
    | queued _ _ _ _ _ count => exact count
  have hread : a.neighbours.val[at'.val]? = some n := by rwa [← hkeep.neighbours]
  have hwrote : (b.neighbours.back (put (LinkEffect.failedRow n hold))).val =
      a.neighbours.val.set at'.val (LinkEffect.failedRow n hold) := by
    rw [(nb_index_mut_bounds b.neighbours at' n put hmut).2.2, hkeep.neighbours]
  refine capa.replace_arp hread hwrote (congrArg nd.Nd.cache hkeep.nd) ?_ hplaces
  simp [isPendingArp, LinkEffect.failedRow, LinkEffect.emptiedRow, waits, hlen]

/-- IPv4 `resolve4` preserves `ResolutionCapacity`. -/
theorem resolve4_preserves_resolution_capacity {s s' : lm.State} {now : U64} {addr : U32}
    (cap : ResolutionCapacity s) (room : EnoughPlaces s) (h : Link.resolve4 lm.mem s now addr = ok s') :
    ResolutionCapacity s' := by
  have hdue : ∀ {s1}, LinkEffect.Resolve4Due lm.mem s now s1 → ResolutionCapacity s1 ∧ EnoughPlaces s1 := fun due => by
    cases due with
    | skip => exact ⟨cap, room⟩
    | fail _ r =>
      exact ⟨fail_due_arp_preserves_resolution_capacity cap r,
        room.same (LinkLayerArp.fail_due_arp_places r)
          (LinkEffect.fail_due_arp_keeps_parts lm.mem r .upwardNotices (by decide))⟩
  cases (LinkEffect.resolve4_effect lm.mem s now addr s').mp h with
  | group _ => exact cap
  | failed _ _ due => exact (hdue due).1
  | unaddressed _ _ _ due => exact (hdue due).1
  | held _ _ _ _ _ _ _ due => exact (hdue due).1
  | full _ _ _ _ _ _ _ _ _ ask due =>
    obtain ⟨cap1, _⟩ := hdue due
    obtain ⟨keptNeighbours, keptNd, keptOwed⟩ := ask_at_fields ask
    exact cap1.frame keptNeighbours (congrArg nd.Nd.cache keptNd) (by rw [keptOwed])
      (tablePlaces_eq.mp (ask_at_step_kept ask).places).2.2
  | @taken s1 _ count at_ p _ _ _ _ _ _ tail due =>
    obtain ⟨cap1, room1⟩ := hdue due
    have hwidth : s1.owed_up_len.val ≤ s1.owed_up.val.length := by unfold ResolutionCapacity at cap1; omega
    cases tail with
    | noCredit _ _ _ _ => exact cap1
    | @write rows rowsMut before n back put used1 ready s1' s3 asRef read credit nextUsed forget
        asMut write readyAt ask =>
      rw [LinkEffect.forget_neighbour_hint_eq, ok.injEq] at forget
      subst forget
      rw [mem_nb_ref] at asRef
      cases Result.ok_injective asRef
      rw [mem_nb_mut] at asMut
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective asMut)
      obtain ⟨hidx8, hread_b⟩ := nb_index_bounds s1.neighbours p before read
      obtain ⟨_, _, hback⟩ := nb_index_mut_bounds s1.neighbours p n put write
      obtain ⟨keptNeighbours, keptNd, keptOwed⟩ := ask_at_fields ask
      have keptUps := (tablePlaces_eq.mp (ask_at_step_kept ask).places).2.2
      generalize hp : LinkEffect.pendingAt at_ count before = pend at credit keptNeighbours
      cases credit with
      | pending =>
        have hbk : LinkEffect.isPending before.kept := by
          unfold LinkEffect.pendingAt at hp
          by_cases e : at_ = count
          · rw [ite_eq_left e] at hp; cases hp
          · rw [ite_eq_right e] at hp
            cases hk : before.kept <;> simp_all
        have hcap1 : ResolutionCapacity { LinkEffect.forgottenHintLink
            { s1 with neighbours_used := LinkEffect.grownUsed s1.neighbours_used used1 } p with
            neighbours := (s1.neighbours.back
              (put (LinkEffect.lookupRow at_ count true addr n))) } :=
          cap1.replace_arp hread_b (hback _) (by simp [LinkEffect.forgottenHintLink])
            (by
              have waited : isPendingArp before = true := hbk
              rw [ite_eq_left waited]
              dsimp only [LinkEffect.forgottenHintLink]
              split <;> omega)
        exact hcap1.frame keptNeighbours (congrArg nd.Nd.cache keptNd) (by rw [keptOwed]) keptUps
      | credit granted =>
        refine .admitted hwidth room1 granted keptOwed ?_ keptUps
        unfold pendingArpCount pendingNdCount
        rw [keptNeighbours, congrArg nd.Nd.cache keptNd]
        change (s1.neighbours.back (put (LinkEffect.lookupRow at_ count false addr n))).val.countP
            isPendingArp + s1.nd.cache.val.countP isPendingNd ≤
          s1.neighbours.val.countP isPendingArp + s1.nd.cache.val.countP isPendingNd + 1
        rw [hback]
        have := countP_set_le_add_one isPendingArp s1.neighbours.val p.val
          (LinkEffect.lookupRow at_ count false addr n) hidx8
        omega

/-- IPv6 `resolve6` preserves `ResolutionCapacity`. -/
theorem resolve6_preserves_resolution_capacity {c : _root_.Link.Calls.Config}
    {s s' : lm.State} {q : _root_.Link.Calls.State} {now : U64} {addr : U128}
    (inv : StateInv c s q) (cap : ResolutionCapacity s)
    (h : discovery.Link.resolve6 lm.mem s now addr = ok s') :
    ResolutionCapacity s' :=
  (resolve6_preserves_resCapInv ⟨cap, inv.cache_nodup, inv.notice_places.room⟩ h).1

/-- `Link.wrap` (IPv4 & IPv6) preserves `ResolutionCapacity`. -/
theorem wrap_preserves_resolution_capacity {c : _root_.Link.Calls.Config}
    {s s' : lm.State} {q : _root_.Link.Calls.State} {now : U64}
    {rq : fictionet_interface_packets.Frame U32} {out out' : Slice U8}
    (inv : StateInv c s q) (cap : ResolutionCapacity s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap lm.mem s now rq out = ok (s', out')) :
    ResolutionCapacity s' := by
  have hr : ResCapInv s := ⟨cap, inv.cache_nodup, inv.notice_places.room⟩
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap at h
  obtain ⟨⟨m, b⟩, hmb, h⟩ := result_bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  split_ifs at h
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact cap.frame rfl rfl (le_refl _)
  · obtain ⟨⟨od, sd⟩, hdfs, h⟩ := result_bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    have hsd : sd = { s with medium := m, neighbour_hint := sd.neighbour_hint } := by
      unfold Link.destination_for_send at hdfs
      obtain ⟨⟨_, slot⟩, -, hdfs⟩ := result_bind_eq_ok hdfs
      simp only [uncurry_apply_pair] at hdfs
      split_ifs at hdfs
      · obtain ⟨sr, hrem, hdfs⟩ := result_bind_eq_ok hdfs
        rw [ok.injEq, Prod.mk.injEq] at hdfs
        have hf := ((LinkEffect.remember_neighbour_effect lm.mem _ _ _).mp hrem).frame
        rw [← hdfs.2, hf]
      · rw [ok.injEq, Prod.mk.injEq] at hdfs
        rw [← hdfs.2]
    have cap_d : ResolutionCapacity sd := by
      rw [hsd]; exact cap.frame rfl rfl (le_refl _)
    have hr_d : ResCapInv sd := by
      rw [hsd]; exact ⟨cap.frame rfl rfl (le_refl _), hr.2.1, hr.2.2.same rfl⟩
    cases od with
    | none => rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact cap_d
    | some _ =>
      dsimp only at h
      unfold Link.wrap_resolved at h
      rw [call_time_eq] at h
      obtain ⟨⟨m1, b1⟩, -, h⟩ := result_bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      split_ifs at h
      · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact cap_d.frame rfl rfl (le_refl _)
      · cases hhop : rq.next_hop with
        | V4 _ =>
          simp only [hhop] at h
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq] at h
          rw [← h.1]
          exact cap_d.frame rfl rfl (le_refl _)
        | V6 a =>
          simp only [hhop, Std.bind_ok] at h
          obtain ⟨hop, -, h⟩ := result_bind_eq_ok h
          obtain ⟨s2, hw6, h⟩ := result_bind_eq_ok h
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq] at h
          rw [← h.1]
          unfold Link.wrapping6 at hw6
          rw [advance_spec, callNow_callNow, Std.bind_ok] at hw6
          generalize hnow1 : (if callNow now > sd.now then callNow now else sd.now) = now1 at hw6
          obtain ⟨dst, -, hw6⟩ := result_bind_eq_ok hw6
          unfold discovery.Link.sending6 at hw6
          obtain ⟨_, -, hw6⟩ := result_bind_eq_ok hw6
          split_ifs at hw6
          · rw [ok.injEq] at hw6; subst hw6; exact (resCapInv_frame hr_d rfl rfl (le_refl _)).1
          · obtain ⟨_, -, hw6⟩ := result_bind_eq_ok hw6
            obtain ⟨_, -, hw6⟩ := result_bind_eq_ok hw6
            obtain ⟨sa, hsa, hw6⟩ := result_bind_eq_ok hw6
            have hra : ResCapInv sa := by
              split_ifs at hsa
              · obtain ⟨n1, hsd, hsa⟩ := result_bind_eq_ok hsa
                rw [ok.injEq] at hsa; subst hsa
                exact resCapInv_frame hr_d rfl (set_dest_cache hsd) (le_refl _)
              · rw [ok.injEq] at hsa; subst hsa; exact resCapInv_frame hr_d rfl rfl (le_refl _)
            obtain ⟨pl, hpl, hw6⟩ := result_bind_eq_ok hw6
            rw [cache_len_eq, Std.bind_ok] at hw6
            split_ifs at hw6
            · rw [ok.injEq] at hw6; subst hw6; exact hra.1
            · simp only [link_places, Std.bind_ok] at hw6
              obtain ⟨n, hn, hw6⟩ := result_bind_eq_ok hw6
              obtain ⟨hpl8, hread_n⟩ := cache_index_bounds sa.nd.cache pl n hn
              obtain ⟨⟨r0, b2⟩, hr0, hw6⟩ := result_bind_eq_ok hw6
              simp only [uncurry_apply_pair] at hw6
              obtain ⟨⟨s0, b3⟩, -, hw6⟩ := result_bind_eq_ok hw6
              simp only [uncurry_apply_pair] at hw6
              obtain ⟨sb, hsb, hw6⟩ := result_bind_eq_ok hw6
              have hrb : ResCapInv sb := by
                by_cases hbt : (b2 && b3) = true
                · simp only [hbt, ↓reduceIte] at hsb
                  have hr0_eq : r0 = n.entry.reach := by
                    cases hrc : n.entry.reach <;> rw [hrc, ok.injEq, Prod.mk.injEq] at hr0 <;> exact hr0.1.symm
                  have hpl_nz : n.address ≠ 0#u128 := by
                    obtain ⟨pl', place_post⟩ := place_spec sa.nd hop
                    have hpl' := place_post.run
                    have hpl_lt := place_post.found
                    rw [hpl, ok.injEq] at hpl'; subst hpl'
                    obtain ⟨hnz, nb', hread', haddr'⟩ := hpl_lt hpl8
                    rw [hread_n, Option.some.injEq] at hread'; subst hread'; exact haddr' ▸ hnz
                  exact neighbour_timer_preserves_resCapInv
                    (n := { n with entry := { n.entry with reach := r0 }, want_ns := s0 })
                    hra hpl8 hread_n rfl hpl_nz rfl hr0_eq hsb
                · rw [ite_eq_right hbt, ok.injEq] at hsb; subst hsb; exact hra
              obtain ⟨n1, -, hw6⟩ := result_bind_eq_ok hw6
              obtain ⟨⟨r1, b4⟩, hr1, hw6⟩ := result_bind_eq_ok hw6
              simp only [uncurry_apply_pair] at hw6
              cases b4 with
              | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hw6; subst hw6; exact hrb.1
              | true =>
                simp only [↓reduceIte] at hw6
                have hr1_st : r1 = .Stale := by
                  cases hrc : n1.entry.reach <;> rw [hrc, ok.injEq, Prod.mk.injEq] at hr1 <;>
                    (rcases hr1 with ⟨rfl, hb4⟩; first | rfl | cases hb4)
                subst hr1_st
                obtain ⟨⟨aft, act⟩, hnud, hw6⟩ := result_bind_eq_ok hw6
                simp only [uncurry_apply_pair] at hw6
                rw [LinkEffect.nud_step_send_stale (en := { n1.entry with reach := .Stale }) _ rfl,
                  ok.injEq, Prod.mk.injEq] at hnud
                rcases hnud with ⟨rfl, rfl⟩
                exact (apply6_resCapInv hrb (by simp [LinkEffect.no_actions_eq])
                  (Or.inl fun _ heq hinc => by cases heq; cases hinc) hw6).1.1

/-- `Link.emit` preserves `ResolutionCapacity`. -/
theorem emit_preserves_resolution_capacity {s s' : lm.State} {now : U64} {out out' : Slice U8}
    (cap : ResolutionCapacity s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit lm.mem s now out = ok (s', out')) :
    ResolutionCapacity s' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at h
  rw [advance_spec, Std.bind_ok] at h
  generalize hnow1 : (if callNow now > s.now then callNow now else s.now) = now1 at h
  let s1 : lm.State := { s with now := now1 }
  have cap1 : ResolutionCapacity s1 := cap.frame rfl rfl (le_refl _)
  by_cases hrdy : s1.owed_len = 0#usize
  · rw [ite_eq_left hrdy] at h
    obtain ⟨⟨b, s2, out1⟩, hwnd, h⟩ := result_bind_eq_ok h
    have cap2 : ResolutionCapacity s2 := by
      unfold discovery.Link.write_nd_ready at hwnd
      obtain ⟨dad, -, hwnd⟩ := result_bind_eq_ok hwnd
      split_ifs at hwnd
      · obtain ⟨⟨s2', _⟩, hed, hwnd⟩ := result_bind_eq_ok hwnd
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hwnd; rw [← hwnd.2.1]
        obtain ⟨_, _, _, _, _, _, _, frame⟩ := emit_dad_own_update hed
        rw [← frame]
        exact cap1.frame rfl rfl (le_refl _)
      · obtain ⟨ns, -, hwnd⟩ := result_bind_eq_ok hwnd
        obtain ⟨_, -, hwnd⟩ := result_bind_eq_ok hwnd
        split_ifs at hwnd
        · obtain ⟨⟨s2', _⟩, hens, hwnd⟩ := result_bind_eq_ok hwnd
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hwnd; rw [← hwnd.2.1]
          unfold discovery.Link.emit_ns at hens
          obtain ⟨_, -, hens⟩ := result_bind_eq_ok hens
          obtain ⟨_, -, hens⟩ := result_bind_eq_ok hens
          obtain ⟨_, -, hens⟩ := result_bind_eq_ok hens
          obtain ⟨⟨_, _, _⟩, -, hens⟩ := result_bind_eq_ok hens; simp only [uncurry_apply_pair] at hens
          obtain ⟨_, -, hens⟩ := result_bind_eq_ok hens
          obtain ⟨⟨_, _⟩, -, hens⟩ := result_bind_eq_ok hens; simp only [uncurry_apply_pair] at hens
          obtain ⟨_, -, hens⟩ := result_bind_eq_ok hens
          obtain ⟨⟨_, _⟩, -, hens⟩ := result_bind_eq_ok hens; simp only [uncurry_apply_pair] at hens
          simp only [link_places, Std.bind_ok, uncurry_apply_pair] at hens
          obtain ⟨⟨entry, back⟩, him, hens⟩ := result_bind_eq_ok hens
          simp only [uncurry_apply_pair] at hens
          obtain ⟨_, hread, hback⟩ := cache_index_mut_bounds s1.nd.cache ns entry back him
          obtain ⟨_, -, hens⟩ := result_bind_eq_ok hens
          obtain ⟨_, -, hens⟩ := result_bind_eq_ok hens
          simp only [ok.injEq, Prod.mk.injEq] at hens; rw [← hens.1]
          exact cap1.replace_nd hread rfl (hback _) (le_refl _)
        · obtain ⟨_, -, hwnd⟩ := result_bind_eq_ok hwnd
          split_ifs at hwnd
          · obtain ⟨⟨s2', _⟩, hers, hwnd⟩ := result_bind_eq_ok hwnd
            simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hwnd; rw [← hwnd.2.1]
            unfold discovery.Link.emit_rs at hers
            obtain ⟨_, -, hers⟩ := result_bind_eq_ok hers
            obtain ⟨_, -, hers⟩ := result_bind_eq_ok hers
            obtain ⟨_, -, hers⟩ := result_bind_eq_ok hers
            obtain ⟨_, -, hers⟩ := result_bind_eq_ok hers
            obtain ⟨⟨_, _⟩, -, hers⟩ := result_bind_eq_ok hers; simp only [uncurry_apply_pair] at hers
            obtain ⟨_, -, hers⟩ := result_bind_eq_ok hers
            obtain ⟨_, -, hers⟩ := result_bind_eq_ok hers
            obtain ⟨_, -, hers⟩ := result_bind_eq_ok hers
            obtain ⟨⟨_, _⟩, -, hers⟩ := result_bind_eq_ok hers; simp only [uncurry_apply_pair] at hers
            obtain ⟨_, -, hers⟩ := result_bind_eq_ok hers
            simp only [ok.injEq, Prod.mk.injEq] at hers; rw [← hers.1]; exact cap1.frame rfl rfl (le_refl _)
          · simp only [ok.injEq, Prod.mk.injEq] at hwnd; rw [← hwnd.2.1]; exact cap1
    simp only [uncurry_apply_pair] at h
    cases b with
    | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact cap2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨at_, count, wants, len, same, other⟩ := LinkEffect.write_request_effect lm.mem h
      rw [neighbours_len_eq] at len
      cases Result.ok_injective len
      by_cases none_ : at_ = s2.neighbours.to_slice.len
      · rw [same none_]; exact cap2
      · have written := other none_
        have keeps := written.keeps
        obtain ⟨_, _, asMut, n1, put, _, index, rows⟩ := written.rows
        rw [mem_nb_mut] at asMut
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective asMut)
        obtain ⟨inside, read, back⟩ := nb_index_mut_bounds s2.neighbours at_ n1 put index
        obtain ⟨found, wanted⟩ := wanted_spec s2 s2.now
        cases Result.ok_injective (wants.symm.trans wanted.run)
        obtain ⟨_, n, at_n, pending, _⟩ := wanted.found inside
        obtain rfl := Option.some.inj (read.symm.trans at_n)
        refine cap2.replace_arp read (by rw [rows]; exact back _) (congrArg nd.Nd.cache keeps.nd) ?_ (by rw [keeps.owed_up])
        rw [keeps.owed_up_len]
        simp [isPendingArp, pending]
  · rw [ite_eq_right hrdy] at h
    obtain ⟨⟨ow, s2⟩, hpop, h⟩ := result_bind_eq_ok h
    have hp := pop_owed_fields hpop
    have cap2 : ResolutionCapacity s2 := cap1.frame hp.1 (congrArg nd.Nd.cache hp.2.1) (by rw [hp.2.2.1])
      (by rw [(LinkEffect.pop_owed_keeps_parts lm.mem hpop).owed_up])
    cases ow with
    | Arp _ =>
      dsimp only at h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact cap2
    | Nd _ =>
      dsimp only at h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact cap2

/-- `Link.unsent` preserves `ResolutionCapacity`. -/
theorem unsent_preserves_resolution_capacity {c : _root_.Link.Calls.Config}
    {s s' : lm.State} {q : _root_.Link.Calls.State} {now : U64}
    {f : fictionet_interface_datagrams.SendRefusal}
    (inv : StateInv c s q) (cap : ResolutionCapacity s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent lm.mem s now f = ok s') :
    ResolutionCapacity s' := by
  have hdrop : ∀ (x : lm.State) (qx : _root_.Link.Calls.State),
      StateInv c x qx → ResolutionCapacity x →
      Link.drop_unsent lm.mem x x.now = ok s' → ResolutionCapacity s' := by
    intro x qx invx capx hd
    unfold Link.drop_unsent at hd
    by_cases hrdy : x.owed_len = 0#usize
    · rw [ite_eq_left hrdy] at hd
      obtain ⟨nd_len, -, hd⟩ := result_bind_eq_ok hd
      by_cases hpos : nd_len > 0#usize
      · rw [ite_eq_left hpos] at hd
        obtain ⟨s_sc, -, hd⟩ := result_bind_eq_ok hd
        by_cases hle : nd_len ≤ s_sc.len
        · simp only [hle, ↓reduceIte] at hd
          obtain ⟨⟨_, _⟩, -, hd⟩ := result_bind_eq_ok hd
          simp only [uncurry_apply_pair] at hd
          obtain ⟨⟨s2, _⟩, hem, hd⟩ := result_bind_eq_ok hd
          simp only [uncurry_apply_pair, ok.injEq] at hd; subst hd
          exact emit_preserves_resolution_capacity capx hem
        · simp only [hle, ↓reduceIte, ok.injEq] at hd; subst hd; exact capx
      · rw [ite_eq_right hpos] at hd
        obtain ⟨⟨o_r, x1⟩, hreq, hd⟩ := result_bind_eq_ok hd
        have capx1 : ResolutionCapacity x1 :=
          request_header_preserves_resolution_capacity invx hreq capx
        simp only [uncurry_apply_pair] at hd
        by_cases hsome : core.option.Option.is_some o_r = true
        · simp only [hsome, ↓reduceIte] at hd
          obtain ⟨s_sc, -, hd⟩ := result_bind_eq_ok hd
          by_cases hle : MIN_FRAME ≤ s_sc.len
          · simp only [hle, ↓reduceIte] at hd
            obtain ⟨⟨_, _⟩, -, hd⟩ := result_bind_eq_ok hd
            simp only [uncurry_apply_pair] at hd
            obtain ⟨⟨s2, _⟩, hem, hd⟩ := result_bind_eq_ok hd
            simp only [uncurry_apply_pair, ok.injEq] at hd; subst hd
            exact emit_preserves_resolution_capacity capx1 hem
          · simp only [hle, ↓reduceIte, ok.injEq] at hd; subst hd; exact capx1
        · simp only [hsome, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hd; subst hd; exact capx1
    · rw [ite_eq_right hrdy] at hd
      obtain ⟨_, -, hd⟩ := result_bind_eq_ok hd
      obtain ⟨_, -, hd⟩ := result_bind_eq_ok hd
      obtain ⟨ow_len, -, hd⟩ := result_bind_eq_ok hd
      obtain ⟨s_sc, -, hd⟩ := result_bind_eq_ok hd
      by_cases hle : ow_len ≤ s_sc.len
      · simp only [hle, ↓reduceIte] at hd
        obtain ⟨⟨_, _⟩, -, hd⟩ := result_bind_eq_ok hd
        simp only [uncurry_apply_pair] at hd
        obtain ⟨⟨s2, _⟩, hem, hd⟩ := result_bind_eq_ok hd
        simp only [uncurry_apply_pair, ok.injEq] at hd; subst hd
        exact emit_preserves_resolution_capacity capx hem
      · simp only [hle, ↓reduceIte, ok.injEq] at hd; subst hd; exact capx
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent at h
  rw [advance_spec, Std.bind_ok] at h
  generalize hnow1 : (if callNow now > s.now then callNow now else s.now) = now1 at h
  let s1 : lm.State := { s with now := now1 }
  have hle : s.now.val ≤ now1.val := by
    rw [← hnow1]; split_ifs with hlt
    · exact Nat.le_of_lt hlt
    · exact le_refl _
  have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hle
  have cap1 : ResolutionCapacity s1 := cap.frame rfl rfl (le_refl _)
  by_cases hrdy : s1.owed_len = 0#usize
  · rw [ite_eq_left hrdy] at h
    obtain ⟨dad, -, h⟩ := result_bind_eq_ok h
    by_cases hdad : dad < s1.nd.own_len
    · rw [ite_eq_left hdad] at h
      unfold discovery.Link.dad_refused at h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      simp only [ok.injEq] at h; subst h; exact cap1.frame rfl rfl (le_refl _)
    · rw [ite_eq_right hdad] at h; exact hdrop s1 (q.at now1.val) inv1 cap1 h
  · rw [ite_eq_right hrdy] at h; exact hdrop s1 (q.at now1.val) inv1 cap1 h

/-- `Link.arrive` preserves `ResolutionCapacity`. -/
theorem arrive_preserves_resolution_capacity {c : _root_.Link.Calls.Config}
    {s s' : lm.State} {q : _root_.Link.Calls.State} {now : U64}
    {below : fictionet_interface_frames.Wire (Slice U8)} {a}
    (inv : StateInv c s q) (cap : ResolutionCapacity s)
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      lm.mem s now below = ok (a, s')) :
    ResolutionCapacity s' := by
  have hr : ResCapInv s := ⟨cap, inv.cache_nodup, inv.notice_places.room⟩
  have clientPreserves {s1 : lm.State} {source : Std.Array U8 6#usize} {kind : U16}
      {cast : fictionet_interface_packets.LinkCast} {bytes : Slice U8}
      (hr1 : ResCapInv s1) (hcli : Link.client lm.mem s1 source kind cast bytes = ok (a, s')) :
      ResolutionCapacity s' := by
    unfold Link.client at hcli
    obtain ⟨b_own, -, hcli⟩ := result_bind_eq_ok hcli
    cases b_own with
    | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at hcli; rw [← hcli.2]; exact hr1.1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcli
      obtain ⟨o, -, hcli⟩ := result_bind_eq_ok hcli
      cases o with
      | none =>
        dsimp only at hcli
        by_cases harp : kind = ARP
        · rw [ite_eq_left harp] at hcli
          obtain ⟨s2, ha, hcli⟩ := result_bind_eq_ok hcli
          rw [ok.injEq, Prod.mk.injEq] at hcli; rw [← hcli.2]
          exact (arp_frame_preserves_resCapInv hr1 ha).1
        · rw [ite_eq_right harp, ok.injEq, Prod.mk.injEq] at hcli; rw [← hcli.2]; exact hr1.1
      | some _ =>
        dsimp only at hcli
        by_cases hv6 : kind = IPV6
        · rw [ite_eq_left hv6] at hcli
          obtain ⟨bdis, -, hcli⟩ := result_bind_eq_ok hcli
          cases bdis with
          | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at hcli; rw [← hcli.2]; exact hr1.1
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hcli
            obtain ⟨⟨_, s2⟩, hd, hcli⟩ := result_bind_eq_ok hcli
            simp only [uncurry_apply_pair] at hcli
            split_ifs at hcli <;> (rw [ok.injEq, Prod.mk.injEq] at hcli; rw [← hcli.2]; exact (discovery_preserves_resCapInv hr1 hd).1)
        · rw [ite_eq_right hv6, ok.injEq, Prod.mk.injEq] at hcli; rw [← hcli.2]; exact hr1.1
  cases (LinkEffect.arrive_effect lm.mem s now below (a, s')).mp h with
  | overLimitIp => exact cap.frame rfl rfl (le_refl _)
  | ip => exact cap.frame rfl rfl (le_refl _)
  | @overLimitEth now1 _ htime _ hadv _ =>
    simp only [call_time_eq, ok.injEq] at htime
    subst htime
    rw [advance_spec, callNow_callNow, ok.injEq] at hadv
    rw [← hadv]
    exact (resCapInv_frame hr rfl rfl (le_refl _)).1
  | @fast4 now1 _ _ htime _ hadv _ _ _ =>
    simp only [call_time_eq, ok.injEq] at htime
    subst htime
    rw [advance_spec, callNow_callNow, ok.injEq] at hadv
    rw [← hadv]
    exact (resCapInv_frame hr rfl rfl (le_refl _)).1
  | @short now1 s1 _ htime _ hadv _ _ _ hshort =>
    simp only [call_time_eq, ok.injEq] at htime
    subst htime
    rw [advance_spec, callNow_callNow, ok.injEq] at hadv
    have hr1 : ResCapInv s1 := by rw [← hadv]; exact resCapInv_frame hr rfl rfl (le_refl _)
    rcases LinkEffect.arrive_short_client_or_drop hshort with same | ⟨_, _, _, _, hclient⟩
    · have sameState : s' = s1 := congrArg Prod.snd same
      rw [sameState]
      exact hr1.1
    · exact clientPreserves hr1 hclient
  | @eth now1 s1 _ htime _ hadv _ heth _ _ =>
    simp only [call_time_eq, ok.injEq] at htime
    subst htime
    rw [advance_spec, callNow_callNow, ok.injEq] at hadv
    have hr1 : ResCapInv s1 := by rw [← hadv]; exact resCapInv_frame hr rfl rfl (le_refl _)
    cases heth with
    | decodeErr => exact hr1.1
    | tagged => exact hr1.1
    | otherUnicast => exact hr1.1
    | llc => exact hr1.1
    | client _ _ _ _ _ _ _ hclient => exact clientPreserves hr1 hclient

end LinkLayerResCap
