import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Bridge.Base.Apply6
import LinkLayer.Lemmas.Nd.Bridge.Base.CleanAt
import LinkLayer.Lemmas.Nd.Bridge.Base.LiveRow
import LinkLayer.Lemmas.Nd.Bridge.Base.Quiescent
import LinkLayer.Lemmas.Nd.Core.ExpireAnycastOwed
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Lemmas.Nd.Recv.Deps
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls
import LinkLayer.Lemmas.Nd.Bridge.Base.TimersQuiet
import LinkLayer.Inv.State.DeferredNowFresh

/-! # ND Bridge: Instantiating `LinkLayerNdRecv.NdRecvDeps` and `LinkLayerTop.TopDeps`

This file: `ndRecvDeps`. -/
open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp LinkLayerNdWire LinkLayerNdCore
open LinkLayerNdRecv LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerNdBridge

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Complete instantiation of all fields of `LinkLayerNdRecv.NdRecvDeps`. -/
theorem ndRecvDeps (c : _root_.Link.Calls.Config) : LinkLayerNdRecv.NdRecvDeps (lm := lm) c where
  owned_spec := LinkLayerNdCore.owned_spec
  own_place_spec := LinkLayerNdCore.own_place_spec
  listens_spec := LinkLayerNdCore.listens_spec
  entry_spec := LinkLayerNdCore.entry_spec
  resolved_spec := fun n addr => by
    obtain ⟨r, hr, hrv⟩ := LinkLayerNdCore.resolved_spec n addr
    refine ⟨r, hr, ?_⟩
    rw [hrv]
    cases n.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr)) with
    | none => rfl
    | some nb =>
      simp only [Option.bind_some]
      cases nb.failed with
      | true => rfl
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; cases nb.entry.reach <;> rfl
  set_dest_pure := LinkLayerNdCore.set_dest_pure
  owe_up_spec := LinkLayerNdCore.owe_up_spec
  owe_up_any_spec := LinkLayerNdCore.owe_up_any_spec
  next_due_spec := LinkLayerNdCore.next_due_spec
  found_duplicate_spec := LinkLayerNdCore.found_duplicate_spec
  refresh_deadlines_spec := LinkLayerNdCore.refresh_deadlines_spec
  router_lifetime_spec := LinkLayerNdCore.router_lifetime_spec
  group_link_spec := LinkLayerNdWire.group_link_spec
  owe_nd_na_writable := owe_nd_na_writable_bridge
  apply6_spec := apply6_ndRecv
  timers_spec := fun inv hdue_le => by
    obtain ⟨s', es, q', timers_quiescent_full_post⟩ :=
      timers_quiescent_full inv
    have htim := timers_quiescent_full_post.run
    have hruns := timers_quiescent_full_post.runs
    have hsil := timers_quiescent_full_post.silent
    have hnow' := timers_quiescent_full_post.now_eq
    have hrs := timers_quiescent_full_post.preserved
    have inv' := timers_quiescent_full_post.inv
    have hq' := timers_quiescent_full_post.quiescent
    exact ⟨s', es, q', htim, hnow', hrs.solicitations, hrs.enabled_at, hrs.rs_delay, hrs.last_rs, hrs.solicit_at,
      hruns, hsil, fun hnm hnod => runs_silent_preserves_not_overdue hruns (silent_of_quiet hsil) hnm hnod (owedNsMatched_of_stateInv inv), inv', hq'⟩
  expire_anycast_owed_spec := fun {s q} inv => by
    obtain ⟨s', es, q', expire_anycast_owed_post⟩ :=
      LinkLayerNdCore.expire_anycast_owed_spec inv
    have hexp := expire_anycast_owed_post.run
    have hruns := expire_anycast_owed_post.runs
    have hsil := expire_anycast_owed_post.silent
    have hs'_eq := expire_anycast_owed_post.frame
    have hs'_len := expire_anycast_owed_post.owed_len_le
    have hnoexp := expire_anycast_owed_post.anycast_fresh
    have hcl := expire_anycast_owed_post.deadline_clean
    have inv' := expire_anycast_owed_post.inv
    have hq_fields : q'.nd.own = q.nd.own ∧ q'.nd.cache = q.nd.cache ∧ q'.nd.routers = q.nd.routers ∧
        q'.nd.dest = q.nd.dest ∧ q'.nd.vars = q.nd.vars ∧ q'.nd.ipv6Disabled = q.nd.ipv6Disabled := by
      have hs'_nd : s'.nd = s.nd := by rw [hs'_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, by rw [inv'.ipv6_enabled, inv.ipv6_enabled]⟩
      · rw [inv'.own_eq, inv.own_eq, hs'_nd]
      · funext a; rw [inv'.cache_eq, inv.cache_eq, hs'_nd]
      · funext a; rw [inv'.routers_eq, inv.routers_eq, hs'_nd]
      · funext a; rw [inv'.dests_eq, inv.dests_eq, hs'_nd]
      · rw [inv'.vars_eq, inv.vars_eq, hs'_nd]
    have hnoexp' : NoExpiredAnycast s' := by
      intro out hout t0 ht0
      have hs'_now : s'.now = s.now := by rw [hs'_eq]
      rw [deferredBefore_congr hs'_now (by rw [hs'_eq]) (by rw [hs'_eq]), hs'_now]; exact hnoexp out hout t0 ht0
    exact ⟨s', es, q', hexp, hs'_eq, hs'_len, hruns, hsil,
      hq_fields.1, hq_fields.2.1, hq_fields.2.2.1, hq_fields.2.2.2.1, hq_fields.2.2.2.2.1, hq_fields.2.2.2.2.2,
      fun hnm hnod => let ⟨h1, h2, _⟩ := hcl hnm hnod; ⟨h1, h2⟩, inv', hnoexp'⟩

end LinkLayerNdBridge
