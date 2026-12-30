import LinkLayer.Effect.Discovery.Emit
import LinkLayer.Effect.Discovery.ArpKeptNd
import LinkLayer.Effect.Discovery.Install
import LinkLayer.Effect.ArpKept
import LinkLayer.Effect.Schedule
import LinkLayer.Effect.Prepare
import LinkLayer.Effect.ArpFrame
import LinkLayer.Lemmas.Nd.NowRs
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Effect.Discovery.GiveUpPlace
import LinkLayer.Effect.Discovery.AdmitSolicited
import LinkLayer.Effect.Discovery.Apply6
import LinkLayer.Effect.Discovery.RouterAdvertised
import LinkLayer.Lemmas.Nd.Core.NextDue.Maintenance
import LinkLayer.Effect.Discovery.Host

/-! # Neighbor Discovery's messages keep the ARP table and a ready link

What it writes (`write_nd_ready`) and what arrives (`discovery`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerTop LinkLayerReady

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

theorem emit_rs_step_kept {s s' : lm.State} {now : U64} {out out' : Slice U8}
    (h : discovery.Link.emit_rs lm.mem s now out = ok (s', out')) : StepKept s s' := by
  unfold discovery.Link.emit_rs at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact .kept rfl

theorem emit_ns_step_kept {s s' : lm.State} {now : U64} {place : Usize}
    {out out' : Slice U8}
    (h : discovery.Link.emit_ns lm.mem s now place out = ok (s', out')) : StepKept s s' := by
  unfold discovery.Link.emit_ns at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, h⟩ := bind_triple_ok_elim h
  obtain ⟨_, -, h⟩ := h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, _, asMut, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, _, lent, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact (cache_row_step_kept asMut lent).before

theorem emit_dad_step_kept {s s' : lm.State} {now : U64} {at_ : Usize}
    {out out' : Slice U8}
    (h : discovery.Link.emit_dad lm.mem s now at_ out = ok (s', out')) : StepKept s s' := by
  obtain ⟨_, _, _, _, _, read, _, frame⟩ := LinkLayerNdWire.emit_dad_own_update h
  rw [← frame]
  exact .rows (write_row (lm := lm) (mem_own_mut s.nd.own) read rfl) rfl

theorem write_nd_ready_step_kept {s s' : lm.State} {now : U64} {out out' : Slice U8} {b : Bool}
    (h : discovery.Link.write_nd_ready lm.mem s now out = ok (b, s', out')) :
    StepKept s s' := by
  cases LinkEffect.write_nd_ready_steps h with
  | dad run => exact emit_dad_step_kept run
  | ns run => exact emit_ns_step_kept run
  | rs run => exact emit_rs_step_kept run
  | none => exact .refl s

theorem router_lifetime_step_kept {s s' : lm.State} {now : U64} {router : U128}
    {seconds : U16}
    (h : discovery.Link.router_lifetime lm.mem s now router seconds = ok s') :
    StepKept s s' := by
  unfold discovery.Link.router_lifetime at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, dropped, h⟩ := bind_ok_elim h
      have kept := routers_changed_step_kept h
      exact kept.after (by rw [drop_router_frame lm.mem dropped]; rfl)
    · rw [ok.injEq] at h; rw [← h]; exact .kept rfl
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · rw [ok.injEq] at h; rw [← h]; exact .kept rfl
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨n, picked, h⟩ := bind_ok_elim h
        have frame : n = { s.nd with dests := n.dests } := by
          split at picked
          · exact drop_router_frame lm.mem picked
          · rw [ok.injEq] at picked; rw [← picked]
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        obtain ⟨next, update, h⟩ := bind_ok_elim h
        have keep := routers_changed_step_kept update
        exact (keep.trans (schedule_step_kept h)).after (by rw [frame]; rfl)
    · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨next, update, h⟩ := bind_ok_elim h
      rw [ok.injEq] at update
      subst next
      exact (schedule_step_kept h).after

theorem refresh_deadlines_step_kept {s s' : lm.State}
    (h : discovery.Link.refresh_deadlines lm.mem s = ok s') : StepKept s s' := by
  have refreshed : ∃ own cache, cache.val.length = s.nd.cache.val.length ∧
      s' = { s with nd := { s.nd with own := own, cache := cache } } := by
    unfold discovery.Link.refresh_deadlines at h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, places, h⟩ := bind_ok_elim h
    obtain rfl := Library.ok_inj ((LinkLayerNdCore.cache_len_eq _).symm.trans places)
    obtain ⟨_, rows, h⟩ := bind_ok_elim h
    obtain ⟨_, again, size, -⟩ := LinkLayerNdCore.refresh_deadlines_loop1_spec s.nd.retrans_ms s.nd.reachable_ms _ s.nd.cache
      0#usize rfl (Nat.zero_le _)
    exact ⟨_, _, Library.ok_inj (again.symm.trans rows) ▸ size, (Library.ok_inj h).symm⟩
  obtain ⟨_, _, size, frame⟩ := refreshed
  refine ⟨frame ▸ .refl s, fun ready => ?_, by simp only [frame, tablePlaces, size]⟩
  obtain ⟨out, post⟩ := LinkLayerNdCore.refresh_deadlines_spec s ready.own_len
  obtain rfl := Library.ok_inj (post.run.symm.trans h)
  refine ready.rows ?_ (by rw [post.frame]; simp only [readyParts, tablePlaces, post.cache_size])
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_map, List.getElem?_map]
  by_cases inside : j < 4
  · have length : s.nd.own.val.length = 4 := s.nd.own.property
    have here := List.getElem?_eq_getElem (l := s.nd.own.val) (by rw [length]; exact inside)
    obtain ⟨row, there, same, -⟩ := post.own_deadlines j inside _ here
    rw [here, there, same]
    rfl
  · rw [List.getElem?_eq_none (by rw [out.nd.own.property]; exact Nat.le_of_not_lt inside),
      List.getElem?_eq_none (by rw [s.nd.own.property]; exact Nat.le_of_not_lt inside)]

/-- An advertised RetransTimer is at least 100 ms. -/
private theorem retrans_pos {timer : U32} {before after : U64} (retrans : LinkEffect.RaRetrans timer before after)
    (old : 0 < before.val) : 0 < after.val := by
  cases retrans with
  | kept _ => exact old
  | taken nonzero clamp =>
    rw [LinkEffect.clamp_ms_eq, ok.injEq] at clamp
    rw [← clamp, LinkEffect.clampMs_val]
    have some_ : timer.val ≠ 0 := fun zero => nonzero (UScalar.eq_of_val_eq zero)
    unfold _root_.Link.Nd.Host.advertisedTime _root_.Link.Nd.Host.minAdvertisedTime
    have most : 0 < (core.convert.num.FromU64U32.from core.num.U32.MAX).val := by decide
    split_ifs <;> omega

/-- The Reachable Time and RetransTimer steps of a Router Advertisement move only the random stream and the timer. -/
theorem reachable_step_kept {s : lm.State} {hop : U8} {base retransMs : U64} {timer mtu : U32} {n : lm.NdState}
    (draw : LinkEffect.RaReachable lm.mem s.nd hop base n) (retrans : LinkEffect.RaRetrans timer n.retrans_ms retransMs) :
    StepKept s { s with nd := { n with retrans_ms := retransMs, link_mtu := mtu } } := by
  refine ⟨by cases draw with
    | keep _ => exact .refl s
    | draw _ sample => rw [LinkEffect.Nd.sample_reachable_keeps lm.mem sample]; exact .refl s, fun ready => ?_,
    by cases draw with
    | keep _ => rfl
    | draw _ sample => rw [LinkEffect.Nd.sample_reachable_keeps lm.mem sample]; rfl⟩
  cases draw with
  | keep _ => exact { ready with retrans := retrans_pos retrans ready.retrans, enough_places := ready.enough_places.same rfl }
  | draw _ sample =>
    have random := LinkEffect.Nd.sample_reachable_ok lm.mem (by exact ready.random) sample
    rw [LinkEffect.Nd.sample_reachable_keeps lm.mem sample] at retrans ⊢
    exact { ready with
      random := random, retrans := retrans_pos retrans ready.retrans, enough_places := ready.enough_places.same rfl }

theorem router_advertised_step_kept {s s' : lm.State} {now : U64}
    {env : ndwire.Envelope} {rd : ndwire.Read}
    (h : discovery.Link.router_advertised lm.mem s now env rd = ok s') :
    StepKept s s' := by
  have report_keeps {before s2 s3 : lm.State} {told : U128}
      (report : LinkEffect.RaReport lm.mem before told s2 s3) : StepKept s2 s3 := by
    cases report with
    | report _ owe => exact owe_parameters_step_kept owe
    | quiet _ => exact .kept rfl
  have solicit_keeps (st : lm.State) (seconds : U16) :
      StepKept st (LinkEffect.raSolicited seconds now st) := by
    unfold LinkEffect.raSolicited
    split_ifs <;> exact .kept rfl
  have deadlines_keep {st out : lm.State} {timing : Bool}
      (deadlines : LinkEffect.RaDeadlines lm.mem st timing out) : StepKept st out := by
    cases deadlines with
    | refresh _ refresh _ =>
      exact (refresh_deadlines_step_kept refresh).before
    | keep _ => exact .kept rfl
  cases (LinkEffect.router_advertised_effect lm.mem s now env rd s').mp h with
  | other _ => exact .kept rfl
  | advertised steps =>
    have applied := apply6_step_kept steps.apply6
    have lifetime := StepKept.trans (reachable_step_kept steps.draw steps.retrans) (router_lifetime_step_kept steps.lifetime)
    have report := report_keeps steps.report
    have deadlines := deadlines_keep steps.deadlines
    exact applied.trans (lifetime.trans (report.trans ((solicit_keeps _ _).trans deadlines)))

theorem found_duplicate_step_kept {s s' : lm.State} {at_ : Usize}
    (h : discovery.Link.found_duplicate lm.mem s at_ = ok s') : StepKept s s' := by
  unfold discovery.Link.found_duplicate at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, asMut, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, _, read, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, _, asMut', h⟩ := bind_pair_ok_elim h
  obtain ⟨_, _, read', h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, s1, hs1, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq] at h; rw [← h]
  refine StepKept.trans ?_ (owe_up_step_kept hs1).before
  exact .rows ((write_row asMut' read' (by rfl)).trans (write_row asMut read (by rfl))) rfl

theorem advertised_step_kept {s s' : lm.State} {now : U64} {target : U128}
    {flags : Bool × Bool × Bool} {tlla : Option (Std.Array U8 6#usize)}
    (h : discovery.Link.advertised lm.mem s now target flags tlla = ok s') :
    StepKept s s' := by
  unfold discovery.Link.advertised at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    split at h
    · exact found_duplicate_step_kept h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · rw [ok.injEq] at h; rw [← h]; exact .kept rfl
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        exact apply6_step_kept h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    exact apply6_step_kept h

theorem redirected_step_kept {s s' : lm.State} {now : U64} {target destination : U128}
    {tlla : Option (Std.Array U8 6#usize)}
    (h : discovery.Link.redirected lm.mem s now target destination tlla = ok s') :
    StepKept s s' := by
  unfold discovery.Link.redirected at h
  rw [LinkLayerState.host_does] at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  obtain ⟨_, named, h⟩ := bind_ok_elim h
  rw [ok.injEq] at h; rw [← h]
  exact (apply6_step_kept hs1).before (by rw [set_dest_frame lm.mem named]; rfl)

theorem admit_solicited_step_kept {s s' : lm.State} {now : U64} {b : Bool}
    (h : discovery.Link.admit_solicited lm.mem s now = ok (b, s')) :
    StepKept s s' := by
  cases (LinkEffect.admit_solicited_effect lm.mem s now b s').mp h with
  | run _ prune _ =>
    cases prune with
    | pruned _ run => exact prune_owed_step_kept run
    | spare => exact .kept rfl

theorem solicited_step_kept {s s' : lm.State} {now : U64} {env : ndwire.Envelope}
    {target : U128} {read : ndwire.Read}
    (h : discovery.Link.solicited lm.mem s now env target read = ok s') :
    StepKept s s' := by
  unfold discovery.Link.solicited at h
  simp -zeta only [↓LinkLayerState.host_bind] at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact .kept rfl
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · exact StepKept.after (found_duplicate_step_kept h)
      · rw [ok.injEq] at h; rw [← h]; exact .kept rfl
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨b2, s1, hs1, h⟩ := bind_pair_ok_elim h
        have h1 := admit_solicited_step_kept hs1
        cases b2 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
          rw [← h]; exact h1
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
          have h2 := h1.trans (apply6_step_kept hs2)
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨o1, -, h⟩ := bind_ok_elim h
          cases o1 with
          | none => rw [ok.injEq] at h; rw [← h]; exact h2
          | some _ =>
            dsimp only at h
            obtain ⟨_, -, h⟩ := bind_ok_elim h
            split at h
            · obtain ⟨_, s4, hs4, h⟩ := bind_pair_ok_elim h
              rw [ok.injEq] at h; rw [← h]
              exact h2.trans (owe_nd_step_kept hs4)
            · obtain ⟨_, s4, hs4, h⟩ := bind_pair_ok_elim h
              rw [ok.injEq] at h; rw [← h]
              exact h2.trans (owe_nd_step_kept hs4)
      · rw [ok.injEq] at h; rw [← h]; exact .kept rfl

theorem discovery_step_kept {s s' : lm.State} {now : U64} {from_ : Std.Array U8 6#usize}
    {p : Slice U8} {b : Bool}
    (h : discovery.Link.discovery lm.mem s now from_ p = ok (b, s')) : StepKept s s' := by
  unfold discovery.Link.discovery at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact .kept rfl
  · obtain ⟨o, -, h⟩ := bind_ok_elim h
    cases o with
    | none => rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact .kept rfl
    | some env =>
      obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
      rw [host_bind] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [Library.bind_ok_pair] at h
      simp only [Bool.or_false, Std.bind_ok, ignores_router_solicitation] at h
      have h1 : StepKept s s1 := by
        split at hs1
        · exact timers_step_kept hs1
        · rw [ok.injEq] at hs1; rw [← hs1]; exact .kept rfl
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact h1
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨o1, -, h⟩ := bind_ok_elim h
        cases o1 with
        | none => rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact h1
        | some rd =>
          obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
          have h2 : StepKept s1 s2 := by
            split at hs2
            · exact expire_anycast_owed_step_kept hs2
            · rw [ok.injEq] at hs2; rw [← hs2]; exact .kept rfl
          cases hh : rd.header <;> rw [hh] at h
          · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact h1.trans h2
          · obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
            rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
            exact (h1.trans h2).trans (router_advertised_step_kept hs3)
          · obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
            rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
            exact (h1.trans h2).trans (solicited_step_kept hs3)
          · obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
            rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
            exact (h1.trans h2).trans (advertised_step_kept hs3)
          · obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
            rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
            exact (h1.trans h2).trans (redirected_step_kept hs3)

theorem request_arp_unchanged {s s' : lm.State} {now : U64} {req : fictionet_interface_packets.AddressRequest}
    (h : discovery.Link.request lm.mem s now req = ok s') : ArpCacheUnchanged s s' :=
  (request_step_kept h).unchanged

end LinkLayerArp
