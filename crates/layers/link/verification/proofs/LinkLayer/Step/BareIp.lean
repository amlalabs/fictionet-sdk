import LinkLayer.Lemmas.Progress.FirstSolicit
import LinkLayer.Effect.Unblocked
import LinkLayer.Top.AtLimit
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.BareIp.Call
import LinkLayer.Lemmas.BareIp.Inv
import LinkLayer.Lemmas.BareIp.Obligations
import LinkLayer.Lemmas.Progress.Encode
import LinkLayer.Effect.Constants

/-! # Bare IP (`Medium::Ip`) refinement of a host's link against `Link.Calls.rfc`

This file: `bare_ip_meets_rfc`, `new_ok_bare_ip_rel`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerNdWire LinkLayerProgress

open LinkReceiveLimit (AtLimit meets_at_limit)

set_option autoImplicit false

namespace LinkLayerBareIp

variable {lm : _root_.Link.Calls.LinkMemory}

private theorem bare_addrs_mut (a : Std.Array U32 4#usize) :
    lm.mem.coreconvertAsMutSelf_AddressesSliceU32Inst.as_mut a = ok (a.to_slice, arrayMutBack a) := rfl

/-! ## Section 6: Full Form 2 `MeetsRfc` theorem for `Medium.Ip` -/

/-- `bare_ip_meets_rfc`, but for what it says of an arrival. -/
theorem bare_ip_meets_rfc_but_arrive (c : _root_.Link.Calls.Config) :
    Machines.Calls.MeetsRfc lm.takes linkApi (_root_.Link.Calls.rfc c)
      _root_.Link.Calls.linkReading (max 60 (14 + c.station.deviceMtu))
      (fun _ _ => True) (fun _ _ => True) (BareIpRel c)
      _root_.Link.Calls.linkSized (fun _ n => n ≤ max 60 (14 + c.station.deviceMtu))
      (arrivalEvidence := some fun _ => False) where
  kept := fun ⟨_, _, hkept, _⟩ => hkept
  arrive := fun _ _ _ none_ => none_.elim
  call := fun now q _ hrel => bare_call now q hrel
  pull := fun now hrel => bare_pull now hrel
  header := fun rq hrel => bare_header rq hrel
  want := fun {s l h} now rq ⟨q, hrun, hkept, inv⟩ => by
    have hw : lm.layer.want s now rq = ok s := by
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want lm.mem s now rq = _
      unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      have hm := inv.medium
      have hs_ip : { s with medium := .Ip } = s := by cases s; simp only at hm; subst hm; rfl
      simp [hm, hs_ip]
    exact ⟨s, [], hw, ⟨q, by simpa using hrun, by simpa using hkept, inv⟩,
      (fun _ hc => by cases hc), bare_onTime (es := []) (by simpa using hrun) inv _ _⟩
  prepare := fun {s l h} now ⟨q, hrun, hkept, inv⟩ => by
    obtain ⟨hadv, hnow1, hstep_t, inv1⟩ := bare_tick inv now
    let now1 : U64 := if callNow now > s.now then callNow now else s.now
    let s1 : lm.State := { s with now := now1 }
    let q1 : _root_.Link.Calls.State := q.at now1.val
    change now1.val = max s.now.val (min now.val (U64.max - 1)) at hnow1
    change BareIpInv c s1 q1 at inv1
    have hclk_eq := bare_clock_eq_max hrun inv now
    have hrun1 := LinkLayerState.runs_append hrun (LinkLayerProgress.runs_single_step hstep_t)
    have hkept1 := bare_kept_extend hrun (LinkLayerProgress.runs_single_step hstep_t) hkept (xs := [])
      (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    refine ⟨none, s1, [.tick now1.val], bare_prepare_none inv now, ⟨q1, hrun1, by rw [List.append_nil] at hkept1; exact hkept1, inv1⟩,
      fun e he => by rw [hclk_eq]; simp at he; subst he; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1],
      (fun _ hc => by cases hc), fun _ => ⟨bare_onTime hrun1 inv1 _ _, fun hpull => ⟨fun _ _ _ ⟨_, runs', owed⟩ => (by
        obtain ⟨-, ⟨_, on, -⟩, -⟩ := (LinkLayerProgress.runs_agree runs' hrun1).solicitationOwed owed
        rw [inv1.nd_enabled_none] at on; cases on), ?_⟩⟩⟩
    intro w hw hw_max _
    rw [bare_wake_eq inv1, ok.injEq] at hw
    have hup0 : s1.owed_up_len = 0#usize := by
      by_contra hne
      have hpos : s1.owed_up_len > 0#usize := by have : s1.owed_up_len.val ≠ 0 := fun e => hne (UScalar.eq_of_val_eq e); scalar_tac
      rw [ite_eq_left hpos] at hw; subst hw; have := u64_max_nat; simp at hw_max; omega
    exact ⟨q1, hrun1, (bare_done_iff inv1).mpr (by rw [inv1.owed_up_eq, hup0]; simp [ringElems])⟩
  unblocked := fun {s l h} hrel => by
    obtain ⟨q, _, _, inv⟩ := id hrel
    refine ⟨s, (LinkEffect.unblocked_eq lm.mem s).trans ?_, hrel⟩
    have hd := inv.deferred_never
    cases s; simp only at hd; subst hd; rfl
  wake := fun {s l h} ⟨q, hrun, _, inv⟩ => by
    refine ⟨if s.owed_up_len > 0#usize then 0#u64 else core.num.U64.MAX, bare_wake_eq inv, ?_⟩
    intro _ t hnot
    exact absurd (bare_recoverable_any hrun inv t) hnot
  progress := by
    refine ⟨fun s => s.owed_up_len.val, fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s l h now s' ⟨q, _, _, inv⟩ hpull
      exact False.elim (bare_pull_idle inv now hpull)
    · intro s l h now s' ⟨q, _, _, inv⟩ hpull
      have same := (bare_pull_idle inv now hpull).2
      change s'.owed_up_len.val ≤ s.owed_up_len.val
      rw [same]
    · intro s l h now s' ⟨q, _, _, inv⟩ hprep
      rw [bare_prepare_none inv now, ok.injEq, Prod.mk.injEq] at hprep
      rw [← hprep.2]
    · intro s l h now s' s'' w ⟨q, _, _, inv⟩ hprep hpull hwake hw_ne _
      rw [bare_prepare_none inv now, ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨-, rfl⟩ := hprep
      obtain ⟨-, -, -, inv1⟩ := bare_tick inv now
      rw [bare_wake_eq inv1, ok.injEq] at hwake
      have hpos : s.owed_up_len > 0#usize := by
        by_contra hle; rw [ite_eq_right hle] at hwake; subst hwake
        exact hw_ne u64_max_val
      have empty := (bare_pull_idle inv1 now hpull).1
      rw [show s.owed_up_len = 0#usize from empty] at hpos
      exact False.elim ((by decide : ¬ 0#usize > 0#usize) hpos)
    · intro s l h now hd s' _ _ _ ⟨q, _, _, inv⟩ hprep
      rw [bare_prepare_none inv now, ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1
    · intro s l h now hd s' _ _ ⟨q, _, _, inv⟩ hprep
      rw [bare_prepare_none inv now, ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1

/-- Bare IP meets the rules, whatever its receive limit. -/
theorem bare_ip_meets_rfc (c : _root_.Link.Calls.Config) (limit : Usize) :
    Machines.Calls.MeetsRfc lm.takes linkApi (_root_.Link.Calls.rfc c)
      _root_.Link.Calls.linkReading (max 60 (14 + c.station.deviceMtu))
      (fun _ _ => True) (fun _ _ => True) (AtLimit limit (BareIpRel c))
      _root_.Link.Calls.linkSized (fun _ n => n ≤ max 60 (14 + c.station.deviceMtu))
      (arrivalEvidence := some fun frame => frame.bytes.length ≤ limit.val) := by
  refine meets_at_limit (bare_ip_meets_rfc_but_arrive c) (fun now b rel fits => ?_) limit
  obtain ⟨a, s', ran, hands, ⟨es, after, rest⟩ | ⟨done, owes, left⟩⟩ := bare_arrive now b rel fits
  · exact ⟨a, s', ran, hands, .inl ⟨es, fun _ => after, rest⟩⟩
  · exact ⟨a, s', ran, hands, .inr ⟨done, .inl owes, left⟩⟩

/-- `Link.new` with `Medium.Ip` establishes `BareIpRel` at the initial state. -/
theorem new_ok_bare_ip_rel (config : memory.Config) (arenas : lm.Arenas)
    (address : Std.Array U8 6#usize) (sources : Sources)
    (deviceMtu : U32) (s₀ : lm.State) (routerPlaces noticePlaces : Nat)
    (hnew : fictionet_layer_link.Link.new lm.mem config arenas .Ip address sources deviceMtu = ok (some s₀)) :
    BareIpRel (_root_.Link.Calls.linkLayerConfig address sources.nd true
      fictionet_layer_link.nd.sample_from KEEP_MS config.unreachable_ms config.upward_notices
      nd.REACHABLE_TIME_MS routerPlaces noticePlaces deviceMtu) s₀ [] [] := by
  obtain ⟨hmed, -, hdmtu, hdmtu_le, ha4l, host, hol, houst, houl, places, hnow, hdue, harpd, hkm,
    hownl, hmtu, hhop, hret, hen, hsol_at, hsols, hnb, hcache, hrtr, hrnext, hreach⟩ :=
    new_ok_bare_ip config arenas address sources deviceMtu s₀ hnew
  refine ⟨_root_.Link.Calls.State.initial _, .nil rfl,
    ⟨⟨_, .nil rfl⟩, rfl, rfl, .nil, .nil⟩, ?_⟩
  exact
    { bareIp_true := rfl
      transmits_zero := rfl
      maxAddrs4_eq := rfl
      maxAddrs6_eq := rfl
      maxOwedUp_eq := by
        change some config.upward_notices.val = some s₀.upward_notices.val
        rw [LinkEffect.link_new_upward_notices _ config arenas _ address sources deviceMtu s₀ hnew]
      enough_places := places
      supportsLifetimes_eq := rfl
      medium := hmed
      device_mtu_eq := ⟨by simp [_root_.Link.Calls.linkLayerConfig, hdmtu],
        by simp [_root_.Link.Calls.linkLayerConfig, hdmtu]⟩
      device_mtu_le := by rw [hdmtu]; exact hdmtu_le
      station_broadcasts := by
        match LinkEffect.link_new_to_run lm.mem config arenas .Ip address sources deviceMtu (some s₀) hnew with
        | .created (fields := made) .. =>
          simp [ArpBroadcastsAgree, readArpBroadcasts, _root_.Link.Calls.linkLayerConfig, made.broadcastsLenEq]
      clock := ⟨by rw [hnow]; exact Nat.zero_le _, .inr (by rw [hnow]; rfl)⟩
      arp_table_nil := rfl
      arp_owed_nil := rfl
      arp_asked_nil := rfl
      addrs4_len := by rw [ha4l]; decide
      addrs4_nodup := by rw [ha4l]; simp
      addrs4_perm := by rw [ha4l]; exact .refl []
      nb_idle := fun n hn => by simp [hnb n hn, LinkEffect.no_neighbour_eq]
      arp_due_max := harpd
      deferred_never := LinkEffect.link_new_deferred _ config arenas _ address sources deviceMtu s₀ hnew
      keep_ms_pos := by rw [hkm]; simp [LinkEffect.keep_ms_eq]
      nd_cache_none := fun _ => rfl
      nd_routers_none := fun _ => rfl
      nd_dest_none := fun _ => rfl
      nd_owedNa_nil := rfl
      nd_owedNs_nil := rfl
      nd_enabled_none := rfl
      nd_rs_nil := rfl
      nd_ipv6_disabled := by
        simp [_root_.Link.Calls.State.initial, _root_.Link.Calls.linkLayerConfig, _root_.Link.Nd.minLinkMtu, hdmtu]
      nd_not_missed := rfl
      dups_nil := rfl
      vars_mtu := by simp [_root_.Link.Calls.State.initial, _root_.Link.Calls.linkLayerConfig, hdmtu]
      vars_hop := rfl
      s_mtu := by rw [hmtu, hdmtu]
      s_hop := hhop
      s_retrans_pos := by rw [hret]; simp [LinkEffect.retrans_timer_ms_eq]
      s_reachable_pos := hreach
      own_len_le := by rw [hownl]; decide
      own_nodup := by rw [hownl]; simp
      own_assigned := fun i hi => by rw [hownl] at hi; exact absurd hi (Nat.not_lt_zero _)
      own_eq := by rw [hownl]; rfl
      cache_empty := hcache
      routers_empty := hrtr
      router_next_zero := hrnext
      enabled_no := hen
      solicit_at_max := hsol_at
      solicitations_zero := hsols
      due_max := hdue
      owed_start_lt := by rw [host]; decide
      owed_len_zero := hol
      owed_up_start_lt := by rw [houst]; exact places.notice
      owed_up_len_le := by rw [houl]; exact Nat.zero_le _
      owed_up_eq := by rw [houl]; rfl }

end LinkLayerBareIp
