import RouterProofs.Contained.Link.PlacesState
import RouterProofs.Contained.Link.PlacesCreditOps
import RouterProofs.Contained.Link.PlacesTimersPost
import RouterProofs.Contained.Link.PlacesEthDad
import LinkLayer.Effect.RequestHeader
import LinkLayer.Effect.Wanted
import LinkLayer.Effect.ReadyAt
import LinkLayer.Effect.Spaced
import LinkLayer.Effect.WhenElapsed
import FictionetLayerLink.Groups.discovery_Link_ready_ns_loop
import FictionetLayerLink.Groups.HEADER

/-! # Pending IPv4 and non-tentative IPv6 lookup timeliness on `Places`

Proves that after `Link::prepare` returns `none` with `deferred = .Never` at
time `ms` (`ms.val = v.ms < U64.max - 1`), every active pending lookup in an
Ethernet `Places` link satisfies `v.ms < lk.last + 1000` (for IPv4 whenever the
port owns an IPv4 address, and for IPv6 whenever the link is not in the
tentative-only source stall).

Also provides `moves_ends_filter_lookups` to drop non-pending unawaited lookups
via `Move.ends` while preserving `PlacesLinkStateRel`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink placesMem)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. `Link::fail_due_arp` postcondition on pending IPv4 rows -/

private theorem places_fail_due_arp_loop_post (now : U64) :
    ∀ (k : Nat) (st fin : PLink) (at_ : Usize),
      8 - at_.val = k → at_.val ≤ 8 →
      Link.fail_due_arp_loop placesMem st now at_ = ok fin →
      st.owed_up_len.val ≤ fin.owed_up_len.val ∧
      (∀ j < at_.val, fin.neighbours.val[j]? = st.neighbours.val[j]?) ∧
      (fin.owed_up_len.val < 32 →
        ∀ j, at_.val ≤ j → j < 8 → ∀ n, fin.neighbours.val[j]? = some n →
          LinkEffect.isPending n.kept = true → n.sent = ARP_ATTEMPTS →
          ¬ (LinkEffect.spacedNow n.asked now = true ∧ n.failed.until.val ≤ now.val)) := by
  intro k; induction k with
  | zero =>
    intro st fin at_ _ _ hrun
    rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok,
      ite_eq_right (by scalar_tac)] at hrun
    obtain rfl := Library.ok_inj hrun
    exact ⟨le_refl _, fun _ _ => rfl, fun _ j h1 h2 => by omega⟩
  | succ k ih =>
    intro st fin at_ hk hle hrun
    have hlt8 : at_ < 8#usize := by scalar_tac
    rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok,
      ite_eq_left hlt8] at hrun
    obtain ⟨sl, hsl, hrun⟩ := Library.bind_ok_inv hrun
    change Array.Insts.CoreConvertAsRefSlice.as_ref st.neighbours = ok sl at hsl
    rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
    obtain ⟨row, hrow, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, hget⟩ := places_slice_get_eq st.neighbours hrow
    obtain ⟨bp, hbp, hrun⟩ := Library.bind_ok_inv hrun
    rw [LinkEffect.pending_eq] at hbp; obtain rfl := Library.ok_inj hbp
    obtain ⟨s1, hs1, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨at1, hat1, hrun⟩ := Library.bind_ok_inv hrun
    have hat1v : at1.val = at_.val + 1 := by rw [Library.add_val hat1]; rfl
    have hstep : st.owed_up_len.val ≤ s1.owed_up_len.val ∧
        (∀ j, j ≠ at_.val → s1.neighbours.val[j]? = st.neighbours.val[j]?) ∧
        (s1.owed_up_len.val < 32 → ∀ n, s1.neighbours.val[at_.val]? = some n →
          LinkEffect.isPending n.kept = true → n.sent = ARP_ATTEMPTS →
          ¬ (LinkEffect.spacedNow n.asked now = true ∧ n.failed.until.val ≤ now.val)) := by
      cases hp : LinkEffect.isPending row.kept with
      | false =>
        rw [hp, ite_eq_right Bool.false_ne_true] at hs1; obtain rfl := Library.ok_inj hs1
        exact ⟨le_refl _, fun _ _ => rfl, fun _ n hn hpn => by
          rw [hget] at hn; obtain rfl := Option.some.inj hn; rw [hp] at hpn; cases hpn⟩
      | true =>
        rw [hp, ite_eq_left rfl] at hs1
        by_cases hsent : row.sent = ARP_ATTEMPTS
        · rw [ite_eq_left hsent] at hs1
          obtain ⟨bs, hbs, hs1⟩ := Library.bind_ok_inv hs1
          rw [LinkEffect.spaced_eq] at hbs; obtain rfl := Library.ok_inj hbs
          cases hsp : LinkEffect.spacedNow row.asked now with
          | false =>
            rw [hsp, ite_eq_right Bool.false_ne_true] at hs1; obtain rfl := Library.ok_inj hs1
            exact ⟨le_refl _, fun _ _ => rfl, fun _ n hn _ _ ⟨h1, _⟩ => by
              rw [hget] at hn; obtain rfl := Option.some.inj hn; rw [hsp] at h1; cases h1⟩
          | true =>
            rw [hsp, ite_eq_left rfl] at hs1
            by_cases hge : now >= row.failed.until
            · rw [ite_eq_left hge] at hs1
              obtain ⟨cap, hcap, hs1⟩ := Library.bind_ok_inv hs1
              have hcap_eq : cap = 32#usize :=
                Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq st))
              subst hcap_eq
              obtain ⟨⟨b2, s2⟩, hqu, hs1⟩ := Library.bind_ok_inv hs1; simp only [Std.uncurry_apply_pair] at hs1
              cases b2 with
              | false =>
                rw [ite_eq_right Bool.false_ne_true] at hs1; obtain rfl := Library.ok_inj hs1
                cases (LinkEffect.queue_up_effect placesMem st _ 32#usize false s2).mp hqu with
                | full hfull =>
                  exact ⟨le_refl _, fun _ _ => rfl, fun hlt32 => by
                    have h32 : (32#usize).val = 32 := rfl; exfalso; omega⟩
              | true =>
                rw [ite_eq_left rfl] at hs1
                have hq : s2.owed_up_len.val = st.owed_up_len.val + 1 ∧ s2.neighbours = st.neighbours := by
                  cases (LinkEffect.queue_up_effect placesMem st _ 32#usize true s2).mp hqu with
                  | @queued _ _ len _ _ _ _ _ _ _ _ hcnt => exact ⟨hcnt, rfl⟩
                obtain ⟨⟨_, back⟩, hasMut, hs1⟩ := Library.bind_ok_inv hs1; simp only [Std.uncurry_apply_pair] at hs1
                change Array.Insts.CoreConvertAsMutSlice.as_mut s2.neighbours = ok (_, back) at hasMut
                rw [LinkLayerState.array_as_mut_eq] at hasMut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hasMut
                obtain ⟨⟨n1, put⟩, him, hs1⟩ := Library.bind_ok_inv hs1; simp only [Std.uncurry_apply_pair] at hs1
                simp only [lift, Std.bind_ok] at hs1
                obtain ⟨n2, hemp, hs1⟩ := Library.bind_ok_inv hs1
                rw [LinkEffect.emptied_eq] at hemp; obtain rfl := Library.ok_inj hemp
                obtain rfl := Library.ok_inj hs1
                let nr := LinkEffect.emptiedRow
                  { n1 with failed := { address := n1.address, «until» := core.num.U64.saturating_add now s2.unreachable_ms } }
                obtain ⟨_, _, hback⟩ := places_slice_index_mut_set s2.neighbours him nr
                refine ⟨by dsimp only; omega,
                  fun j hne => by dsimp only; rw [hback, List.getElem?_set_ne (Ne.symm hne), hq.2],
                  fun _ n hn hpn => by
                    dsimp only at hn; rw [hback, List.getElem?_set_self (by rw [s2.neighbours.property]; exact hlt8)] at hn
                    obtain rfl := Option.some.inj hn; simp [nr, LinkEffect.emptiedRow, LinkEffect.isPending] at hpn⟩
            · rw [ite_eq_right hge] at hs1; obtain rfl := Library.ok_inj hs1
              exact ⟨le_refl _, fun _ _ => rfl, fun _ n hn _ _ ⟨_, hle'⟩ => by
                rw [hget] at hn; obtain rfl := Option.some.inj hn; exact hge hle'⟩
        · rw [ite_eq_right hsent] at hs1; obtain rfl := Library.ok_inj hs1
          exact ⟨le_refl _, fun _ _ => rfl, fun _ n hn _ hs => by
            rw [hget] at hn; obtain rfl := Option.some.inj hn; exact absurd hs hsent⟩
    obtain ⟨hmono, hkeep, hpost⟩ := ih s1 fin at1 (by omega) (by omega) hrun
    refine ⟨le_trans hstep.1 hmono,
      fun j hj => (hkeep j (by omega)).trans (hstep.2.1 j (by omega)),
      fun hlt32 j hj1 hj2 n hn hpn hsent => ?_⟩
    by_cases hjeq : j = at_.val
    · subst hjeq
      rw [hkeep at_.val (by omega)] at hn
      exact hstep.2.2 (by omega) n hn hpn hsent
    · exact hpost hlt32 j (by omega) hj2 n hn hpn hsent

private theorem places_fail_due_arp_post {st fin : PLink} {now : U64}
    (hrun : Link.fail_due_arp placesMem st now = ok fin) :
    st.owed_up_len.val ≤ fin.owed_up_len.val ∧
    (fin.owed_up_len.val < 32 →
      ∀ j < 8, ∀ n, fin.neighbours.val[j]? = some n →
        LinkEffect.isPending n.kept = true → n.sent = ARP_ATTEMPTS →
        ¬ (LinkEffect.spacedNow n.asked now = true ∧ n.failed.until.val ≤ now.val)) := by
  have h := places_fail_due_arp_loop_post now 8 st fin 0#usize rfl (by decide) hrun
  exact ⟨h.1, fun hlt j hj => h.2.2 hlt j (Nat.zero_le _) hj⟩


private theorem places_fail_due_arp_keeps {st fin : PLink} {now : U64}
    (hrun : Link.fail_due_arp placesMem st now = ok fin) :
    fin.now = st.now ∧ fin.nd = st.nd ∧ fin.due = st.due ∧
    fin.deferred = st.deferred ∧ fin.addresses_len = st.addresses_len ∧
    st.owed_up_len.val ≤ fin.owed_up_len.val := by
  have hloop : ∀ (k : Nat) (s0 s1 : PLink) (at_ : Usize), 8 - at_.val = k → at_.val ≤ 8 →
      Link.fail_due_arp_loop placesMem s0 now at_ = ok s1 →
      s1.now = s0.now ∧ s1.nd = s0.nd ∧ s1.due = s0.due ∧
      s1.deferred = s0.deferred ∧ s1.addresses_len = s0.addresses_len ∧
      s0.owed_up_len.val ≤ s1.owed_up_len.val := by
    intro k; induction k with
    | zero =>
      intro s0 s1 at_ _ _ hr
      rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok,
        ite_eq_right (by scalar_tac)] at hr
      obtain rfl := Library.ok_inj hr; exact ⟨rfl, rfl, rfl, rfl, rfl, le_refl _⟩
    | succ k ih =>
      intro s0 s1 at_ _ _ hr
      rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok,
        ite_eq_left (by scalar_tac)] at hr
      obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨m, hm, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
      have hat1v : at1.val = at_.val + 1 := by rw [Library.add_val hat1]; rfl
      have hm_k : m.now = s0.now ∧ m.nd = s0.nd ∧ m.due = s0.due ∧
          m.deferred = s0.deferred ∧ m.addresses_len = s0.addresses_len ∧
          s0.owed_up_len.val ≤ m.owed_up_len.val := by
        split at hm
        · split at hm
          · obtain ⟨_, _, hm⟩ := Library.bind_ok_inv hm
            split at hm
            · split at hm
              · obtain ⟨_, _, hm⟩ := Library.bind_ok_inv hm
                obtain ⟨⟨b2, s2⟩, hqu, hm⟩ := Library.bind_ok_inv hm; simp only [Std.uncurry_apply_pair] at hm
                have hq : s2.now = s0.now ∧ s2.nd = s0.nd ∧ s2.due = s0.due ∧
                    s2.deferred = s0.deferred ∧ s2.addresses_len = s0.addresses_len ∧
                    s0.owed_up_len.val ≤ s2.owed_up_len.val := by
                  cases (LinkEffect.queue_up_effect placesMem s0 _ _ b2 s2).mp hqu with
                  | full => exact ⟨rfl, rfl, rfl, rfl, rfl, le_refl _⟩
                  | @queued _ _ len _ _ _ _ _ _ _ _ hcnt => exact ⟨rfl, rfl, rfl, rfl, rfl, by dsimp only; omega⟩
                split at hm
                · obtain ⟨⟨_, _⟩, _, hm⟩ := Library.bind_ok_inv hm; simp only [Std.uncurry_apply_pair] at hm
                  obtain ⟨⟨_, _⟩, _, hm⟩ := Library.bind_ok_inv hm; simp only [Std.uncurry_apply_pair] at hm
                  simp only [lift, Std.bind_ok] at hm
                  obtain ⟨_, _, hm⟩ := Library.bind_ok_inv hm; obtain rfl := Library.ok_inj hm
                  exact hq
                · obtain rfl := Library.ok_inj hm; exact hq
              · obtain rfl := Library.ok_inj hm; exact ⟨rfl, rfl, rfl, rfl, rfl, le_refl _⟩
            · obtain rfl := Library.ok_inj hm; exact ⟨rfl, rfl, rfl, rfl, rfl, le_refl _⟩
          · obtain rfl := Library.ok_inj hm; exact ⟨rfl, rfl, rfl, rfl, rfl, le_refl _⟩
        · obtain rfl := Library.ok_inj hm; exact ⟨rfl, rfl, rfl, rfl, rfl, le_refl _⟩
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih m s1 at1 (by omega) (by omega) hr
      exact ⟨h1.trans hm_k.1, h2.trans hm_k.2.1, h3.trans hm_k.2.2.1, h4.trans hm_k.2.2.2.1,
        h5.trans hm_k.2.2.2.2.1, le_trans hm_k.2.2.2.2.2 h6⟩
  exact hloop 8 st fin 0#usize rfl (by decide) hrun

private theorem places_prepare_arp_keeps {now : U64} {t l : PLink}
    (ha : LinkEffect.PrepareArp placesMem now t none l) :
    l.now = t.now ∧ l.nd = t.nd ∧ l.due = t.due ∧
    l.deferred = t.deferred ∧ l.addresses_len = t.addresses_len ∧
    t.owed_up_len.val ≤ l.owed_up_len.val := by
  cases ha with
  | quiet _ => exact ⟨rfl, rfl, rfl, rfl, rfl, le_refl _⟩
  | request _ hreq =>
    cases (LinkEffect.request_header_effect placesMem t none l).mp hreq with
    | early _ => exact ⟨rfl, rfl, rfl, rfl, rfl, le_refl _⟩
    | scanned _ hfail hscan =>
      have hk := places_fail_due_arp_keeps hfail
      have hfr := hscan.frame
      rw [hfr]; exact hk

/-! ## 3. Pending IPv4 lookup timeliness -/

/-- After `Link::prepare` returns `none` with `deferred = .Never` at time `ms`
(`ms.val = v.ms < U64.max`), every pending IPv4 lookup on an Ethernet `Places`
port that owns an IPv4 address satisfies `v.ms < lk.last + 1000`. -/
theorem places_lookup_v4_pending_in_time {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {l0 l : PLink} {ms : U64} {j : Nat} {n : Neighbour} {lk : Lookup}
    (h : PlacesLinkStateRel p set v l) (hcb : PlacesCreditBound l) (heth : l.medium = .Ethernet)
    (hdef : l.deferred = .Never)
    (hprep : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare placesMem l0 ms = ok (none, l))
    (hms : ms.val = v.ms) (hms_lt : ms.val < U64.max)
    (hj : j < 8) (hn : l.neighbours.val[j]? = some n) (hpend : LinkEffect.isPending n.kept = true)
    (hlk : lk ∈ v.lookups) (hhop : lk.hop = (p, (core.num.U32.to_be_bytes n.address).val))
    (huniq : ∀ lk1 ∈ v.lookups, lk1.hop = lk.hop → lk1 = lk)
    (hown4 : ∃ own ∈ v.own p, own.length = 4) :
    v.ms < lk.last + 1000 := by
  have hkept_or : n.kept = .Wanted ∨ n.kept = .Unresolved := by
    cases hk : n.kept <;> rw [hk] at hpend <;> simp [LinkEffect.isPending] at hpend ⊢
  obtain ⟨hwant, hsent_le, hnever_zero, _, _, lk1, hlk1_mem, hlk1_hop, _, hasked_le⟩ :=
    (h.lookup_inv heth).v4_lookups n (List.mem_of_getElem? hn) hkept_or
  have hlk_eq : lk1 = lk := huniq lk1 hlk1_mem (hlk1_hop.trans hhop.symm)
  subst hlk_eq
  have hfail_le := ((h.lookup_inv heth).v4_failed_le n (List.mem_of_getElem? hn)).2
  have haddr_ne0 : l.addresses_len ≠ 0#usize := by
    obtain ⟨own, hown_mem, hown_len⟩ := hown4
    unfold View.own at hown_mem
    cases hp : v.ports[p]? with
    | none => rw [hp] at hown_mem; cases hown_mem
    | some opt =>
      rw [hp] at hown_mem; cases opt with
      | none => cases hown_mem
      | some s0 =>
        obtain ⟨c, hc_mem, hc_eq⟩ := List.mem_map.mp hown_mem
        cases ha : c.address with
        | V4 a =>
          have hmem := (h.own_inv heth).v4_mem a (by
            unfold View.own; rw [hp]; exact List.mem_map.mpr ⟨c, hc_mem, by rw [ha]; rfl⟩)
          intro h0; rw [h0] at hmem; simp at hmem
        | V6 a =>
          rw [ha] at hc_eq; change a.val = own at hc_eq
          rw [← hc_eq, a.property] at hown_len; cases hown_len
  have hnow_and_arp : l.now.val = v.ms ∧
      ∃ t, t.now = l.now ∧ LinkEffect.PrepareArp placesMem l.now t none l := by
    cases (LinkEffect.prepare_effect placesMem l0 ms none l).mp hprep with
    | @due s1 s2 s3 _ _ due _ hs _ _ _ _ _ _ ha =>
      obtain ⟨hs1n, hs3n, _, _⟩ := places_prepare_settle_now hs
      have hk := places_prepare_arp_keeps ha
      have hnow_eq : l.now.val = v.ms := by
        have h1 : l.now = LinkEffect.advancedNow l0.now ms := by rw [hk.1]; exact hs3n.trans hs1n
        have h2 : min ms.val (U64.max - 1) ≤ l.now.val := by rw [h1, LinkEffect.advancedNow_val]; omega
        have h3 := (h.asked_inv heth).now_le_ms
        omega
      have hl_s1 : s1.now = l.now := hs3n.symm.trans hk.1.symm
      exact ⟨hnow_eq, { s3 with due := due }, hk.1.symm, hl_s1 ▸ ha⟩
    | @idle s1 s2 s3 _ _ hs _ _ _ ha =>
      obtain ⟨hs1n, hs3n, _, _⟩ := places_prepare_settle_now hs
      have hk := places_prepare_arp_keeps ha
      have hnow_eq : l.now.val = v.ms := by
        have h1 : l.now = LinkEffect.advancedNow l0.now ms := by rw [hk.1]; exact hs3n.trans hs1n
        have h2 : min ms.val (U64.max - 1) ≤ l.now.val := by rw [h1, LinkEffect.advancedNow_val]; omega
        have h3 := (h.asked_inv heth).now_le_ms
        omega
      have hl_s1 : s1.now = l.now := hs3n.symm.trans hk.1.symm
      exact ⟨hnow_eq, s3, hk.1.symm, hl_s1 ▸ ha⟩
    | @held s1 s2 s3 _ _ hheld hh =>
      have hdef3 : l.deferred = s3.deferred := by cases hh <;> rfl
      rw [hdef] at hdef3
      rw [← hdef3] at hheld; simp [LinkEffect.deferredAt] at hheld
  obtain ⟨hnow_eq, t, htnow, ha⟩ := hnow_and_arp
  have hquiet : l.now < l.arp_due → v.ms < lk1.last + 1000 := by
    intro hlt_due
    have hle := h.extra.arp_due_le_pending haddr_ne0 j hj n hn hpend hwant
    have hlt_val : l.now.val < l.arp_due.val := hlt_due
    have hrt := LinkEffect.readyTime_val n
    cases ha_n : n.asked with
    | Never =>
      have hz := hnever_zero ha_n
      have hne3 : n.sent ≠ ARP_ATTEMPTS := by
        rw [hz]; intro hc; have := congrArg UScalar.val hc; simp [LinkEffect.arp_attempts_eq] at this
      rw [ite_eq_right hne3] at hle
      rw [ha_n] at hrt; simp [LinkLayerState.whenReady] at hrt; omega
    | At t0 =>
      have ht0_le : t0.val ≤ lk1.last := (hasked_le t0 ha_n).1
      have hf_le : n.failed.until.val ≤ t0.val + 1 := hfail_le t0 ha_n
      rw [ha_n] at hrt; simp [LinkLayerState.whenReady] at hrt
      split at hle <;> omega
  cases ha with
  | quiet hlt => exact hquiet hlt
  | request _ hreq =>
    cases (LinkEffect.request_header_effect placesMem t none l).mp hreq with
    | early hlt => exact hquiet hlt
    | @scanned sA _ _ _ hfail hscan =>
      cases hscan with
      | @idle idx cnt _ _ hwanted hlen hmiss _ _ =>
        have hcnt8 : cnt = 8#usize := Library.ok_inj (hlen.symm.trans (Effect.Interface.places_neighbours_len_eq sA))
        subst hcnt8; subst hmiss
        have hsA_now : sA.now = t.now := (places_fail_due_arp_keeps hfail).1
        dsimp only at hnow_eq
        by_cases hlt3 : n.sent.val < 3
        · have hj_le : j ≤ UScalar.cMax .Usize := Nat.le_trans (Nat.le_of_lt hj) (by decide)
          let jU : Usize := UScalar.ofNat j hj_le
          have hskip : LinkEffect.WantedSkip placesMem sA sA.now jU := by
            cases (LinkEffect.wanted_effect placesMem sA sA.now 8#usize).mp (hsA_now ▸ hwanted) with
            | unaddressed _ h0 => exact absurd h0 haddr_ne0
            | scan hlen2 _ hfirst =>
              have h8 : _ = 8#usize := Library.ok_inj (hlen2.symm.trans (Effect.Interface.places_neighbours_len_eq sA))
              subst h8
              cases hfirst with
              | none hall => exact hall jU (Nat.zero_le _) (by change j < (8#usize : Usize).val; exact hj)
              | hit _ hlt _ hhit => cases hhit; omega
          cases hskip with
          | @skip _ n' asRef read waits =>
            change Array.Insts.CoreConvertAsRefSlice.as_ref sA.neighbours = ok _ at asRef
            rw [LinkLayerState.array_as_ref_eq] at asRef; obtain rfl := Library.ok_inj asRef
            obtain ⟨_, hget2⟩ := places_slice_get_eq sA.neighbours read
            have hget2' : sA.neighbours.val[j]? = some n' := by simpa [jU] using hget2
            rw [hn] at hget2'; obtain rfl := Option.some.inj hget2'
            have hnot_sp : ¬ LinkEffect.spacedNow n.asked sA.now = true := by
              intro hsp
              have ht := (LinkEffect.asksNow_eq_true n sA.now).mpr ⟨hpend, hwant, hlt3, hsp⟩
              rw [ht] at waits; cases waits
            cases ha_n : n.asked with
            | Never => exact absurd (by simp [LinkEffect.spacedNow]) (ha_n ▸ hnot_sp)
            | At t0 =>
              have ht0_le : t0.val ≤ lk1.last := (hasked_le t0 ha_n).1
              rw [ha_n, LinkEffect.spacedNow_iff] at hnot_sp; omega
        · have hsent3 : n.sent = ARP_ATTEMPTS := by
            apply UScalar.eq_of_val_eq
            have ha3 : ARP_ATTEMPTS.val = 3 := by simp [LinkEffect.arp_attempts_eq]
            omega
          have hlt32 : sA.owed_up_len.val < 32 := by
            have hpos : 0 < pending4Count sA := by
              unfold pending4Count
              exact List.countP_pos_iff.mpr ⟨n, List.mem_of_getElem? hn, hpend⟩
            have hcbv := hcb; unfold PlacesCreditBound pending4Count pending6Count at hcbv
            dsimp only at hcbv; unfold pending4Count at hpos; omega
          have hpost := (places_fail_due_arp_post hfail).2 hlt32 j hj n hn hpend hsent3
          rw [← hsA_now] at hpost
          cases ha_n : n.asked with
          | Never =>
            have hz := hnever_zero ha_n
            rw [hz] at hsent3; have := congrArg UScalar.val hsent3; simp [LinkEffect.arp_attempts_eq] at this
          | At t0 =>
            have ht0_le : t0.val ≤ lk1.last := (hasked_le t0 ha_n).1
            have hf_le : n.failed.until.val ≤ t0.val + 1 := hfail_le t0 ha_n
            rw [ha_n, LinkEffect.spacedNow_iff] at hpost
            omega


/-! ## 4. `ready_ns` and `discovery::Link::timers` postconditions for IPv6 -/

private theorem places_ready_ns_loop_skip (s : PLink) (now : U64) :
    ∀ (k : Nat) (place : Usize), 8 - place.val = k → place.val ≤ 8 →
      discovery.Link.ready_ns_loop placesMem s.medium s.receive_limit s.device_mtu s.address
        s.addresses s.addresses_len s.ipv4_broadcasts s.broadcasts_capacity s.broadcasts_len
        s.neighbours s.neighbours_used s.neighbour_hint s.keep_ms s.unreachable_ms
        s.nd.own s.nd.own_len s.nd.cache s.nd.routers s.nd.base_reachable_ms s.nd.reachable_ms
        s.nd.retrans_ms s.nd.cur_hop_limit s.nd.link_mtu s.nd.dad_transmits s.nd.solicitations
        s.nd.solicit_at s.nd.random s.nd.nonces s.nd.generation s.nd.router_told s.nd.router_next
        s.nd.dests s.nd.enabled s.nd.enabled_at s.nd.rs_delay s.nd.last_rs s.nd.ns_unheld
        s.nd.dest_next s.owed s.owed_start s.owed_len s.owed_up s.owed_up_start s.owed_up_len
        s.upward_notices s.now s.due s.arp_due s.deferred s.last_deferral s.prior_deferral
        now 8#usize s.nd.cache.to_slice place = ok 8#usize →
      ∀ j, place.val ≤ j → j < 8 → ∀ n, s.nd.cache.val[j]? = some n →
        n.address ≠ 0#u128 → n.want_ns ≠ .Nothing →
        when_elapsed n.ns_spaced_from now s.nd.retrans_ms = ok false := by
  intro k; induction k with
  | zero => intro place _ _ _ j h1 h2; omega
  | succ k ih =>
    intro place hk hle hrun j hj1 hj2 n hgn hne0 hwant
    have hlt8 : place < 8#usize := by scalar_tac
    rw [discovery.Link.ready_ns_loop.eq_1, ite_eq_left hlt8] at hrun
    obtain ⟨row, hrow, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, hget⟩ := places_slice_get_eq s.nd.cache hrow
    obtain ⟨b, hb, hrun⟩ := Library.bind_ok_inv hrun
    have hb_iff : b = true ↔ row.want_ns = .Nothing := by
      cases hw : row.want_ns <;> rw [hw] at hb <;> obtain rfl := Library.ok_inj hb <;> simp
    obtain ⟨b1, hb1, hrun⟩ := Library.bind_ok_inv hrun
    unfold discovery.Link.ns_ready at hb1
    split at hrun
    · have h8 := congrArg UScalar.val (Library.ok_inj hrun)
      have h8v : (8#usize : Usize).val = 8 := rfl; omega
    · rename_i hcond
      obtain ⟨pl1, hpl1, hrun⟩ := Library.bind_ok_inv hrun
      have hpl1v : pl1.val = place.val + 1 := by rw [Library.add_val hpl1]; rfl
      by_cases hjeq : j = place.val
      · subst hjeq
        rw [hget] at hgn; obtain rfl := Option.some.inj hgn
        cases hb1_val : b1 with
        | false => rw [hb1_val] at hb1; exact hb1
        | true =>
          exfalso; apply hcond
          have hbf : b = false := by cases hbv : b with | false => rfl | true => exact absurd (hb_iff.mp hbv) hwant
          simp [hne0, hbf, hb1_val]
      · exact ih pl1 (by omega) (by omega) hrun j (by omega) hj2 n hgn hne0 hwant

private theorem places_nd_ready_len_zero_ns_false {s : PLink} {now : U64} {len : Usize}
    (hnd : discovery.Link.nd_ready_len placesMem s now = ok len) (hnot : ¬ (len > 0#usize))
    {src : U128} (hsrc : nd.Nd.assigned_source placesMem s.nd = ok src) (hsrc_ne : src ≠ 0#u128)
    {j : Nat} (hj : j < 8) {n : nd.Neighbour6} (hgn : s.nd.cache.val[j]? = some n)
    (hne0 : n.address ≠ 0#u128) (hwant : n.want_ns ≠ .Nothing) :
    when_elapsed n.ns_spaced_from now s.nd.retrans_ms = ok false := by
  unfold discovery.Link.nd_ready_len at hnd
  obtain ⟨dad, _, hnd⟩ := Library.bind_ok_inv hnd
  by_cases hdad : dad < s.nd.own_len
  · rw [ite_eq_left hdad] at hnd
    obtain ⟨_, _, hnd⟩ := Library.bind_ok_inv hnd
    obtain ⟨_, _, hnd⟩ := Library.bind_ok_inv hnd
    obtain ⟨_, _, hnd⟩ := Library.bind_ok_inv hnd
    obtain ⟨i, _, hnd⟩ := Library.bind_ok_inv hnd
    have hv := Library.add_val hnd
    have hhd : HEADER.val = 14 := by simp [LinkEffect.header_eq]
    exfalso; apply hnot; change 0 < len.val; omega
  · rw [ite_eq_right hdad] at hnd
    obtain ⟨ns, hns, hnd⟩ := Library.bind_ok_inv hnd
    rw [Effect.Interface.places_cache_len_eq, Std.bind_ok] at hnd
    by_cases hnslt : ns < 8#usize
    · rw [ite_eq_left hnslt] at hnd
      obtain ⟨i2, hi2, hnd⟩ := Library.bind_ok_inv hnd
      obtain ⟨i3, hi3, hnd⟩ := Library.bind_ok_inv hnd
      have hv1 := Library.add_val hi2; have hv2 := Library.add_val hi3; have hv3 := Library.add_val hnd
      have h24 : (24#usize : Usize).val = 24 := rfl
      exfalso; apply hnot; change 0 < len.val; omega
    · have hns8 : ns = 8#usize := by
        unfold discovery.Link.ready_ns at hns
        rw [Effect.Interface.places_cache_len_eq, Std.bind_ok, hsrc, Std.bind_ok,
          ite_eq_right hsrc_ne] at hns
        obtain ⟨sl, hsl, hns⟩ := Library.bind_ok_inv hns
        change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok sl at hsl
        rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
        have hle8 : ∀ (k : Nat) (pl : Usize), 8 - pl.val = k → pl.val ≤ 8 →
            discovery.Link.ready_ns_loop placesMem s.medium s.receive_limit s.device_mtu s.address
              s.addresses s.addresses_len s.ipv4_broadcasts s.broadcasts_capacity s.broadcasts_len
              s.neighbours s.neighbours_used s.neighbour_hint s.keep_ms s.unreachable_ms
              s.nd.own s.nd.own_len s.nd.cache s.nd.routers s.nd.base_reachable_ms s.nd.reachable_ms
              s.nd.retrans_ms s.nd.cur_hop_limit s.nd.link_mtu s.nd.dad_transmits s.nd.solicitations
              s.nd.solicit_at s.nd.random s.nd.nonces s.nd.generation s.nd.router_told s.nd.router_next
              s.nd.dests s.nd.enabled s.nd.enabled_at s.nd.rs_delay s.nd.last_rs s.nd.ns_unheld
              s.nd.dest_next s.owed s.owed_start s.owed_len s.owed_up s.owed_up_start s.owed_up_len
              s.upward_notices s.now s.due s.arp_due s.deferred s.last_deferral s.prior_deferral
              now 8#usize s.nd.cache.to_slice pl = ok ns → ns.val ≤ 8 := by
          intro k; induction k with
          | zero =>
            intro pl _ _ hr
            rw [discovery.Link.ready_ns_loop.eq_1, ite_eq_right (by scalar_tac)] at hr
            obtain rfl := Library.ok_inj hr; decide
          | succ k ih =>
            intro pl _ _ hr
            rw [discovery.Link.ready_ns_loop.eq_1, ite_eq_left (by scalar_tac)] at hr
            obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
            obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
            obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
            split at hr
            · obtain rfl := Library.ok_inj hr; omega
            · obtain ⟨pl1, hpl1, hr⟩ := Library.bind_ok_inv hr
              have hpl1v : pl1.val = pl.val + 1 := by rw [Library.add_val hpl1]; rfl
              exact ih pl1 (by omega) (by omega) hr
        have hle := hle8 8 0#usize rfl (by decide) hns
        apply UScalar.eq_of_val_eq
        have hge : 8 ≤ ns.val := by scalar_tac
        have h8v : (8#usize : Usize).val = 8 := rfl
        omega
      subst hns8
      unfold discovery.Link.ready_ns at hns
      rw [Effect.Interface.places_cache_len_eq, Std.bind_ok, hsrc, Std.bind_ok,
        ite_eq_right hsrc_ne] at hns
      obtain ⟨sl, hsl, hns⟩ := Library.bind_ok_inv hns
      change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok sl at hsl
      rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
      exact places_ready_ns_loop_skip s now 8 0#usize rfl (by decide) hns j (Nat.zero_le _) hj n hgn hne0 hwant

/-! ## 5. Pending non-tentative IPv6 lookup timeliness -/

/-- After `Link::prepare` returns `none` with `deferred = .Never` at time `ms`
(`ms.val = v.ms < U64.max - 1`), every pending IPv6 lookup on a non-tentative
Ethernet `Places` port satisfies `v.ms < lk.last + 1000`. -/
theorem places_lookup_v6_pending_non_tentative_in_time {R : Type} {p : Nat} {set : PortSet}
    {v : View R} {l0 l : PLink} {ms : U64} {j : Nat} {n : nd.Neighbour6} {lk : Lookup}
    (h : PlacesLinkStateRel p set v l) (hcb : PlacesCreditBound l) (heth : l.medium = .Ethernet)
    (hnontent : ¬ (l.medium = .Ethernet ∧
      nd.Nd.assigned_source placesMem l.nd = ok 0#u128 ∧
      nd.Nd.has_tentative placesMem l.nd = ok true))
    (hdef : l.deferred = .Never)
    (hprep : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare placesMem l0 ms = ok (none, l))
    (hms : ms.val = v.ms) (hms_lt : ms.val < U64.max - 1)
    (hj : j < 8) (hn : l.nd.cache.val[j]? = some n) (hpend : isPending6 n = true)
    (_hlk : lk ∈ v.lookups) (hhop : lk.hop = (p, (core.num.U128.to_be_bytes n.address).val))
    (huniq : ∀ lk1 ∈ v.lookups, lk1.hop = lk.hop → lk1 = lk) :
    v.ms < lk.last + 1000 := by
  obtain ⟨hne0, hrf, hinc⟩ := (isPending6_eq_true n).mp hpend
  obtain ⟨_, _, _, _, lk1, hlk1_mem, hlk1_hop, _, hwn_bounds, hsp_le, _, _⟩ :=
    (h.lookup_inv heth).v6_lookups n (List.mem_of_getElem? hn) hne0 hrf hinc
  have hlk_eq : lk1 = lk := huniq lk1 hlk1_mem (hlk1_hop.trans hhop.symm)
  subst hlk_eq
  have hret1000 : l.nd.retrans_ms = 1000#u64 := (h.own_inv heth).retrans_ms_eq
  have hsrc_ok : ∃ src, nd.Nd.assigned_source placesMem l.nd = ok src ∧
      (src ≠ 0#u128 ∨ (src = 0#u128 ∧ nd.Nd.has_tentative placesMem l.nd = ok false)) := by
    obtain ⟨src, hsrc⟩ := Top.places_nd_assigned_source_ok l.nd h.inv.own_len_le
    obtain ⟨bt, hbt⟩ := Top.places_nd_has_tentative_ok l.nd h.inv.own_len_le
    by_cases h0 : src = 0#u128
    · subst h0
      cases bt with
      | true => exact False.elim (hnontent ⟨heth, hsrc, hbt⟩)
      | false => exact ⟨0#u128, hsrc, Or.inr ⟨rfl, hbt⟩⟩
    · exact ⟨src, hsrc, Or.inl h0⟩
  have hlt32 : l.owed_up_len.val < 32 := by
    have hpos : 0 < pending6Count l := List.countP_pos_iff.mpr ⟨n, List.mem_of_getElem? hn, hpend⟩
    have hcbv := hcb; unfold PlacesCreditBound at hcbv; omega
  cases (LinkEffect.prepare_effect placesMem l0 ms none l).mp hprep with
  | @held s1 s2 s3 _ _ hheld hh =>
    have hdef3 : l.deferred = s3.deferred := by cases hh <;> rfl
    rw [hdef] at hdef3; rw [← hdef3] at hheld; simp [LinkEffect.deferredAt] at hheld
  | idle hs _ _ hnotdue ha =>
    obtain ⟨hs1n, hs3n, _, _⟩ := places_prepare_settle_now hs
    have hk := places_prepare_arp_keeps ha
    have hnow_eq : l.now.val = v.ms := by
      have h1 : l.now = LinkEffect.advancedNow l0.now ms := by rw [hk.1]; exact hs3n.trans hs1n
      have h2 : min ms.val (U64.max - 1) ≤ l.now.val := by rw [h1, LinkEffect.advancedNow_val]; omega
      have h3 := (h.asked_inv heth).now_le_ms; omega
    have hlt_due : l.now.val < l.due.val := by
      rw [hk.1, hk.2.2.1, hs3n]; exact Nat.lt_of_not_ge hnotdue
    by_cases hwn : n.want_ns = .Nothing
    · have hdl := h.extra.due_le_cache j hj n hn hne0
      obtain ⟨hsince_le, hdl_le⟩ := hwn_bounds hwn
      omega
    · obtain ⟨hnever, hat_le⟩ :=
        let ⟨src, hsrc, hcase⟩ := hsrc_ok
        h.extra.due_le_ns ⟨src, hsrc, hcase.elim Or.inl (fun hp => Or.inr hp.2)⟩ j hj n hn hne0 hwn
      cases hsp : n.ns_spaced_from with
      | Never => have hz := hnever hsp; omega
      | At t0 =>
        have ht0 := hsp_le t0 hsp
        have hle := hat_le t0 hsp
        have hrv : l.nd.retrans_ms.val = 1000 := by rw [hret1000]; rfl
        omega
  | @due s1 s2 s3 _ _ _ _ hs _ _ hdue hndlen hnotpos _ ha =>
    obtain ⟨hs1n, hs3n, _, _⟩ := places_prepare_settle_now hs
    have hk := places_prepare_arp_keeps ha
    have hnow_eq : l.now.val = v.ms := by
      have h1 : l.now = LinkEffect.advancedNow l0.now ms := by rw [hk.1]; exact hs3n.trans hs1n
      have h2 : min ms.val (U64.max - 1) ≤ l.now.val := by rw [h1, LinkEffect.advancedNow_val]; omega
      have h3 := (h.asked_inv heth).now_le_ms; omega
    have hs3_nd : s3.nd = l.nd := hk.2.1.symm
    have hs1_now : s1.now = l.now := hs3n.symm.trans hk.1.symm
    have hs3_ow : s3.owed_up_len.val < 32 := by have := hk.2.2.2.2.2; dsimp only at this; omega
    -- Extract a `discovery.Link.timers` run producing `t1` with `t1.nd = l.nd` and `t1.owed_up_len < 32`
    have htimers_run : ∃ t0 t1, discovery.Link.timers placesMem t0 l.now = ok t1 ∧
        t1.nd = l.nd ∧ t1.owed_up_len.val < 32 := by
      cases hs.prune with
      | empty _ =>
        cases hs.timers with
        | early hnd => exact absurd hdue hnd
        | due _ htim => exact ⟨s1, s2, hs1_now ▸ htim, hs3_nd, hs3_ow⟩
      | owed _ hpr =>
        rw [LinkEffect.prune_owed_eq] at hpr
        obtain ⟨settled, hst, hexp⟩ := Library.bind_ok_inv hpr
        have hke := LinkEffect.expire_anycast_owed_keeps_parts placesMem hexp
        split at hst
        · exact ⟨s2, settled, hs1_now ▸ hst, hke.nd.symm.trans hs3_nd, by rw [← hke.owed_up_len]; exact hs3_ow⟩
        · rename_i hnot2; obtain rfl := Library.ok_inj hst
          rw [hke.due] at hdue; exact absurd hdue hnot2
    obtain ⟨t0, t1, htim, ht1_nd, ht1_ow⟩ := htimers_run
    have ht1_nodup : ∀ i1 i2, i1 < 8 → i2 < 8 → i1 ≠ i2 →
        ∀ n1 n2, t1.nd.cache.val[i1]? = some n1 → t1.nd.cache.val[i2]? = some n2 →
        n1.address ≠ 0#u128 → n1.address ≠ n2.address := fun i1 i2 h1 h2 hne n1 n2 g1 g2 =>
      h.extra.cache_nodup i1 i2 h1 h2 hne n1 n2 (ht1_nd ▸ g1) (ht1_nd ▸ g2)
    have hpost := places_timers_cache_post htim ht1_nodup ht1_ow j hj n (ht1_nd.symm ▸ hn) hpend
    by_cases hwn : n.want_ns = .Nothing
    · have hnot_both := hpost.1 hwn
      obtain ⟨hsince_le, hdl_le⟩ := hwn_bounds hwn
      have hcdl := (h.extra.cache_deadline_inv j hj n hn hne0).2.2 hrf
      rw [hinc] at hcdl
      have hrv : l.nd.retrans_ms.val = 1000 := by rw [hret1000]; rfl
      have htv : t1.nd.retrans_ms.val = 1000 := by rw [ht1_nd]; exact hrv
      rcases hcdl with hmax | ⟨_, hmin⟩
      · rw [hmax] at hdl_le
        have hmv : core.num.U64.MAX.val = U64.max := LinkLayerState.u64_max_val
        omega
      · by_contra hge
        have hdl_le_now : n.deadline.val ≤ l.now.val := by omega
        have hsince_now : n.since.val + t1.nd.retrans_ms.val ≤ l.now.val := by omega
        exact hnot_both ⟨hdl_le_now, hsince_now⟩
    · have hwe_false : when_elapsed n.ns_spaced_from l.now l.nd.retrans_ms = ok false := by
        obtain ⟨src, hsrc, hcase⟩ := hsrc_ok
        rcases hcase with hsrc_ne | ⟨hsrc0, htentf⟩
        · have hsrc3 : nd.Nd.assigned_source placesMem s3.nd = ok src := by rw [hs3_nd]; exact hsrc
          have hwe3 := places_nd_ready_len_zero_ns_false (hs1_now ▸ hndlen) hnotpos hsrc3 hsrc_ne
            hj (hs3_nd.symm ▸ hn) hne0 hwn
          rw [hs3_nd] at hwe3; exact hwe3
        · subst hsrc0
          have hsrc_t1 : nd.Nd.assigned_source placesMem t1.nd = ok 0#u128 := by rw [ht1_nd]; exact hsrc
          have htent_t1 : nd.Nd.has_tentative placesMem t1.nd = ok false := by rw [ht1_nd]; exact htentf
          have hwe1 := (hpost.2 hwn hsrc_t1).1 htent_t1
          rw [ht1_nd] at hwe1; exact hwe1
      rw [LinkLayerState.when_elapsed_spec] at hwe_false
      have hrv : l.nd.retrans_ms.val = 1000 := by rw [hret1000]; rfl
      cases hsp : n.ns_spaced_from with
      | Never => rw [hsp] at hwe_false; cases Library.ok_inj hwe_false
      | At t0 =>
        have ht0 := hsp_le t0 hsp
        rw [hsp] at hwe_false
        have hf : decide (t0.val + l.nd.retrans_ms.val ≤ l.now.val) = false := Library.ok_inj hwe_false
        have hlt : l.now.val < t0.val + l.nd.retrans_ms.val := by
          by_contra hge; rw [decide_eq_true (Nat.le_of_not_lt hge)] at hf; cases hf
        omega

private theorem noSourceNow6_of_fresh_dad {R : Type} {p : Nat} {set : PortSet}
    {v : View R} {l : PLink}
    (h : PlacesLinkStateRel p set v l) (heth : l.medium = .Ethernet)
    (hsrc0 : nd.Nd.assigned_source placesMem l.nd = ok 0#u128)
    (htent : nd.Nd.has_tentative placesMem l.nd = ok true)
    (hprobed : ∀ k < l.nd.own_len.val, ∀ o, l.nd.own.val[k]? = some o →
      o.state = .Tentative → o.dad.sent ≠ 0#u32)
    (hfresh : ∀ k < l.nd.own_len.val, ∀ o, l.nd.own.val[k]? = some o →
      o.state = .Tentative → o.dad.sent ≠ 0#u32 → v.ms < o.last.val + 1000) :
    v.NoSourceNow6 p := by
  have hunder : ∀ k < l.nd.own_len.val, ∀ o, l.nd.own.val[k]? = some o →
      o.state = .Tentative → v.probed p (core.num.U128.to_be_bytes o.address).val = true := by
    intro k hk o hgo hst
    have hu := h.untested_inv heth
    have hnf : (p, (core.num.U128.to_be_bytes o.address).val) ∉ v.failed :=
      hu.non_duplicate_not_failed k hk o hgo (by rw [hst]; simp)
    have h0 : o.dad.sent ≠ 0#u32 := hprobed k hk o hgo hst
    have hmem := hu.tentative_tested k hk o hgo hst h0
    have hlt1000 := hfresh k hk o hgo hst h0
    unfold View.probed
    rw [show (!v.failed.contains (p, (core.num.U128.to_be_bytes o.address).val)) = true by simp [hnf], Bool.true_and]
    exact List.any_eq_true.mpr ⟨(_, _, o.last.val, nonceOpt o.nonce), hmem, by simp [hlt1000]⟩
  refine ⟨?_, ?_⟩
  · have hloop_true : ∀ (owned : Slice nd.Own) (m : Nat) (at_ : Usize),
        owned.val.length - at_.val = m → at_.val ≤ owned.val.length →
        nd.Nd.has_tentative_loop owned at_ = ok true →
        ∃ k < owned.val.length, ∃ o, owned.val[k]? = some o ∧ o.state = .Tentative := by
      intro owned m; induction m with
      | zero =>
        intro at_ hm hle hr
        rw [nd.Nd.has_tentative_loop.eq_1, ite_eq_right (by scalar_tac)] at hr
        cases Library.ok_inj hr
      | succ m ih =>
        intro at_ hm hle hr
        have hlt : at_ < owned.len := by scalar_tac
        rw [nd.Nd.has_tentative_loop.eq_1, ite_eq_left hlt] at hr
        obtain ⟨o, ho, hr⟩ := Library.bind_ok_inv hr
        have hoget : owned.val[at_.val]? = some o := by
          obtain ⟨o', ho', hv⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec owned at_ (by scalar_tac))
          obtain rfl := Library.ok_inj (ho.symm.trans ho')
          rw [List.getElem?_eq_getElem (by scalar_tac), hv]
        cases hst : o.state with
        | Tentative => exact ⟨at_.val, by omega, o, hoget, hst⟩
        | Assigned | Duplicate =>
          rw [hst] at hr
          simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at hr
          obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
          have hat1v : at1.val = at_.val + 1 := Library.add_val hat1
          exact ih at1 (by omega) (by omega) hr
    have hown_ex : ∃ k < l.nd.own_len.val, ∃ o, l.nd.own.val[k]? = some o ∧ o.state = .Tentative := by
      unfold nd.Nd.has_tentative at htent
      obtain ⟨owned, hown_call, htent⟩ := Library.bind_ok_inv htent
      obtain ⟨holen, hoget_eq⟩ := Top.places_nd_owned_spec h.inv.own_len_le hown_call
      obtain ⟨k, hk, o, hoget, hst⟩ := hloop_true owned owned.val.length 0#usize (by simp) (Nat.zero_le _) htent
      have hkl : k < l.nd.own_len.val := by rw [← holen]; exact hk
      exact ⟨k, hkl, o, (hoget_eq k hkl).symm.trans hoget, hst⟩
    obtain ⟨k, hk, o, hgo, hst⟩ := hown_ex
    have hna := (h.own_inv heth).tentative_non_anycast k hk o hgo hst
    exact ⟨(core.num.U128.to_be_bytes o.address).val, (h.own_inv heth).v6_own k hk o hgo hna,
      (core.num.U128.to_be_bytes o.address).property, hunder k hk o hgo hst⟩
  · intro own hown_mem h16
    let a : Std.Array U8 16#usize := Std.Array.make 16#usize own h16
    have ha_val : a.val = own := by simp [a, Std.Array.make, Std.Array.from_val]
    obtain ⟨k, hk, o, hgo, haddr_eq, hany⟩ := (h.own_inv heth).v6_mem a (ha_val.symm ▸ hown_mem)
    have ho_bytes : (core.num.U128.to_be_bytes o.address).val = own := by
      rw [haddr_eq, AddressOctets.u128_to_from, ha_val]
    cases hst : o.state with
    | Assigned =>
      exact False.elim (places_assigned_source_zero_inv h.inv
        (fun i hi o' hg => ((h.own_inv heth).v6_valid i hi o' hg).1) hsrc0 k hk o hgo hst hany)
    | Duplicate =>
      exact Or.inl (ho_bytes ▸ ((h.untested_inv heth).duplicate_failed k hk o hgo hst).2)
    | Tentative =>
      exact Or.inr (ho_bytes ▸ hunder k hk o hgo hst)

/-- After `Link::prepare` returns `none` with `deferred = .Never` at time `ms`
(`ms.val = v.ms < U64.max - 1`), every pending IPv6 lookup on a tentative-only
Ethernet `Places` port has no usable IPv6 source (`v.NoSourceNow6 p`) and
satisfies `v.ms < lk.last + 3000`. -/
theorem places_lookup_v6_pending_tentative_in_time {R : Type} {p : Nat} {set : PortSet}
    {v : View R} {l0 l : PLink} {ms : U64} {j : Nat} {n : nd.Neighbour6} {lk : Lookup}
    (h : PlacesLinkStateRel p set v l) (hcb : PlacesCreditBound l) (heth : l.medium = .Ethernet)
    (hsrc0 : nd.Nd.assigned_source placesMem l.nd = ok 0#u128)
    (htent : nd.Nd.has_tentative placesMem l.nd = ok true)
    (hdef : l.deferred = .Never)
    (hprep : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare placesMem l0 ms = ok (none, l))
    (hms : ms.val = v.ms) (hms_lt : ms.val < U64.max - 1)
    (hj : j < 8) (hn : l.nd.cache.val[j]? = some n) (hpend : isPending6 n = true)
    (_hlk : lk ∈ v.lookups) (hhop : lk.hop = (p, (core.num.U128.to_be_bytes n.address).val))
    (huniq : ∀ lk1 ∈ v.lookups, lk1.hop = lk.hop → lk1 = lk) :
    v.NoSourceNow6 p ∧ v.ms < lk.last + 3000 := by
  obtain ⟨hne0, hrf, hinc⟩ := (isPending6_eq_true n).mp hpend
  obtain ⟨_, _, _, _, lk1, hlk1_mem, hlk1_hop, _, hwn_bounds, hsp_le, _, _, hsince0, hsent_sp⟩ :=
    (h.lookup_inv heth).v6_lookups n (List.mem_of_getElem? hn) hne0 hrf hinc
  have hlk_eq : lk1 = lk := huniq lk1 hlk1_mem (hlk1_hop.trans hhop.symm)
  subst lk1
  have hret1000 : l.nd.retrans_ms = 1000#u64 := (h.own_inv heth).retrans_ms_eq
  have hrv : l.nd.retrans_ms.val = 1000 := by rw [hret1000]; rfl
  have hbase_le : LinkLayerState.unsendableBaseVal n ≤ lk.last := by
    unfold LinkLayerState.unsendableBaseVal
    by_cases hpos : 0 < n.sent.val
    · simp only [hpos, ↓reduceIte]
      obtain ⟨t0, ht0⟩ := hsent_sp hpos
      rw [ht0]; exact hsp_le t0 ht0
    · simp only [hpos, ↓reduceIte]
      exact hsince0 (UScalar.eq_of_val_eq (by have h0 : (0#u8 : U8).val = 0 := rfl; omega))
  have hwait3000 : LinkLayerState.unsendableWaitVal l.nd.retrans_ms.val = 3000 := by
    unfold LinkLayerState.unsendableWaitVal; rw [hrv]
    have hmu : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
    omega
  have hlt32 : l.owed_up_len.val < 32 := by
    have hpos : 0 < pending6Count l := List.countP_pos_iff.mpr ⟨n, List.mem_of_getElem? hn, hpend⟩
    have hcbv := hcb; unfold PlacesCreditBound at hcbv; omega
  cases (LinkEffect.prepare_effect placesMem l0 ms none l).mp hprep with
  | @held s1 s2 s3 _ _ hheld hh =>
    have hdef3 : l.deferred = s3.deferred := by cases hh <;> rfl
    rw [hdef] at hdef3; rw [← hdef3] at hheld; simp [LinkEffect.deferredAt] at hheld
  | idle hs _ _ hnotdue ha =>
    obtain ⟨hs1n, hs3n, _, _⟩ := places_prepare_settle_now hs
    have hk := places_prepare_arp_keeps ha
    have hnow_eq : l.now.val = v.ms := by
      have h1 : l.now = LinkEffect.advancedNow l0.now ms := by rw [hk.1]; exact hs3n.trans hs1n
      have h2 : min ms.val (U64.max - 1) ≤ l.now.val := by rw [h1, LinkEffect.advancedNow_val]; omega
      have h3 := (h.asked_inv heth).now_le_ms; omega
    have hlt_due : l.now.val < l.due.val := by
      rw [hk.1, hk.2.2.1, hs3n]; exact Nat.lt_of_not_ge hnotdue
    refine ⟨noSourceNow6_of_fresh_dad h heth hsrc0 htent
      (fun k hk_lt o hgo hst h0 => by
        have hdl_ge := h.extra.due_le_dad k hk_lt o hgo hst
        have hdl_le := h.extra.own_dad_zero_deadline k hk_lt o hgo hst h0
        omega)
      (fun k hk_lt o hgo hst hsent_ne => ?_), ?_⟩
    · have hdl_ge := h.extra.due_le_dad k hk_lt o hgo hst
      have hpos : 0 < o.dad.sent.val := by
        have : o.dad.sent.val ≠ 0 := fun hz => hsent_ne (UScalar.eq_of_val_eq hz); omega
      have hdl_eq := (h.extra.own_dad_inv k hk_lt o hgo hst).2.2 hpos
      rw [hrv] at hdl_eq; omega
    · by_cases hwn : n.want_ns = .Nothing
      · have hdl := h.extra.due_le_cache j hj n hn hne0
        obtain ⟨hsince_le, hdl_le⟩ := hwn_bounds hwn
        omega
      · have hdue_le := h.extra.due_le_ns_tentative hsrc0 htent j hj n hn hne0 hwn
        unfold LinkLayerState.unsendableTentativeAt LinkLayerState.activeAt at hdue_le
        rw [hwait3000] at hdue_le
        cases hsp : n.ns_spaced_from with
        | Never =>
          rw [hsp] at hdue_le; dsimp only [LinkLayerState.whenReady] at hdue_le; omega
        | At t0 =>
          have ht0 := hsp_le t0 hsp
          rw [hsp] at hdue_le; dsimp only [LinkLayerState.whenReady] at hdue_le; omega
  | @due s1 s2 s3 _ _ _ _ hs _ _ hdue hndlen hnotpos _ ha =>
    obtain ⟨hs1n, hs3n, _, _⟩ := places_prepare_settle_now hs
    have hk := places_prepare_arp_keeps ha
    have hnow_eq : l.now.val = v.ms := by
      have h1 : l.now = LinkEffect.advancedNow l0.now ms := by rw [hk.1]; exact hs3n.trans hs1n
      have h2 : min ms.val (U64.max - 1) ≤ l.now.val := by rw [h1, LinkEffect.advancedNow_val]; omega
      have h3 := (h.asked_inv heth).now_le_ms; omega
    have hs3_nd : s3.nd = l.nd := hk.2.1.symm
    have hs1_now : s1.now = l.now := hs3n.symm.trans hk.1.symm
    have hs3_ow : s3.owed_up_len.val < 32 := by have := hk.2.2.2.2.2; dsimp only at this; omega
    have htimers_run : ∃ t0 t1, discovery.Link.timers placesMem t0 l.now = ok t1 ∧
        t1.nd = l.nd ∧ t1.owed_up_len.val < 32 := by
      cases hs.prune with
      | empty _ =>
        cases hs.timers with
        | early hnd => exact absurd hdue hnd
        | due _ htim => exact ⟨s1, s2, hs1_now ▸ htim, hs3_nd, hs3_ow⟩
      | owed _ hpr =>
        rw [LinkEffect.prune_owed_eq] at hpr
        obtain ⟨settled, hst, hexp⟩ := Library.bind_ok_inv hpr
        have hke := LinkEffect.expire_anycast_owed_keeps_parts placesMem hexp
        split at hst
        · exact ⟨s2, settled, hs1_now ▸ hst, hke.nd.symm.trans hs3_nd, by rw [← hke.owed_up_len]; exact hs3_ow⟩
        · rename_i hnot2; obtain rfl := Library.ok_inj hst
          rw [hke.due] at hdue; exact absurd hdue hnot2
    obtain ⟨t0, t1, htim, ht1_nd, ht1_ow⟩ := htimers_run
    have ht1_nodup : ∀ i1 i2, i1 < 8 → i2 < 8 → i1 ≠ i2 →
        ∀ n1 n2, t1.nd.cache.val[i1]? = some n1 → t1.nd.cache.val[i2]? = some n2 →
        n1.address ≠ 0#u128 → n1.address ≠ n2.address := fun i1 i2 h1 h2 hne n1 n2 g1 g2 =>
      h.extra.cache_nodup i1 i2 h1 h2 hne n1 n2 (ht1_nd ▸ g1) (ht1_nd ▸ g2)
    have hpost := places_timers_cache_post htim ht1_nodup ht1_ow j hj n (ht1_nd.symm ▸ hn) hpend
    have hdad_post := places_timers_dad_post htim (by omega)
      (by rw [ht1_nd]; exact h.extra.dad_transmits_eq)
      (by rw [ht1_nd]; exact h.extra.own_dad_inv)
    have hprobed_due : ∀ k < l.nd.own_len.val, ∀ o, l.nd.own.val[k]? = some o →
        o.state = .Tentative → o.dad.sent ≠ 0#u32 := by
      have hp3 := places_nd_ready_len_zero_dad_probed
        (by rw [hs3_nd]; exact h.inv.own_len_le)
        (by rw [hs3_nd]; exact h.extra.dad_transmits_eq)
        hndlen hnotpos
        (fun k hk_lt o hgo hst => (h.extra.own_dad_inv k (by rw [← hs3_nd]; exact hk_lt) o (by rw [← hs3_nd]; exact hgo) hst).1)
      intro k hk_lt o hgo hst
      exact hp3 k (by rw [hs3_nd]; exact hk_lt) o (by rw [hs3_nd]; exact hgo) hst
    refine ⟨noSourceNow6_of_fresh_dad h heth hsrc0 htent hprobed_due fun k hk_lt o hgo hst hsent_ne => ?_, ?_⟩
    · have hlt := hdad_post k (by rw [ht1_nd]; exact hk_lt) o (by rw [ht1_nd]; exact hgo) hst hsent_ne
      rw [ht1_nd, hrv] at hlt; omega
    · by_cases hwn : n.want_ns = .Nothing
      · have hnot_both := hpost.1 hwn
        obtain ⟨hsince_le, hdl_le⟩ := hwn_bounds hwn
        have hcdl := (h.extra.cache_deadline_inv j hj n hn hne0).2.2 hrf
        rw [hinc] at hcdl
        have htv : t1.nd.retrans_ms.val = 1000 := by rw [ht1_nd]; exact hrv
        rcases hcdl with hmax | ⟨_, hmin⟩
        · rw [hmax] at hdl_le
          have hmv : core.num.U64.MAX.val = U64.max := LinkLayerState.u64_max_val
          omega
        · by_contra hge
          have hdl_le_now : n.deadline.val ≤ l.now.val := by omega
          have hsince_now : n.since.val + t1.nd.retrans_ms.val ≤ l.now.val := by omega
          exact hnot_both ⟨hdl_le_now, hsince_now⟩
      · have hsrc_t1 : nd.Nd.assigned_source placesMem t1.nd = ok 0#u128 := by rw [ht1_nd]; exact hsrc0
        have htent_t1 : nd.Nd.has_tentative placesMem t1.nd = ok true := by rw [ht1_nd]; exact htent
        rcases (hpost.2 hwn hsrc_t1).2 htent_t1 with hwe_false | hlt_u
        · rw [ht1_nd, LinkLayerState.when_elapsed_spec] at hwe_false
          cases hsp : n.ns_spaced_from with
          | Never => rw [hsp] at hwe_false; cases Library.ok_inj hwe_false
          | At t0 =>
            have ht0 := hsp_le t0 hsp
            rw [hsp] at hwe_false
            have hf : decide (t0.val + l.nd.retrans_ms.val ≤ l.now.val) = false := Library.ok_inj hwe_false
            have hlt : l.now.val < t0.val + l.nd.retrans_ms.val := by
              by_contra hge; rw [decide_eq_true (Nat.le_of_not_lt hge)] at hf; cases hf
            omega
        · rw [ht1_nd, hwait3000] at hlt_u; omega

/-! ## 6. Dropping non-pending unawaited lookups via `Move.ends` -/

/-- Predicate asserting that hop `(p, octs)` corresponds to a live pending
IPv4 or IPv6 neighbour lookup on `l`. -/
def IsPendingOnLink (p : Nat) (l : PLink) (hop : Nat × Octets) : Prop :=
  hop.1 = p ∧
  ((∃ j < 8, ∃ n, l.neighbours.val[j]? = some n ∧ LinkEffect.isPending n.kept = true ∧
      (core.num.U32.to_be_bytes n.address).val = hop.2) ∨
   (∃ j < 8, ∃ n, l.nd.cache.val[j]? = some n ∧ isPending6 n = true ∧
      (core.num.U128.to_be_bytes n.address).val = hop.2))

/-- Iterated `Move.ends`: drops every lookup `lk` with `¬ keep lk` whenever no
held packet awaits `lk.hop`. -/
theorem moves_ends_filter_lookups {R : Type} (rule : rules.Rule R) (v : View R)
    (keep : Lookup → Bool)
    (halone : ∀ lk ∈ v.lookups, keep lk = false → ∀ k ∈ v.held, ¬ k.Asked lk.hop) :
    Moves rule v [] { v with lookups := v.lookups.filter keep } := by
  have hgen : ∀ (pre cur : List Lookup) (v0 : View R),
      v0.lookups = pre ++ cur →
      (∀ lk ∈ cur, keep lk = false → ∀ k ∈ v0.held, ¬ k.Asked lk.hop) →
      Moves rule v0 [] { v0 with lookups := pre ++ cur.filter keep } := by
    intro pre cur; induction cur generalizing pre with
    | nil =>
      intro v0 hv0 _; simp only [List.filter_nil, List.append_nil] at hv0 ⊢
      have heq : ({ v0 with lookups := pre } : View R) = v0 := by cases v0; simp_all
      rw [heq]; exact Moves.none v0
    | cons hd tl ih =>
      intro v0 hv0 hal
      cases hk : keep hd with
      | true =>
        simp only [List.filter_cons, hk, ↓reduceIte]
        have h1 : v0.lookups = (pre ++ [hd]) ++ tl := by rw [hv0, List.append_assoc]; rfl
        have h2 := ih (pre ++ [hd]) v0 h1 (fun lk hmem => hal lk (List.mem_cons_of_mem hd hmem))
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using h2
      | false =>
        simp only [List.filter_cons, hk, Bool.false_eq_true, ↓reduceIte]
        have hmv : Move rule v0 [] { v0 with lookups := pre ++ tl } :=
          Move.ends hv0 (hal hd List.mem_cons_self hk)
        have hrest := ih pre { v0 with lookups := pre ++ tl } rfl
          (fun lk hmem => hal lk (List.mem_cons_of_mem hd hmem))
        simpa only [List.nil_append] using Moves.next hmv hrest
  simpa only [List.nil_append] using hgen [] v.lookups v rfl halone

/-- Filtering `v.lookups` preserves `PlacesLinkStateRel` on port `p` whenever
every lookup matching a pending IPv4 or IPv6 row on `l` is kept. -/
theorem placesLinkStateRel_filter_lookups {R : Type} {p : Nat} {set : PortSet}
    {v : View R} {l : PLink} (h : PlacesLinkStateRel p set v l)
    (keep : Lookup → Bool)
    (hkeep : ∀ lk ∈ v.lookups, IsPendingOnLink p l lk.hop → keep lk = true) :
    PlacesLinkStateRel p set { v with lookups := v.lookups.filter keep } l :=
  { at_port := h.at_port
    inv := h.inv
    extra := h.extra
    bare_quiet := h.bare_quiet
    bare_no_lookups := fun hip lk hlk =>
      h.bare_no_lookups hip lk (List.mem_filter.mp hlk).1
    coh := fun heth =>
      { hint_coherent := (h.coh heth).hint_coherent
        neighbours_reaches := (h.coh heth).neighbours_reaches
        broadcasts_valid := (h.coh heth).broadcasts_valid
        nd_failed_not_stale := (h.coh heth).nd_failed_not_stale }
    medium_eq := h.medium_eq
    mtu_eq := h.mtu_eq
    nd_mtu_eq := h.nd_mtu_eq
    v6_resolved_reaches := h.v6_resolved_reaches
    dest_reaches := h.dest_reaches
    own_inv := fun heth => placesOwnInv_of_ports_eq (h.own_inv heth) rfl
    untested_inv := fun heth => placesUntestedInv_of_view_eq (h.untested_inv heth) rfl rfl rfl rfl rfl
    owed_inv := h.owed_inv
    wanted_inv := fun heth =>
      let hw := h.wanted_inv heth
      ⟨hw.delay_wanted, hw.probe_wanted, hw.unicast_ns_probe, hw.cache_valid⟩
    asked_inv := fun heth =>
      let ha := h.asked_inv heth
      ⟨ha.spacing, ha.v4_backed, ha.v6_backed, ha.v4_asked_le_now, ha.v6_asked_le_now, ha.now_le_ms⟩
    lookup_inv := fun heth =>
      let hl := h.lookup_inv heth
      { hl with
        v4_lookups := fun n hn hkept => by
          obtain ⟨h1, h2, h3, h4, h5, lk, hlk_mem, hlk_hop, h6, h7⟩ := hl.v4_lookups n hn hkept
          obtain ⟨j, hj, hget⟩ : ∃ j < 8, l.neighbours.val[j]? = some n := by
            obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp hn
            exact ⟨j, by rw [l.neighbours.property] at hj; exact hj, by rw [List.getElem?_eq_getElem hj, hgj]⟩
          have hp : LinkEffect.isPending n.kept = true := by rcases hkept with h0 | h0 <;> simp [h0, LinkEffect.isPending]
          have hkeep_lk := hkeep lk hlk_mem ⟨by rw [hlk_hop], Or.inl ⟨j, hj, n, hget, hp, by rw [hlk_hop]⟩⟩
          exact ⟨h1, h2, h3, h4, h5, lk, List.mem_filter.mpr ⟨hlk_mem, hkeep_lk⟩, hlk_hop, h6, h7⟩
        v6_lookups := fun n hn hne0 hrf hinc => by
          obtain ⟨h1, h2, h3, h4, lk, hlk_mem, hlk_hop, h5, h6, h7, h8, h9⟩ := hl.v6_lookups n hn hne0 hrf hinc
          obtain ⟨j, hj, hget⟩ : ∃ j < 8, l.nd.cache.val[j]? = some n := by
            obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp hn
            exact ⟨j, by rw [l.nd.cache.property] at hj; exact hj, by rw [List.getElem?_eq_getElem hj, hgj]⟩
          have hp : isPending6 n = true := (isPending6_eq_true n).mpr ⟨hne0, hrf, hinc⟩
          have hkeep_lk := hkeep lk hlk_mem ⟨by rw [hlk_hop], Or.inr ⟨j, hj, n, hget, hp, by rw [hlk_hop]⟩⟩
          exact ⟨h1, h2, h3, h4, lk, List.mem_filter.mpr ⟨hlk_mem, hkeep_lk⟩, hlk_hop, h5, h6, h7, h8, h9⟩ } }

end RouterProofs.Contained.Link
