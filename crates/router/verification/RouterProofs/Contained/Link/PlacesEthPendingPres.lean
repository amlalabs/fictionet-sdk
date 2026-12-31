import RouterProofs.Contained.Link.PlacesEthPendingBase
import RouterProofs.Contained.Link.PlacesBridge
import LinkLayer.Effect.Decide

/-! # Preservation of Ethernet pending state across `serve` ops

Proves `EthServeReady` and `EthServeStepPres` across `unblocked`, `advance`,
`deferred`, `header`, `wrap`, `want`, `prepare`, and `emit` on concrete router
`Places` links. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink placesMem)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

private theorem neighbour_matches_local (n : Neighbour) (addr : U32) :
    neighbour_matches n addr = ok (match n.kept with | .Empty => false | _ => decide (n.address = addr)) := by
  unfold neighbour_matches; cases n.kept <;> simp

private theorem places_place_of_lt8_spec {s : PLink} {addr : U32} {at_ : Usize}
    (_hinv : PlacesLinkInv s) (hcoh : PlacesHintCoherent s)
    (hpl : Link.place_of placesMem s addr = ok at_) (hlt : at_.val < 8) :
    ∃ n, s.neighbours.val[at_.val]? = some n ∧ n.kept ≠ .Empty ∧ n.address = addr := by
  have h8 : s.neighbours.to_slice.len = 8#usize :=
    UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.neighbours.property])
  have hloop0 : ∀ (k : Nat) (i : Usize), s.neighbours_used.val - i.val = k → i.val ≤ s.neighbours_used.val →
      Link.place_of_loop0 s.neighbours_used addr s.neighbours.to_slice i = ok at_ →
      ∃ n, s.neighbours.val[at_.val]? = some n ∧ n.kept ≠ .Empty ∧ n.address = addr := by
    intro k; induction k with
    | zero =>
      intro i _ _ hr
      rw [Link.place_of_loop0.eq_1, ite_eq_right (by scalar_tac), h8] at hr
      obtain rfl := Library.ok_inj hr; exact absurd hlt (by decide)
    | succ k ih =>
      intro i _ _ hr
      have hlt_u : i < s.neighbours_used := by scalar_tac
      rw [Link.place_of_loop0.eq_1, ite_eq_left hlt_u] at hr
      obtain ⟨n, hn, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, hget⟩ := places_slice_get_eq s.neighbours hn
      obtain ⟨b, hb, hr⟩ := Library.bind_ok_inv hr
      rw [neighbour_matches_local] at hb; obtain rfl := Library.ok_inj hb
      by_cases hm : (match n.kept with | .Empty => false | _ => decide (n.address = addr)) = true
      · rw [ite_eq_left hm] at hr; obtain rfl := Library.ok_inj hr
        have hne : n.kept ≠ .Empty ∧ n.address = addr := by
          cases hk : n.kept with
          | Empty => rw [hk] at hm; cases hm
          | _ => rw [hk] at hm; exact ⟨by simp, of_decide_eq_true hm⟩
        exact ⟨n, hget, hne⟩
      · rw [ite_eq_right hm] at hr
        obtain ⟨i1, hi1, hr⟩ := Library.bind_ok_inv hr
        have hi1v : i1.val = i.val + 1 := by rw [Library.add_val hi1]; rfl
        exact ih i1 (by omega) (by omega) hr
  have hloop1 : ∀ (k : Nat) (i : Usize), s.neighbours_used.val - i.val = k → i.val ≤ s.neighbours_used.val →
      Link.place_of_loop1 s.neighbours_used addr s.neighbours.to_slice i = ok at_ →
      ∃ n, s.neighbours.val[at_.val]? = some n ∧ n.kept ≠ .Empty ∧ n.address = addr := by
    intro k; induction k with
    | zero =>
      intro i _ _ hr
      rw [Link.place_of_loop1.eq_1, ite_eq_right (by scalar_tac), h8] at hr
      obtain rfl := Library.ok_inj hr; exact absurd hlt (by decide)
    | succ k ih =>
      intro i _ _ hr
      have hlt_u : i < s.neighbours_used := by scalar_tac
      rw [Link.place_of_loop1.eq_1, ite_eq_left hlt_u] at hr
      obtain ⟨n, hn, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, hget⟩ := places_slice_get_eq s.neighbours hn
      obtain ⟨b, hb, hr⟩ := Library.bind_ok_inv hr
      rw [neighbour_matches_local] at hb; obtain rfl := Library.ok_inj hb
      by_cases hm : (match n.kept with | .Empty => false | _ => decide (n.address = addr)) = true
      · rw [ite_eq_left hm] at hr; obtain rfl := Library.ok_inj hr
        have hne : n.kept ≠ .Empty ∧ n.address = addr := by
          cases hk : n.kept with
          | Empty => rw [hk] at hm; cases hm
          | _ => rw [hk] at hm; exact ⟨by simp, of_decide_eq_true hm⟩
        exact ⟨n, hget, hne⟩
      · rw [ite_eq_right hm] at hr
        obtain ⟨i1, hi1, hr⟩ := Library.bind_ok_inv hr
        have hi1v : i1.val = i.val + 1 := by rw [Library.add_val hi1]; rfl
        exact ih i1 (by omega) (by omega) hr
  unfold Link.place_of at hpl
  obtain ⟨sl, hsl, hpl⟩ := Library.bind_ok_inv hpl
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours = ok sl at hsl
  rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
  by_cases hnz : s.neighbour_hint.until ≠ 0#u64
  · rw [ite_eq_left (bne_iff_ne.mpr hnz)] at hpl
    by_cases haddr : s.neighbour_hint.address = addr
    · rw [ite_eq_left haddr] at hpl; obtain rfl := Library.ok_inj hpl
      obtain ⟨n, hgn, hres, hna, _, _⟩ := hcoh hnz
      exact ⟨n, hgn, by rw [hres]; simp, hna.trans haddr⟩
    · rw [ite_eq_right haddr] at hpl
      exact hloop0 s.neighbours_used.val 0#usize (by simp) (Nat.zero_le _) hpl
  · have h0 : s.neighbour_hint.until = 0#u64 := Classical.not_not.mp hnz
    simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hpl
    exact hloop1 s.neighbours_used.val 0#usize (by simp) (Nat.zero_le _) hpl

theorem places_resolving_true_to_pending {l : PLink} {ip : fictionet_core.addresses.Address}
    (hinv : PlacesLinkInv l) (hcoh : PlacesHintCoherent l)
    (hv4 : ∀ a, ip = .V4 a → 0 < l.addresses_len.val)
    (hv6 : ∀ a, ip = .V6 a → OwnV6SourceOrTentative l)
    (hres : Link.resolving placesMem l ip = ok true) :
    EthHopPending l ip := by
  cases ip with
  | V4 a =>
    unfold Link.resolving at hres; simp only [lift, Std.bind_ok] at hres
    obtain ⟨at_, hpl, hres⟩ := Library.bind_ok_inv hres
    obtain ⟨len, hlen, hres⟩ := Library.bind_ok_inv hres
    rw [Effect.Interface.places_neighbours_len_eq] at hlen; obtain rfl := Library.ok_inj hlen
    by_cases hge : at_ ≥ 8#usize
    · rw [ite_eq_left hge] at hres; cases Library.ok_inj hres
    · rw [ite_eq_right hge] at hres
      have hlt8 : at_.val < 8 := by scalar_tac
      obtain ⟨sl, hsl, hres⟩ := Library.bind_ok_inv hres
      change Array.Insts.CoreConvertAsRefSlice.as_ref l.neighbours = ok sl at hsl
      rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
      obtain ⟨n, hn, hres⟩ := Library.bind_ok_inv hres
      obtain ⟨_, hget⟩ := places_slice_get_eq l.neighbours hn
      obtain ⟨bp, hbp, hres⟩ := Library.bind_ok_inv hres
      rw [LinkEffect.pending_eq] at hbp; obtain rfl := Library.ok_inj hbp
      obtain ⟨_, _, hres⟩ := Library.bind_ok_inv hres
      have hboth := Bool.and_eq_true _ _ |>.mp (Library.ok_inj hres)
      obtain ⟨n', hgn', _, hna'⟩ := places_place_of_lt8_spec hinv hcoh hpl hlt8
      rw [hget] at hgn'; obtain rfl := Option.some.inj hgn'
      exact ⟨hv4 a rfl, at_.val, hlt8, n, hget, hna', hboth.1⟩
  | V6 a =>
    obtain ⟨at_, row, hpl, hlt8, hget, hna, hf, hinc⟩ := places_resolving_v6_true hres
    have hne0 : row.address ≠ 0#u128 := by
      obtain ⟨_, hfound, _⟩ := Top.places_nd_place_spec hpl
      obtain ⟨ha0, _⟩ := hfound hlt8; rw [hna]; exact ha0
    exact ⟨hv6 a rfl, at_.val, hlt8, row, hget, hna, (isPending6_eq_true row).mpr ⟨hne0, hf, hinc⟩⟩

/-! ## 3. All `Router.serve` link operations preserve `EthServeReady` and `EthServeStepPres` -/

private theorem places_remember_slot_hintCoherent {s s' : PLink}
    {hop : fictionet_core.addresses.Address} {mac : Option (Std.Array U8 6#usize)} {slot : Usize}
    (hinv : PlacesLinkInv s) (hcoh : PlacesHintCoherent s)
    (hslotted : Link.destination_slot placesMem s hop = ok (mac, slot))
    (hne : slot ≠ core.num.Usize.MAX)
    (hrem : Link.remember_neighbour placesMem s slot = ok s') :
    PlacesHintCoherent s' := by
  cases hop with
  | V6 a => exact absurd (LinkEffect.destination_slot_v6_slot placesMem hslotted) hne
  | V4 a =>
    obtain ⟨p0, hp0, hslotInfo, _⟩ := LinkStationSend.ok_of_spec (LinkStationSend.destination_slot_v4_spec
      placesMem s s.neighbours.to_slice (LinkLayerState.array_as_ref_eq s.neighbours)
      s.ipv4_broadcasts.to_slice (LinkLayerState.array_as_ref_eq s.ipv4_broadcasts)
      (by simp [Slice.length, Array.val_to_slice, s.neighbours.property]; exact hinv.neighbours_used_le)
      (fun hnz => by simpa [Array.val_to_slice] using hcoh hnz) a)
    obtain rfl := Library.ok_inj (hslotted.symm.trans hp0)
    obtain ⟨_, n, hget, hresn, _, _, _⟩ := hslotInfo hne
    have hget' : s.neighbours.val[slot.val]? = some n := by simpa [Array.val_to_slice] using hget
    cases (LinkEffect.remember_neighbour_effect placesMem s s' slot).mp hrem with
    | ok hasRef hread =>
      change Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours = ok _ at hasRef
      rw [LinkLayerState.array_as_ref_eq] at hasRef; obtain rfl := Library.ok_inj hasRef
      obtain ⟨_, hget0⟩ := places_slice_get_eq s.neighbours hread
      rw [hget'] at hget0; obtain rfl := Option.some.inj hget0
      intro _; exact ⟨n, hget', hresn, rfl, rfl, rfl⟩

private theorem places_destination_for_send_hintCoherent {s s' : PLink}
    {hop : fictionet_core.addresses.Address} {mac : Option (Std.Array U8 6#usize)}
    (hinv : PlacesLinkInv s) (hcoh : PlacesHintCoherent s)
    (hrun : Link.destination_for_send placesMem s hop = ok (mac, s')) :
    PlacesHintCoherent s' := by
  cases LinkEffect.destination_for_send_to_run placesMem hrun with
  | kept => exact hcoh
  | remembered hslotted hne hrem =>
    exact places_remember_slot_hintCoherent hinv hcoh hslotted hne hrem

theorem places_ethServe_unblocked {s s' : PLink} {ms : Nat}
    (hr : EthServeReady ms s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unblocked placesMem s = ok s') :
    EthServeReady ms s' ∧ EthServeStepPres s s' := by
  rw [LinkEffect.unblocked_eq] at h; obtain rfl := Library.ok_inj h
  exact ⟨⟨Effect.Interface.places_unblocked_inv hr.1 (LinkEffect.unblocked_eq placesMem s),
    Top.places_unblocked_extra_inv hr.2.1 (LinkEffect.unblocked_eq placesMem s),
    hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩, ethServeStepPres_refl s⟩

theorem places_ethServe_advance {s s' : PLink} {now : U64} {ms : Nat}
    (hr : EthServeReady ms s) (hms : now.val = ms) (_hlt : ms < U64.max - 1)
    (h : Link.advance placesMem s now = ok s') :
    EthServeReady ms s' ∧ EthServeStepPres s s' ∧ s'.now.val = ms := by
  rw [LinkEffect.advance_eq] at h; obtain rfl := Library.ok_inj h
  have hnv : (LinkEffect.advancedLink s now).now.val = ms := by
    have hv := LinkEffect.advancedNow_val s.now now
    change (LinkEffect.advancedNow s.now now).val = ms; have := hr.2.2.2.2.1; omega
  exact ⟨⟨Effect.Interface.places_advance_inv hr.1 (LinkEffect.advance_eq placesMem s now),
    Top.places_advance_extra_inv hr.2.1 (LinkEffect.advance_eq placesMem s now),
    hr.2.2.1, hr.2.2.2.1, by omega, hr.2.2.2.2.2⟩, ethServeStepPres_refl s, hnv⟩

theorem places_ethServe_deferred {s s' : PLink} {now : U64} {ms : Nat}
    (hr : EthServeReady ms s) (hms : now.val = ms)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred placesMem s now = ok s') :
    EthServeReady ms s' ∧ EthServeStepPres s s' := by
  rw [LinkEffect.deferred_eq] at h; obtain rfl := Library.ok_inj h
  have hnv : (LinkEffect.markDeferred (LinkEffect.advancedLink s now)).now.val ≤ ms := by
    have hv := LinkEffect.advancedNow_val s.now now
    change (LinkEffect.advancedNow s.now now).val ≤ ms; have := hr.2.2.2.2.1; omega
  exact ⟨⟨Effect.Interface.places_deferred_inv hr.1 (LinkEffect.deferred_eq placesMem s now),
    Top.places_deferred_extra_inv hr.2.1 (LinkEffect.deferred_eq placesMem s now),
    hr.2.2.1, hr.2.2.2.1, hnv, hr.2.2.2.2.2⟩, ethServeStepPres_refl s⟩

theorem places_ethServe_header {s s' : PLink} {ms : Nat}
    {req : fictionet_interface_packets.Frame U32} {ans}
    (hr : EthServeReady ms s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header placesMem s req = ok (ans, s')) :
    EthServeReady ms s' ∧ EthServeStepPres s s' ∧ s'.now = s.now := by
  obtain ⟨hinv', hfr⟩ := Top.places_header_inv_frame hr.1 h
  have hextra' := Top.places_header_extra_inv hr.2.1 h
  have hup' := places_upCleanPoll_header hr.1 hr.2.2.1 h
  have hcoh' : PlacesHintCoherent s' := by
    unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header at h
    obtain ⟨⟨ready, next⟩, hprep, hok⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at hok
    have hs'_eq : s' = next := by cases ready <;> exact (Library.ok_pair_inj hok).2.symm
    subst hs'_eq
    unfold Link.prepare_header at hprep
    obtain ⟨dec, hdec, hstep⟩ := Library.bind_ok_inv hprep
    cases LinkEffect.decide_to_run placesMem hdec with
    | @answer o _ _ =>
      cases o with
      | Now hd =>
        change (if (core.num.Usize.MAX != core.num.Usize.MAX) = true then
            Std.bind (Link.remember_neighbour placesMem s core.num.Usize.MAX)
              (fun remembered => ok (.Now ⟨hd.len, LinkEffect.noMac, hd.least⟩, remembered))
          else ok (.Now ⟨hd.len, LinkEffect.noMac, hd.least⟩, s)) = ok (ready, s') at hstep
        rw [ite_eq_right (by simp)] at hstep; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hstep; exact hr.2.2.2.1
      | Later | Never _ =>
        dsimp only [LinkEffect.placed] at hstep; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hstep; exact hr.2.2.2.1
    | @now mac slot _ _ hslotted =>
      change (if (slot != core.num.Usize.MAX) = true then
          Std.bind (Link.remember_neighbour placesMem s slot)
            (fun remembered => ok (.Now ⟨LinkEffect.resolvedHeader.len, mac, LinkEffect.resolvedHeader.least⟩, remembered))
        else ok (.Now ⟨LinkEffect.resolvedHeader.len, mac, LinkEffect.resolvedHeader.least⟩, s)) = ok (ready, s') at hstep
      by_cases hmax : slot = core.num.Usize.MAX
      · rw [ite_eq_right (by simp [hmax])] at hstep; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hstep; exact hr.2.2.2.1
      · rw [ite_eq_left (by simpa using hmax)] at hstep
        obtain ⟨_, hrem, hstep⟩ := Library.bind_ok_inv hstep; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hstep
        exact places_remember_slot_hintCoherent hr.1 hr.2.2.2.1 hslotted hmax hrem
  exact ⟨⟨hinv', hextra', hup', hcoh', by rw [show s'.now = s.now by rw [hfr]]; exact hr.2.2.2.2.1,
      ownV6NonZero_of_fields hr.2.2.2.2.2 (by rw [hfr]) (by rw [hfr])⟩,
    ethServeStepPres_of_fields (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]),
    by rw [hfr]⟩

/-- When `Link::header` answers `Sending::Later`, the link holds a usable
source address for the hop's family (`0 < addresses_len` for IPv4,
`OwnV6SourceOrTentative` for IPv6). -/
theorem places_header_later_has_source {s s' : PLink} {req : fictionet_interface_packets.Frame U32}
    (hinv : PlacesLinkInv s) (hnz : OwnV6NonZero s)
    (hhdr : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header placesMem s req = ok (.Later, s')) :
    (∀ a, req.next_hop = .V4 a → 0 < s'.addresses_len.val) ∧
    (∀ a, req.next_hop = .V6 a → OwnV6SourceOrTentative s') := by
  have hhdr0 := hhdr
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header at hhdr
  obtain ⟨⟨ready, next⟩, hprep, hok⟩ := Library.bind_ok_inv hhdr
  simp only [Std.uncurry_apply_pair] at hok
  cases ready with
  | Now _ => simp only [ok.injEq, Prod.mk.injEq] at hok; cases hok.1
  | Never _ => simp only [ok.injEq, Prod.mk.injEq] at hok; cases hok.1
  | Later =>
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok
    unfold Link.prepare_header at hprep
    obtain ⟨dec, hdec, hstep⟩ := Library.bind_ok_inv hprep
    cases dec with
    | Now hd =>
      rcases hd with ⟨len, ⟨mac, slot⟩, least⟩
      rw [LinkEffect.header_prepared_now placesMem s req len least mac slot hdec] at hhdr0
      obtain ⟨_, _, hnow⟩ := Library.bind_ok_inv hhdr0; cases (Library.ok_pair_inj hnow).1
    | Never _ => cases (Library.ok_pair_inj hstep).1
    | Later =>
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj hstep
      have hrun : LinkEffect.HeaderRun placesMem s req .Later :=
        (LinkEffect.header_effect placesMem s req .Later).mp (by unfold LinkEffect.headerAnswer; rw [hdec, Std.bind_ok])
      cases hrun with
      | v4 _ _ hhop hv4 =>
        cases hv4 with
        | waiting _ _ had =>
          constructor
          · intro _ _; have : s.addresses_len.val ≠ 0 := fun h => had (UScalar.eq_of_val_eq h); omega
          · intro _ hc; rw [hhop] at hc; cases hc
      | v6 _ _ _ hhop hv6 =>
        cases hv6 with
        | waiting _ _ _ hass htent hsome =>
          constructor
          · intro _ hc; rw [hhop] at hc; cases hc
          · intro _ _; exact places_ownV6SourceOrTentative_of_checks hinv hnz hass htent hsome

theorem places_ethServe_wrap {s s' : PLink} {now : U64} {ms : Nat}
    {req : fictionet_interface_packets.Frame U32} {out out' : Slice U8}
    (hr : EthServeReady ms s) (hms : now.val = ms) (hms_lt : ms + 5000 < U64.max)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap placesMem s now req out = ok (s', out')) :
    EthServeReady ms s' ∧ EthServeStepPres s s' := by
  have hinv' := (Top.places_wrap_inv_owed_up_full hr.1 h).1
  have hextra' := Top.places_wrap_extra_inv hr.2.1 h
  have hup' := places_upCleanPoll_wrap hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.2.1 hms hms_lt h
  have hnow' : s'.now.val ≤ ms := by
    have := places_wrap_now_le hr.1 h; have := hr.2.2.2.2.1; omega
  have htail : PlacesHintCoherent s' ∧ OwnV6NonZero s' ∧ EthServeStepPres s s' :=
    places_wrap_pres (P := fun a => PlacesHintCoherent a ∧ OwnV6NonZero a ∧ EthServeStepPres s a)
      hr.1 hr.2.1 ⟨hr.2.2.2.1, hr.2.2.2.2.2, ethServeStepPres_refl s⟩
      (fun hi _ hP hd => by
        have hfr := Effect.Interface.places_destination_for_send_frame hd
        exact ⟨places_destination_for_send_hintCoherent hi hP.1 hd,
          ownV6NonZero_of_fields hP.2.1 (by rw [hfr]) (by rw [hfr]),
          ethServeStepPres_trans hP.2.2
            (ethServeStepPres_of_fields (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]))⟩)
      (fun _ _ _ hP hadv => by
        have hfr := Library.ok_inj (hadv.symm.trans (LinkEffect.advance_eq placesMem _ _))
        exact ⟨hintCoherent_of_fields hP.1 (by rw [hfr]; rfl) (by rw [hfr]; rfl),
          ownV6NonZero_of_fields hP.2.1 (by rw [hfr]; rfl) (by rw [hfr]; rfl),
          ethServeStepPres_trans hP.2.2
            (ethServeStepPres_of_fields (by rw [hfr]; rfl) (by rw [hfr]; rfl) (by rw [hfr]; rfl)
              (by rw [hfr]; rfl) (by rw [hfr]; rfl))⟩)
      (fun _ _ _ _ hP => hP)
      (fun {a _ pl row _} hi hx _ _ hP hplt8 hgetn hne0 hcase happ => by
        obtain ⟨hp, hch, _, hown, hownl⟩ := places_apply6_ethServeStepPres hi hP.1 (by simp [LinkEffect.no_actions_eq])
          (fun _ _ ⟨m, hm, hma, hpm⟩ => by
            obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem hm
            have hj8 : j < 8 := by rw [a.nd.cache.property] at hj; exact hj
            have hmeq : m = row := by
              by_cases hjp : j = pl.val
              · subst hjp; exact Option.some.inj (by rw [← hgj, ← List.getElem?_eq_getElem hj, hgetn])
              · exact absurd hma.symm (hx.cache_nodup pl.val j hplt8 hj8 (Ne.symm hjp) row m hgetn
                  (by rw [List.getElem?_eq_getElem hj, hgj]) hne0)
            rw [hmeq] at hpm; have hinc := ((isPending6_eq_true row).mp hpm).2.2
            rcases hcase with ⟨_, hrc, _, _⟩ | ⟨hrc, _⟩ <;> rw [hrc] at hinc <;> cases hinc)
          (fun hc0 => by cases hc0) happ
        exact ⟨hch, ownV6NonZero_of_fields hP.2.1 hown hownl, ethServeStepPres_trans hP.2.2 hp⟩)
      h
  exact ⟨⟨hinv', hextra', hup', htail.1, hnow', htail.2.1⟩, htail.2.2⟩

theorem places_ethServe_want {s s' : PLink} {now : U64} {ms : Nat}
    {req : fictionet_interface_packets.Frame U32}
    (hr : EthServeReady ms s) (hms : now.val = ms)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want placesMem s now req = ok s') :
    EthServeReady ms s' ∧ EthServeStepPres s s' ∧
      s'.addresses_len = s.addresses_len ∧
      (OwnV6SourceOrTentative s → OwnV6SourceOrTentative s') := by
  obtain ⟨l0, h0, hinv', hn'⟩ := Top.places_want_ok s now req hr.1 hr.2.1.hint_at_lt
  obtain rfl := Library.ok_inj (h.symm.trans h0)
  have hextra' := Top.places_want_extra_inv hr.1 hr.2.1 h
  have hup' := places_upCleanPoll_want hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.2.1 hms h
  have hnow' : s'.now.val ≤ ms := by have := hr.2.2.2.2.1; omega
  have htail : PlacesHintCoherent s' ∧ OwnV6NonZero s' ∧ EthServeStepPres s s' ∧
      s'.addresses_len = s.addresses_len ∧ (OwnV6SourceOrTentative s → OwnV6SourceOrTentative s') := by
    unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want at h
    obtain ⟨⟨m, b⟩, hmb, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    have hmeq : m = s.medium := by cases hm : s.medium <;> rw [hm] at hmb <;> exact (Library.ok_pair_inj hmb).1.symm
    have hcopy : { s with medium := m } = s := by cases s; simp only at hmeq; subst hmeq; rfl
    rw [hcopy] at h
    cases b with
    | true => simp only [↓reduceIte] at h; obtain rfl := Library.ok_inj h; exact ⟨hr.2.2.2.1, hr.2.2.2.2.2, ethServeStepPres_refl s, rfl, id⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨s1, hadv, h⟩ := Library.bind_ok_inv h
      rw [LinkEffect.advance_eq] at hadv; obtain rfl := Library.ok_inj hadv
      have hi1 := Effect.Interface.places_advance_inv hr.1 (LinkEffect.advance_eq placesMem s now)
      have hx1 := Top.places_advance_extra_inv hr.2.1 (LinkEffect.advance_eq placesMem s now)
      have hs1_now : (LinkEffect.advancedLink s now).now.val ≤ ms := by
        have hv := LinkEffect.advancedNow_val s.now now; have := hr.2.2.2.2.1
        change (LinkEffect.advancedNow s.now now).val ≤ ms; omega
      cases hnh : req.next_hop with
      | V4 a =>
        rw [hnh] at h; simp only [lift, Std.bind_ok] at h
        have hdue_eq : ∀ {s2 : PLink},
            LinkEffect.Resolve4Due placesMem (LinkEffect.advancedLink s now) (LinkEffect.advancedLink s now).now s2 →
            s2 = LinkEffect.advancedLink s now := fun hdue =>
          places_resolve4Due_eq_of_noDueFailV4 hs1_now hr.2.2.1.2.2.1 hdue
        cases (LinkEffect.resolve4_effect placesMem _ _ (core.num.U32.from_be_bytes a) s').mp h with
        | group _ =>
          exact ⟨hr.2.2.2.1, hr.2.2.2.2.2, ethServeStepPres_refl s, rfl, id⟩
        | failed _ _ hdue | unaddressed _ _ _ hdue | held _ _ _ _ _ _ _ hdue =>
          rw [hdue_eq hdue]; exact ⟨hr.2.2.2.1, hr.2.2.2.2.2, ethServeStepPres_refl s, rfl, id⟩
        | full _ _ _ _ _ _ _ _ _ hask hdue =>
          obtain rfl := hdue_eq hdue
          have hka := places_ask_at_frame hask
          exact ⟨hintCoherent_of_fields hr.2.2.2.1 (by rw [hka]; rfl) (by rw [hka]; rfl),
            ownV6NonZero_of_fields hr.2.2.2.2.2 (by rw [hka]; rfl) (by rw [hka]; rfl),
            ethServeStepPres_of_fields (by rw [hka]; rfl) (by rw [hka]; rfl) (by rw [hka]; rfl) (by rw [hka]; rfl) (by rw [hka]; rfl),
            by rw [hka]; rfl, fun hst => ownV6SourceOrTentative_of_fields hst (by rw [hka]; rfl) (by rw [hka]; rfl)⟩
        | @taken s2 _ count at_ pSlot _ _ _ hlen hpl hspot htail4 hdue =>
          obtain rfl := hdue_eq hdue
          have hcnt8 : count = 8#usize := Library.ok_inj (hlen.symm.trans (Effect.Interface.places_neighbours_len_eq _))
          subst hcnt8
          cases htail4 with
          | noCredit _ _ _ _ => exact ⟨hr.2.2.2.1, hr.2.2.2.2.2, ethServeStepPres_refl s, rfl, id⟩
          | @write rows _ before n back put _ _ s1m _ hasRef hread _ _ hforg hmut himut _ hask =>
            have hka := places_ask_at_frame hask
            rw [LinkEffect.forget_neighbour_hint_eq] at hforg; obtain rfl := Library.ok_inj hforg
            change Array.Insts.CoreConvertAsRefSlice.as_ref _ = ok rows at hasRef
            rw [LinkLayerState.array_as_ref_eq] at hasRef; obtain rfl := Library.ok_inj hasRef
            obtain ⟨hplt, hget_b⟩ := places_slice_get_eq (LinkEffect.advancedLink s now).neighbours hread
            dsimp only [LinkEffect.advancedLink] at hplt hget_b
            have hplt8 : pSlot.val < 8 := by rw [s.neighbours.property] at hplt; exact hplt
            change Array.Insts.CoreConvertAsMutSlice.as_mut _ = ok (_, back) at hmut
            rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
            let newN := LinkEffect.lookupRow at_ 8#usize (LinkEffect.pendingAt at_ 8#usize before) (core.num.U32.from_be_bytes a) n
            obtain ⟨_, hget_n, hback⟩ := places_slice_index_mut_set (LinkEffect.advancedLink s now).neighbours himut newN
            dsimp only [LinkEffect.advancedLink] at hget_n hback
            have hbn : before = n := Option.some.inj (hget_b.symm.trans hget_n)
            subst hbn
            have hnb' : s'.neighbours.val = s.neighbours.val.set pSlot.val newN := by
              rw [hka]; exact hback
            have had' : s'.addresses_len = s.addresses_len := by rw [hka]; rfl
            have hown' : s'.nd.own = s.nd.own := by rw [hka]; rfl
            have hownl' : s'.nd.own_len = s.nd.own_len := by rw [hka]; rfl
            have hcoh' : PlacesHintCoherent s' := by
              intro hnz
              have hnh_eq : s'.neighbour_hint = LinkEffect.forgottenHint s.neighbour_hint pSlot := by
                rw [hka]; rfl
              rw [hnh_eq] at hnz ⊢
              unfold LinkEffect.forgottenHint at hnz ⊢
              by_cases hhp : s.neighbour_hint.at = pSlot
              · rw [ite_eq_left hhp] at hnz; exact absurd rfl hnz
              · rw [ite_eq_right hhp] at hnz ⊢
                obtain ⟨m, hgm, hresm, hma, hml, hmu⟩ := hr.2.2.2.1 hnz
                refine ⟨m, ?_, hresm, hma, hml, hmu⟩
                rw [hnb', List.getElem?_set_ne (fun heq => hhp (UScalar.eq_of_val_eq heq.symm))]; exact hgm
            refine ⟨hcoh', ownV6NonZero_of_fields hr.2.2.2.2.2 hown' hownl', fun ip hp => ?_,
              had', fun hst => ownV6SourceOrTentative_of_fields hst hown' hownl'⟩
            cases ip with
            | V4 a' =>
              obtain ⟨haddr, j, hj, r, hgr, hra, hpr⟩ := hp
              refine ⟨had'.symm ▸ haddr, ?_⟩
              by_cases hjp : j = pSlot.val
              · subst hjp; rw [hget_b] at hgr; obtain rfl := Option.some.inj hgr
                cases hspot with
                | fresh hlacks hoff hroom =>
                  rcases places_place_for_evict_spec hoff hroom hget_b with hemp | ⟨hres, _⟩
                  · rw [hemp] at hpr; cases hpr
                  · rw [hres] at hpr; cases hpr
                | own hne _ =>
                  refine ⟨at_.val, hplt8, newN, by rw [hnb', List.getElem?_set_self (by rw [s.neighbours.property]; exact hplt8)], ?_, ?_⟩
                  · dsimp only [newN, LinkEffect.lookupRow]
                    rw [LinkEffect.roundRow_address]; unfold LinkEffect.startRow
                    rw [ite_eq_right hne]; exact hra
                  · exact LinkEffect.lookupRow_pending at_ 8#usize (core.num.U32.from_be_bytes a) before
              · refine ⟨j, hj, r, ?_, hra, hpr⟩
                rw [hnb', List.getElem?_set_ne (Ne.symm hjp)]; exact hgr
            | V6 a' =>
              exact ⟨ownV6SourceOrTentative_of_fields hp.1 hown' hownl', by rw [show s'.nd.cache = s.nd.cache by rw [hka]; rfl]; exact hp.2⟩
      | V6 a =>
        rw [hnh] at h; simp only [lift, Std.bind_ok] at h
        unfold discovery.Link.resolve6 at h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        split at h
        · obtain rfl := Library.ok_inj h; exact ⟨hr.2.2.2.1, hr.2.2.2.2.2, ethServeStepPres_refl s, rfl, id⟩
        · obtain ⟨s2, hs2, h⟩ := Library.bind_ok_inv h
          have h2 : EthServeReady ms s2 ∧ EthServeStepPres s s2 ∧
              s2.addresses_len = s.addresses_len ∧ (OwnV6SourceOrTentative s → OwnV6SourceOrTentative s2) := by
            split at hs2
            · obtain ⟨hr2, hp2, hsot2⟩ := places_timers_ethServeStepPres (s := LinkEffect.advancedLink s now)
                ⟨hi1, hx1, hr.2.2.1, hr.2.2.2.1, hs1_now, hr.2.2.2.2.2⟩
                (by change (LinkEffect.advancedNow s.now now).val = min ms (U64.max - 1)
                    rw [LinkEffect.advancedNow_val]; have := hr.2.1.now_lt_max; have := hr.2.2.2.2.1; omega) hs2
              have had2 : s2.addresses_len = s.addresses_len := by
                obtain ⟨_, _, _, hadd, _⟩ := places_timers_noUnreach hi1 hx1 hs1_now hr.2.2.1.1 hr.2.2.1.2.1 hs2
                exact hadd
              exact ⟨hr2, hp2, had2, hsot2⟩
            · obtain rfl := Library.ok_inj hs2; exact ⟨⟨hi1, hx1, hr.2.2.1, hr.2.2.2.1, hs1_now, hr.2.2.2.2.2⟩, ethServeStepPres_refl s, rfl, id⟩
          cases (LinkEffect.resolve6_now_effect placesMem s2 _ (core.num.U128.from_be_bytes a) s').mp h with
          | stays _ => exact ⟨h2.1.2.2.2.1, h2.1.2.2.2.2.2, h2.2.1, h2.2.2.1, h2.2.2.2⟩
          | asks _ _ _ _ _ happ =>
            obtain ⟨hp', hch', had', hown', hownl'⟩ := places_apply6_ethServeStepPres h2.1.1 h2.1.2.2.2.1
              (by simp [LinkEffect.lookupActions, LinkEffect.no_actions_eq])
              (fun en hen _ => by obtain rfl := Option.some.inj hen; rfl)
              (fun hc0 => by cases hc0) happ
            exact ⟨hch', ownV6NonZero_of_fields h2.1.2.2.2.2.2 hown' hownl', ethServeStepPres_trans h2.2.1 hp',
              had'.trans h2.2.2.1,
              fun hst => ownV6SourceOrTentative_of_fields (h2.2.2.2 hst) hown' hownl'⟩
  exact ⟨⟨hinv', hextra', hup', htail.1, hnow', htail.2.1⟩, htail.2.2.1, htail.2.2.2.1, htail.2.2.2.2⟩

theorem places_ethServe_prepare {s s' : PLink} {now : U64} {ms : Nat} {o}
    (hr : EthServeReady ms s) (hms : now.val = ms)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare placesMem s now = ok (o, s')) :
    EthServeReady ms s' ∧ EthServeStepPres s s' := by
  have hinv' := Top.places_prepare_inv_full hr.1 h
  have hextra' := Top.places_prepare_extra_inv hr.1 hr.2.1 h
  have hup' := places_upCleanPoll_prepare hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.2.1 hms h
  have hsettle : ∀ {s1 s2 s3 : PLink}, LinkEffect.PrepareSettle placesMem s now s1 s2 s3 →
      EthServeReady ms s3 ∧ EthServeStepPres s s3 ∧ s3.now = s1.now := by
    intro s1 s2 s3 ps
    have hs1_eq : s1 = LinkEffect.advancedLink s now := Library.ok_inj (ps.advance.symm.trans (LinkEffect.advance_eq placesMem s now))
    subst hs1_eq
    have hi1 := Effect.Interface.places_advance_inv hr.1 ps.advance
    have hx1 := Top.places_advance_extra_inv hr.2.1 ps.advance
    have hs1_now : (LinkEffect.advancedLink s now).now.val ≤ ms := by
      have hv := LinkEffect.advancedNow_val s.now now; have := hr.2.2.2.2.1
      change (LinkEffect.advancedNow s.now now).val ≤ ms; omega
    have hs1_now_eq : (LinkEffect.advancedLink s now).now.val = min ms (U64.max - 1) := by
      change (LinkEffect.advancedNow s.now now).val = min ms (U64.max - 1)
      rw [LinkEffect.advancedNow_val]; have := hr.2.1.now_lt_max; have := hr.2.2.2.2.1; omega
    have h2 : EthServeReady ms s2 ∧ EthServeStepPres s s2 ∧ s2.now = (LinkEffect.advancedLink s now).now := by
      cases ps.timers with
      | early _ => exact ⟨⟨hi1, hx1, hr.2.2.1, hr.2.2.2.1, hs1_now, hr.2.2.2.2.2⟩, ethServeStepPres_refl s, rfl⟩
      | due _ htim =>
        obtain ⟨hr2, hp2, _⟩ := places_timers_ethServeStepPres ⟨hi1, hx1, hr.2.2.1, hr.2.2.2.1, hs1_now, hr.2.2.2.2.2⟩ hs1_now_eq htim
        exact ⟨hr2, hp2, (Top.places_timers_inv hi1 htim).2⟩
    cases ps.prune with
    | empty _ => exact h2
    | owed _ hpr =>
      rw [LinkEffect.prune_owed_eq] at hpr
      obtain ⟨st, hst, hexp⟩ := Library.bind_ok_inv hpr
      have hst' : EthServeReady ms st ∧ EthServeStepPres s st ∧ st.now = (LinkEffect.advancedLink s now).now := by
        split at hst
        · obtain ⟨hrt, hpt, _⟩ := places_timers_ethServeStepPres h2.1 (h2.2.2 ▸ hs1_now_eq) hst
          exact ⟨hrt, ethServeStepPres_trans h2.2.1 hpt, (Top.places_timers_inv h2.1.1 hst).2.trans h2.2.2⟩
        · obtain rfl := Library.ok_inj hst; exact h2
      have hke := LinkEffect.expire_anycast_owed_keeps_parts placesMem hexp
      exact ⟨⟨(Top.places_expire_anycast_owed_inv hst'.1.1 hexp).1,
        (Top.places_expire_anycast_owed_extra_inv hst'.1.2.1 hexp).1,
        ⟨owedUpNoUnreach_iff.mpr (by rw [hke.owed_up, hke.owed_up_start, hke.owed_up_len]; exact owedUpNoUnreach_iff.mp hst'.1.2.2.1.1),
         noDueFailV6_iff.mpr (by rw [congrArg nd.Nd.cache hke.nd]; exact noDueFailV6_iff.mp hst'.1.2.2.1.2.1),
         noDueFailV4_of_fields hst'.1.2.2.1.2.2.1 hke.neighbours hke.addresses_len hke.arp_due,
         noDueForgetNoSource_of_fields hst'.1.2.2.1.2.2.2.1 hke.owed_up hke.owed_up_start hke.owed_up_len
           (congrArg nd.Nd.cache hke.nd) (congrArg nd.Nd.own hke.nd) (congrArg nd.Nd.own_len hke.nd)
           (congrArg nd.Nd.retrans_ms hke.nd),
         noDueUnsendable6_of_fields hst'.1.2.2.1.2.2.2.2 (congrArg nd.Nd.own hke.nd) (congrArg nd.Nd.own_len hke.nd)
           (congrArg nd.Nd.cache hke.nd) (congrArg nd.Nd.retrans_ms hke.nd)⟩,
        hintCoherent_of_fields hst'.1.2.2.2.1 hke.neighbours hke.neighbour_hint,
        by rw [hke.now]; exact hst'.1.2.2.2.2.1,
        ownV6NonZero_of_fields hst'.1.2.2.2.2.2 (congrArg nd.Nd.own hke.nd) (congrArg nd.Nd.own_len hke.nd)⟩,
        ethServeStepPres_trans hst'.2.1 (ethServeStepPres_of_fields hke.neighbours hke.addresses_len
          (congrArg nd.Nd.cache hke.nd) (congrArg nd.Nd.own hke.nd) (congrArg nd.Nd.own_len hke.nd)),
        hke.now.trans hst'.2.2⟩
  have harp : ∀ {t u : PLink} {hd}, LinkUpCleanPoll ms t → PlacesHintCoherent t → t.now.val ≤ ms → OwnV6NonZero t →
      LinkEffect.PrepareArp placesMem t.now t hd u →
      PlacesHintCoherent u ∧ OwnV6NonZero u ∧ EthServeStepPres t u ∧ u.now.val ≤ ms := by
    intro t u hd hup_t hcoh_t hnow_t hnz_t ha
    cases ha with
    | quiet _ => exact ⟨hcoh_t, hnz_t, ethServeStepPres_refl t, hnow_t⟩
    | request hge hreq =>
      cases (LinkEffect.request_header_effect placesMem t hd u).mp hreq with
      | early _ => exact ⟨hcoh_t, hnz_t, ethServeStepPres_refl t, hnow_t⟩
      | @scanned s1 _ _ _ hfail hscan =>
        have hfn : ∀ n ∈ t.neighbours.val, LinkEffect.isPending n.kept = true →
            n.sent = ARP_ATTEMPTS → ∃ t0, n.asked = .At t0 ∧ ms < t0.val + 1000 := by
          rcases hup_t.2.2.1 with ⟨_, hlt⟩ | hfn
          · have : t.arp_due.val ≤ t.now.val := by scalar_tac
            omega
          · exact hfn
        have hnoop := places_fail_due_arp_noop_of_noDueFailV4 hnow_t hfn hfail
        rw [hnoop] at hscan
        have hfr := hscan.frame
        exact ⟨hintCoherent_of_fields hcoh_t (by rw [hfr]) (by rw [hfr]),
          ownV6NonZero_of_fields hnz_t (by rw [hfr]) (by rw [hfr]),
          ethServeStepPres_of_fields (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]),
          by rw [show u.now = t.now by rw [hfr]]; exact hnow_t⟩
  cases (LinkEffect.prepare_effect placesMem s now o s').mp h with
  | owed ps _ _ _ _ _ | nd ps _ _ _ _ _ =>
    obtain ⟨hr3, hp3, _⟩ := hsettle ps
    exact ⟨⟨hinv', hextra', hup', hr3.2.2.2.1, hr3.2.2.2.2.1, hr3.2.2.2.2.2⟩, hp3⟩
  | held ps _ hh =>
    obtain ⟨hr3, hp3, _⟩ := hsettle ps
    cases hh <;> exact ⟨⟨hinv', hextra', hup', hr3.2.2.2.1, hr3.2.2.2.2.1, hr3.2.2.2.2.2⟩, hp3⟩
  | @due _ _ s3 _ _ due _ ps _ _ _ _ _ _ ha =>
    obtain ⟨hr3, hp3, hns3⟩ := hsettle ps
    rw [← hns3] at ha
    obtain ⟨hch, hnz', hpa, hnow'⟩ := harp (t := { s3 with due := due }) hr3.2.2.1 hr3.2.2.2.1 hr3.2.2.2.2.1 hr3.2.2.2.2.2 ha
    exact ⟨⟨hinv', hextra', hup', hch, hnow', hnz'⟩, ethServeStepPres_trans hp3 hpa⟩
  | idle ps _ _ _ ha =>
    obtain ⟨hr3, hp3, hns3⟩ := hsettle ps
    rw [← hns3] at ha
    obtain ⟨hch, hnz', hpa, hnow'⟩ := harp hr3.2.2.1 hr3.2.2.2.1 hr3.2.2.2.2.1 hr3.2.2.2.2.2 ha
    exact ⟨⟨hinv', hextra', hup', hch, hnow', hnz'⟩, ethServeStepPres_trans hp3 hpa⟩

theorem places_ethServe_emit {s s' : PLink} {now : U64} {ms : Nat} {out out' : Slice U8}
    (hr : EthServeReady ms s) (hinv' : PlacesLinkInv s') (hms : now.val = ms) (hms_lt : ms < U64.max - 1)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit placesMem s now out = ok (s', out')) :
    EthServeReady ms s' ∧ EthServeStepPres s s' := by
  have hextra' := Top.places_emit_extra_inv hr.1 hr.2.1 h
  have hup' := places_upCleanPoll_emit hr.1 hr.2.2.1 hr.2.2.2.2.1 hms hms_lt h
  have htail : PlacesHintCoherent s' ∧ OwnV6NonZero s' ∧ EthServeStepPres s s' ∧ s'.now.val ≤ ms := by
    unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at h
    obtain ⟨s1, hadv, h⟩ := Library.bind_ok_inv h
    rw [LinkEffect.advance_eq] at hadv; obtain rfl := Library.ok_inj hadv
    have hs1_now : (LinkEffect.advancedLink s now).now.val ≤ ms := by
      have hv := LinkEffect.advancedNow_val s.now now; have := hr.2.2.2.2.1
      change (LinkEffect.advancedNow s.now now).val ≤ ms; omega
    by_cases h0 : (LinkEffect.advancedLink s now).owed_len = 0#usize
    · rw [ite_eq_left h0] at h
      obtain ⟨⟨sent, s2, _⟩, hwnd, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
      have h2 : PlacesHintCoherent s2 ∧ OwnV6NonZero s2 ∧ EthServeStepPres s s2 ∧ s2.now.val ≤ ms := by
        unfold discovery.Link.write_nd_ready at hwnd
        obtain ⟨dad, _, hwnd⟩ := Library.bind_ok_inv hwnd
        split at hwnd
        · obtain ⟨⟨s2', _⟩, hed, hwnd⟩ := Library.bind_ok_inv hwnd; simp only [Std.uncurry_apply_pair] at hwnd
          obtain ⟨_, h2eq, _⟩ := Library.ok_triple_inj hwnd; subst h2eq
          obtain ⟨e0, enh, _, _, _, e4, e5, _, _, _, e9, e10, _, hlt_o, tested, dl, i1, hget_t, hback_t⟩ := places_emit_dad_frame hed
          change s.nd.own.val[dad.val]? = some tested at hget_t
          have hown_nz : OwnV6NonZero s2' := by
            intro j hj o hg; rw [e9] at hj; rw [hback_t] at hg
            by_cases hjd : j = dad.val
            · subst hjd; rw [List.getElem?_set_self (by rw [(LinkEffect.advancedLink s now).nd.own.property]; exact hlt_o)] at hg; obtain rfl := Option.some.inj hg
              exact hr.2.2.2.2.2 dad.val hj tested hget_t
            · rw [List.getElem?_set_ne (Ne.symm hjd)] at hg; exact hr.2.2.2.2.2 j hj o hg
          refine ⟨hintCoherent_of_fields hr.2.2.2.1 e4 enh, hown_nz, fun ip hp => ?_, by rw [e0]; exact hs1_now⟩
          cases ip with
          | V4 a =>
            obtain ⟨haddr, j, hj, r, hgr, hra, hpr⟩ := hp
            exact ⟨e5.symm ▸ haddr, j, hj, r, by rw [e4]; exact hgr, hra, hpr⟩
          | V6 a =>
            obtain ⟨⟨j, hj, ox, hgx, hne, hna, hst⟩, hc_p⟩ := hp
            refine ⟨⟨j, by rw [e9]; exact hj, ?_⟩, by rw [e10]; exact hc_p⟩
            by_cases hjd : j = dad.val
            · subst hjd; rw [hget_t] at hgx; obtain rfl := Option.some.inj hgx
              exact ⟨{ tested with dad := { sent := i1 }, deadline := dl, last := (LinkEffect.advancedLink s now).now, refused := .Never },
                by rw [hback_t, List.getElem?_set_self (by rw [(LinkEffect.advancedLink s now).nd.own.property]; exact hlt_o)], hne, hna, hst⟩
            · exact ⟨ox, by rw [hback_t, List.getElem?_set_ne (Ne.symm hjd)]; exact hgx, hne, hna, hst⟩
        · obtain ⟨ns, hns, hwnd⟩ := Library.bind_ok_inv hwnd
          obtain ⟨_, hclen, hwnd⟩ := Library.bind_ok_inv hwnd
          rw [Effect.Interface.places_cache_len_eq] at hclen; obtain rfl := Library.ok_inj hclen
          by_cases hnslt : ns < 8#usize
          · rw [ite_eq_left hnslt] at hwnd
            obtain ⟨⟨_, _⟩, hens, hwnd⟩ := Library.bind_ok_inv hwnd; simp only [Std.uncurry_apply_pair] at hwnd
            obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj hwnd
            obtain ⟨e0, enh, _, _, _, e4, e5, _, _, _, e8, e9, _, _, en, dl, hget1, hback, _⟩ := places_emit_ns_frame hens
            change s.nd.cache.val[ns.val]? = some en at hget1
            let en' : nd.Neighbour6 := { en with since := (LinkEffect.advancedLink s now).now, deadline := dl, sent := core.num.U8.saturating_add en.sent 1#u8, want_ns := .Nothing, ns_spaced_from := .At (LinkEffect.advancedLink s now).now }
            refine ⟨hintCoherent_of_fields hr.2.2.2.1 e4 enh, ownV6NonZero_of_fields hr.2.2.2.2.2 e8 e9, fun ip hp => ?_, by rw [e0]; exact hs1_now⟩
            cases ip with
            | V4 _ =>
              obtain ⟨haddr, j, hj, r, hgr, hra, hpr⟩ := hp
              exact ⟨e5.symm ▸ haddr, j, hj, r, by rw [e4]; exact hgr, hra, hpr⟩
            | V6 a =>
              obtain ⟨hown_s, j, hj, r, hgr, hra, hpr⟩ := hp
              refine ⟨ownV6SourceOrTentative_of_fields hown_s e8 e9, ?_⟩
              by_cases hjn : j = ns.val
              · subst hjn; rw [hget1] at hgr; obtain rfl := Option.some.inj hgr
                refine ⟨ns.val, hj, en', ?_, hra, hpr⟩
                rw [hback, List.getElem?_set_self (by rw [(LinkEffect.advancedLink s now).nd.cache.property]; exact hj)]
              · refine ⟨j, hj, r, ?_, hra, hpr⟩
                rw [hback, List.getElem?_set_ne (Ne.symm hjn)]; exact hgr
          · rw [ite_eq_right hnslt] at hwnd
            obtain ⟨_, _, hwnd⟩ := Library.bind_ok_inv hwnd
            split at hwnd
            · obtain ⟨⟨_, _⟩, hers, hwnd⟩ := Library.bind_ok_inv hwnd; simp only [Std.uncurry_apply_pair] at hwnd
              obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj hwnd
              obtain ⟨e0, enh, _, _, _, e4, e5, _, _, _, e8, e9, e10, _⟩ := places_emit_rs_frame hers
              exact ⟨hintCoherent_of_fields hr.2.2.2.1 e4 enh, ownV6NonZero_of_fields hr.2.2.2.2.2 e8 e9,
                ethServeStepPres_of_fields e4 e5 e10 e8 e9, by rw [e0]; exact hs1_now⟩
            · obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj hwnd
              exact ⟨hr.2.2.2.1, hr.2.2.2.2.2, ethServeStepPres_refl s, hs1_now⟩
      cases sent with
      | true => simp only [↓reduceIte] at h; obtain ⟨rfl, _⟩ := Library.ok_pair_inj h; exact h2
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨at', count, hwant, hlen, hsame, hoth⟩ := LinkEffect.write_request_effect placesMem h
        by_cases heq : at' = count
        · rw [hsame heq]; exact h2
        · have hw := hoth heq
          have hcnt8 : count = 8#usize := Library.ok_inj (hlen.symm.trans (Effect.Interface.places_neighbours_len_eq s2))
          obtain ⟨_, back, hasMut, n1, put, sent1, him, hrows⟩ := hw.rows
          change Array.Insts.CoreConvertAsMutSlice.as_mut s2.neighbours = ok (_, back) at hasMut
          rw [LinkLayerState.array_as_mut_eq] at hasMut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hasMut
          let n1' : Neighbour := { n1 with kept := .Unresolved, sent := sent1, asked := .At s2.now }
          obtain ⟨hat_lt, hget1, hback⟩ := places_slice_index_mut_set s2.neighbours him n1'
          have hat8 : at'.val < 8 := by rw [s2.neighbours.property] at hat_lt; exact hat_lt
          have hn1_pend : LinkEffect.isPending n1.kept = true := by
            cases (LinkEffect.wanted_effect placesMem s2 s2.now at').mp hwant with
            | unaddressed hlen2 _ => exact absurd (Library.ok_inj (hlen2.symm.trans hlen)) heq
            | scan hlen2 _ hfirst =>
              cases hfirst with
              | none _ => exact absurd (Library.ok_inj (hlen2.symm.trans hlen)) heq
              | hit _ _ _ hhit =>
                cases hhit with
                | hit asRef read asks =>
                  change Array.Insts.CoreConvertAsRefSlice.as_ref s2.neighbours = ok _ at asRef
                  rw [LinkLayerState.array_as_ref_eq] at asRef; obtain rfl := Library.ok_inj asRef
                  obtain ⟨_, hg0⟩ := places_slice_get_eq s2.neighbours read
                  rw [hget1] at hg0; obtain rfl := Option.some.inj hg0
                  exact ((LinkEffect.asksNow_eq_true n1 s2.now).mp asks).1
          have hcoh' : PlacesHintCoherent s' := by
            intro hnz
            rw [hw.keeps.neighbour_hint] at hnz ⊢
            obtain ⟨m, hgm, hresm, hma, hml, hmu⟩ := h2.1 hnz
            have hne_at : s2.neighbour_hint.at.val ≠ at'.val := by
              intro heq_i; rw [heq_i, hget1] at hgm; obtain rfl := Option.some.inj hgm
              rw [hresm] at hn1_pend; cases hn1_pend
            refine ⟨m, ?_, hresm, hma, hml, hmu⟩
            rw [hrows, hback, List.getElem?_set_ne (Ne.symm hne_at)]; exact hgm
          have hpres_w : EthServeStepPres s2 s' := by
            intro ip hp
            cases ip with
            | V4 a =>
              obtain ⟨haddr, j, hj, r, hgr, hra, hpr⟩ := hp
              refine ⟨hw.keeps.addresses_len.symm ▸ haddr, ?_⟩
              by_cases hja : j = at'.val
              · subst hja; rw [hget1] at hgr; obtain rfl := Option.some.inj hgr
                exact ⟨at'.val, hat8, n1', by rw [hrows, hback, List.getElem?_set_self (by rw [s2.neighbours.property]; exact hat8)], hra, rfl⟩
              · exact ⟨j, hj, r, by rw [hrows, hback, List.getElem?_set_ne (Ne.symm hja)]; exact hgr, hra, hpr⟩
            | V6 a =>
              exact ⟨ownV6SourceOrTentative_of_fields hp.1 (congrArg nd.Nd.own hw.keeps.nd) (congrArg nd.Nd.own_len hw.keeps.nd),
                by rw [congrArg nd.Nd.cache hw.keeps.nd]; exact hp.2⟩
          exact ⟨hcoh', ownV6NonZero_of_fields h2.2.1 (congrArg nd.Nd.own hw.keeps.nd) (congrArg nd.Nd.own_len hw.keeps.nd),
            ethServeStepPres_trans h2.2.2.1 hpres_w, by rw [hw.keeps.now]; exact h2.2.2.2⟩
    · rw [ite_eq_right h0] at h
      obtain ⟨⟨ow, s2⟩, hpop, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
      have hk := LinkEffect.pop_owed_keeps_parts placesMem hpop
      have hs'_eq : s' = s2 := by
        cases ow with
        | Arp _ => dsimp only at h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; exact (Library.ok_pair_inj h).1.symm
        | Nd _ =>
          dsimp only at h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
          obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
          obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; exact (Library.ok_pair_inj h).1.symm
      subst hs'_eq
      exact ⟨hintCoherent_of_fields hr.2.2.2.1 hk.neighbours hk.neighbour_hint,
        ownV6NonZero_of_fields hr.2.2.2.2.2 (congrArg nd.Nd.own hk.nd) (congrArg nd.Nd.own_len hk.nd),
        ethServeStepPres_of_fields hk.neighbours hk.addresses_len (congrArg nd.Nd.cache hk.nd)
          (congrArg nd.Nd.own hk.nd) (congrArg nd.Nd.own_len hk.nd),
        by rw [hk.now]; exact hs1_now⟩
  exact ⟨⟨hinv', hextra', hup', htail.1, htail.2.2.2, htail.2.1⟩, htail.2.2.1⟩

end RouterProofs.Contained.Link
