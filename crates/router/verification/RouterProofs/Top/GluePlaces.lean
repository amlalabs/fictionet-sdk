import RouterProofs.Top.GluePlacesArrive
import RouterProofs.Top.GlueSettlePres

/-! # Top-level `PollPlacesContract` assembly on `RouterLink`

Assembles all fields of `Top.PollPlacesContract` from the router-`RouterLink`
totality, invariant, `ExtraSettleInv` preservation, and clock proofs in
`Top/GluePlaces*` and `Top/GlueSettle*`, taking only `PlacesPollMeasures`
(the two termination measures `unansweredMeasure` and `ownMeasure` from
`Top/BridgePlacesPollWork`). -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link

open RouterProofs.Effect.Places (PLink)

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

/-- Loop-termination measure contract supplied by `Top/BridgePlacesPollWork`. -/
structure PlacesPollMeasures : Type where
  unansweredMeasure : PLink → Nat
  ownMeasure : U64 → PLink → Nat
  pull_up_dec : ∀ (l l' : PLink) (ms : U64)
      (report : fictionet_interface_packets.ToIp (Slice U8)),
    PlacesLinkInv l → ExtraSettleInv l →
    Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      Effect.Places.placesMem l ms = ok (.Up report, l') →
    unansweredMeasure l' < unansweredMeasure l
  prepare_emit_dec : ∀ (l l' l2 : PLink) (ms : U64)
      (own : fictionet_core.layer.Header fictionet_interface_frames.Device) (s s' : Slice U8),
    PlacesLinkInv l → ExtraSettleInv l →
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      Effect.Places.placesMem l ms = ok (some own, l') →
    s.length = own.len.val →
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
      Effect.Places.placesMem l' ms s = ok (l2, s') →
    ownMeasure ms l2 < ownMeasure ms l

/-- `Used::unanswered` terminates, updates only `link`, preserves `PlacesLinkInv`,
`ExtraSettleInv`, and `link.now ≤ max u.link.now ms`, and strictly decreases
`unansweredMeasure` whenever it returns `some hop`. -/
theorem places_used_unanswered_ok_inv_now {D : Type} (hm : PlacesPollMeasures)
    (u : interface.Used D) (ms : U64) (hinv : PlacesLinkInv u.link)
    (hextra : ExtraSettleInv u.link) :
    ∃ o u', interface.Used.unanswered u ms = ok (o, u') ∧
      u' = { u with link := u'.link } ∧
      PlacesLinkInv u'.link ∧ ExtraSettleInv u'.link ∧
      u'.link.now.val ≤ max u.link.now.val ms.val ∧
      (o.isSome → hm.unansweredMeasure u'.link < hm.unansweredMeasure u.link) := by
  have hloop : ∀ (k : Nat) (cur : interface.Used D),
      PlacesLinkInv cur.link → ExtraSettleInv cur.link → hm.unansweredMeasure cur.link = k →
      ∃ o l', interface.Used.unanswered_loop ms cur =
        ok (o, cur.device, l', cur.device_mtu, cur.own, cur.limit, cur.counts,
          cur.waiting, cur.wake, cur.is_blocked, cur.has_more) ∧
        PlacesLinkInv l' ∧ ExtraSettleInv l' ∧
        l'.now.val ≤ max cur.link.now.val ms.val ∧
        (o.isSome → hm.unansweredMeasure l' < hm.unansweredMeasure cur.link) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro cur hcur hcurEx hk
      rw [interface.Used.unanswered_loop]
      obtain ⟨p, l, hp, hlinv, hlnow⟩ := places_pull_ok_inv_now cur.link ms hcur
      have hlextra := places_pull_extra_inv hcur hcurEx hp
      rw [hp, Std.bind_ok]
      cases p with
      | Taken =>
        exact ⟨none, l, rfl, hlinv, hlextra, hlnow, by simp⟩
      | Nothing =>
        exact ⟨none, l, rfl, hlinv, hlextra, hlnow, by simp⟩
      | Up report =>
        have hdec : hm.unansweredMeasure l < hm.unansweredMeasure cur.link :=
          hm.pull_up_dec cur.link l ms report hcur hcurEx hp
        cases report with
        | Unreachable au =>
          exact ⟨some (au.next_hop, au.reason), l, rfl, hlinv, hlextra, hlnow, fun _ => hdec⟩
        | Packet _ | Address _ | Parameters _ =>
          obtain ⟨o, l', hrec, hl'inv, hl'ex, hl'now, hrec_dec⟩ :=
            ih (hm.unansweredMeasure l) (hk ▸ hdec) { cur with link := l } hlinv hlextra rfl
          refine ⟨o, l', hrec, hl'inv, hl'ex, ?_, ?_⟩
          · exact hl'now.trans (max_le_max_right ms.val hlnow |>.trans (by omega))
          · intro hsome
            exact Nat.lt_trans (hrec_dec hsome) hdec
  obtain ⟨o, l', hrun, hl'inv, hl'ex, hl'now, hdec⟩ :=
    hloop (hm.unansweredMeasure u.link) u hinv hextra rfl
  refine ⟨o, { u with link := l' }, ?_, rfl, hl'inv, hl'ex, hl'now, hdec⟩
  unfold interface.Used.unanswered
  simp only [hrun, Std.bind_ok, Std.uncurry_apply_pair]

/-- Discharges all 11 fields of `Top.PollPlacesContract` on `RouterLink`. -/
def pollPlacesContract_of_measures (hm : PlacesPollMeasures) :
    PollPlacesContract where
  unansweredMeasure := hm.unansweredMeasure
  ownMeasure := hm.ownMeasure
  unanswered_ok u ms hinv hextra := places_used_unanswered_ok_inv_now hm u ms hinv hextra
  arrive_ok l ms bytes hinv hextra := by
    obtain ⟨a, l', harr, hl'inv, hl'now⟩ := places_arrive_ok l ms bytes hinv hextra.hint_at_lt
    exact ⟨a, l', harr, hl'inv, places_arrive_extra_inv hinv hextra harr, hl'now⟩
  header_wrap_ok l f hinv hextra := by
    obtain ⟨s1, l', hhdr, hl'inv, hl'now, hnowWrap⟩ := places_header_wrap_ok l f hinv
    have hl'ex := places_header_extra_inv hextra hhdr
    refine ⟨s1, l', hhdr, hl'inv, hl'ex, hl'now, fun link hlink => ?_⟩
    obtain ⟨hlen14, hleast64, hwrapFn⟩ := hnowWrap link hlink
    refine ⟨hlen14, hleast64, fun ms out h1 h2 => ?_⟩
    obtain ⟨l2, out', hwrap, hl2inv, houtLen, hl2now⟩ := hwrapFn ms out h1 h2
    exact ⟨l2, out', hwrap, hl2inv, places_wrap_extra_inv hl'ex hwrap, houtLen, hl2now⟩
  want_ok l ms f hinv hextra := by
    obtain ⟨l', hwant, hl'inv, hl'now⟩ := places_want_ok l ms f hinv hextra.hint_at_lt
    exact ⟨l', hwant, hl'inv, places_want_extra_inv hinv hextra hwant, hl'now⟩
  resolving_ok l nh hinv := places_resolving_ok l nh hinv.neighbours_used_le
  resolution_failed_ok l nh _ := places_resolution_failed_ok l nh
  prepare_emit_ok l ms hinv hextra := by
    obtain ⟨o, l', hprep, hl'inv, hl'now, hemit⟩ :=
      places_prepare_emit_ok_inv_now l ms hinv (fun x t ⟨o0, hp0⟩ hxinv hge hlt =>
        places_due_sound_of_le_now hxinv (places_prepare_extra_inv hinv hextra hp0) hge hlt)
    have hl'ex := places_prepare_extra_inv hinv hextra hprep
    refine ⟨o, l', hprep, hl'inv, hl'ex, hl'now, fun own hown s hslen => ?_⟩
    obtain ⟨l2, s', hem, hl2inv, hl2now⟩ := hemit own hown s hslen
    exact ⟨l2, s', hem, hl2inv, places_emit_extra_inv hl'inv hl'ex hem, hl2now,
      hm.prepare_emit_dec l l' l2 ms own s s' hinv hextra (hown ▸ hprep) hslen hem⟩
  supports_family_ok l a _ := places_supports_family_ok l a
  nd_resolved_ok l a _ := places_nd_resolved_ok l.nd a
  nd_assigned_source_ok l hinv := places_nd_assigned_source_ok l.nd hinv.own_len_le
  nd_has_tentative_ok l hinv := places_nd_has_tentative_ok l.nd hinv.own_len_le
  set_ip_addrs_now_limit u u' now cidrs b hnow h :=
    places_set_ip_addrs_now_limit u u' now cidrs b hnow h

end RouterProofs.Top
