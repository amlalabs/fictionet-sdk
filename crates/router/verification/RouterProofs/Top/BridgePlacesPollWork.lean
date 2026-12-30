import RouterProofs.Top.BridgePlacesEmitStep
import RouterProofs.Top.BridgePollLoops
import RouterProofs.Top.GluePlaces
import FictionetRouterCounted.interface_Used_unanswered_loop
import FictionetRouterCounted.router_Router_send_own_loop

/-! # Router `RouterLink` poll work contract (`PlacesPollWorkContract`)

Discharges `Top.PlacesPollWorkContract` for `RouterLink` links with concrete
constants `K_pull_total = 82500`, `K_pull_exit = 1370`, and `K_own = 148000`
(`82500 + 1370 + 148000 = 231870 ≤ 240000`), leaving `RouterAccept.stepsOf`
untouched. Also exports `placesPullPot`, `places_unanswered_amortized`,
`places_send_own_loop_work`, and termination measures (`owedSupply`,
`sendOwnPot`) for `Used::unanswered` and `Router::send_own_loop`. -/

open Aeneas Aeneas.Std Result _root_.Counted fictionet_router fictionet_layer_link

open RouterProofs.Effect.Places (PLink)

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

section PollWorkBounded
unseal _root_.Counted.Bounded
private theorem poll_work_bounded_of_run {α : Type _} {t : C α} {K : Nat}
    (h : ∀ r c, t.run = ok (r, c) → c ≤ K) : Bounded t K := h
end PollWorkBounded

/-! ## 1. `Used::unanswered` amortized potential -/

/-- Amortized `Link::pull` potential at clock `ms` (`≤ 82500`). -/
noncomputable def placesPullPot (ms : U64) (l : PLink) : Nat :=
  1360 * owedSupply l + timerPot l (LinkEffect.advancedNow l.now ms)

theorem placesPullPot_le (ms : U64) (l : PLink) (hinv : Effect.Interface.PlacesLinkInv l) :
    placesPullPot ms l ≤ 82500 := by
  have hs := owedSupply_le l hinv
  have ht := timerPot_le l (LinkEffect.advancedNow l.now ms)
  unfold placesPullPot; omega

private theorem places_unanswered_loop_amortized {D : Type} (ms : U64)
    (u : interface.Used D)
    {o : Option (fictionet_core.addresses.Address × fictionet_interface_packets.UnreachableReason)}
    {d : D} {l : PLink} {mtu : Usize} {own : fictionet_layer_ip.given.GivenAddrs}
    {lim : fictionet_layer_ip.icmp.Limit} {cnt : Counts} {w : Usize} {wk : U64}
    {blk more : Bool} {c : Nat}
    (hinv : Effect.Interface.PlacesLinkInv u.link) (hex : PlacesPollWorkExtra u.link)
    (hrun : (fictionet_router.Counted.interface.Used.unanswered_loop ms u).run =
      ok ((o, d, l, mtu, own, lim, cnt, w, wk, blk, more), c)) :
    c + placesPullPot ms l + (if o.isSome then 1 else 0) ≤
      placesPullPot ms u.link + (if o.isSome then 0 else 1360) := by
  generalize hk : owedSupply u.link = k
  induction k using Nat.strong_induction_on generalizing u l c with
  | _ k ih =>
    subst hk
    rw [fictionet_router.Counted.interface.Used.unanswered_loop.eq_def] at hrun
    obtain ⟨⟨p, l1⟩, c1, c2, h1, h2, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
    dsimp only at h2
    obtain ⟨hadv1, hc1, hinv1, hex1, hsup1⟩ := places_pull_step hinv hex h1
    have hpot1 : placesPullPot ms l1 =
        1360 * owedSupply l1 + timerPot l1 (LinkEffect.advancedNow u.link.now ms) := by
      unfold placesPullPot; rw [hadv1]
    cases p with
    | Taken =>
      obtain ⟨heq, hc2⟩ := _root_.Counted.run_pure_value_ok h2
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, _, rfl, _⟩ := heq
      dsimp only [placesPullPot] at hpot1 ⊢
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rw [hadv1]; omega
    | Nothing =>
      obtain ⟨heq, hc2⟩ := _root_.Counted.run_pure_value_ok h2
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, _, rfl, _⟩ := heq
      dsimp only [placesPullPot] at hpot1 ⊢
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rw [hadv1]; omega
    | Up report =>
      obtain ⟨_, ct, c3, ht, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h2
      have hct : ct ≤ 1 := Bounded.tick.run_le ht
      have hstep : c1 + ct + placesPullPot ms l1 + 1 ≤ placesPullPot ms u.link := by
        rw [hpot1]; unfold placesPullPot; omega
      cases report with
      | Unreachable _ =>
        obtain ⟨heq, hc3⟩ := _root_.Counted.run_pure_value_ok h3
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, _, rfl, _⟩ := heq
        simp only [Option.isSome_some, ↓reduceIte]; omega
      | Packet _ =>
        have hlt : owedSupply l1 < owedSupply u.link := by omega
        have hrec := ih (owedSupply l1) hlt { u with link := l1 } hinv1 hex1 h3 rfl
        dsimp only at hrec; omega
      | Address _ =>
        have hlt : owedSupply l1 < owedSupply u.link := by omega
        have hrec := ih (owedSupply l1) hlt { u with link := l1 } hinv1 hex1 h3 rfl
        dsimp only at hrec; omega
      | Parameters _ =>
        have hlt : owedSupply l1 < owedSupply u.link := by omega
        have hrec := ih (owedSupply l1) hlt { u with link := l1 } hinv1 hex1 h3 rfl
        dsimp only at hrec; omega

/-- Amortized `Used::unanswered` work bound telescoping across `placesPullPot`. -/
theorem places_unanswered_amortized {D : Type} (u : interface.Used D) (ms : U64)
    (o : Option (fictionet_core.addresses.Address × fictionet_interface_packets.UnreachableReason))
    (u' : interface.Used D) (c : Nat)
    (hinv : Effect.Interface.PlacesLinkInv u.link) (hex : PlacesPollWorkExtra u.link)
    (hrun : (fictionet_router.Counted.interface.Used.unanswered u ms).run = ok ((o, u'), c)) :
    c + placesPullPot ms u'.link ≤
      placesPullPot ms u.link + (if o.isSome then 0 else 1370) := by
  unfold fictionet_router.Counted.interface.Used.unanswered at hrun
  obtain ⟨_, c0, c1, h0, h1, hc_eq⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 : c0 ≤ 1 := Bounded.tick.run_le h0
  obtain ⟨⟨o1, _, _, _, _, _, _, _, _, _, _⟩, c2, c3, h2, h3, hc1_eq⟩ :=
    _root_.Counted.run_bind_inv_explicit h1
  dsimp only at h3
  obtain ⟨heq, hc3⟩ := _root_.Counted.run_pure_value_ok h3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  have hloop := places_unanswered_loop_amortized ms u hinv hex h2
  dsimp only
  cases o with
  | none => simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hloop ⊢; omega
  | some _ => simp only [Option.isSome_some, ↓reduceIte] at hloop ⊢; omega

/-! ## 2. `Router::send_own_loop` concrete work bound -/

private theorem places_send_own_loop_amortized {D Ports Routes : Type}
    (dev : fictionet_stack.device.Device D)
    (portMutBack : Option (interface.Used D) → table.Table Ports Routes)
    (ms : U64) (now : fictionet_stack.time.Instant) (u : interface.Used D)
    {res : table.Table Ports Routes} {c : Nat}
    (hinv : Effect.Interface.PlacesLinkInv u.link) (hex : PlacesPollWorkExtra u.link)
    (hrun : (fictionet_router.Counted.router.Router.send_own_loop dev portMutBack ms now u).run =
      ok (res, c)) :
    c ≤ sendOwnPot (LinkEffect.advancedNow u.link.now ms) u.link + 2020 := by
  generalize hk : sendOwnPot (LinkEffect.advancedNow u.link.now ms) u.link = k
  induction k using Nat.strong_induction_on generalizing u res c with
  | _ k ih =>
    subst hk
    rw [fictionet_router.Counted.router.Router.send_own_loop.eq_def] at hrun
    obtain ⟨⟨o, l⟩, c1, c2, h1, h2, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
    dsimp only at h2
    obtain ⟨hlnow, hlinv, hlex, _, hprep⟩ := places_prepare_step hinv hex h1
    have hadvL : LinkEffect.advancedNow l.now ms = LinkEffect.advancedNow u.link.now ms := by
      rw [hlnow]; exact places_advancedNow_idem u.link.now ms
    cases o with
    | none =>
      obtain ⟨_, hc2⟩ := _root_.Counted.run_pure_value_ok h2
      omega
    | some own =>
      obtain ⟨hownLen, hcases⟩ := hprep
      obtain ⟨_, ct, c3, ht, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h2
      have hct : ct ≤ 1 := Bounded.tick.run_le ht
      obtain ⟨⟨o1, _⟩, cs, c4, hs, h4, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
      dsimp only at h4
      have hcs : cs ≤ 1 := (Bounded.storage _).run_le hs
      have hdefExit : ∀ {l1 : PLink} {cd : Nat},
          (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred
            Effect.Places.placesMem l ms).run = ok (l1, cd) →
          c1 + ct + cs + cd ≤ sendOwnPot (LinkEffect.advancedNow u.link.now ms) u.link + 2020 := by
        intro _ cd hd
        have hcd := (places_deferred_work l ms).run_le hd
        rcases hcases with ⟨hne, hcp⟩ | ⟨_, hcp, _⟩ | ⟨_, hcp, _⟩ | ⟨_, hcp, _, _⟩
        · have howGe : 1 ≤ l.owed_len.val := by
            have : l.owed_len.val ≠ 0 := fun h => hne (UScalar.eq_of_val_eq h); omega
          have hge : 5400 ≤ sendOwnPot (LinkEffect.advancedNow u.link.now ms) l := by
            unfold sendOwnPot; omega
          omega
        · omega
        · omega
        · omega
      cases o1 with
      | none =>
        obtain ⟨_, cd, cp, hd, hp, rfl⟩ := _root_.Counted.run_bind_inv_explicit h4
        obtain ⟨_, hcp⟩ := _root_.Counted.run_pure_value_ok hp
        have := hdefExit hd; omega
      | some out =>
        dsimp only at h4
        by_cases hge : Slice.len out ≥ own.len
        · rw [ite_eq_left hge] at h4
          obtain ⟨⟨sl, _⟩, cl, c5, hl, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit h4
          dsimp only at h5
          have hcl : cl = 0 := by have := (Bounded.lift _).run_le hl; omega
          have hslLen : sl.length ≤ 102 := by
            have hmut := _root_.Counted.run_lift_ok hl
            have hle : own.len.val ≤ out.length := by rw [← Slice.len_val]; exact hge
            simp only [core.slice.index.Slice.index_mut,
              core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, hle, ↓reduceIte] at hmut
            obtain ⟨rfl, _⟩ := Library.ok_pair_inj hmut
            simp only [Slice.length, Slice.from_val, List.slice_length]; omega
          obtain ⟨⟨l1, _⟩, ce, c6, he, h6, rfl⟩ := _root_.Counted.run_bind_inv_explicit h5
          dsimp only at h6
          obtain ⟨t1, csd, c7, hsd, h7, rfl⟩ := _root_.Counted.run_bind_inv_explicit h6
          have hcsd : csd ≤ 1 := (Bounded.storage _).run_le hsd
          have hlnow' : l.now = LinkEffect.advancedNow l.now ms := by rw [hadvL]; exact hlnow
          obtain ⟨hl1inv, hl1ex, hl1now, _, hemit⟩ := places_emit_step hlinv hlex hlnow' hslLen he
          have hadvL1 : LinkEffect.advancedNow l1.now ms = LinkEffect.advancedNow u.link.now ms := by
            rw [hl1now, hlnow]; exact places_advancedNow_idem u.link.now ms
          have hstepDrop : c1 + ct + cs + cl + ce + csd +
              sendOwnPot (LinkEffect.advancedNow u.link.now ms) l1 ≤
              sendOwnPot (LinkEffect.advancedNow u.link.now ms) u.link ∧
              sendOwnPot (LinkEffect.advancedNow u.link.now ms) l1 <
                sendOwnPot (LinkEffect.advancedNow u.link.now ms) u.link := by
            rw [hlnow] at hemit
            rcases hcases with ⟨hne, hcp⟩ | ⟨hz, hcp, hnd⟩ | ⟨hz, hcp, hw⟩ | ⟨hz, hcp, hnoNd, hw⟩
            · rcases hemit with ⟨_, hce, hdrop⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
              · exact ⟨by omega, by omega⟩
              · exact absurd hbad hne
              · exact absurd hbad hne
            · rcases hemit with ⟨hbad, _⟩ | ⟨_, hce, hdrop, _⟩ | ⟨_, _, hnd1, hnd2, hnd3, _⟩
              · exact absurd hz hbad
              · exact ⟨by omega, by omega⟩
              · exfalso
                rcases hnd with ⟨d, hd, hlt⟩ | ⟨ns, hns, hlt⟩ | hrs
                · rw [Library.ok_inj (hd.symm.trans hnd1)] at hlt; scalar_tac
                · rw [Library.ok_inj (hns.symm.trans hnd2)] at hlt; scalar_tac
                · have := Library.ok_inj (hrs.symm.trans hnd3); cases this
            · rcases hemit with ⟨hbad, _⟩ | ⟨_, hce, hdrop, _⟩ | ⟨_, hce, _, _, _, hdrop⟩
              · exact absurd hz hbad
              · exact ⟨by omega, by omega⟩
              · have hd := hdrop hw; exact ⟨by omega, by omega⟩
            · rcases hemit with ⟨hbad, _⟩ | ⟨_, _, _, hnotAll⟩ | ⟨_, hce, _, _, _, hdrop⟩
              · exact absurd hz hbad
              · exact absurd hnoNd hnotAll
              · have hd := hdrop hw; exact ⟨by omega, by omega⟩
          have hrec := ih (sendOwnPot (LinkEffect.advancedNow u.link.now ms) l1)
            hstepDrop.2 { u with device := t1, link := l1 } hl1inv hl1ex h7 (by rw [hadvL1])
          omega
        · rw [ite_eq_right hge] at h4
          obtain ⟨_, cd, cp, hd, hp, rfl⟩ := _root_.Counted.run_bind_inv_explicit h4
          obtain ⟨_, hcp⟩ := _root_.Counted.run_pure_value_ok hp
          have := hdefExit hd; omega

/-- Concrete step bound (`≤ 148000`) for `Router::send_own_loop` on `RouterLink`. -/
theorem places_send_own_loop_work {D Ports Routes : Type}
    (dev : fictionet_stack.device.Device D)
    (portMutBack : Option (interface.Used D) → table.Table Ports Routes)
    (ms : U64) (now : fictionet_stack.time.Instant) (u : interface.Used D)
    (hinv : Effect.Interface.PlacesLinkInv u.link) (hex : PlacesPollWorkExtra u.link) :
    Bounded (fictionet_router.Counted.router.Router.send_own_loop dev portMutBack ms now u) 148000 := by
  apply poll_work_bounded_of_run
  intro res c hrun
  have h1 := places_send_own_loop_amortized dev portMutBack ms now u hinv hex hrun
  have h2 := sendOwnPot_le (LinkEffect.advancedNow u.link.now ms) u.link hinv
  omega

/-! ## 3. Termination measures and discharge of `Top.PlacesPollWorkContract` -/

/-- Native termination measure step for `Link::pull` on `.Up` notices (`owedSupply`). -/
theorem places_unanswered_measure_step {s s' : PLink} {ms : U64}
    {rep : fictionet_interface_packets.ToIp (Slice U8)}
    (hinv : Effect.Interface.PlacesLinkInv s) (hex : PlacesPollWorkExtra s)
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      Effect.Places.placesMem s ms = ok (.Up rep, s')) :
    owedSupply s' < owedSupply s := by
  obtain ⟨c, hc⟩ := (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull.erase
    Effect.Places.placesMem s ms (.Up rep, s')).mp h
  have ⟨_, _, _, _, hsup⟩ := places_pull_step hinv hex hc
  omega

/-- Native termination measure step for `Link::prepare` + `Link::emit` (`sendOwnPot`). -/
theorem places_own_measure_step {s l l' : PLink} {ms : U64}
    {own : fictionet_core.layer.Header fictionet_interface_frames.Device}
    {out out' : Slice U8}
    (hinv : Effect.Interface.PlacesLinkInv s) (hex : PlacesPollWorkExtra s)
    (hout : out.length = own.len.val)
    (hp : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      Effect.Places.placesMem s ms = ok (some own, l))
    (he : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
      Effect.Places.placesMem l ms out = ok (l', out')) :
    sendOwnPot (LinkEffect.advancedNow l'.now ms) l' <
      sendOwnPot (LinkEffect.advancedNow s.now ms) s := by
  obtain ⟨cp, hcp⟩ := (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare.erase
    Effect.Places.placesMem s ms (some own, l)).mp hp
  obtain ⟨ce, hce⟩ := (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit.erase
    Effect.Places.placesMem l ms out (l', out')).mp he
  obtain ⟨hlnow, hlinv, hlex, _, hownLen, hcases⟩ := places_prepare_step hinv hex hcp
  have hadvL : LinkEffect.advancedNow l.now ms = LinkEffect.advancedNow s.now ms := by
    rw [hlnow]; exact places_advancedNow_idem s.now ms
  have hlnow' : l.now = LinkEffect.advancedNow l.now ms := by rw [hadvL]; exact hlnow
  obtain ⟨_, _, hl1now, _, hemit⟩ := places_emit_step hlinv hlex hlnow' (by omega) hce
  have hadvL1 : LinkEffect.advancedNow l'.now ms = LinkEffect.advancedNow s.now ms := by
    rw [hl1now, hlnow]; exact places_advancedNow_idem s.now ms
  rw [hadvL1]
  rw [hlnow] at hemit
  rcases hcases with ⟨hne, hcp'⟩ | ⟨hz, hcp', hnd⟩ | ⟨hz, hcp', hw⟩ | ⟨hz, hcp', hnoNd, hw⟩
  · rcases hemit with ⟨_, _, hdrop⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
    · omega
    · exact absurd hbad hne
    · exact absurd hbad hne
  · rcases hemit with ⟨hbad, _⟩ | ⟨_, _, hdrop, _⟩ | ⟨_, _, hnd1, hnd2, hnd3, _⟩
    · exact absurd hz hbad
    · omega
    · exfalso
      rcases hnd with ⟨d, hd, hlt⟩ | ⟨ns, hns, hlt⟩ | hrs
      · rw [Library.ok_inj (hd.symm.trans hnd1)] at hlt; scalar_tac
      · rw [Library.ok_inj (hns.symm.trans hnd2)] at hlt; scalar_tac
      · have := Library.ok_inj (hrs.symm.trans hnd3); cases this
  · rcases hemit with ⟨hbad, _⟩ | ⟨_, _, hdrop, _⟩ | ⟨_, _, _, _, _, hdrop⟩
    · exact absurd hz hbad
    · omega
    · have := hdrop hw; omega
  · rcases hemit with ⟨hbad, _⟩ | ⟨_, _, _, hnotAll⟩ | ⟨_, _, _, _, _, hdrop⟩
    · exact absurd hz hbad
    · exact absurd hnoNd hnotAll
    · have := hdrop hw; omega

/-- Discharges `Top.PlacesPollWorkContract` for `RouterLink` links at
`(K_pull_total, K_pull_exit, K_own) = (82500, 1370, 148000)`. -/
noncomputable def placesPollWorkContract {D Ports Routes : Type}
    (driver : fictionet_stack.device.Device D) :
    PlacesPollWorkContract (Ports := Ports) (Routes := Routes) driver 82500 1370 148000 :=
  { pullPot := placesPullPot
    pullPot_le := fun ms l hinv _ => placesPullPot_le ms l hinv
    unanswered_amortized := fun u ms o u' c hinv hextra hrun =>
      places_unanswered_amortized u ms o u' c hinv ⟨hextra.reachable_pos, hextra.cache_nodup⟩ hrun
    send_own_loop_work := fun portMutBack ms now u hinv hextra =>
      places_send_own_loop_work (RouterAccept.recording driver) portMutBack ms now u hinv
        ⟨hextra.reachable_pos, hextra.cache_nodup⟩ }

/-- Discharges `Top.PlacesPollMeasures` for `RouterLink` links using
`owedSupply` and `sendOwnPot`. -/
noncomputable def placesPollMeasures : PlacesPollMeasures :=
  { unansweredMeasure := owedSupply
    ownMeasure := fun ms l => sendOwnPot (LinkEffect.advancedNow l.now ms) l
    pull_up_dec := fun _ _ _ _ hinv hextra h =>
      places_unanswered_measure_step hinv ⟨hextra.reachable_pos, hextra.cache_nodup⟩ h
    prepare_emit_dec := fun _ _ _ _ _ _ _ hinv hextra hp hout he =>
      places_own_measure_step hinv ⟨hextra.reachable_pos, hextra.cache_nodup⟩ hout hp he }

/-- Upper bound `≤ 56` on `placesPollMeasures.unansweredMeasure` under `PlacesLinkInv`. -/
theorem placesPollMeasures_unanswered_le (l : PLink) (hinv : Effect.Interface.PlacesLinkInv l) :
    placesPollMeasures.unansweredMeasure l ≤ 56 :=
  owedSupply_le l hinv

/-- Budget side conditions for `BridgePollBounds` and `GluePollBounds`. -/
theorem placesPollWorkContract_budget_le : 82500 + 1370 + 148000 ≤ 240000 := by decide
theorem placesPollWorkContract_budget_le_tight : 82500 + 1370 + 148000 ≤ 232000 := by decide

end RouterProofs.Top
