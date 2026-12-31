import RouterProofs.Contained.Link.PlacesCredit
import RouterProofs.Contained.Link.PlacesEthConfig
import RouterProofs.Contained.Link.PlacesLinkSending6
import LinkLayer.Effect.Prepare
import LinkLayer.Effect.RequestHeader
import LinkLayer.Effect.Pull
import LinkLayer.Effect.WriteRequest
import LinkLayer.Effect.Wanted
import LinkLayer.Effect.PopOwed
import LinkLayer.Effect.Discovery.ExpireAnycastOwed
import LinkLayer.Effect.Discovery.OweParameters
import LinkLayer.Effect.Nd.SetDest
import LinkLayer.Effect.Nd.NudStep
import LinkLayer.Effect.Decide
import LinkLayer.Effect.RememberNeighbour
import LinkLayer.Effect.Deferred
import LinkLayer.Effect.Unblocked
import LinkLayer.Effect.Schedule

/-! # Resolution credit bound across link operations on `Places`

Proves `PlacesCreditBound` preservation across `Link::new`, `advance`,
`deferred`, `unblocked`, `header`, `owe_parameters`, `set_ipv4_broadcasts`,
`Link::call`, `Used::set_ip_addrs`, `Port::new`, `wrap`, `prepare`, `emit`,
and `pull`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv PlacesArenas)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. Framing and simple operations -/

theorem placesCreditBound_frame {s s' : PLink} (h : PlacesCreditBound s)
    (hnb : s'.neighbours = s.neighbours) (hc : s'.nd.cache = s.nd.cache)
    (hou : s'.owed_up_len.val ≤ s.owed_up_len.val) :
    PlacesCreditBound s' := by
  unfold PlacesCreditBound pending4Count pending6Count at h ⊢
  rw [hnb, hc]; omega

theorem placesCreditBound_new {arenas : PlacesArenas} {med : Medium}
    {station : Std.Array U8 6#usize} {sources : Sources} {device_mtu : U32} {l : PLink}
    (hnew : Link.new Effect.Places.placesMem Effect.Places.routerConfig arenas med station sources device_mtu = ok (some l)) :
    PlacesCreditBound l := by
  obtain ⟨_, _, _, _, _, _, _, _, howed_up⟩ :=
    places_link_new_bridge arenas med station sources device_mtu hnew
  exact placesCreditBound_of_owed_up_le_16 (by rw [howed_up]; decide)

theorem placesCreditBound_advance {s s' : PLink} {now : U64}
    (hcb : PlacesCreditBound s)
    (hrun : Link.advance Effect.Places.placesMem s now = ok s') :
    PlacesCreditBound s' := by
  rw [LinkEffect.advance_eq] at hrun; obtain rfl := Library.ok_inj hrun; exact hcb

theorem placesCreditBound_deferred {s s' : PLink} {now : U64}
    (hcb : PlacesCreditBound s)
    (hrun : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred
      Effect.Places.placesMem s now = ok s') :
    PlacesCreditBound s' := by
  rw [LinkEffect.deferred_eq] at hrun; obtain rfl := Library.ok_inj hrun; exact hcb

theorem placesCreditBound_unblocked {s s' : PLink}
    (hcb : PlacesCreditBound s)
    (hrun : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unblocked
      Effect.Places.placesMem s = ok s') :
    PlacesCreditBound s' := by
  rw [LinkEffect.unblocked_eq] at hrun; obtain rfl := Library.ok_inj hrun; exact hcb

private theorem placesCreditBound_remember_neighbour {s s' : PLink} {slot : Usize}
    (hcb : PlacesCreditBound s)
    (hrem : Link.remember_neighbour Effect.Places.placesMem s slot = ok s') :
    PlacesCreditBound s' := by
  have hfr := ((LinkEffect.remember_neighbour_effect Effect.Places.placesMem s s' slot).mp hrem).frame
  exact placesCreditBound_frame hcb (by rw [hfr]) (by rw [hfr]) (by rw [hfr])

theorem placesCreditBound_header {s s' : PLink}
    {req : fictionet_interface_packets.Frame U32} {res}
    (hcb : PlacesCreditBound s)
    (hrun : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      Effect.Places.placesMem s req = ok (res, s')) :
    PlacesCreditBound s' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header at hrun
  obtain ⟨⟨s0, s1⟩, hprep, hok⟩ := Library.bind_ok_inv hrun
  simp only [Std.uncurry_apply_pair] at hok
  have hs1 : s1 = s' := by cases s0 <;> exact (Library.ok_pair_inj hok).2
  subst hs1
  unfold Link.prepare_header at hprep
  obtain ⟨dec, _, hstep⟩ := Library.bind_ok_inv hprep
  cases dec with
  | Now hd =>
    rcases hd with ⟨_, ⟨_, _⟩, _⟩
    change (if _ then _ else _) = ok (s0, s1) at hstep
    split at hstep
    · obtain ⟨s2, hrem, hok⟩ := Library.bind_ok_inv hstep
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok
      exact placesCreditBound_remember_neighbour hcb hrem
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hstep; exact hcb
  | Later | Never _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj hstep; exact hcb

theorem placesCreditBound_owe_parameters {s s' : PLink}
    (hu16 : s.upward_notices = 16#usize) (hcb : PlacesCreditBound s)
    (hrun : discovery.Link.owe_parameters Effect.Places.placesMem s = ok s') :
    PlacesCreditBound s' := by
  cases (LinkEffect.owe_parameters_effect Effect.Places.placesMem s s').mp hrun with
  | full _ _ => exact hcb
  | told _ queued =>
    cases queued with
    | @queued _ _ len _ _ _ hroom _ _ _ _ hcnt =>
      have hv : len.val ≤ 16 := by rw [hu16] at hroom; rw [hcnt]; scalar_tac
      exact placesCreditBound_of_owed_up_le_16 hv

/-! ## 2. `set_ipv4_broadcasts`, `Link::call`, `Used::set_ip_addrs`, `Port::new` -/

theorem placesCreditBound_set_ipv4_broadcasts {s s' : PLink} {broadcasts : Slice U32}
    (hcb : PlacesCreditBound s)
    (hrun : Link.set_ipv4_broadcasts Effect.Places.placesMem s broadcasts = ok s') :
    PlacesCreditBound s' := by
  obtain ⟨w, hw⟩ := LinkEffect.set_ipv4_broadcasts_to_run Effect.Places.placesMem s broadcasts s' hrun
  have hforg : ∀ {cur st : PLink} {at_ : Usize}, PlacesCreditBound cur →
      LinkEffect.FailureForgotten Effect.Places.placesMem cur at_ st → PlacesCreditBound st := by
    intro cur st at_ h0 hf
    cases hf with
    | kept _ _ _ => exact h0
    | @cleared _ _ _ _ row _ _ _ _ asMut write =>
      change Array.Insts.CoreConvertAsMutSlice.as_mut cur.neighbours = ok (_, _) at asMut
      rw [LinkLayerState.array_as_mut_eq] at asMut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj asMut
      let row' : Neighbour := { row with failed := NO_NEIGHBOUR.failed }
      obtain ⟨_, hget, hback⟩ := places_slice_index_mut_set cur.neighbours write row'
      unfold PlacesCreditBound pending4Count pending6Count at h0 ⊢
      dsimp only
      have hle := countP_set_of_imp cur.neighbours.val at_.val row' row (fun r => LinkEffect.isPending r.kept) hget id
      rw [hback]; omega
  have hloop : ∀ {cur fin : PLink} {at_ : Usize},
      LinkEffect.SetIpv4BroadcastsLoopRun Effect.Places.placesMem cur at_ fin →
      PlacesCreditBound cur → PlacesCreditBound fin := by
    intro cur fin at_ hr; induction hr with
    | done _ => exact id
    | @clear _ start _ _ at_ _ _ _ _ _ row _ _ hf _ _ _ hfh asMut write _ _ ih =>
      intro h0
      have h1 := hforg h0 hf
      rw [LinkEffect.forget_neighbour_hint_eq] at hfh; obtain rfl := Library.ok_inj hfh
      have h2 : PlacesCreditBound (LinkEffect.forgottenHintLink start at_) := h1
      change Array.Insts.CoreConvertAsMutSlice.as_mut (LinkEffect.forgottenHintLink start at_).neighbours = ok (_, _) at asMut
      rw [LinkLayerState.array_as_mut_eq] at asMut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj asMut
      obtain ⟨_, hget, hback⟩ := places_slice_index_mut_set (LinkEffect.forgottenHintLink start at_).neighbours write
        (LinkEffect.clearedRow row (LinkEffect.forgottenHintLink start at_).now)
      apply ih
      unfold PlacesCreditBound pending4Count pending6Count at h2 ⊢
      dsimp only
      have hnp : LinkEffect.isPending (LinkEffect.clearedRow row (LinkEffect.forgottenHintLink start at_).now).kept = false := by
        rcases LinkEffect.clearedRow_cases row (LinkEffect.forgottenHintLink start at_).now with ⟨heq, _⟩ | ⟨heq, _⟩
        · rw [heq]; simp [LinkEffect.emptiedRow, LinkEffect.isPending]
        · rw [heq]; simp [LinkEffect.isPending]
      have hle := countP_set_of_imp _ at_.val _ _ (fun r => LinkEffect.isPending r.kept) hget (by rw [hnp]; intro hc; cases hc)
      rw [hback]; omega
    | keep _ hf _ _ _ _ _ ih => intro h0; exact ih (hforg h0 hf)
  have hcb_loop := hloop hw.loopRun hcb
  have htrim := (LinkEffect.trim_neighbours_effect Effect.Places.placesMem _ _).mp hw.trimCall
  generalize hAT : w.afterTrim = afterTrim at htrim
  cases htrim with
  | ok _ _ =>
    rw [hw.outEq]; dsimp only; rw [hAT]; exact hcb_loop

private theorem places_drop_owed_na_credit_fields {s s' : PLink} {addr : U128}
    (h : discovery.Link.drop_owed_na Effect.Places.placesMem s addr = ok s') :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len ∧
      s'.upward_notices = s.upward_notices := by
  have hk := LinkEffect.drop_owed_na_keeps_parts Effect.Places.placesMem h
  exact ⟨hk.neighbours, hk.nd, hk.owed_up_len, hk.upward_notices⟩

private theorem places_withdraw_own_credit_fields {s s' : PLink} {addr : U128}
    (h : discovery.Link.withdraw_own Effect.Places.placesMem s addr = ok s') :
    s'.neighbours = s.neighbours ∧ s'.nd.cache = s.nd.cache ∧ s'.owed_up_len = s.owed_up_len ∧
      s'.upward_notices = s.upward_notices := by
  unfold discovery.Link.withdraw_own at h
  obtain ⟨at_, _, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain rfl := Library.ok_inj h; exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain rfl := Library.ok_inj h; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem placesCreditBound_install {s s' : PLink} {now : U64} {addr : U128} {anycast : Bool}
    (hinv : PlacesLinkInv s) (hcb : PlacesCreditBound s)
    (hrun : discovery.Link.install Effect.Places.placesMem s now addr anycast = ok s') :
    PlacesCreditBound s' := by
  unfold discovery.Link.install at hrun
  obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
  split at hrun
  · obtain rfl := Library.ok_inj hrun; exact hcb
  · obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨s1, hs1, hrun⟩ := Library.bind_ok_inv hrun
    have h1 : s1.neighbours = s.neighbours ∧ s1.nd.cache = s.nd.cache ∧ s1.owed_up_len = s.owed_up_len ∧
        s1.upward_notices = s.upward_notices := by
      split at hs1
      · obtain rfl := Library.ok_inj hs1; exact ⟨rfl, rfl, rfl, rfl⟩
      · have hkn := places_drop_owed_na_credit_fields hs1
        exact ⟨hkn.1, congrArg nd.Nd.cache hkn.2.1, hkn.2.2.1, hkn.2.2.2⟩
    obtain ⟨s2, hs2, hrun⟩ := Library.bind_ok_inv hrun
    have h2 := places_withdraw_own_credit_fields hs2
    have hcb2 : PlacesCreditBound s2 :=
      placesCreditBound_frame hcb (h2.1.trans h1.1) (h2.2.1.trans h1.2.1) (by rw [h2.2.2.1, h1.2.2.1])
    have hu2 : s2.upward_notices = 16#usize := h2.2.2.2.trans (h1.2.2.2.trans hinv.upward_notices_eq)
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    split at hrun
    · obtain rfl := Library.ok_inj hrun; exact hcb2
    · obtain ⟨⟨_, _⟩, _, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
      obtain ⟨⟨_, _⟩, _, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
      obtain ⟨s3, hs3, hrun⟩ := Library.bind_ok_inv hrun
      have h3 : PlacesCreditBound s3 ∧ s3.upward_notices = 16#usize := by
        split at hs3
        · obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
          obtain ⟨⟨_, n⟩, hdraw, hs3⟩ := Library.bind_ok_inv hs3; simp only [Std.uncurry_apply_pair] at hs3
          obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
          obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
          obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
          have hk := LinkEffect.schedule_keeps_parts Effect.Places.placesMem hs3
          have hnd_c : n.cache = s2.nd.cache := by
            unfold nd.Nd.draw at hdraw; obtain ⟨⟨_, _⟩, _, hdraw⟩ := Library.bind_ok_inv hdraw
            simp only [Std.uncurry_apply_pair] at hdraw; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hdraw; rfl
          exact ⟨placesCreditBound_frame hcb2 hk.neighbours (by rw [hk.nd, hnd_c]) (by rw [hk.owed_up_len]),
            hk.upward_notices.trans hu2⟩
        · obtain rfl := Library.ok_inj hs3; exact ⟨hcb2, hu2⟩
      obtain ⟨⟨row, s4⟩, hnew, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
      have h4 : PlacesCreditBound s4 ∧ s4.upward_notices = 16#usize := by
        unfold discovery.Link.new_own at hnew
        obtain ⟨⟨_, _⟩, _, hnew⟩ := Library.bind_ok_inv hnew; simp only [Std.uncurry_apply_pair] at hnew
        obtain ⟨_, _, hnew⟩ := Library.bind_ok_inv hnew
        split at hnew
        · obtain ⟨_, _, hnew⟩ := Library.bind_ok_inv hnew
          obtain ⟨⟨_, n⟩, hdn, hnew⟩ := Library.bind_ok_inv hnew; simp only [Std.uncurry_apply_pair] at hnew
          obtain ⟨s4', hsch, hnew⟩ := Library.bind_ok_inv hnew
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj hnew
          have hk := LinkEffect.schedule_keeps_parts Effect.Places.placesMem hsch
          have hnd_c : n.cache = s3.nd.cache := by
            unfold nd.Nd.draw_nonce at hdn; obtain ⟨⟨_, _⟩, _, hdn⟩ := Library.bind_ok_inv hdn
            simp only [Std.uncurry_apply_pair] at hdn; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hdn; rfl
          exact ⟨placesCreditBound_frame h3.1 hk.neighbours (by rw [hk.nd, hnd_c]) (by rw [hk.owed_up_len]),
            hk.upward_notices.trans h3.2⟩
        · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hnew; exact h3
      obtain ⟨⟨_, _⟩, _, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
      obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      split at hrun
      · obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨⟨_, _⟩, howe, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
        obtain rfl := Library.ok_inj hrun
        cases (LinkEffect.owe_up_effect Effect.Places.placesMem _ _ _ _).mp howe with
        | full _ => exact h4.1
        | @queued _ _ len _ _ _ hroom _ _ _ _ hcnt =>
          have hv : len.val ≤ 16 := by rw [h4.2] at hroom; rw [hcnt]; scalar_tac
          exact placesCreditBound_of_owed_up_le_16 hv
      · obtain rfl := Library.ok_inj hrun; exact h4.1

theorem placesCreditBound_call {s s' : PLink} {now : U64}
    {call : fictionet_interface_packets.LinkCall} {ans}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (hcb : PlacesCreditBound s)
    (hrun : Link.call Effect.Places.placesMem s now call = ok (ans, s')) :
    PlacesCreditBound s' := by
  unfold Link.call at hrun
  obtain ⟨s1, hadv, hrun⟩ := Library.bind_ok_inv hrun
  have hi1 := Effect.Interface.places_advance_inv hinv hadv
  have hx1 := Top.places_advance_extra_inv hextra hadv
  have hcb1 := placesCreditBound_advance hcb hadv
  cases call with
  | Address4 rq =>
    obtain ⟨s2, ha4, hok⟩ := Library.bind_ok_inv hrun; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok
    obtain ⟨hfr, _, _⟩ := places_address4_spec hi1.addresses_len_le hi1.owed_start_lt hi1.owed_len_le ha4
    exact placesCreditBound_frame hcb1 (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
  | Address rq =>
    obtain ⟨s2, hreq, hok⟩ := Library.bind_ok_inv hrun; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok
    unfold discovery.Link.request at hreq
    cases rq with
    | Install addr anycast pref valid =>
      dsimp only at hreq
      split at hreq
      · obtain rfl := Library.ok_inj hreq; exact hcb1
      · exact placesCreditBound_install hi1 hcb1 hreq
    | Withdraw addr =>
      unfold discovery.Link.withdraw at hreq
      obtain ⟨s2a, hd, hw⟩ := Library.bind_ok_inv hreq
      have h1 := places_drop_owed_na_credit_fields hd
      have h2 := places_withdraw_own_credit_fields hw
      exact placesCreditBound_frame hcb1 (h2.1.trans h1.1) (h2.2.1.trans (congrArg nd.Nd.cache h1.2.1))
        (by rw [h2.2.2.1, h1.2.2.1])
  | Confirm conf =>
    obtain ⟨s2, hcf, hok⟩ := Library.bind_ok_inv hrun; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok
    unfold discovery.Link.confirm6 at hcf
    obtain ⟨bdis, _, hcf⟩ := Library.bind_ok_inv hcf
    cases bdis with
    | true => simp only [↓reduceIte] at hcf; obtain rfl := Library.ok_inj hcf; exact hcb1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcf
      obtain ⟨bef, hbef, hcf⟩ := Library.bind_ok_inv hcf
      obtain ⟨⟨aft, act⟩, hnud, happ⟩ := Library.bind_ok_inv hcf; simp only [Std.uncurry_apply_pair] at happ
      have hact : act.queued ≠ .Unreachable ∧
          (∀ en, aft = some en → en.reach = .Incomplete → ∃ b, bef = some b ∧ b.reach = .Incomplete) := by
        cases (LinkEffect.nud_step_effect bef .UpperConfirm (aft, act)).mp hnud with
        | absent _ => exact ⟨by simp [LinkEffect.no_actions_eq], fun _ hc => by cases hc⟩
        | confirmSame hr hsame =>
          rw [LinkEffect.same_eq] at hsame; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hsame
          exact ⟨by simp [LinkEffect.no_actions_eq], fun _ heq _ => ⟨_, rfl, hr⟩⟩
        | confirmReachable _ hen =>
          rw [LinkEffect.in_state_eq] at hen; obtain rfl := Library.ok_inj hen
          exact ⟨by simp [LinkEffect.no_actions_eq], fun _ heq hinc => by obtain rfl := Option.some.inj heq; cases hinc⟩
      exact placesCreditBound_apply6 hi1 hx1 hcb1 (fun hc => absurd hc hact.1) (fun en hen hinc hno => by
        obtain ⟨b, hb_eq, hbinc⟩ := hact.2 en hen hinc
        rw [hb_eq] at hbef
        exfalso
        unfold nd.Nd.entry at hbef
        obtain ⟨at_, hpl, hbef⟩ := Library.bind_ok_inv hbef
        obtain ⟨sl, hsl, hbef⟩ := Library.bind_ok_inv hbef
        change Array.Insts.CoreConvertAsRefSlice.as_ref s1.nd.cache = ok sl at hsl
        rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
        dsimp only at hbef
        rw [show Slice.len s1.nd.cache.to_slice = 8#usize from
          UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, Array.val_to_slice, s1.nd.cache.property])] at hbef
        by_cases h8 : at_ = 8#usize
        · rw [ite_eq_left h8] at hbef; cases Library.ok_inj hbef
        · rw [ite_eq_right h8] at hbef
          obtain ⟨row, hrow, hbef⟩ := Library.bind_ok_inv hbef
          obtain ⟨hlt, hget⟩ := places_slice_get_eq s1.nd.cache hrow
          have hlt8 : at_.val < 8 := by rw [s1.nd.cache.property] at hlt; scalar_tac
          obtain ⟨_, hfound, _⟩ := Top.places_nd_place_spec hpl
          obtain ⟨ha0, hmap⟩ := hfound hlt8
          rw [hget] at hmap
          have hna : row.address = conf.neighbor := Option.some.inj hmap
          cases hrf : row.failed with
          | true => rw [hrf, ite_eq_left rfl] at hbef; cases Library.ok_inj hbef
          | false =>
            rw [hrf, ite_eq_right Bool.false_ne_true] at hbef
            obtain rfl := Option.some.inj (Library.ok_inj hbef)
            exact hno row (List.mem_of_getElem? hget) hna hrf hbinc) happ
  | Report _ =>
    obtain ⟨o, _, hok⟩ := Library.bind_ok_inv hrun
    cases o <;> (obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok; exact hcb1)
  | Parameters =>
    obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hrun; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok; exact hcb1

theorem placesCreditBound_used_set_ip_addrs {D : Type} {self after : interface.Used D}
    {now : U64} {cidrs : Slice IpCidr} {ok_ : Bool}
    (hinv : PlacesLinkInv self.link) (hextra : Top.ExtraSettleInv self.link) (hcb : PlacesCreditBound self.link)
    (hrun : interface.Used.set_ip_addrs self now cidrs = ok (ok_, after)) :
    PlacesCreditBound after.link := by
  unfold interface.Used.set_ip_addrs at hrun
  obtain ⟨o, _, hrun⟩ := Library.bind_ok_inv hrun
  cases o with
  | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrun; exact hcb
  | some own =>
    dsimp only at hrun
    obtain ⟨⟨_, _, _, _⟩, _, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    split at hrun
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrun; exact hcb
    · obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨b1, _, hrun⟩ := Library.bind_ok_inv hrun
      cases b1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at hrun; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrun; exact hcb
      | true =>
        simp only [↓reduceIte] at hrun
        obtain ⟨u1, hrep, hrun⟩ := Library.bind_ok_inv hrun
        have h1 := places_used_replace_preserves
          (P := fun l => PlacesLinkInv l ∧ Top.ExtraSettleInv l ∧ PlacesCreditBound l)
          (fun l call ans l' ⟨hi, hx, hc⟩ hcall =>
            ⟨Top.places_call_inv now l call ans l' hi hcall, Top.places_call_extra_inv hi hx hcall,
             placesCreditBound_call hi hx hc hcall⟩)
          ⟨hinv, hextra, hcb⟩ hrep
        obtain ⟨u2, hab, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrun
        unfold interface.Used.answer_broadcasts at hab
        obtain ⟨_, _, hab⟩ := Library.bind_ok_inv hab
        obtain ⟨_, _, hab⟩ := Library.bind_ok_inv hab
        obtain ⟨l', hsetb, hab⟩ := Library.bind_ok_inv hab
        obtain rfl := Library.ok_inj hab
        exact placesCreditBound_set_ipv4_broadcasts h1.2.2 hsetb

theorem placesCreditBound_port_new {D : Type} {driver : fictionet_stack.device.Device D}
    {device : D} {hw : fictionet_net.address.HardwareAddress} {secrets : interface.LinkSecrets}
    {addrs : Slice IpCidr} {port : interface.Port D} {used : interface.Used D}
    (hnew : interface.Port.new driver device hw secrets addrs = ok (.Ok port))
    (hu : port.used = some used) :
    PlacesCreditBound used.link := by
  obtain ⟨_, med, station, _, mtu, arenas, _, u1, _, _, _, _, _, _, hl, hset, rfl⟩ :=
    Effect.Interface.port_new_ok_inv hnew
  obtain rfl := Option.some.inj hu
  obtain ⟨hi, hx, _⟩ := places_link_new_bridge arenas med station _ mtu hl
  exact placesCreditBound_used_set_ip_addrs hi hx (placesCreditBound_new hl) hset

/-! ## 3. `Link::wrap`, `Link::prepare`, `Link::emit`, and `Link::pull` -/

theorem placesCreditBound_wrap {s s' : PLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32} {out out' : Slice U8}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (hcb : PlacesCreditBound s)
    (hrun : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
      Effect.Places.placesMem s now req out = ok (s', out')) :
    PlacesCreditBound s' :=
  places_wrap_pres (P := PlacesCreditBound) hinv hextra hcb
    (fun _ _ hP hd => by
      cases LinkEffect.destination_for_send_to_run Effect.Places.placesMem hd with
      | kept _ _ => exact hP
      | remembered _ _ hrem => exact placesCreditBound_remember_neighbour hP hrem)
    (fun _ _ _ hP hadv => placesCreditBound_advance hP hadv)
    (fun _ _ _ _ hP => placesCreditBound_frame hP rfl rfl (le_refl _))
    (fun hi hx _ _ hP _ _ _ hcase happ =>
      placesCreditBound_apply6 hi hx hP (fun hc => by simp [LinkEffect.no_actions_eq] at hc)
        (fun _ hen hinc => by
          obtain rfl := Option.some.inj hen
          rcases hcase with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> cases hinc) happ)
    hrun

theorem placesCreditBound_prepare {s s' : PLink} {now : U64} {o}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (hmed : s.medium ≠ .Ip)
    (hcb : PlacesCreditBound s)
    (hrun : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      Effect.Places.placesMem s now = ok (o, s')) :
    PlacesCreditBound s' := by
  have hsettle : ∀ {s1 s2 s3 : PLink}, LinkEffect.PrepareSettle Effect.Places.placesMem s now s1 s2 s3 →
      PlacesCreditBound s3 := by
    intro s1 s2 s3 hs
    have hi1 := Effect.Interface.places_advance_inv hinv hs.advance
    have hx1 := Top.places_advance_extra_inv hextra hs.advance
    have hcb1 := placesCreditBound_advance hcb hs.advance
    have hm1 : s1.medium ≠ .Ip := by
      have hadv := hs.advance; rw [LinkEffect.advance_eq] at hadv; obtain rfl := Library.ok_inj hadv; exact hmed
    have h2 : PlacesLinkInv s2 ∧ Top.ExtraSettleInv s2 ∧ s2.medium ≠ .Ip ∧ PlacesCreditBound s2 := by
      cases hs.timers with
      | early _ => exact ⟨hi1, hx1, hm1, hcb1⟩
      | due _ htim =>
        have hx2 := Top.places_timers_extra_inv hi1 hx1 htim
        exact ⟨(Top.places_timers_inv hi1 htim).1, hx2.1, hx2.2.2.1.symm ▸ hm1,
          (placesCreditBound_timers_and_quiet hi1 hx1 hm1 hcb1 htim).1⟩
    cases hs.prune with
    | empty _ => exact h2.2.2.2
    | owed _ hpr =>
      rw [LinkEffect.prune_owed_eq] at hpr
      obtain ⟨s2', ht2, hexp⟩ := Library.bind_ok_inv hpr
      have hcb2' : PlacesCreditBound s2' := by
        split at ht2
        · exact (placesCreditBound_timers_and_quiet h2.1 h2.2.1 h2.2.2.1 h2.2.2.2 ht2).1
        · obtain rfl := Library.ok_inj ht2; exact h2.2.2.2
      have hk := LinkEffect.expire_anycast_owed_keeps_parts Effect.Places.placesMem hexp
      exact placesCreditBound_frame hcb2' hk.neighbours (congrArg nd.Nd.cache hk.nd) (by rw [hk.owed_up_len])
  have harp : ∀ {t : PLink} {tNow : U64} {hd}, PlacesCreditBound t →
      LinkEffect.PrepareArp Effect.Places.placesMem tNow t hd s' → PlacesCreditBound s' := by
    intro t tNow hd hcbt ha
    cases ha with
    | quiet _ => exact hcbt
    | request _ hreq =>
      cases (LinkEffect.request_header_effect Effect.Places.placesMem t hd s').mp hreq with
      | early _ => exact hcbt
      | scanned _ hfail hscan =>
        have hfr := hscan.frame
        exact placesCreditBound_frame (placesCreditBound_fail_due_arp hcbt hfail)
          (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
  cases (LinkEffect.prepare_effect Effect.Places.placesMem s now o s').mp hrun with
  | owed hs _ _ _ _ _ => exact hsettle hs
  | nd hs _ _ _ _ _ => exact hsettle hs
  | @due _ _ s3 _ _ due _ hs _ _ _ _ _ _ ha =>
    exact harp (placesCreditBound_frame (s' := { s3 with due := due }) (hsettle hs) rfl rfl (le_refl _)) ha
  | idle hs _ _ _ ha => exact harp (hsettle hs) ha
  | held hs _ hh =>
    have hc3 := hsettle hs
    cases hh <;> exact hc3

theorem placesCreditBound_emit {s s' : PLink} {now : U64} {out out' : Slice U8}
    (hcb : PlacesCreditBound s)
    (hrun : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
      Effect.Places.placesMem s now out = ok (s', out')) :
    PlacesCreditBound s' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at hrun
  obtain ⟨s1, hadv, hrun⟩ := Library.bind_ok_inv hrun
  have hcb1 := placesCreditBound_advance hcb hadv
  by_cases h0 : s1.owed_len = 0#usize
  · rw [ite_eq_left h0] at hrun
    obtain ⟨⟨sent, s2, out1⟩, hwnd, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
    have hcb2 : PlacesCreditBound s2 := by
      unfold discovery.Link.write_nd_ready at hwnd
      obtain ⟨dad, _, hwnd⟩ := Library.bind_ok_inv hwnd
      split at hwnd
      · obtain ⟨⟨s2', _⟩, hed, hwnd⟩ := Library.bind_ok_inv hwnd; simp only [Std.uncurry_apply_pair] at hwnd
        obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj hwnd
        obtain ⟨_, _, _, _, e3, e4, _, _, _, _, _, e10, _, _⟩ := places_emit_dad_frame hed
        exact placesCreditBound_frame hcb1 e4 e10 (by rw [e3])
      · obtain ⟨ns, _, hwnd⟩ := Library.bind_ok_inv hwnd
        obtain ⟨_, _, hwnd⟩ := Library.bind_ok_inv hwnd
        split at hwnd
        · obtain ⟨⟨s2', _⟩, hens, hwnd⟩ := Library.bind_ok_inv hwnd; simp only [Std.uncurry_apply_pair] at hwnd
          obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj hwnd
          obtain ⟨_, _, _, _, e3, e4, _, _, _, _, _, _, _, _, en, dl, hget, hback, _⟩ := places_emit_ns_frame hens
          let en' : nd.Neighbour6 := { en with since := s1.now, deadline := dl, sent := core.num.U8.saturating_add en.sent 1#u8, want_ns := .Nothing, ns_spaced_from := .At s1.now }
          unfold PlacesCreditBound pending4Count pending6Count at hcb1 ⊢
          have hle := countP_set_of_imp s1.nd.cache.val ns.val en' en isPending6 hget id
          dsimp only [en'] at hle; rw [e3, e4, hback]; omega
        · obtain ⟨_, _, hwnd⟩ := Library.bind_ok_inv hwnd
          split at hwnd
          · obtain ⟨⟨s2', _⟩, hers, hwnd⟩ := Library.bind_ok_inv hwnd; simp only [Std.uncurry_apply_pair] at hwnd
            obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj hwnd
            obtain ⟨_, _, _, _, e3, e4, _, _, _, _, _, _, e10, _⟩ := places_emit_rs_frame hers
            exact placesCreditBound_frame hcb1 e4 e10 (by rw [e3])
          · obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj hwnd; exact hcb1
    cases sent with
    | true => simp only [↓reduceIte] at hrun; obtain ⟨rfl, _⟩ := Library.ok_pair_inj hrun; exact hcb2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrun
      obtain ⟨at', count, hwant, hlen, hsame, hoth⟩ := LinkEffect.write_request_effect Effect.Places.placesMem hrun
      by_cases heq : at' = count
      · rw [hsame heq]; exact hcb2
      · have hw := hoth heq
        obtain ⟨_, back, hasMut, n1, put, sent1, him, hrows⟩ := hw.rows
        change Array.Insts.CoreConvertAsMutSlice.as_mut s2.neighbours = ok (_, back) at hasMut
        rw [LinkLayerState.array_as_mut_eq] at hasMut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hasMut
        let n1' : Neighbour := { n1 with kept := .Unresolved, sent := sent1, asked := .At s2.now }
        obtain ⟨_, hget, hback⟩ := places_slice_index_mut_set s2.neighbours him n1'
        have hpend : LinkEffect.isPending n1.kept = true := by
          cases (LinkEffect.wanted_effect Effect.Places.placesMem s2 s2.now at').mp hwant with
          | unaddressed hlen2 _ => rw [hlen] at hlen2; exact absurd (Library.ok_inj hlen2).symm heq
          | scan hlen2 _ hfirst =>
            rw [hlen] at hlen2; obtain rfl := Library.ok_inj hlen2
            cases hfirst with
            | none _ => exact absurd rfl heq
            | hit _ _ _ hhit =>
              cases hhit with
              | hit asRef read asks =>
                change Array.Insts.CoreConvertAsRefSlice.as_ref s2.neighbours = ok _ at asRef
                rw [LinkLayerState.array_as_ref_eq] at asRef; obtain rfl := Library.ok_inj asRef
                obtain ⟨_, hget2⟩ := places_slice_get_eq s2.neighbours read
                rw [hget] at hget2; obtain rfl := Option.some.inj hget2
                exact (LinkEffect.asksNow_eq_true n1 s2.now).mp asks |>.1
        unfold PlacesCreditBound pending4Count pending6Count at hcb2 ⊢
        have hle := countP_set_of_imp s2.neighbours.val at'.val n1' n1 (fun r => LinkEffect.isPending r.kept) hget
          (fun _ => hpend)
        rw [hw.keeps.owed_up_len, hw.keeps.nd, hrows, hback]; omega
  · rw [ite_eq_right h0] at hrun
    obtain ⟨⟨ow, s2⟩, hpop, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
    have hk := LinkEffect.pop_owed_keeps_parts Effect.Places.placesMem hpop
    have hcb2 := placesCreditBound_frame hcb1 hk.neighbours (congrArg nd.Nd.cache hk.nd) (by rw [hk.owed_up_len])
    cases ow with
    | Arp _ => dsimp only at hrun; obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun; obtain ⟨rfl, _⟩ := Library.ok_pair_inj hrun; exact hcb2
    | Nd _ =>
      dsimp only at hrun
      obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨⟨_, _⟩, _, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
      obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj hrun; exact hcb2

theorem placesCreditBound_pull {s s' : PLink} {now : U64} {out}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (hmed : s.medium ≠ .Ip)
    (hcb : PlacesCreditBound s)
    (hrun : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      Effect.Places.placesMem s now = ok (out, s')) :
    PlacesCreditBound s' := by
  by_cases hq : LinkEffect.Quiet s now
  · rw [LinkEffect.pull_quiet Effect.Places.placesMem hq] at hrun
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrun; exact hcb
  · rw [LinkEffect.pull_busy Effect.Places.placesMem hq] at hrun
    have hswept : ∀ {timed swept : PLink}, LinkEffect.Swept Effect.Places.placesMem s now timed swept →
        PlacesLinkInv swept ∧ PlacesCreditBound swept := by
      intro timed swept hp
      have hadv := LinkEffect.advance_eq Effect.Places.placesMem s now
      have hi1 := Effect.Interface.places_advance_inv hinv hadv
      have hx1 := Top.places_advance_extra_inv hextra hadv
      have hc1 := placesCreditBound_advance hcb hadv
      have htim : PlacesLinkInv timed ∧ PlacesCreditBound timed := by
        have ht := hp.timers
        split at ht
        · exact ⟨(Top.places_timers_inv hi1 ht).1, (placesCreditBound_timers_and_quiet hi1 hx1 hmed hc1 ht).1⟩
        · obtain rfl := Library.ok_inj ht; exact ⟨hi1, hc1⟩
      have ha := hp.arp
      split at ha
      · exact ⟨Effect.Interface.places_fail_due_arp_inv htim.1 ha, placesCreditBound_fail_due_arp htim.2 ha⟩
      · obtain rfl := Library.ok_inj ha; exact htim
    cases (LinkEffect.pull_owed_effect Effect.Places.placesMem s now out s').mp hrun with
    | nothing passes _ => exact (hswept passes).2
    | @up _ swept _ _ _ _ start len passes _ _ _ _ hcnt hretry =>
      obtain ⟨hisw, hcsw⟩ := hswept passes
      let popped : PLink := { swept with owed_up_start := start, owed_up_len := len }
      have hcpop : PlacesCreditBound popped :=
        placesCreditBound_frame hcsw rfl rfl (by change len.val ≤ swept.owed_up_len.val; omega)
      cases hm : swept.medium with
      | Ip =>
        rw [LinkEffect.retryAfterPop_bare Effect.Places.placesMem (popped := popped) hm rfl] at hretry
        obtain rfl := Library.ok_inj hretry; exact hcpop
      | Ethernet =>
        rw [LinkEffect.retryAfterPop_ethernet Effect.Places.placesMem (popped := popped) hm rfl] at hretry
        split at hretry
        · obtain ⟨_, _, hretry⟩ := Library.bind_ok_inv hretry
          split at hretry
          · exact placesCreditBound_owe_parameters (s := popped) hisw.upward_notices_eq hcpop hretry
          · obtain rfl := Library.ok_inj hretry; exact hcpop
        · obtain rfl := Library.ok_inj hretry; exact hcpop

end RouterProofs.Contained.Link
