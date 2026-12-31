import RouterProofs.Top.GlueSettlePrepare
import LinkLayer.Effect.Header
import LinkLayer.Effect.RememberNeighbour
import LinkLayer.Effect.ForgetNeighbourHint
import LinkLayer.Effect.Resolve4
import LinkLayer.Effect.AskAt
import LinkLayer.Effect.SetIpv4Broadcasts
import LinkLayer.Effect.TrimNeighbours
import LinkLayer.Effect.Wrap

/-! # `ExtraSettleInv` preservation for send, poll, and emit `Link` operations

Proves `ExtraSettleInv` preservation across `advance`, `deferred`, `unblocked`,
`remember_neighbour`, `forget_neighbour_hint`, `header`, `wrap`, `resolve4`,
`want`, `pull`, `prepare`, `set_ipv4_broadcasts`, and `emit` on `RouterLink`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link
open RouterProofs.Effect.Interface (PlacesLinkInv)

open RouterProofs.Effect.Places (PLink)

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## 1. Simple frame operations (`advance`, `deferred`, `unblocked`, `header`, `wrap`) -/

private theorem places_slice_index_mut_lt {α : Type} {sl : Slice α} {i : Usize} {v : α}
    {put : α → Slice α} (h : Slice.index_mut_usize sl i = ok (v, put)) :
    i.val < sl.length := by
  unfold Slice.index_mut_usize at h
  obtain ⟨_, hidx, _⟩ := Library.bind_ok_inv h
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at hidx
  cases hg : sl.val[i.val]? with
  | none => rw [hg] at hidx; simp at hidx
  | some _ => exact (List.getElem?_eq_some_iff.mp hg).1

/-- `Link::advance` preserves `ExtraSettleInv`. -/
theorem places_advance_extra_inv {s s' : PLink} {now : U64}
    (hextra : ExtraSettleInv s)
    (h : Link.advance Effect.Places.placesMem s now = ok s') :
    ExtraSettleInv s' := by
  rw [LinkEffect.advance_eq] at h
  obtain rfl := Library.ok_inj h
  exact extraSettleInv_advancedLink hextra

/-- `Link::deferred` preserves `ExtraSettleInv`. -/
theorem places_deferred_extra_inv {s s' : PLink} {now : U64}
    (hextra : ExtraSettleInv s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred
      Effect.Places.placesMem s now = ok s') :
    ExtraSettleInv s' := by
  rw [LinkEffect.deferred_eq] at h
  obtain rfl := Library.ok_inj h
  have hx1 := extraSettleInv_advancedLink (now := now) hextra
  exact extraSettleInv_copy hx1 (h14 := hx1.now_lt_max)

/-- `Link::unblocked` preserves `ExtraSettleInv`. -/
theorem places_unblocked_extra_inv {s s' : PLink}
    (hextra : ExtraSettleInv s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unblocked
      Effect.Places.placesMem s = ok s') :
    ExtraSettleInv s' := by
  rw [LinkEffect.unblocked_eq] at h
  obtain rfl := Library.ok_inj h
  exact extraSettleInv_copy hextra (h14 := hextra.now_lt_max)

/-- `Link::remember_neighbour` preserves `ExtraSettleInv` (`at_ < 8` from indexing `neighbours`). -/
theorem places_remember_neighbour_extra_inv {s s' : PLink} {at_ : Usize}
    (hextra : ExtraSettleInv s)
    (h : Link.remember_neighbour Effect.Places.placesMem s at_ = ok s') :
    ExtraSettleInv s' := by
  cases (LinkEffect.remember_neighbour_effect Effect.Places.placesMem s s' at_).mp h with
  | ok hasRef hidx =>
    change Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours = ok _ at hasRef
    rw [LinkLayerState.array_as_ref_eq] at hasRef; obtain rfl := Library.ok_inj hasRef
    have hlt : at_.val < 8 := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at hidx
      cases hg : s.neighbours.to_slice.val[at_.val]? with
      | none => rw [hg] at hidx; simp at hidx
      | some _ =>
        have := (List.getElem?_eq_some_iff.mp hg).1
        simpa [Array.val_to_slice, s.neighbours.property] using this
    exact { hextra with hint_at_lt := hlt }

/-- `Link::header` preserves `ExtraSettleInv`. -/
theorem places_header_extra_inv {s s' : PLink} {rq : fictionet_interface_packets.Frame U32}
    {ans : fictionet_core.layer.Sending fictionet_interface_frames.Device
      fictionet_interface_datagrams.SendRefusal}
    (hextra : ExtraSettleInv s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      Effect.Places.placesMem s rq = ok (ans, s')) :
    ExtraSettleInv s' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header at h
  obtain ⟨⟨ready, next⟩, hprep, hok⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at hok
  have hs' : s' = next := by cases ready <;> exact (Library.ok_pair_inj hok).2.symm
  subst s'
  rcases LinkEffect.prepare_header_frame Effect.Places.placesMem s next rq ready hprep with
    rfl | ⟨slot, hrem⟩
  · exact hextra
  · exact places_remember_neighbour_extra_inv hextra
      ((LinkEffect.remember_neighbour_effect Effect.Places.placesMem s next slot).mpr hrem)

/-- `Link::wrap` preserves `ExtraSettleInv`. -/
theorem places_wrap_extra_inv {s s' : PLink} {now : U64}
    {request : fictionet_interface_packets.Frame U32} {out out' : Slice U8}
    (hextra : ExtraSettleInv s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
      Effect.Places.placesMem s now request out = ok (s', out')) :
    ExtraSettleInv s' := by
  have hdest : ∀ {a b : PLink} {hop o}, ExtraSettleInv a →
      Link.destination_for_send Effect.Places.placesMem a hop = ok (o, b) → ExtraSettleInv b := by
    intro a b hop o hxa hd
    unfold Link.destination_for_send at hd
    obtain ⟨⟨_, _⟩, _, hd⟩ := Library.bind_ok_inv hd; simp only [Std.uncurry_apply_pair] at hd
    split at hd
    · obtain ⟨b1, hrem, hd⟩ := Library.bind_ok_inv hd
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj hd
      exact places_remember_neighbour_extra_inv hxa hrem
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hd; exact hxa
  cases LinkEffect.wrap_to_run Effect.Places.placesMem h with
  | bare => exact hextra
  | unknown _ hasked => exact hdest hextra hasked
  | @resolved _ next _ _ _ hasked hwrote =>
    have hx1 := hdest hextra hasked
    unfold Link.wrap_resolved at hwrote
    obtain ⟨⟨m, b⟩, hmb, hwrote⟩ := Library.bind_ok_inv hwrote; simp only [Std.uncurry_apply_pair] at hwrote
    have hmeq : m = next.medium := by
      cases hm : next.medium <;> rw [hm] at hmb <;> exact (Library.ok_pair_inj hmb).1.symm
    cases b with
    | true =>
      simp only [↓reduceIte] at hwrote; obtain ⟨rfl, _⟩ := Library.ok_pair_inj hwrote
      exact extraSettleInv_copy hx1 (h11 := hmeq) (h14 := hx1.now_lt_max)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hwrote
      have hmeth : m = .Ethernet := by
        cases hm : next.medium <;> rw [hm] at hmb
        · exact (Library.ok_pair_inj hmb).1.symm
        · cases (Library.ok_pair_inj hmb).2
      cases hnh : request.next_hop with
      | V4 _ =>
        rw [hnh] at hwrote; dsimp only at hwrote
        obtain ⟨_, _, hwrote⟩ := Library.bind_ok_inv hwrote
        obtain ⟨_, _, hwrote⟩ := Library.bind_ok_inv hwrote
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj hwrote
        exact extraSettleInv_copy hx1 (h11 := hmeq) (h14 := hx1.now_lt_max)
      | V6 _ =>
        rw [hnh] at hwrote; dsimp only at hwrote
        obtain ⟨_, _, hwrote⟩ := Library.bind_ok_inv hwrote
        obtain ⟨_, _, hwrote⟩ := Library.bind_ok_inv hwrote
        obtain ⟨s1, hwrap6, hwrote⟩ := Library.bind_ok_inv hwrote
        obtain ⟨_, _, hwrote⟩ := Library.bind_ok_inv hwrote
        obtain ⟨_, _, hwrote⟩ := Library.bind_ok_inv hwrote
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj hwrote
        unfold Link.wrapping6 at hwrap6
        obtain ⟨s2, hadv, hwrap6⟩ := Library.bind_ok_inv hwrap6
        obtain ⟨_, _, hwrap6⟩ := Library.bind_ok_inv hwrap6
        have hmed2 : s2.medium ≠ .Ip := by
          rw [LinkEffect.advance_eq] at hadv; obtain rfl := Library.ok_inj hadv
          change m ≠ .Ip; rw [hmeth]; simp
        have hx1m : ExtraSettleInv { next with medium := m } :=
          extraSettleInv_copy hx1 (h11 := hmeq) (h14 := hx1.now_lt_max)
        exact places_sending6_extra_inv (places_advance_extra_inv hx1m hadv) hmed2 hwrap6

/-! ## 2. `resolve4`, `want`, `pull`, `prepare`, and `set_ipv4_broadcasts` -/

/-- `Link::want` preserves `ExtraSettleInv`. -/
theorem places_want_extra_inv {s s' : PLink} {now : U64}
    {request : fictionet_interface_packets.Frame U32}
    (hinv : PlacesLinkInv s) (hextra : ExtraSettleInv s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      Effect.Places.placesMem s now request = ok s') :
    ExtraSettleInv s' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want at h
  obtain ⟨⟨m, b⟩, hmb, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  have hmeq : m = s.medium := by
    cases hm : s.medium <;> rw [hm] at hmb <;> exact (Library.ok_pair_inj hmb).1.symm
  cases b with
  | true =>
    simp only [↓reduceIte] at h; obtain rfl := Library.ok_inj h
    exact extraSettleInv_copy hextra (h11 := hmeq) (h14 := hextra.now_lt_max)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hmeth : m = .Ethernet := by
      cases hm : s.medium <;> rw [hm] at hmb
      · exact (Library.ok_pair_inj hmb).1.symm
      · cases (Library.ok_pair_inj hmb).2
    obtain ⟨s1, hadv, h⟩ := Library.bind_ok_inv h
    have hi1 := Effect.Interface.places_advance_inv (placesLinkInv_copy hinv) hadv
    have hx0m : ExtraSettleInv { s with medium := m } :=
      extraSettleInv_copy hextra (h11 := hmeq) (h14 := hextra.now_lt_max)
    have hx1 := places_advance_extra_inv hx0m hadv
    have hmed1 : s1.medium ≠ .Ip := by
      rw [LinkEffect.advance_eq] at hadv; obtain rfl := Library.ok_inj hadv
      change m ≠ .Ip; rw [hmeth]; simp
    cases hnh : request.next_hop with
    | V4 _ =>
      rw [hnh] at h; dsimp only at h
      simp only [lift, Std.bind_ok] at h; exact places_resolve4_extra_inv hi1 hx1 h
    | V6 _ =>
      rw [hnh] at h; dsimp only at h
      simp only [lift, Std.bind_ok] at h; exact places_resolve6_extra_inv hi1 hx1 hmed1 h

/-- `Link::pull` preserves `ExtraSettleInv`. -/
theorem places_pull_extra_inv {s s' : PLink} {now : U64}
    {p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))}
    (hinv : PlacesLinkInv s) (hextra : ExtraSettleInv s)
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      Effect.Places.placesMem s now = ok (p, s')) :
    ExtraSettleInv s' := by
  by_cases hq : LinkEffect.Quiet s now
  · rw [Effect.Interface.places_pull_quiet s now hq] at h
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact hextra
  · rw [LinkEffect.pull_busy Effect.Places.placesMem hq] at h
    have hsw : ∀ {timed swept}, LinkEffect.Swept Effect.Places.placesMem s now timed swept →
        ExtraSettleInv swept := by
      intro timed swept hs
      have hi1 : PlacesLinkInv (LinkEffect.advancedLink s now) := placesLinkInv_copy hinv
      have hx1 : ExtraSettleInv (LinkEffect.advancedLink s now) :=
        extraSettleInv_advancedLink hextra
      have h2 : PlacesLinkInv timed ∧ ExtraSettleInv timed := by
        have ht := hs.timers
        split at ht
        · exact ⟨(places_timers_inv hi1 ht).1, (places_timers_extra_inv hi1 hx1 ht).1⟩
        · obtain rfl := Library.ok_inj ht; exact ⟨hi1, hx1⟩
      have ha := hs.arp
      split at ha
      · exact (places_fail_due_arp_extra_inv h2.1 h2.2 ha).1
      · obtain rfl := Library.ok_inj ha; exact h2.2
    cases (LinkEffect.pull_owed_effect Effect.Places.placesMem s now p s').mp h with
    | nothing passes _ => exact hsw passes
    | @up _ swept _ _ _ _ start len passes _ _ _ _ _ hretry =>
      let popped : PLink := { swept with owed_up_start := start, owed_up_len := len }
      have hxs := hsw passes
      have hxpop : ExtraSettleInv popped := extraSettleInv_copy hxs (h14 := hxs.now_lt_max)
      rw [LinkEffect.retryAfterPop_fields Effect.Places.placesMem (before := swept) (popped := popped) rfl hretry]
      exact extraSettleInv_copy hxpop (h14 := hxpop.now_lt_max)

/-- `Link::prepare` preserves `ExtraSettleInv`. -/
theorem places_prepare_extra_inv {s s' : PLink} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (hinv : PlacesLinkInv s) (hextra : ExtraSettleInv s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      Effect.Places.placesMem s now = ok (o, s')) :
    ExtraSettleInv s' := by
  have hsettle : ∀ {s1 s2 s3}, LinkEffect.PrepareSettle Effect.Places.placesMem s now s1 s2 s3 →
      PlacesLinkInv s3 ∧ ExtraSettleInv s3 := by
    intro s1 s2 s3 hs
    have hi1 := Effect.Interface.places_advance_inv hinv hs.advance
    have hx1 := places_advance_extra_inv hextra hs.advance
    have h2 : PlacesLinkInv s2 ∧ ExtraSettleInv s2 := by
      cases hs.timers with
      | early _ => exact ⟨hi1, hx1⟩
      | due _ ht => exact ⟨(places_timers_inv hi1 ht).1, (places_timers_extra_inv hi1 hx1 ht).1⟩
    cases hs.prune with
    | empty _ => exact h2
    | owed _ hp => exact ⟨(places_prune_owed_inv h2.1 hp).1, (places_prune_owed_extra_inv h2.1 h2.2 hp).1⟩
  cases LinkEffect.prepare_to_run Effect.Places.placesMem s now o s' h with
  | owed hs _ _ _ _ _ | nd hs _ _ _ _ _ => exact (hsettle hs).2
  | @due _ _ s3 _ _ due _ hs _ _ _ _ _ hnext harp =>
    obtain ⟨hi3, hx3⟩ := hsettle hs
    obtain ⟨hdue_dad, hdue_cache, hdue_ns, hdue_ns_t⟩ := places_next_due_le_dad_and_ns hi3.own_len_le hnext
    have hx3d : ExtraSettleInv { s3 with due := due } :=
      { hx3 with due_le_dad := hdue_dad, due_le_cache := hdue_cache, due_le_ns := hdue_ns, due_le_ns_tentative := hdue_ns_t }
    cases harp with
    | quiet _ => exact hx3d
    | request _ hr => exact places_request_header_extra_inv (placesLinkInv_copy hi3) hx3d hr
  | idle hs _ _ _ harp =>
    obtain ⟨hi3, hx3⟩ := hsettle hs
    cases harp with
    | quiet _ => exact hx3
    | request _ hr => exact places_request_header_extra_inv hi3 hx3 hr
  | held hs _ hheld =>
    obtain ⟨hi3, hx3⟩ := hsettle hs
    cases hheld with
    | owed _ | nd _ _ _ _ | idle _ _ => exact hx3
    | @due _ due _ _ _ _ hnext =>
      obtain ⟨hdue_dad, hdue_cache, hdue_ns, hdue_ns_t⟩ := places_next_due_le_dad_and_ns hi3.own_len_le hnext
      exact { hx3 with due_le_dad := hdue_dad, due_le_cache := hdue_cache, due_le_ns := hdue_ns, due_le_ns_tentative := hdue_ns_t }

/-- `Link::set_ipv4_broadcasts` preserves `ExtraSettleInv`. -/
theorem places_set_ipv4_broadcasts_extra_inv {s s' : PLink} {broadcasts : Slice U32}
    (hextra : ExtraSettleInv s)
    (h : Link.set_ipv4_broadcasts Effect.Places.placesMem s broadcasts = ok s') :
    ExtraSettleInv s' := by
  have hff : ∀ {cur start : PLink} {at_ : Usize},
      LinkEffect.FailureForgotten Effect.Places.placesMem cur at_ start →
      ExtraSettleInv { cur with arp_due := 0#u64 } →
      ExtraSettleInv { start with arp_due := 0#u64 } := by
    intro cur start at_ hf hx
    cases hf with
    | kept _ _ _ => exact hx
    | @cleared _ _ _ _ row put _ _ _ hmut himut =>
      change Array.Insts.CoreConvertAsMutSlice.as_mut cur.neighbours = ok _ at hmut
      rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
      have hlt := places_slice_index_mut_lt himut
      obtain ⟨⟨row', put'⟩, him', hrow'v, hput'v⟩ :=
        LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec cur.neighbours.to_slice at_ hlt)
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (himut.symm.trans him')
      have hrow_get : cur.neighbours.val[at_.val]? = some row := by
        rw [List.getElem?_eq_getElem (by simpa [Slice.length, Array.val_to_slice] using hlt)]
        simpa [Array.val_to_slice] using congrArg some hrow'v.symm
      have hputval : (put { row with failed := NO_NEIGHBOUR.failed }).val =
          cur.neighbours.val.set at_.val { row with failed := NO_NEIGHBOUR.failed } := by
        rw [hput'v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
      have hback : (LinkLayerState.arrayMutBack cur.neighbours
          (put { row with failed := NO_NEIGHBOUR.failed })).val =
          cur.neighbours.val.set at_.val { row with failed := NO_NEIGHBOUR.failed } := by
        rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hputval, List.length_set]; exact cur.neighbours.property), hputval]
      exact { hx with
        arp_sent_le := by
          intro j hj n hget; dsimp only at hget; rw [hback] at hget
          by_cases hja : j = at_.val
          · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)] at hget
            obtain rfl := Option.some.inj hget
            exact hx.arp_sent_le at_.val hj row hrow_get
          · rw [List.getElem?_set_ne (Ne.symm hja)] at hget; exact hx.arp_sent_le j hj n hget
        arp_sent_want := by
          intro j hj n hget hp hpos; dsimp only at hget; rw [hback] at hget
          by_cases hja : j = at_.val
          · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)] at hget
            obtain rfl := Option.some.inj hget
            exact hx.arp_sent_want at_.val hj row hrow_get hp hpos
          · rw [List.getElem?_set_ne (Ne.symm hja)] at hget; exact hx.arp_sent_want j hj n hget hp hpos
        arp_due_le_pending := fun _ _ _ _ _ _ _ => Nat.zero_le _ }
  have hloop : ∀ {cur final : PLink} {at_ : Usize},
      LinkEffect.SetIpv4BroadcastsLoopRun Effect.Places.placesMem cur at_ final →
      ExtraSettleInv { cur with arp_due := 0#u64 } →
      ExtraSettleInv { final with arp_due := 0#u64 } := by
    intro cur final at_ r hx
    induction r with
    | done => exact hx
    | @clear cur' start mid _ at' _ _ _ _ _ row put _ hstep _ _ _ hforg hmut himut _ _ ih =>
      have hx1 := hff hstep hx
      have hx2 : ExtraSettleInv { mid with arp_due := 0#u64 } := by
        rw [LinkEffect.forget_neighbour_hint_eq] at hforg; obtain rfl := Library.ok_inj hforg
        unfold LinkEffect.forgottenHintLink LinkEffect.forgottenHint
        by_cases heq : start.neighbour_hint.at = at'
        · rw [ite_eq_left heq]; exact { hx1 with hint_at_lt := hx1.hint_at_lt }
        · rw [ite_eq_right heq]; exact { hx1 with enabled_yes := hx1.enabled_yes }
      change Array.Insts.CoreConvertAsMutSlice.as_mut mid.neighbours = ok _ at hmut
      rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
      have hlt := places_slice_index_mut_lt himut
      obtain ⟨⟨row', put'⟩, him', hrow'v, hput'v⟩ :=
        LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec mid.neighbours.to_slice at' hlt)
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (himut.symm.trans him')
      have hrow_sent : row.sent.val ≤ 3 := by
        have hl : at'.val < mid.neighbours.val.length := by simpa [Slice.length, Array.val_to_slice] using hlt
        have hget : mid.neighbours.val[at'.val]? = some row := by
          rw [List.getElem?_eq_getElem hl]; simpa [Array.val_to_slice] using congrArg some hrow'v.symm
        exact hx2.arp_sent_le at'.val (by have := mid.neighbours.property; scalar_tac) row hget
      have hcl_sent : (LinkEffect.clearedRow row mid.now).sent.val ≤ 3 := by
        unfold LinkEffect.clearedRow
        split
        · simp [LinkEffect.emptiedRow]
        · exact hrow_sent
      have hputval : (put (LinkEffect.clearedRow row mid.now)).val =
          mid.neighbours.val.set at'.val (LinkEffect.clearedRow row mid.now) := by
        rw [hput'v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
      have hback : (LinkLayerState.arrayMutBack mid.neighbours (put (LinkEffect.clearedRow row mid.now))).val =
          mid.neighbours.val.set at'.val (LinkEffect.clearedRow row mid.now) := by
        rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hputval, List.length_set]; exact mid.neighbours.property), hputval]
      have hcl_not_pend : ¬ LinkEffect.isPending (LinkEffect.clearedRow row mid.now).kept := by
        unfold LinkEffect.clearedRow; split
        · simp [LinkEffect.emptiedRow, LinkEffect.isPending]
        · simp [LinkEffect.isPending]
      refine ih { hx2 with
        arp_sent_le := by
          intro j hj n hget; dsimp only at hget; rw [hback] at hget
          by_cases hja : j = at'.val
          · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)] at hget
            obtain rfl := Option.some.inj hget; exact hcl_sent
          · rw [List.getElem?_set_ne (Ne.symm hja)] at hget; exact hx2.arp_sent_le j hj n hget
        arp_sent_want := by
          intro j hj n hget hp hpos; dsimp only at hget; rw [hback] at hget
          by_cases hja : j = at'.val
          · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)] at hget
            obtain rfl := Option.some.inj hget; exact absurd hp hcl_not_pend
          · rw [List.getElem?_set_ne (Ne.symm hja)] at hget; exact hx2.arp_sent_want j hj n hget hp hpos
        arp_due_le_pending := fun _ _ _ _ _ _ _ => Nat.zero_le _ }
    | keep _ hstep _ _ _ _ _ ih =>
      exact ih (hff hstep hx)
  obtain ⟨w, hw⟩ := LinkEffect.set_ipv4_broadcasts_to_run Effect.Places.placesMem s broadcasts s' h
  have hx0 : ExtraSettleInv
      { { s with ipv4_broadcasts := w.placesBack w.places1, broadcasts_len := w.broadcastsLen } with
        arp_due := 0#u64 } :=
    extraSettleInv_copy hextra (h14 := hextra.now_lt_max) (h16 := Nat.zero_le _)
  have hx1 := hloop hw.loopRun hx0
  have htrim : ∀ {a b : PLink}, LinkEffect.TrimNeighboursRun Effect.Places.placesMem a b →
      ExtraSettleInv { a with arp_due := 0#u64 } → ExtraSettleInv { b with arp_due := 0#u64 } := by
    intro a b ht hx
    cases ht with
    | ok _ _ => exact extraSettleInv_copy hx (h14 := hx.now_lt_max)
  have hx2 := htrim ((LinkEffect.trim_neighbours_effect Effect.Places.placesMem w.afterLoop w.afterTrim).mp hw.trimCall) hx1
  obtain ⟨d, hd_eq, hdue⟩ := places_rearm_arp_le_pending (s := w.afterTrim) hw.rearmCall
  have hw_due : w.arpDue = d := congrArg Link.arp_due hd_eq
  rw [hw.outEq, hw_due]
  exact { hx2 with
    arp_due_le_pending := fun haddr j hj n hget hp hw' =>
      Nat.le_trans (hdue haddr j hj n hget hp hw') (Nat.le_max_right _ _) }

/-! ## 3. `Link::emit` (`emit_dad`, `emit_ns`, `write_request`, `pop_owed`) -/

private theorem places_ready_dad_hit_lt (now : U64) (transmits : U32) (retrans : U64)
    (owned : Slice nd.Own) :
    ∀ (k : Nat) (at_ res : Usize),
      owned.length - at_.val = k → at_.val ≤ owned.length →
      discovery.Link.ready_dad_loop now transmits retrans owned at_ = ok res →
      res.val < owned.length →
      ∀ o, owned.val[res.val]? = some o → o.dad.sent.val < transmits.val := by
  intro k; induction k with
  | zero =>
    intro at_ res _ _ hrun hlt
    rw [discovery.Link.ready_dad_loop.eq_1, ite_eq_right (by scalar_tac)] at hrun
    obtain rfl := Library.ok_inj hrun
    have : (Slice.len owned).val = owned.length := Slice.len_val owned
    omega
  | succ k ih =>
    intro at_ res _ _ hrun hlt o hget
    rw [discovery.Link.ready_dad_loop.eq_1, ite_eq_left (by scalar_tac)] at hrun
    obtain ⟨own, hown, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨own', hown', hown'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec owned at_ (by omega))
    obtain rfl := Library.ok_inj (hown.symm.trans hown')
    have hown_get : owned.val[at_.val]? = some own := by
      have hl : at_.val < owned.val.length := by rw [← Slice.length]; omega
      rw [List.getElem?_eq_getElem hl]; exact congrArg some hown'v.symm
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    split at hrun
    · rename_i hcond
      obtain rfl := Library.ok_inj hrun
      rw [hown_get] at hget; obtain rfl := Option.some.inj hget
      have h1 := (Bool.and_eq_true _ _ |>.mp hcond).1
      have h2 := (Bool.and_eq_true _ _ |>.mp h1).2
      exact of_decide_eq_true h2
    · obtain ⟨at1, hat1, hrun⟩ := Library.bind_ok_inv hrun
      have hat1v := Library.add_val hat1; have hone : (1#usize).val = 1 := rfl
      exact ih at1 res (by omega) (by omega) hrun hlt o hget

private theorem places_emit_dad_extra_inv {s s' : PLink} {now : U64} {at_ : Usize} {out out' : Slice U8}
    (hinv : PlacesLinkInv s) (hextra : ExtraSettleInv s)
    (hlt_sent : ∀ o, s.nd.own.val[at_.val]? = some o → o.dad.sent.val < s.nd.dad_transmits.val)
    (h : discovery.Link.emit_dad Effect.Places.placesMem s now at_ out = ok (s', out')) :
    ExtraSettleInv s' := by
  unfold discovery.Link.emit_dad at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨dl, hdl, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, back⟩, hmut, h⟩ := Library.bind_ok_inv h
  change Array.Insts.CoreConvertAsMutSlice.as_mut s.nd.own = ok _ at hmut
  rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨⟨tested, put⟩, himut, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨i1, hi1, h⟩ := Library.bind_ok_inv h
  obtain ⟨due', hnext, h⟩ := Library.bind_ok_inv h
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj h
  have hlt := places_slice_index_mut_lt himut
  obtain ⟨⟨t', put'⟩, him', ht'v, hput'v⟩ := LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec s.nd.own.to_slice at_ hlt)
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (himut.symm.trans him')
  have ht_get : s.nd.own.val[at_.val]? = some tested := by
    have hl : at_.val < s.nd.own.val.length := by simpa [Slice.length, Array.val_to_slice] using hlt
    rw [List.getElem?_eq_getElem hl]; simpa [Array.val_to_slice] using congrArg some ht'v.symm
  have hsent_lt := hlt_sent tested ht_get
  have hi1v := Library.add_val hi1; have hone : (1#u32).val = 1 := rfl
  have hdl_val := places_active_at_sat_add_val hdl
  let newEntry : nd.Own := { tested with dad := { sent := i1 }, deadline := dl, last := now, refused := .Never }
  let sMid : PLink := { s with nd := { s.nd with own := LinkLayerState.arrayMutBack s.nd.own (put newEntry) } }
  have hputval : (put newEntry).val = s.nd.own.val.set at_.val newEntry := by
    rw [hput'v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
  have hback : (LinkLayerState.arrayMutBack s.nd.own (put newEntry)).val =
      s.nd.own.val.set at_.val newEntry := by
    rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hputval, List.length_set]; exact s.nd.own.property), hputval]
  obtain ⟨hdue_dad, hdue_cache, hdue_ns, hdue_ns_t⟩ :=
    places_next_due_le_dad_and_ns (s := sMid) hinv.own_len_le hnext
  exact { hextra with
    own_dad_inv := by
      intro j hj o hget hst
      rw [hback] at hget
      by_cases hja : j = at_.val
      · subst hja
        rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)] at hget
        obtain rfl := Option.some.inj hget
        exact ⟨rfl, by dsimp only [newEntry]; omega, fun _ => hdl_val⟩
      · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
        exact hextra.own_dad_inv j hj o hget hst
    own_dad_zero_deadline := by
      intro j hj o hget hst hz
      rw [hback] at hget
      by_cases hja : j = at_.val
      · subst hja
        rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)] at hget
        obtain rfl := Option.some.inj hget
        dsimp only [newEntry] at hz
        have : i1.val = 0 := congrArg UScalar.val hz
        omega
      · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
        exact hextra.own_dad_zero_deadline j hj o hget hst hz
    due_le_dad := hdue_dad
    due_le_cache := hdue_cache
    due_le_ns := hdue_ns
    due_le_ns_tentative := hdue_ns_t }

private theorem places_emit_ns_extra_inv {s s' : PLink} {now : U64} {place : Usize} {out out' : Slice U8}
    (hinv : PlacesLinkInv s) (hextra : ExtraSettleInv s)
    (h : discovery.Link.emit_ns Effect.Places.placesMem s now place out = ok (s', out')) :
    ExtraSettleInv s' := by
  unfold discovery.Link.emit_ns at h
  obtain ⟨sl, hsl, h⟩ := Library.bind_ok_inv h
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok sl at hsl
  rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
  obtain ⟨n, hn, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨e, _, _⟩, he, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  have he_eq : e = n.entry := by
    cases hw : n.want_ns <;> rw [hw] at he
    · exact (Library.ok_pair_inj he).1.symm
    · obtain ⟨_, _, he⟩ := Library.bind_ok_inv he
      obtain ⟨_, _, he⟩ := Library.bind_ok_inv he
      exact (Library.ok_pair_inj he).1.symm
    · exact (Library.ok_pair_inj he).1.symm
  subst he_eq
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, dl⟩, hdl, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨⟨_, back⟩, hmut, h⟩ := Library.bind_ok_inv h
  change Array.Insts.CoreConvertAsMutSlice.as_mut s.nd.cache = ok _ at hmut
  rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨⟨entry, put⟩, himut, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨due', hnext, h⟩ := Library.bind_ok_inv h
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj h
  have hlt := places_slice_index_mut_lt himut
  obtain ⟨⟨en', put'⟩, him', hen'v, hput'v⟩ :=
    LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec s.nd.cache.to_slice place hlt)
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (himut.symm.trans him')
  obtain ⟨n', hn', hn'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.cache.to_slice place hlt)
  obtain rfl := Library.ok_inj (hn.symm.trans hn')
  have hen_eq : entry = n := hen'v.trans hn'v.symm
  clear hen'v
  subst entry
  have hn_get : s.nd.cache.val[place.val]? = some n := by
    have hl : place.val < s.nd.cache.val.length := by simpa [Slice.length, Array.val_to_slice] using hlt
    rw [List.getElem?_eq_getElem hl]; simpa [Array.val_to_slice] using congrArg some hn'v.symm
  have hdl_spec : match n.entry.reach with
      | .Stale => dl = core.num.U64.MAX
      | .Reachable => dl.val = min (now.val + s.nd.reachable_ms.val) (U64.max - 1)
      | .Delay => dl.val = min (now.val + nd.DELAY_FIRST_PROBE_TIME_MS.val) (U64.max - 1)
      | .Incomplete | .Probe => dl.val = min (now.val + s.nd.retrans_ms.val) (U64.max - 1) := by
    cases hr : n.entry.reach <;> rw [hr] at hdl
    · simp only [lift, Std.bind_ok] at hdl
      obtain ⟨d1, hd1, hdl⟩ := Library.bind_ok_inv hdl
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj hdl
      exact places_active_at_sat_add_val hd1
    · simp only [lift, Std.bind_ok] at hdl
      obtain ⟨d1, hd1, hdl⟩ := Library.bind_ok_inv hdl
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj hdl
      exact places_active_at_sat_add_val hd1
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hdl; rfl
    · simp only [lift, Std.bind_ok] at hdl
      obtain ⟨d1, hd1, hdl⟩ := Library.bind_ok_inv hdl
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj hdl
      exact places_active_at_sat_add_val hd1
    · simp only [lift, Std.bind_ok] at hdl
      obtain ⟨d1, hd1, hdl⟩ := Library.bind_ok_inv hdl
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj hdl
      exact places_active_at_sat_add_val hd1
  let newRow : nd.Neighbour6 :=
    { n with
      since := now
      deadline := dl
      sent := core.num.U8.saturating_add n.sent 1#u8
      want_ns := .Nothing
      ns_spaced_from := .At now }
  let sMid : PLink :=
    { s with nd := { s.nd with cache := LinkLayerState.arrayMutBack s.nd.cache (put newRow) } }
  have hputval : (put newRow).val = s.nd.cache.val.set place.val newRow := by
    rw [hput'v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
  have hback : (LinkLayerState.arrayMutBack s.nd.cache (put newRow)).val =
      s.nd.cache.val.set place.val newRow := by
    rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hputval, List.length_set]; exact s.nd.cache.property), hputval]
  obtain ⟨hdue_dad, hdue_cache, hdue_ns, hdue_ns_t⟩ :=
    places_next_due_le_dad_and_ns (s := sMid) hinv.own_len_le hnext
  exact { hextra with
    cache_nodup := by
      intro i j hi hj hne ni nj hgi hgj hni0
      rw [hback] at hgi hgj
      by_cases hip : i = place.val
      · subst hip
        rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)] at hgi
        obtain rfl := Option.some.inj hgi
        rw [List.getElem?_set_ne hne] at hgj
        exact hextra.cache_nodup place.val j hi hj hne n nj hn_get hgj hni0
      · rw [List.getElem?_set_ne (Ne.symm hip)] at hgi
        by_cases hjp : j = place.val
        · subst hjp
          rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)] at hgj
          obtain rfl := Option.some.inj hgj
          exact hextra.cache_nodup i place.val hi hj hne ni n hgi hn_get hni0
        · rw [List.getElem?_set_ne (Ne.symm hjp)] at hgj
          exact hextra.cache_nodup i j hi hj hne ni nj hgi hgj hni0
    cache_deadline_inv := by
      intro j hj m hget hm0
      rw [hback] at hget
      by_cases hjp : j = place.val
      · subst hjp
        rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)] at hget
        obtain rfl := Option.some.inj hget
        refine ⟨fun hf => ⟨rfl, ((hextra.cache_deadline_inv place.val hj n hn_get hm0).1 hf).2⟩,
          fun hc => absurd rfl hc, fun _ => ?_⟩
        dsimp only [newRow]
        cases hr : n.entry.reach <;> rw [hr] at hdl_spec <;> dsimp only at hdl_spec ⊢
        · exact Or.inr ⟨rfl, hdl_spec⟩
        · exact hdl_spec
        · exact hdl_spec
        · exact hdl_spec
        · exact Or.inr ⟨rfl, hdl_spec⟩
      · rw [List.getElem?_set_ne (Ne.symm hjp)] at hget
        exact hextra.cache_deadline_inv j hj m hget hm0
    ip_cache_empty := by
      intro hmed j hj m hget
      rw [hback] at hget
      by_cases hjp : j = place.val
      · subst hjp
        rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)] at hget
        obtain rfl := Option.some.inj hget
        exact hextra.ip_cache_empty hmed place.val hj n hn_get
      · rw [List.getElem?_set_ne (Ne.symm hjp)] at hget
        exact hextra.ip_cache_empty hmed j hj m hget
    due_le_dad := hdue_dad
    due_le_cache := hdue_cache
    due_le_ns := hdue_ns
    due_le_ns_tentative := hdue_ns_t }

private theorem places_write_request_extra_inv {s s' : PLink} {out out' : Slice U8}
    (hextra : ExtraSettleInv s)
    (h : Link.write_request Effect.Places.placesMem s out = ok (s', out')) :
    ExtraSettleInv s' := by
  unfold Link.write_request at h
  obtain ⟨at_, hwanted, h⟩ := Library.bind_ok_inv h
  obtain ⟨cnt, hcnt, h⟩ := Library.bind_ok_inv h
  rw [Effect.Interface.places_neighbours_len_eq] at hcnt; obtain rfl := Library.ok_inj hcnt
  by_cases heq : at_ = 8#usize
  · rw [ite_eq_left heq] at h; obtain ⟨rfl, _⟩ := Library.ok_pair_inj h; exact hextra
  · rw [ite_eq_right heq] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨_, back⟩, hmut, h⟩ := Library.bind_ok_inv h
    change Array.Insts.CoreConvertAsMutSlice.as_mut s.neighbours = ok _ at hmut
    rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨n1, put⟩, himut, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    obtain ⟨i1, hi1, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, hrearm, h⟩ := Library.bind_ok_inv h
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj h
    have hlt := places_slice_index_mut_lt himut
    obtain ⟨⟨n1', put'⟩, him', hn1'v, hput'v⟩ :=
      LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec s.neighbours.to_slice at_ hlt)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (himut.symm.trans him')
    have hasks_n1 : LinkEffect.isPending n1.kept ∧ n1.want = .Yes ∧ n1.sent.val < 3 ∧
        LinkEffect.spacedNow n1.asked s.now = true ∧ s.addresses_len ≠ 0#usize := by
      cases (LinkEffect.wanted_effect Effect.Places.placesMem s s.now at_).mp hwanted with
      | unaddressed hlen _ =>
        rw [Effect.Interface.places_neighbours_len_eq] at hlen; obtain rfl := Library.ok_inj hlen
        exact absurd rfl heq
      | scan hlen haddr hfirst =>
        rw [Effect.Interface.places_neighbours_len_eq] at hlen; obtain rfl := Library.ok_inj hlen
        cases hfirst with
        | none _ => exact absurd rfl heq
        | hit _ _ _ hhit =>
          cases hhit with
          | hit hasRef hidx hasks =>
            change Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours = ok _ at hasRef
            rw [LinkLayerState.array_as_ref_eq] at hasRef; obtain rfl := Library.ok_inj hasRef
            obtain ⟨m, hm, hmv⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.neighbours.to_slice at_ hlt)
            have hm_eq := Library.ok_inj (hidx.symm.trans hm)
            rw [hm_eq] at hasks
            have hmeq : m = n1 := hmv.trans hn1'v.symm
            rw [hmeq] at hasks
            obtain ⟨hp, hw, hs3, hsp⟩ := (LinkEffect.asksNow_eq_true n1 s.now).mp hasks
            exact ⟨hp, hw, hs3, hsp, haddr⟩
    have hsent_lt3 : n1.sent.val < 3 := hasks_n1.2.2.1
    have hi1v := Library.add_val hi1; have hone : (1#u8).val = 1 := rfl
    let sMid : PLink :=
      { s with
        neighbours := LinkLayerState.arrayMutBack s.neighbours
          (put { n1 with kept := .Unresolved, sent := i1, asked := .At s.now }) }
    obtain ⟨_, rfl, hdue⟩ := places_rearm_arp_le_pending (s := sMid) hrearm
    have hputval : (put { n1 with kept := .Unresolved, sent := i1, asked := .At s.now }).val =
        s.neighbours.val.set at_.val { n1 with kept := .Unresolved, sent := i1, asked := .At s.now } := by
      rw [hput'v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
    have hback : (LinkLayerState.arrayMutBack s.neighbours
        (put { n1 with kept := .Unresolved, sent := i1, asked := .At s.now })).val =
        s.neighbours.val.set at_.val { n1 with kept := .Unresolved, sent := i1, asked := .At s.now } := by
      rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hputval, List.length_set]; exact s.neighbours.property), hputval]
    exact { hextra with
      arp_sent_le := by
        intro j hj r hget; rw [hback] at hget
        by_cases hja : j = at_.val
        · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)] at hget
          obtain rfl := Option.some.inj hget; dsimp only; omega
        · rw [List.getElem?_set_ne (Ne.symm hja)] at hget; exact hextra.arp_sent_le j hj r hget
      arp_sent_want := by
        intro j hj r hget hp hpos; rw [hback] at hget
        by_cases hja : j = at_.val
        · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)] at hget
          obtain rfl := Option.some.inj hget; exact hasks_n1.2.1
        · rw [List.getElem?_set_ne (Ne.symm hja)] at hget; exact hextra.arp_sent_want j hj r hget hp hpos
      arp_due_le_pending := fun haddr j hj r hget hp hw =>
        Nat.le_trans (hdue haddr j hj r hget hp hw) (Nat.le_max_right _ _) }

/-- `Link::emit` preserves `ExtraSettleInv`. -/
theorem places_emit_extra_inv {s s' : PLink} {now : U64} {out out' : Slice U8}
    (hinv : PlacesLinkInv s) (hextra : ExtraSettleInv s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
      Effect.Places.placesMem s now out = ok (s', out')) :
    ExtraSettleInv s' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at h
  obtain ⟨s1, hadv, h⟩ := Library.bind_ok_inv h
  have hi1 := Effect.Interface.places_advance_inv hinv hadv
  have hx1 := places_advance_extra_inv hextra hadv
  split at h
  · obtain ⟨⟨b, s2, out1⟩, hnd, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    have hx2 : ExtraSettleInv s2 := by
      unfold discovery.Link.write_nd_ready at hnd
      obtain ⟨dad, hdad, hnd⟩ := Library.bind_ok_inv hnd
      by_cases hdl : dad < s1.nd.own_len
      · rw [ite_eq_left hdl] at hnd
        obtain ⟨⟨s2', _⟩, hemit, hnd⟩ := Library.bind_ok_inv hnd; simp only [Std.uncurry_apply_pair] at hnd
        obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj hnd)
        refine places_emit_dad_extra_inv hi1 hx1 ?_ hemit
        unfold discovery.Link.ready_dad at hdad; simp only [lift, Std.bind_ok] at hdad
        obtain ⟨owned, howned, hloop⟩ := Library.bind_ok_inv hdad
        obtain ⟨holen, hoget⟩ := places_nd_owned_spec hi1.own_len_le howned
        intro o hget
        have htr_eq : core.convert.num.FromU32U8.from s1.nd.dad_transmits = 1#u32 := by
          rw [hx1.dad_transmits_eq]; unfold nd.DUP_ADDR_DETECT_TRANSMITS; decide
        have htr_val : s1.nd.dad_transmits.val = 1 := by
          rw [hx1.dad_transmits_eq]; unfold nd.DUP_ADDR_DETECT_TRANSMITS; decide
        have := places_ready_dad_hit_lt s1.now _ s1.nd.retrans_ms owned owned.length 0#usize dad
          (by scalar_tac) (by scalar_tac) hloop (by scalar_tac) o (by rw [hoget dad.val hdl]; exact hget)
        rw [htr_eq] at this; scalar_tac
      · rw [ite_eq_right hdl] at hnd
        obtain ⟨ns, _, hnd⟩ := Library.bind_ok_inv hnd
        obtain ⟨clen, hclen, hnd⟩ := Library.bind_ok_inv hnd
        split at hnd
        · obtain ⟨⟨s2', _⟩, hemit, hnd⟩ := Library.bind_ok_inv hnd; simp only [Std.uncurry_apply_pair] at hnd
          obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj hnd)
          exact places_emit_ns_extra_inv hi1 hx1 hemit
        · obtain ⟨brs, hrs, hnd⟩ := Library.bind_ok_inv hnd
          rw [places_ready_rs_false hx1] at hrs; obtain rfl := Library.ok_inj hrs
          simp only [Bool.false_eq_true, ↓reduceIte] at hnd
          obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj hnd); exact hx1
    cases b with
    | true => simp only [↓reduceIte] at h; obtain ⟨rfl, _⟩ := Library.ok_pair_inj h; exact hx2
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact places_write_request_extra_inv hx2 h
  · obtain ⟨⟨owed, s2⟩, hpop, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    have hx2 := places_pop_owed_extra_inv hx1 hpop
    cases owed with
    | Arp _ =>
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨rfl, _⟩ := Library.ok_pair_inj h; exact hx2
    | Nd _ =>
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj h; exact hx2

end RouterProofs.Top
