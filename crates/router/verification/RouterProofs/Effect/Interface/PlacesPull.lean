import RouterProofs.Effect.Interface.PlacesLink
import LinkLayer.Effect.Lengths
import LinkLayer.Effect.Pull
import LinkLayer.Effect.Advance
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.StationSend

/-! # Router `RouterLink` adapters for `Link::pull` and table sizes

Instantiates the generic `LinkEffect` table-size and `Link::pull` lemmas on
`RouterLink` links (`Own = 8`, `Neighbours = 8`, `Routers = 2`,
`OwedUp = 32`), including the quiet-state fixpoint and the upward-queue drain
step used by `Used::unanswered` and `Router::poll`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link

set_option autoImplicit false

namespace RouterProofs.Effect.Interface

/-- On `RouterLink`, `Link::up_capacity` always returns `32`. -/
theorem places_up_capacity_eq (s : PlacesLink) :
    Link.up_capacity Places.placesMem s = ok 32#usize := by
  rw [LinkEffect.up_capacity_of Places.placesMem (LinkLayerState.array_as_ref_eq _)]
  exact congrArg ok (UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.owed_up.property]))

/-- On `RouterLink`, `nd::Nd::cache_len` always returns `8`. -/
theorem places_cache_len_eq (n : Places.PNd) :
    nd.Nd.cache_len Places.placesMem n = ok 8#usize := by
  rw [LinkEffect.cache_len_of Places.placesMem (LinkLayerState.array_as_ref_eq _)]
  exact congrArg ok (UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, n.cache.property]))

/-- On `RouterLink`, `nd::Nd::routers_len` always returns `2`. -/
theorem places_routers_len_eq (n : Places.PNd) :
    nd.Nd.routers_len Places.placesMem n = ok 2#usize := by
  rw [LinkEffect.routers_len_of Places.placesMem (LinkLayerState.array_as_ref_eq _)]
  exact congrArg ok (UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, n.routers.property]))

/-- When nothing is owed up and no timer is due at `now`, `Link::pull` on `RouterLink`
immediately returns `Nothing` without modifying the link. -/
theorem places_pull_quiet (s : PlacesLink)
    (now : U64) (quiet : LinkEffect.Quiet s now) :
    Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      Places.placesMem s now = ok (.Nothing, s) :=
  LinkEffect.pull_quiet Places.placesMem quiet

/-- Every `.Up` output produced by `Link::pull` on `RouterLink` is a notice (never a `.Packet`). -/
theorem places_pull_up_notice (s s' : PlacesLink)
    (now : U64) {x : fictionet_interface_packets.ToIp (Slice U8)}
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      Places.placesMem s now = ok (.Up x, s')) :
    LinkEffect.UpNotice x :=
  LinkEffect.pull_up_notice Places.placesMem s now h

/-- When `s` is already at or past `callNow now` with no timers due (`advancedLink s now` has
`now < due` and `now < arp_due`), a non-empty upward queue with `owed_up_start < 32` and
`owed_up_len ≠ upward_notices` pops one notice and strictly decreases `owed_up_len`. -/
theorem places_pull_pop_step (s : PlacesLink)
    (now : U64)
    (hdue : (LinkEffect.advancedLink s now).now < s.due)
    (harp : (LinkEffect.advancedLink s now).now < s.arp_due)
    (hpos : 0 < s.owed_up_len.val)
    (hstart : s.owed_up_start.val < 32)
    (hretry : s.owed_up_len ≠ s.upward_notices) :
    ∃ notice s',
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        Places.placesMem s now = ok (.Up notice, s') ∧
      LinkEffect.UpNotice notice ∧
      s'.owed_up_len.val + 1 = s.owed_up_len.val ∧
      s'.owed_up_start.val < 32 ∧
      s'.due = s.due ∧ s'.arp_due = s.arp_due ∧
      s'.now = (LinkEffect.advancedLink s now).now ∧
      s'.upward_notices = s.upward_notices := by
  let adv := LinkEffect.advancedLink s now
  have hnotq : ¬ LinkEffect.Quiet s now := by
    intro hq
    simp only [LinkEffect.Quiet, Bool.and_eq_true, decide_eq_true_eq] at hq
    have hz : s.owed_up_len.val = 0 := congrArg UScalar.val hq.1.1
    omega
  have hndue : ¬ ((LinkEffect.advancedLink s now).now ≥ (LinkEffect.advancedLink s now).due) := by
    change ¬ ((LinkEffect.advancedLink s now).now ≥ s.due); scalar_tac
  have hnarp : ¬ ((LinkEffect.advancedLink s now).now ≥ adv.arp_due) := by
    change ¬ ((LinkEffect.advancedLink s now).now ≥ s.arp_due); scalar_tac
  have hpasses : LinkEffect.Swept Places.placesMem s now adv adv :=
    ⟨by simp only [hndue, ↓reduceIte]; rfl, by simp only [hnarp, ↓reduceIte]⟩
  have hstart' : adv.owed_up_start.val < 32 := hstart
  have hpos' : 0 < adv.owed_up_len.val := hpos
  have hlen_eq : adv.owed_up_len = s.owed_up_len := rfl
  obtain ⟨item, hitem, _⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec adv.owed_up.to_slice adv.owed_up_start
      (by simp [Slice.length, Array.val_to_slice, adv.owed_up.property]; exact hstart'))
  obtain ⟨start1, hstart1, hstart1_lt⟩ : ∃ start1,
      after adv.owed_up_start 32#usize = ok start1 ∧ start1.val < 32 := by
    unfold after
    obtain ⟨nxt, hnxt, hnxtv⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := adv.owed_up_start) (y := 1#usize) (by
        have hlarge : 32 ≤ Usize.max := by scalar_tac
        have h1 : (1#usize : Usize).val = 1 := rfl
        omega))
    simp only [hnxt, Std.bind_ok]
    by_cases hlt : nxt < 32#usize
    · exact ⟨nxt, by simp [hlt], by scalar_tac⟩
    · exact ⟨0#usize, by simp [hlt], by decide⟩
  obtain ⟨len1, hlen1, hlen1v⟩ := LinkStationSend.ok_of_spec
    (Usize.sub_spec (x := adv.owed_up_len) (y := 1#usize) (by scalar_tac))
  let out := { adv with owed_up_start := start1, owed_up_len := len1 }
  have hret : LinkEffect.retryAfterPop Places.placesMem adv out = ok out := by
    unfold LinkEffect.retryAfterPop
    have hne : adv.owed_up_len ≠ adv.upward_notices := hretry
    simp only [hne, ↓reduceIte]
  have hpull : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      Places.placesMem s now = ok (.Up (LinkLayerState.queuedNotice item), out) := by
    rw [LinkEffect.pull_busy Places.placesMem hnotq]
    exact (LinkEffect.pull_owed_effect Places.placesMem s now _ out).mpr
      (.up hpasses (LinkLayerState.array_as_ref_eq adv.owed_up) hitem
        (places_up_capacity_eq adv) hstart1 (by scalar_tac) hret)
  exact ⟨LinkLayerState.queuedNotice item, out, hpull,
    by cases item <;> trivial,
    by change len1.val + 1 = s.owed_up_len.val; rw [← hlen_eq]; scalar_tac,
    hstart1_lt, rfl, rfl, rfl, rfl⟩

end RouterProofs.Effect.Interface
