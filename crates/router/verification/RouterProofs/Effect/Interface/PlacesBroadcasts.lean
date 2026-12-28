import RouterProofs.Effect.Interface.PlacesLink
import LinkLayer.Effect.SetIpv4Broadcasts
import LinkLayer.Effect.FreedAt
import LinkLayer.Effect.ReadyAt
import LinkLayer.Effect.SpacedFrom
import LinkLayer.Effect.TrimNeighbours
import LinkLayer.Effect.ForgetNeighbourHint
import LinkLayer.Lemmas.Broadcasts.Loop
import LinkLayer.Lemmas.StationSend
import LinkLayer.Inv.State.Memory
import Library

/-! # Router `Places` adapter for `Link::set_ipv4_broadcasts` and `Link::next_arp`

Proves totality and frame preservation of `Link::next_arp` and
`Link::set_ipv4_broadcasts` on router `Places` links (`neighbours_used ≤ 8`),
mirroring `LinkLayerTop.set_ipv4_broadcasts_returns` for `Places`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link

set_option autoImplicit false

namespace RouterProofs.Effect.Interface

private theorem places_ready_at_ok (s : PlacesLink) (at_ : Usize) (hlt : at_.val < 8) :
    ∃ r, Link.ready_at Places.placesMem s at_ = ok r := by
  obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.neighbours.to_slice at_
      (by simp [Slice.length, Array.val_to_slice, s.neighbours.property]; exact hlt))
  exact ⟨LinkEffect.readyTime n,
    (LinkEffect.ready_at_effect Places.placesMem s at_ _).mpr
      (.ready (LinkLayerState.array_as_ref_eq s.neighbours) hn)⟩

private theorem places_next_arp_loop_ok (s : PlacesLink) :
    ∀ (k : Nat) (due : U64) (at_ : Usize), 8 - at_.val = k → at_.val ≤ 8 →
      ∃ res, Link.next_arp_loop Places.placesMem s.medium s.receive_limit s.device_mtu s.address
        s.addresses s.addresses_len s.ipv4_broadcasts s.broadcasts_capacity s.broadcasts_len
        s.neighbours s.neighbours_used s.neighbour_hint s.keep_ms s.unreachable_ms
        s.nd s.owed s.owed_start s.owed_len s.owed_up s.owed_up_start
        s.owed_up_len s.upward_notices s.now s.due s.arp_due s.deferred s.last_deferral
        s.prior_deferral 8#usize due at_ = ok res := by
  intro k
  induction k with
  | zero =>
    intro due at_ hk hle
    have hnot : ¬ (at_ < 8#usize) := by scalar_tac
    refine ⟨due, ?_⟩
    rw [Link.next_arp_loop.eq_1]
    simp only [hnot, ↓reduceIte]
  | succ k ih =>
    intro due at_ hk hle
    have hlt : at_ < 8#usize := by scalar_tac
    obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.neighbours.to_slice at_
        (by simp [Slice.length, Array.val_to_slice, s.neighbours.property]; omega))
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    have hstep : ∀ due1 : U64,
        ∃ res, Link.next_arp_loop Places.placesMem s.medium s.receive_limit s.device_mtu s.address
          s.addresses s.addresses_len s.ipv4_broadcasts s.broadcasts_capacity s.broadcasts_len
          s.neighbours s.neighbours_used s.neighbour_hint s.keep_ms s.unreachable_ms
          s.nd s.owed s.owed_start s.owed_len s.owed_up s.owed_up_start
          s.owed_up_len s.upward_notices s.now s.due s.arp_due s.deferred s.last_deferral
          s.prior_deferral 8#usize due1 at1 = ok res :=
      fun due1 => ih due1 at1 (by scalar_tac) (by scalar_tac)
    obtain ⟨b, hb⟩ : ∃ b, pending n.kept = ok b := by
      unfold pending; cases n.kept <;> exact ⟨_, rfl⟩
    rw [Link.next_arp_loop.eq_1]
    simp only [hlt, ↓reduceIte, Places.placesMem,
      places.Places.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32,
      LinkLayerState.array_as_ref_eq, hn, hb, Std.bind_ok]
    cases n.want with
    | No =>
      simp only [Std.bind_ok, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hat1]
      exact hstep due
    | Yes =>
      cases b with
      | false =>
        simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hat1]
        exact hstep due
      | true =>
        simp only [Std.bind_ok, Bool.and_true, ↓reduceIte]
        obtain ⟨rdy, hrdy⟩ := places_ready_at_ok s at_ (by omega)
        set rdy1 : U64 :=
          if (n.sent = ARP_ATTEMPTS) && (n.failed.«until» > rdy) then n.failed.«until» else rdy
        obtain ⟨rdy2, hrdy2⟩ : ∃ rdy2,
            (if rdy1 = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok rdy1) = ok rdy2 := by
          by_cases hmax : rdy1 = core.num.U64.MAX
          · obtain ⟨r, hr, _⟩ := LinkStationSend.ok_of_spec
              (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64)
                (by
                  have hmv : core.num.U64.MAX.val = 18446744073709551615 := by
                    simp [core.num.U64.MAX, U64.rMax]
                  have h1 : (1#u64 : U64).val = 1 := rfl
                  omega))
            exact ⟨r, by simp [hmax, hr]⟩
          · exact ⟨rdy1, by simp [hmax]⟩
        change ∃ res, (do
          let due1 ← (do
            let ready ← Link.ready_at Places.placesMem s at_
            let ready1 ←
              if (n.sent = ARP_ATTEMPTS) && (n.failed.«until» > ready)
              then ok n.failed.«until» else ok ready
            let ready2 ← if ready1 = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok ready1
            if ready2 < due then ok ready2 else ok due)
          let at1 ← at_ + 1#usize
          Link.next_arp_loop Places.placesMem s.medium s.receive_limit s.device_mtu s.address
            s.addresses s.addresses_len s.ipv4_broadcasts s.broadcasts_capacity s.broadcasts_len
            s.neighbours s.neighbours_used s.neighbour_hint s.keep_ms s.unreachable_ms
            s.nd s.owed s.owed_start s.owed_len s.owed_up s.owed_up_start
            s.owed_up_len s.upward_notices s.now s.due s.arp_due s.deferred s.last_deferral
            s.prior_deferral 8#usize due1 at1) = ok res
        simp only [hrdy, Std.bind_ok]
        have hr1 : (if (n.sent = ARP_ATTEMPTS) && (n.failed.«until» > rdy)
            then ok n.failed.«until» else ok rdy) = ok rdy1 := by
          dsimp only [rdy1]; split <;> rfl
        simp only [hr1, Std.bind_ok, hrdy2]
        by_cases hcmp : rdy2 < due
        · simp only [hcmp, ↓reduceIte, hat1, Std.bind_ok]; exact hstep rdy2
        · simp only [hcmp, ↓reduceIte, hat1, Std.bind_ok]; exact hstep due

/-- `Link::next_arp` always returns on a router `Places` link. -/
theorem places_next_arp_ok (s : PlacesLink) :
    ∃ due, Link.next_arp Places.placesMem s = ok due := by
  unfold Link.next_arp
  by_cases h0 : s.addresses_len = 0#usize
  · simp only [h0, ↓reduceIte]; exact ⟨core.num.U64.MAX, rfl⟩
  · simp only [h0, ↓reduceIte, places_neighbours_len_eq, Std.bind_ok]
    exact places_next_arp_loop_ok s 8 core.num.U64.MAX 0#usize rfl (by decide)

private theorem places_freed_at_step_ok (s : PlacesLink) (at_ : Usize) (hlt : at_.val < 8)
    (earliest : U64) :
    ∃ earliest', LinkEffect.FreedAtStep Places.placesMem s s.neighbours.to_slice at_ earliest earliest' := by
  obtain ⟨n, read, _⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.neighbours.to_slice at_
      (by simp [Slice.length, Array.val_to_slice, s.neighbours.property]; exact hlt))
  cases kept : LinkEffect.isPending n.kept with
  | false => exact ⟨_, .settled read kept⟩
  | true =>
    obtain ⟨ready, readyRun⟩ := places_ready_at_ok s at_ hlt
    have hmul_le : (LinkEffect.attemptsLeft n).val * RETRY_MS.val ≤ U64.max := by
      have hleft : (LinkEffect.attemptsLeft n).val ≤ 255 := by
        unfold LinkEffect.attemptsLeft
        change (UScalar.cast .U64 (core.num.U8.saturating_sub ARP_ATTEMPTS n.sent)).val ≤ 255
        have hb := (core.num.U8.saturating_sub ARP_ATTEMPTS n.sent).hBounds
        simp only [UScalar.cast_val_eq, UScalarTy.numBits] at hb ⊢
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      have hretry : RETRY_MS.val = 1000 := by simp [LinkEffect.retry_ms_eq]
      have hmax : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits, UScalarTy.numBits]
      rw [hretry, hmax]
      omega
    obtain ⟨retries, hretries, _⟩ := LinkStationSend.ok_of_spec
      (U64.mul_spec (x := LinkEffect.attemptsLeft n) (y := RETRY_MS) hmul_le)
    exact ⟨_, .unresolved read kept readyRun hretries⟩

private theorem places_freed_at_fold_ok (s : PlacesLink) :
    ∀ (k : Nat) (earliest : U64) (at_ : Usize), 8 - at_.val = k → at_.val ≤ 8 →
      ∃ res, Loop.LoopFold (Slice.len s.neighbours.to_slice)
        (LinkEffect.FreedAtStep Places.placesMem s s.neighbours.to_slice) at_ earliest res := by
  intro k
  have hlen : (Slice.len s.neighbours.to_slice).val = 8 := by
    rw [Slice.len_val, Slice.length, Array.val_to_slice]
    exact s.neighbours.property
  induction k with
  | zero =>
    intro earliest at_ hk hle
    exact ⟨earliest, .done (by rw [hlen]; omega)⟩
  | succ k ih =>
    intro earliest at_ hk hle
    have hlt : at_.val < (Slice.len s.neighbours.to_slice).val := by rw [hlen]; omega
    obtain ⟨earliest', hstep⟩ := places_freed_at_step_ok s at_ (by omega) earliest
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    obtain ⟨res, hrest⟩ := ih earliest' at1 (by scalar_tac) (by scalar_tac)
    exact ⟨res, .step hlt hstep hat1 hrest⟩

/-- `Link::freed_at` always returns on a router `Places` link. -/
theorem places_freed_at_ok (s : PlacesLink) :
    ∃ res, Link.freed_at Places.placesMem s = ok res := by
  obtain ⟨res, hfold⟩ := places_freed_at_fold_ok s 8 core.num.U64.MAX 0#usize rfl (by decide)
  exact ⟨res, (LinkEffect.freed_at_effect Places.placesMem s res).mpr
    (.scan (LinkLayerState.array_as_ref_eq s.neighbours) hfold)⟩

private theorem places_ask_at_ok (s : PlacesLink) (at_ : U64) :
    ∃ due, Link.ask_at Places.placesMem s at_ = ok { s with arp_due := due } := by
  unfold Link.ask_at
  obtain ⟨at1, hat1⟩ : ∃ at1,
      (if at_ = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok at_) = ok at1 := by
    by_cases hmax : at_ = core.num.U64.MAX
    · obtain ⟨r, hr, _⟩ := LinkStationSend.ok_of_spec
        (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64)
          (by
            have hmv : core.num.U64.MAX.val = 18446744073709551615 := by
              simp [core.num.U64.MAX, U64.rMax]
            have h1 : (1#u64 : U64).val = 1 := rfl
            omega))
      exact ⟨r, by simp [hmax, hr]⟩
    · exact ⟨at_, by simp [hmax]⟩
  rw [hat1, Std.bind_ok]
  by_cases hlt : at1 < s.arp_due
  · exact ⟨at1, by simp [hlt]⟩
  · exact ⟨s.arp_due, by simp [hlt]⟩

/-- `Link::rearm_arp` always returns on a router `Places` link, updating only `arp_due`. -/
theorem places_rearm_arp_ok (s : PlacesLink) :
    ∃ due, Link.rearm_arp Places.placesMem s = ok { s with arp_due := due } := by
  obtain ⟨next, hnext⟩ := places_next_arp_ok s
  obtain ⟨freed, hfreed⟩ := places_freed_at_ok { s with arp_due := next }
  unfold Link.rearm_arp
  rw [hnext, Std.bind_ok, hfreed, Std.bind_ok]
  by_cases hcond : (s.addresses_len > 0#usize) && (s.now < freed)
  · rw [ite_eq_left hcond]
    obtain ⟨due, hdue⟩ := places_ask_at_ok { s with arp_due := next } freed
    exact ⟨due, hdue⟩
  · rw [ite_eq_right hcond]
    exact ⟨next, rfl⟩

private theorem places_broadcasts_loop_frame {cur final : PlacesLink} {at_ : Usize}
    (run : LinkEffect.SetIpv4BroadcastsLoopRun Places.placesMem cur at_ final) :
    final = { cur with neighbours := final.neighbours, neighbour_hint := final.neighbour_hint } := by
  induction run with
  | done => rfl
  | clear _ hforgot _ _ _ hforget _ _ _ _ ih =>
    rw [LinkEffect.forget_neighbour_hint_eq, ok.injEq] at hforget
    subst hforget
    rw [hforgot.frame] at ih
    exact ih
  | keep _ hforgot _ _ _ _ _ ih =>
    rw [hforgot.frame] at ih
    exact ih

private theorem places_failure_forgotten_ok (cur : PlacesLink) {at_ : Usize} (at8 : at_.val < 8) :
    ∃ start, LinkEffect.FailureForgotten Places.placesMem cur at_ start := by
  have small : at_.val < cur.neighbours.to_slice.length := by
    simp [Array.val_to_slice, cur.neighbours.property]; exact at8
  obtain ⟨entry, read, _⟩ := Library.ok_of_spec
    (Slice.index_usize_spec cur.neighbours.to_slice at_ small)
  obtain ⟨broadcast, test, _⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.broadcast_hop4_spec Places.placesMem cur cur.ipv4_broadcasts.to_slice
      (LinkLayerState.array_as_ref_eq cur.ipv4_broadcasts) entry.failed.address)
  cases broadcast with
  | false => exact ⟨cur, .kept (LinkLayerState.array_as_ref_eq cur.neighbours) read test⟩
  | true =>
    obtain ⟨⟨row, put⟩, write, _⟩ := Library.ok_of_spec
      (Slice.index_mut_usize_spec cur.neighbours.to_slice at_ small)
    exact ⟨_, .cleared (LinkLayerState.array_as_ref_eq cur.neighbours) read test
      (LinkLayerState.array_as_mut_eq cur.neighbours) write⟩

private theorem places_broadcasts_loop_ok :
    ∀ (fuel : Nat) (cur : PlacesLink) (at_ : Usize), cur.neighbours_used.val ≤ 8 →
      cur.neighbours_used.val - at_.val ≤ fuel →
      ∃ final, LinkEffect.SetIpv4BroadcastsLoopRun Places.placesMem cur at_ final := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur at_ _ rest
    exact ⟨cur, .done fun inside => by have : at_.val < cur.neighbours_used.val := inside; omega⟩
  | succ fuel ih =>
    intro cur at_ small rest
    by_cases inside : at_ < cur.neighbours_used
    · have inside' : at_.val < cur.neighbours_used.val := inside
      have at8 : at_.val < 8 := by omega
      obtain ⟨start, forgot⟩ := places_failure_forgotten_ok cur at8
      have hused : start.neighbours_used = cur.neighbours_used := by rw [forgot.frame]
      have low : at_.val < start.neighbours.to_slice.length := by
        simp [Array.val_to_slice, start.neighbours.property]; exact at8
      obtain ⟨entry, read, _⟩ := Library.ok_of_spec
        (Slice.index_usize_spec start.neighbours.to_slice at_ low)
      obtain ⟨broadcast, test, _⟩ := LinkStationSend.ok_of_spec
        (LinkStationSend.broadcast_hop4_spec Places.placesMem start start.ipv4_broadcasts.to_slice
          (LinkLayerState.array_as_ref_eq start.ipv4_broadcasts) entry.address)
      obtain ⟨next, add, value⟩ := Library.ok_of_spec
        (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      have value : next.val = at_.val + 1 := by scalar_tac
      cases broadcast with
      | true =>
        obtain ⟨⟨row, put⟩, write, _⟩ := Library.ok_of_spec
          (Slice.index_mut_usize_spec (LinkEffect.forgottenHintLink start at_).neighbours.to_slice at_ low)
        obtain ⟨final, last⟩ := ih { LinkEffect.forgottenHintLink start at_ with
          neighbours := LinkLayerState.arrayMutBack start.neighbours
            (put (LinkEffect.clearedRow row start.now)) } next
          (by change start.neighbours_used.val ≤ 8; rw [hused]; exact small)
          (by change start.neighbours_used.val - next.val ≤ fuel; rw [hused]; omega)
        exact ⟨final, .clear inside forgot (LinkLayerState.array_as_ref_eq start.neighbours) read test
          (LinkEffect.forget_neighbour_hint_eq Places.placesMem start at_)
          (LinkLayerState.array_as_mut_eq start.neighbours) write add last⟩
      | false =>
        obtain ⟨final, last⟩ := ih start next (by rw [hused]; exact small) (by rw [hused]; omega)
        exact ⟨final, .keep inside forgot (LinkLayerState.array_as_ref_eq start.neighbours) read test add last⟩
    · exact ⟨cur, .done inside⟩

/-- `Link::set_ipv4_broadcasts` always returns on a router `Places` link when
`s.neighbours_used ≤ 8`, preserving `neighbours_used ≤ 8`, `now`, `nd`, `owed_up_len`, and
`upward_notices`. -/
theorem link_set_ipv4_broadcasts_places_ok (s : PlacesLink) (broadcasts : Slice U32)
    (small : s.neighbours_used.val ≤ 8) :
    ∃ s', Link.set_ipv4_broadcasts Places.placesMem s broadcasts = ok s' ∧
      s'.neighbours_used.val ≤ s.neighbours_used.val ∧
      s'.now = s.now ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len ∧
      s'.upward_notices = s.upward_notices := by
  obtain ⟨places, count, copy, _, _, _, _, _⟩ :=
    LinkEffect.set_ipv4_broadcasts_loop0_spec s.broadcasts_capacity broadcasts
      s.ipv4_broadcasts.to_slice 0#usize
  let afterCopy : PlacesLink :=
    { s with ipv4_broadcasts := LinkLayerState.arrayMutBack s.ipv4_broadcasts places,
             broadcasts_len := count }
  obtain ⟨afterLoop, loop⟩ := places_broadcasts_loop_ok 8 afterCopy 0#usize small
    (Nat.le_trans (Nat.sub_le _ _) small)
  have hframe := places_broadcasts_loop_frame loop
  have hused : afterLoop.neighbours_used.val ≤ 8 := by rw [hframe]; exact small
  obtain ⟨final, trim⟩ := LinkLayerBroadcasts.trim_returns afterLoop.neighbours.to_slice
    (by simp [Array.val_to_slice, afterLoop.neighbours.property]) 8 afterLoop.neighbours_used
    hused hused
  have hfinal_le : final.val ≤ afterLoop.neighbours_used.val :=
    (LinkLayerBroadcasts.trim_loop trim).1
  obtain ⟨due, rearm⟩ := places_rearm_arp_ok { afterLoop with neighbours_used := final }
  let out : PlacesLink := { afterLoop with neighbours_used := final, arp_due := due }
  have hrun : Link.set_ipv4_broadcasts Places.placesMem s broadcasts = ok out :=
    LinkEffect.set_ipv4_broadcasts_of_run Places.placesMem s broadcasts out
      (w :=
        { places := s.ipv4_broadcasts.to_slice
          placesBack := LinkLayerState.arrayMutBack s.ipv4_broadcasts
          places1 := places
          broadcastsLen := count
          afterLoop := afterLoop
          afterTrim := { afterLoop with neighbours_used := final }
          arpDue := due })
      ⟨LinkLayerState.array_as_mut_eq s.ipv4_broadcasts, copy, loop,
       (LinkEffect.trim_neighbours_effect Places.placesMem afterLoop _).mpr
         (.ok (LinkLayerState.array_as_ref_eq afterLoop.neighbours) trim),
       rearm, rfl⟩
  refine ⟨out, hrun, ?_, ?_, ?_, ?_, ?_⟩
  · change final.val ≤ s.neighbours_used.val
    rw [hframe] at hfinal_le
    exact hfinal_le
  · change afterLoop.now = s.now; rw [hframe]
  · change afterLoop.nd = s.nd; rw [hframe]
  · change afterLoop.owed_up_len = s.owed_up_len; rw [hframe]
  · change afterLoop.upward_notices = s.upward_notices; rw [hframe]

end RouterProofs.Effect.Interface
