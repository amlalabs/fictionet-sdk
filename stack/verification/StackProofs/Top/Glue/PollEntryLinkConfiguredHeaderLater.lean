import LinkLayer.Lemmas.Arp.Hint.Header
import LinkLayer.Effect.Header
import LinkLayer.Effect.Discovery.Resolving
import LinkLayer.Effect.Prepare
import LinkLayer.Inv.State.Invariant
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.Held
import LinkLayer.Lemmas.Arp.Request
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Wire.Header
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.StationSend
import LinkLayer.Step.Arp.Free
import LinkLayer.Step.Arp.Resolve4
import LinkLayer.Top.Deps.Calls
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Deps.TopDeps
import LinkLayer.Top.Deps.Wrap

/-! State-level `Later` progress obligations (`Busy` and finite `wake` after
idle `prepare`) for `MeetsRfc.header` on IPv6-capable Ethernet links, parametric
in the effective Link configuration `c`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerTop
open LinkLayerNdBridge (HasActiveOrTentative)
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace StackGlue.Poll

/-- IPv4 `Later` branch of `MeetsRfc.header`: `want` makes the link busy and
keeps `wake` finite after an idle `prepare`. -/
theorem linkConfig_header_v4_later {c : _root_.Link.Calls.Config} (deps : TopDeps c)
    {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q)
    (rq : fictionet_interface_packets.Frame U32) (a : Std.Array U8 4#usize)
    (hhop : rq.next_hop = .V4 a)
    (ho : LinkEffect.headerAnswer Mem s rq = ok .Later)
    (hcond : s.addresses_len.val > 0)
    (hnot : ∀ n ∈ s.neighbours.val, n.address = core.num.U32.from_be_bytes a →
      ¬ (n.kept = .Resolved ∧ s.now.val < n.until.val))
    (now : U64) {s' : ArrayLink}
    (hwant : linkLayer.want s now rq = ok s')
    (hguard : (∃ s₀, linkLayer.prepare s₀ now = ok (none, s)) ∨
      LinkEffect.headerAnswer Mem s' rq = ok .Later) :
    Machines.Calls.Busy linkTakes s' now ∧
    ∀ s'', linkLayer.prepare s' now = ok (none, s'') →
      ∃ w, linkLayer.wake s'' = ok w ∧ w.val ≠ U64.max := by
  obtain ⟨sourceGroup, sourceFailure⟩ := later_v4_guards inv rq a hhop ho
  let now1 : U64 := if Machines.callNow now > s.now then Machines.callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
  have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  have hres4 : Link.resolve4 Mem s1 s1.now (core.num.U32.from_be_bytes a) = ok s' := by
    change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem s now rq = _ at hwant
    unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want at hwant
    rw [inv.medium] at hwant
    simp only [Std.bind_ok, advance_spec, hhop, lift] at hwant
    have hs_m : { s with medium := Medium.Ethernet, now := now1 } = s1 := by
      have hm := inv.medium; cases s; simp only [s1] at *; rw [hm]
    change (if false = true then _ else Link.resolve4 Mem { s with medium := Medium.Ethernet, now := now1 } now1
      (core.num.U32.from_be_bytes a)) = ok s' at hwant
    simp only [Bool.false_eq_true, ↓reduceIte, hs_m] at hwant
    exact hwant
  have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hle
  let target := core.num.U32.from_be_bytes a
  have unicast : Link.arp_group4 Mem s1 target = ok false := by
    have first := arp_group4_matches_station s c.station inv.station_broadcasts target
    have second := arp_group4_matches_station s1 c.station inv1.station_broadcasts target
    exact second.trans (first.symm.trans sourceGroup)
  have fresh : Link.failed4 Mem s1 s1.now target = ok false := by
    obtain ⟨before, original, reflected⟩ := failed4_read_at s s.now target
    rw [sourceFailure, ok.injEq] at original
    obtain ⟨read, result, witnessed⟩ := failed4_read_at s1 s1.now target
    cases read with
    | false => exact result
    | true =>
      obtain ⟨row, member, empty, address, live⟩ := witnessed.mp rfl
      have earlier := reflected.mpr ⟨row, member, empty, address, Nat.lt_of_le_of_lt hle live⟩
      rw [← original] at earlier
      cases earlier
  by_cases hcond1 : s1.addresses_len.val > 0
  · have hnot1 : ∀ n ∈ s1.neighbours.val, n.address = core.num.U32.from_be_bytes a →
        ¬ (n.kept = .Resolved ∧ s1.now.val < n.until.val) := fun n hn ha ⟨hr, hlt⟩ =>
      hnot n hn ha ⟨hr, Nat.lt_of_le_of_lt hle hlt⟩
    obtain ⟨s'_ok, resolve4_post⟩ := resolve4_spec inv1 target
    have hres4' := resolve4_post.run
    have hs'_f := resolve4_post.frame
    have inv' := resolve4_post.inv
    have scheduled := resolve4_post.scheduled
    rw [hres4, ok.injEq] at hres4'; subst hres4'
    have progress := scheduled hcond1 unicast fresh hnot1
    have hwake_of_arp : ∀ (st : ArrayLink), st.owed_start.val < 8 → st.owed_len.val ≤ 8 →
        (st.arp_due.val < U64.max ∨ 0 < st.owed_up_len.val) → ∃ w, linkLayer.wake st = ok w ∧ w.val ≠ U64.max := by
      intro st _ _ hlt
      apply LinkEffect.wake_ne_max_of_plain Mem st
      unfold LinkEffect.plainWake
      split
      · have := u64_max_nat; intro h0; change (0 : Nat) = _ at h0; omega
      · rename_i noOutput
        have noUpper : ¬ 0 < st.owed_up_len.val := by
          intro positive; apply noOutput
          have count : st.owed_up_len > 0#usize := by change (0#usize).val < st.owed_up_len.val; exact positive
          rw [decide_eq_true count, Bool.or_true]
        have deadline : st.arp_due.val < U64.max := hlt.resolve_right noUpper
        split <;> rename_i hc
        · omega
        · have : st.due.val ≤ st.arp_due.val := by
            have : ¬ (st.arp_due.val < st.due.val) := fun h => hc h
            omega
          omega
    have wakeNow : s'.arp_due.val < U64.max ∨ 0 < s'.owed_up_len.val :=
      progress.elim Or.inr (fun scheduled => Or.inl scheduled.1)
    refine ⟨Or.inl (hwake_of_arp s' inv'.owed_start_lt inv'.owed_len_le wakeNow), ?_⟩
    intro s'' hprep
    have hs'_now : s'.now = now1 := by rw [hs'_f]
    have hnow_le_s' : min now.val (U64.max - 1) ≤ s'.now.val := by rw [hs'_now, hnow1_val]; exact le_max_right _ _
    rw [prepare_eq_at_now s' now hnow_le_s'] at hprep
    change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s' s'.now = _ at hprep
    have run := (LinkEffect.prepare_effect Mem s' s'.now none s'').mp hprep
    have hnot_gt : ¬ (Machines.callNow s'.now > s'.now) := not_callNow_gt (Nat.min_le_left _ _)
    have hadv' : Link.advance Mem s' s'.now = ok s' := by
      rw [advance_spec]; simp only [hnot_gt, ↓reduceIte]
    obtain ⟨s2, q2, htm, inv2, ⟨now2, addresses2, neighbours2, keep2, arpDue2⟩, h2_up⟩ : ∃ s2 q2,
        LinkEffect.PrepareTimers Mem s' s2 ∧ StateInv c s2 q2 ∧
        (s2.now = s'.now ∧ s2.addresses_len = s'.addresses_len ∧
         s2.neighbours = s'.neighbours ∧ s2.keep_ms = s'.keep_ms ∧ s2.arp_due = s'.arp_due) ∧
        s'.owed_up_len.val ≤ s2.owed_up_len.val := by
      by_cases hge : s'.now >= s'.due
      · obtain ⟨s2, -, q2, htm, -, -, -, -, -, -, inv2, -, h1, h2, h3, h5, h6, up, -⟩ :=
          deps.timers_spec inv' hge
        exact ⟨s2, q2, .due hge htm, inv2, ⟨h1, h2, h3, h5, h6⟩, up⟩
      · exact ⟨s', q.at now1.val, .early hge, inv', ⟨rfl, rfl, rfl, rfl, rfl⟩, Nat.le_refl _⟩
    obtain ⟨s3, q3, hpr, inv3, h3_arp, h3_up⟩ : ∃ s3 q3,
        LinkEffect.PreparePrune Mem s2 s'.now s3 ∧ StateInv c s3 q3 ∧
        (s3.now = s'.now ∧ s3.addresses_len = s'.addresses_len ∧
         s3.neighbours = s'.neighbours ∧ s3.keep_ms = s'.keep_ms ∧ s3.arp_due = s'.arp_due) ∧
        s'.owed_up_len.val ≤ s3.owed_up_len.val := by
      by_cases hpos_o : s2.owed_len > 0#usize
      · have h2n : s'.now = s2.now := now2.symm; rw [h2n]
        obtain ⟨s3, -, q3, hpr, -, -, -, -, -, -, inv3, -, h1, h2, h3, h5, h6, up, -, -⟩ :=
          deps.prune_owed_spec inv2
        exact ⟨s3, q3, .owed hpos_o hpr, inv3, ⟨h1, h2.trans addresses2,
          h3.trans neighbours2, h5.trans keep2, h6.trans arpDue2⟩, h2_up.trans up⟩
      · exact ⟨s2, q2, .empty hpos_o, inv2, ⟨now2, addresses2, neighbours2, keep2, arpDue2⟩, h2_up⟩
    have settle : LinkEffect.PrepareSettle Mem s' s'.now s' s2 s3 :=
      { advance := hadv', timers := htm, prune := hpr }
    by_cases hheld : LinkEffect.deferredAt s3.deferred s3.now = true
    · obtain ⟨-, held⟩ := run.held_of settle hheld
      rcases held.eq_or_due with rfl | ⟨_, _, _, _, _, _, _, rfl⟩ <;>
      · apply hwake_of_arp _ (by exact inv3.owed_start_lt) (by exact inv3.owed_len_le)
        exact progress.elim (fun upper => Or.inr (upper.trans_le h3_up))
          (fun ⟨scheduledAt, _⟩ => Or.inl (by (try dsimp only); rw [h3_arp.2.2.2.2]; exact scheduledAt))
    have hdef : LinkEffect.deferredAt s3.deferred s3.now = false := by simpa using hheld
    obtain ⟨s3d, inv3d, ⟨now3d, addresses3d, neighbours3d, -, arpDue3d⟩, h3d_up, hreq_or_lt⟩ : ∃ s3d, StateInv c s3d q3 ∧
        (s3d.now = s'.now ∧ s3d.addresses_len = s'.addresses_len ∧
          s3d.neighbours = s'.neighbours ∧ s3d.keep_ms = s'.keep_ms ∧ s3d.arp_due = s'.arp_due) ∧
        s'.owed_up_len.val ≤ s3d.owed_up_len.val ∧ LinkEffect.PrepareArp Mem s'.now s3d none s'' := by
      by_cases hreq_eq : s3.owed_len = 0#usize
      · by_cases hge : s'.now >= s3.due
        · obtain ⟨len, _, _, _, _, nd_ready_len_post⟩ := LinkLayerNdWire.nd_ready_len_spec s3 s'.now inv3.own_len_le
          have hrl := nd_ready_len_post.len_run
          by_cases hpos : len > 0#usize
          · cases (run.nd_of settle hdef hreq_eq hge hrl hpos).1
          · obtain ⟨d, hd_ok, hd_bound, -⟩ := LinkLayerNdCore.next_due_spec s3 inv3.own_len_le
            exact ⟨{ s3 with due := d }, inv3.with_due hd_bound, h3_arp, h3_up,
              run.due_of settle hdef hreq_eq hge hrl hpos hd_ok⟩
        · exact ⟨s3, inv3, h3_arp, h3_up, run.idle_of settle hdef hreq_eq hge⟩
      · exfalso
        obtain ⟨item, hitem, -⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec s3.owed.to_slice s3.owed_start
            (by simp [Slice.length, Array.val_to_slice, s3.owed.property]; exact inv3.owed_start_lt))
        obtain ⟨n, owed_len_of_post⟩ := LinkLayerNdWire.owed_len_of_spec item
        cases (run.owed_of settle hdef hreq_eq (mem_owed_ref s3.owed) hitem owed_len_of_post.run).1
    by_cases hlt_a : s'.now < s3d.arp_due
    · obtain ⟨-, rfl⟩ := hreq_or_lt.quiet_of hlt_a
      apply hwake_of_arp s3d inv3d.owed_start_lt inv3d.owed_len_le
      exact progress.elim (fun upper => Or.inr (upper.trans_le h3d_up))
        (fun ⟨scheduledAt, _⟩ => Or.inl (by rw [arpDue3d]; exact scheduledAt))
    · have hreq_or_lt := hreq_or_lt.request_of hlt_a
      by_cases upper : 0 < s'.owed_up_len.val
      · have retained := request_header_upward_length_le inv3d hreq_or_lt
        obtain ⟨_, _, _, _, request_header_post⟩ := request_header_spec inv3d
        have read := request_header_post.run
        rw [hreq_or_lt, ok.injEq, Prod.mk.injEq] at read; obtain ⟨-, rfl⟩ := read
        exact hwake_of_arp _ request_header_post.inv.owed_start_lt request_header_post.inv.owed_len_le
          (Or.inr (upper.trans_le (h3d_up.trans retained)))
      obtain ⟨harp_lt, hpost⟩ := progress.resolve_left upper
      have hge_a : s'.arp_due.val ≤ s'.now.val := by
        have : ¬ (s'.now.val < s3d.arp_due.val) := fun h => hlt_a h
        rw [arpDue3d] at this; omega
      have hcond3 : s3d.addresses_len.val > 0 ∧
          ((∃ n ∈ s3d.neighbours.val, n.kept = .Unresolved ∧ n.want = .Yes) ∨
            (s3d.now.val ≥ U64.max - 1 ∧ Link.free_place Mem s3d s3d.now = ok 8#usize)) := by
        obtain ⟨hpos, hunres | ⟨capacity, hfp8, hlt_m1⟩⟩ := hpost
        · exact ⟨by rw [addresses3d]; exact hpos, Or.inl (by rw [neighbours3d]; exact hunres)⟩
        · refine ⟨by rw [addresses3d]; exact hpos, Or.inr ⟨?_, ?_⟩⟩
          · rw [now3d]; by_contra hlt_n; exact absurd (hlt_m1 (by omega)) (by omega)
          · obtain ⟨index, read, bound, reusable, _⟩ := free_place_spec s3d s3d.now
            have atEnd : index.val = 8 := by
              by_contra smaller
              obtain ⟨row, found, eligible⟩ := reusable (by omega)
              have member := List.mem_of_getElem? found
              rw [neighbours3d] at member
              have beforeClock : s3d.now = s1.now := by rw [now3d, hs'_f]
              rw [beforeClock] at eligible
              rcases eligible with freshSlot | old
              · exact (capacity row member).1 freshSlot
              · exact (capacity row member).2 old
            have eight : index = 8#usize := UScalar.eq_of_val_eq atEnd
            rwa [eight] at read
      have hs''_arp := request_header_busy_of_resolve4 inv3d (by rw [arpDue3d]; exact harp_lt) hreq_or_lt hcond3
      obtain ⟨_, _, _, _, request_header_post⟩ := request_header_spec inv3d
      have hreq' := request_header_post.run
      rw [hreq_or_lt, ok.injEq, Prod.mk.injEq] at hreq'; obtain ⟨-, rfl⟩ := hreq'
      exact hwake_of_arp s'' request_header_post.inv.owed_start_lt request_header_post.inv.owed_len_le hs''_arp
  · exfalso
    rcases hguard with ⟨_, _⟩ | hhd'
    · exact hcond1 hcond
    · obtain ⟨s'_ok, resolve4_post⟩ := resolve4_spec inv1 (core.num.U32.from_be_bytes a)
      have hres4' := resolve4_post.run
      rw [hres4, ok.injEq] at hres4'; subst hres4'
      obtain ⟨o', header_v4_post⟩ := header_v4_spec resolve4_post.inv rq a hhop
      have ho' := header_v4_post.run
      change LinkEffect.headerAnswer Mem s' rq = ok o' at ho'
      rw [hhd', ok.injEq] at ho'; subst ho'
      obtain ⟨hcond', -, -, -⟩ := header_v4_post.later_case rfl
      rw [resolve4_post.frame] at hcond'
      exact hcond1 hcond'

/-- IPv6 `Later` branch of `MeetsRfc.header`: `want` makes the link busy and
keeps `wake` finite after an idle `prepare`. -/
theorem linkConfig_header_v6_later {c : _root_.Link.Calls.Config} (deps : TopDeps c)
    {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q)
    (rq : fictionet_interface_packets.Frame U32) (a : Std.Array U8 16#usize)
    (hhop : rq.next_hop = .V6 a)
    (ho : LinkEffect.headerAnswer Mem s rq = ok .Later)
    (hcond6 :
      (Link.stale_would_fill_active Mem s (.V6 a) = ok true ∧ activeCount s.nd.cache.val = 7) ∨
      (Link.destination Mem s (.V6 a) = ok none ∧
        let addr := core.num.U128.from_be_bytes a
        addr ≠ 0#u128 ∧ addr ≠ 1#u128 ∧ addr.val / 2 ^ 120 ≠ 0xff ∧
        (∃ src, nd.Nd.assigned_source Mem s.nd = ok src ∧
          (src ≠ 0#u128 ∨ nd.Nd.has_tentative Mem s.nd = ok true))))
    (now : U64) {s' : ArrayLink}
    (hwant : linkLayer.want s now rq = ok s')
    (hguard : (∃ s₀, linkLayer.prepare s₀ now = ok (none, s)) ∨
      LinkEffect.headerAnswer Mem s' rq = ok .Later) :
    Machines.Calls.Busy linkTakes s' now ∧
    ∀ s'', linkLayer.prepare s' now = ok (none, s'') →
      ∃ w, linkLayer.wake s'' = ok w ∧ w.val ≠ U64.max := by
  let now1 : U64 := if Machines.callNow now > s.now then Machines.callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
  have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  have hres6 : discovery.Link.resolve6 Mem s1 s1.now (core.num.U128.from_be_bytes a) = ok s' := by
    change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem s now rq = _ at hwant
    unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want at hwant
    rw [inv.medium] at hwant
    simp only [Std.bind_ok, advance_spec, hhop, lift] at hwant
    have hs_m : { s with medium := Medium.Ethernet, now := now1 } = s1 := by
      have hm := inv.medium; cases s; simp only [s1] at *; rw [hm]
    change (if false = true then _ else discovery.Link.resolve6 Mem { s with medium := Medium.Ethernet, now := now1 }
      now1 (core.num.U128.from_be_bytes a)) = ok s' at hwant
    simp only [Bool.false_eq_true, ↓reduceIte, hs_m] at hwant
    exact hwant
  have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hle
  obtain ⟨s2, _, _, resolve6_post⟩ := deps.resolve6_spec inv1 (core.num.U128.from_be_bytes a)
  have hres6' := resolve6_post.run
  rw [hres6, ok.injEq] at hres6'; subst hres6'
  have haddr_ne1 : core.num.U128.from_be_bytes a ≠ 1#u128 := by
    intro h1
    cases (LinkEffect.header_effect Mem s rq _).mp ho with
    | v4 _ _ hop' _ => rw [hhop] at hop'; cases hop'
    | v6 _ _ _ hop' send =>
      rw [hhop] at hop'; cases hop'
      cases send with
      | stale usable _ _ => exact usable (Or.inr h1)
      | waiting usable _ _ _ _ _ => exact usable (Or.inr h1)
  have hcond6_1 :
      (Link.stale_would_fill_active Mem s1 (.V6 a) = ok true ∧ activeCount s1.nd.cache.val = 7 ∧
        core.num.U128.from_be_bytes a ≠ 1#u128) ∨
      (Link.destination Mem s1 (.V6 a) = ok none ∧
        let addr := core.num.U128.from_be_bytes a
        addr ≠ 0#u128 ∧ addr ≠ 1#u128 ∧ addr.val / 2 ^ 120 ≠ 0xff ∧
        (s1.resolution_serial ≠ core.num.U64.MAX ∨ HasActiveOrTentative s1) ∧
        (∃ src, nd.Nd.assigned_source Mem s1.nd = ok src ∧
          (src ≠ 0#u128 ∨ nd.Nd.has_tentative Mem s1.nd = ok true))) :=
    hcond6.imp (fun h => ⟨h.1, h.2, haddr_ne1⟩) (fun h => by
      obtain ⟨dest, nonzero, nonloop, multicast, sources⟩ := h
      refine ⟨dest, nonzero, nonloop, multicast, ?_, sources⟩
      cases (LinkEffect.header_effect Mem s rq _).mp ho with
      | v4 _ _ hop _ => rw [hhop] at hop; cases hop
      | v6 _ _ _ hop send =>
        rw [hhop] at hop; cases hop
        cases send with
        | stale _ resolved _ =>
          change Link.destination Mem s (.V6 a) = ok none at dest
          rw [dest] at resolved; cases Library.ok_inj resolved
        | waiting _ _ _ room _ _ _ =>
          rcases room with space | ⟨token, tokenRead⟩
          · exact Or.inl space
          · obtain ⟨answer, answerRead, row⟩ := LinkEffect.resolving_v6_read s rq
            unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 at answerRead
            rw [hhop] at answerRead
            simp only [lift, Std.bind_ok, tokenRead] at answerRead
            have answerEq : answer = some token := congrArg Prod.fst (Library.ok_inj answerRead).symm
            obtain ⟨address, index, socket, hopRead, _, within, slot, socketAddr, live, incomplete, _, _⟩ :=
              row token answerEq
            have addrEq : address = a := by rw [hhop] at hopRead; cases hopRead; rfl
            subst address
            exact Or.inr (Or.inr (Or.inl
              ⟨index.val, within, socket, slot, socketAddr ▸ nonzero, Or.inr ⟨live, Or.inl incomplete⟩⟩)))
  have hguard6 :
      (∃ s₀, linkLayer.prepare s₀ s1.now = ok (none, s1)) ∨
      (Link.stale_would_fill_active Mem s' (.V6 a) = ok true ∧ activeCount s'.nd.cache.val = 7) ∨
      Link.destination Mem s' (.V6 a) = ok none := by
    rcases hguard with ⟨s₀, hprep₀⟩ | hlat'
    · left
      have hnow_le : min now.val (U64.max - 1) ≤ s.now.val := prepare_now_ge hprep₀
      have hnow1_eq : now1 = s.now := UScalar.eq_of_val_eq (by rw [hnow1_val]; omega)
      have hs1_eq : s1 = s := by dsimp only [s1]; rw [hnow1_eq]
      rw [hs1_eq]
      exact ⟨s₀, prepare_at_output_now hprep₀⟩
    · obtain ⟨o', header_v6_post⟩ := LinkLayerNdWire.header_v6_spec resolve6_post.inv rq a hhop
      have ho' := header_v6_post.run
      change LinkEffect.headerAnswer Mem s' rq = ok o' at ho'
      rw [hlat', ok.injEq] at ho'; subst ho'
      obtain ⟨-, hcond'⟩ := header_v6_post.later rfl
      rcases hcond' with hsf | hdst
      · exact Or.inr (Or.inl hsf)
      · exact Or.inr (Or.inr hdst.1)
  obtain ⟨hbusy_s', hprep_s'⟩ := resolve6_post.stale_fill a rfl hcond6_1 hguard6
  have hnow_le_s' : min now.val (U64.max - 1) ≤ s'.now.val := by rw [resolve6_post.now_eq, hnow1_val]; exact le_max_right _ _
  have hprep_eq := prepare_eq_at_now s' now hnow_le_s'
  refine ⟨?_, fun s'' hp => hprep_s' s'' (by rwa [← hprep_eq])⟩
  rcases hbusy_s' with hw | ⟨hd, s'', hp⟩
  · exact Or.inl hw
  · exact Or.inr ⟨hd, s'', by rwa [hprep_eq]⟩

#print axioms linkConfig_header_v4_later
#print axioms linkConfig_header_v6_later

end StackGlue.Poll
