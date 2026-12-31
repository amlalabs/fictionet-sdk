import RouterProofs.Contained.Link.PlacesOwedUp

/-! # No-source cache guards and `wrap` preservation on `Places`

Proves `placesOwedUpInv_wrap` together with preservation of `NoDueForgetNoSource`,
`NoSourceNotInCache`, and `SendGuardOfMode` across all concrete `Places` link
operations. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink placesMem)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. `Link::wrap` preservation of `PlacesOwedUpInvWith` -/

private theorem places_dest_v4_ne_of_owed {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s : PLink} {a : Std.Array U8 4#usize} {mac : Std.Array U8 6#usize} {addr : U32}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hd : Link.destination placesMem s (.V4 a) = ok (some mac))
    (hbh : Link.broadcast_hop4 placesMem s addr = ok false)
    (hmc : ((core.num.U32.to_be_bytes addr).val.getD 0 0#u8).val / 16 ≠ 14)
    (hemp : ∀ n ∈ s.neighbours.val, n.address = addr → n.kept = .Empty) :
    (core.num.U32.to_be_bytes addr).val ≠ a.val := by
  intro heq
  have haeq : core.num.U32.to_be_bytes addr = a := (Std.Array.eq_iff _ _).mpr heq
  have hna : addr = core.num.U32.from_be_bytes a := by rw [← haeq, AddressOctets.u32_from_to]
  have hcoh := h.coh heth
  obtain ⟨_, hslotted⟩ := (LinkEffect.destination_effect placesMem s (.V4 a) (some mac)).mp hd
  obtain ⟨res, hres, _, hpost⟩ := LinkStationSend.ok_of_spec (LinkStationSend.destination_slot_v4_spec
    placesMem s s.neighbours.to_slice (LinkLayerState.array_as_ref_eq s.neighbours)
    s.ipv4_broadcasts.to_slice (LinkLayerState.array_as_ref_eq s.ipv4_broadcasts)
    (by simp [Slice.length, Array.val_to_slice, s.neighbours.property]; exact h.inv.neighbours_used_le)
    (fun hnz => by simpa [Array.val_to_slice] using hcoh.hint_coherent hnz) a)
  obtain rfl := Library.ok_inj (hslotted.symm.trans hres)
  obtain ⟨b, hb, hbp⟩ := LinkStationSend.ok_of_spec (LinkStationSend.broadcast_hop4_spec
    placesMem s s.ipv4_broadcasts.to_slice (LinkLayerState.array_as_ref_eq s.ipv4_broadcasts) addr)
  have hbf : b = false := Library.ok_inj (hb.symm.trans hbh)
  rcases hpost mac rfl with ⟨hbcast, _⟩ | ⟨hmc', _⟩ | ⟨m, hm, hma, hresm, _, _⟩
  · have htrue : b = true := hbp.mpr <| by
      rcases hbcast with h255 | ⟨a', ha', hcases⟩
      · left
        have h255' : a.val = [255#u8, 255#u8, 255#u8, 255#u8] := by
          have hl : a.val.length = 4 := a.property
          match hx : a.val with
          | [b0, b1, b2, b3] =>
            rw [hx] at h255; simp only [List.map_cons, List.map_nil, List.cons.injEq] at h255
            obtain ⟨h0, h1, h2, h3⟩ := h255
            have hof : ∀ x : U8, _root_.Link.ofWire x = 255 → x = 255#u8 := fun x hx0 =>
              UScalar.eq_of_val_eq (by simpa [_root_.Link.ofWire] using congrArg UInt8.toNat hx0)
            simp [hof _ h0, hof _ h1, hof _ h2, hof _ h3.1]
          | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => rw [hx] at hl; simp at hl
        have ha' : a = Std.Array.make 4#usize [255#u8, 255#u8, 255#u8, 255#u8] := (Std.Array.eq_iff _ _).mpr h255'
        rw [hna, ha']; decide
      · have hof_inj : Function.Injective _root_.Link.ofWire := fun _ _ hxy =>
          UScalar.eq_of_val_eq (congrArg UInt8.toNat hxy)
        obtain rfl : a = a' := (Std.Array.eq_iff a a').mpr (List.map_injective_iff.mpr hof_inj ha')
        rw [hna]; exact hcases
    rw [hbf] at htrue; cases htrue
  · rw [haeq] at hmc; exact hmc hmc'
  · have hm_mem : m ∈ s.neighbours.val := by simpa [Array.val_to_slice] using hm
    have he := hemp m hm_mem (hma.trans hna.symm)
    rw [hresm] at he; cases he

private theorem places_dest_v6_live_of_some {s : PLink}
    {a : Std.Array U8 16#usize} {mac : Std.Array U8 6#usize}
    (hd : Link.destination placesMem s (.V6 a) = ok (some mac))
    (hmc : a.val.getD 0 0#u8 ≠ 255#u8) :
    ∃ n ∈ s.nd.cache.val, n.address = core.num.U128.from_be_bytes a ∧
      n.failed = false ∧ n.entry.reach ≠ .Incomplete := by
  obtain ⟨_, hslotted⟩ := (LinkEffect.destination_effect placesMem s (.V6 a) (some mac)).mp hd
  unfold Link.destination_slot at hslotted
  obtain ⟨dis, _, hslotted⟩ := Library.bind_ok_inv hslotted
  cases dis with
  | true => rw [ite_eq_left rfl] at hslotted; cases (Library.ok_pair_inj hslotted).1
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at hslotted
    obtain ⟨b0, hb0, hb0v⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec a 0#usize (by simp [a.property]))
    rw [hb0, Std.bind_ok] at hslotted
    have hne255 : b0 ≠ 255#u8 := by
      rw [hb0v]; intro h255
      exact hmc (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [a.property]), Option.getD_some]; exact h255)
    rw [ite_eq_right hne255] at hslotted; simp only [lift, Std.bind_ok] at hslotted
    obtain ⟨om, hom, hslotted⟩ := Library.bind_ok_inv hslotted
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj hslotted
    unfold nd.Nd.resolved nd.Nd.entry at hom
    obtain ⟨oent, hoent, hom⟩ := Library.bind_ok_inv hom
    cases oent with
    | none => cases Library.ok_inj hom
    | some en =>
      obtain ⟨pl, hpl, hoent⟩ := Library.bind_ok_inv hoent
      change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache) _ = _ at hoent
      rw [LinkLayerState.array_as_ref_eq, Std.bind_ok] at hoent
      have hlen8 : Slice.len s.nd.cache.to_slice = 8#usize :=
        UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, Array.val_to_slice, s.nd.cache.property])
      rw [hlen8] at hoent
      by_cases hpl8 : pl = 8#usize
      · rw [ite_eq_left hpl8] at hoent; cases Library.ok_inj hoent
      · rw [ite_eq_right hpl8] at hoent
        obtain ⟨n, hn, hoent⟩ := Library.bind_ok_inv hoent
        obtain ⟨_, hget⟩ := places_slice_get_eq s.nd.cache hn
        obtain ⟨hle, hfound, _⟩ := Top.places_nd_place_spec hpl
        have hplt : pl.val < 8 := by have : pl.val ≠ 8 := fun h8 => hpl8 (UScalar.eq_of_val_eq h8); omega
        obtain ⟨_, hmap⟩ := hfound hplt
        rw [hget] at hmap
        cases hnf : n.failed with
        | true => rw [hnf, ite_eq_left rfl] at hoent; cases Library.ok_inj hoent
        | false =>
          rw [hnf, ite_eq_right Bool.false_ne_true] at hoent
          obtain rfl := Option.some.inj (Library.ok_inj hoent)
          have hnr : n.entry.reach ≠ .Incomplete := by
            intro hinc; dsimp only at hom; rw [hinc] at hom; simp at hom
          exact ⟨n, List.mem_of_getElem? hget, Option.some.inj hmap, hnf, hnr⟩

private theorem places_dest_v6_ne_of_owed {s : PLink}
    {a : Std.Array U8 16#usize} {mac : Std.Array U8 6#usize} {addr : U128}
    (hd : Link.destination placesMem s (.V6 a) = ok (some mac))
    (hmc : (core.num.U128.to_be_bytes addr).val.getD 0 0#u8 ≠ 255#u8)
    (hf : ∀ n ∈ s.nd.cache.val, n.address = addr → n.failed = true) :
    (core.num.U128.to_be_bytes addr).val ≠ a.val := by
  intro heq
  have haeq : core.num.U128.to_be_bytes addr = a := (Std.Array.eq_iff _ _).mpr heq
  have hna : addr = core.num.U128.from_be_bytes a := by rw [← haeq, AddressOctets.u128_from_to]
  obtain ⟨n, hn, hna', hnf, _⟩ := places_dest_v6_live_of_some hd (haeq ▸ hmc)
  have hft := hf n hn (hna'.trans hna.symm); rw [hnf] at hft; cases hft

theorem placesOwedUpInv_wrap {mode : NoSourceMode} {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {now : U64} {req : fictionet_interface_packets.Frame U32}
    {out out1 : Slice U8} {mac0 : Std.Array U8 6#usize}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hdest0 : Link.destination placesMem s req.next_hop = ok (some mac0))
    (hou : PlacesOwedUpInvWith mode p v s) (hguard : SendGuardOfMode mode v.ms s)
    (hwrap : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap placesMem s now req out = ok (s', out1)) :
    PlacesOwedUpInvWith mode p (v.went (p, octetsOf req.next_hop)) s' := by
  cases LinkEffect.wrap_to_run placesMem hwrap with
  | bare hip => rw [heth] at hip; cases hip
  | unknown _ hasked =>
    exfalso
    have hnone : Link.destination placesMem s req.next_hop = ok none := by
      cases LinkEffect.destination_for_send_to_run placesMem hasked with
      | kept hsl _ | remembered hsl _ _ =>
        exact (LinkEffect.destination_effect placesMem s req.next_hop none).mpr ⟨_, hsl⟩
    rw [hdest0] at hnone; cases Library.ok_inj hnone
  | @resolved mac next _ _ _ hasked hwrote =>
    have hdest : Link.destination placesMem s req.next_hop = ok (some mac) := by
      cases LinkEffect.destination_for_send_to_run placesMem hasked with
      | kept hsl _ | remembered hsl _ _ =>
        exact (LinkEffect.destination_effect placesMem s req.next_hop (some mac)).mpr ⟨_, hsl⟩
    have hfr_next := LinkEffect.destination_for_send_frame hasked
    have hkept_v4 : ∀ addr, Link.broadcast_hop4 placesMem s addr = ok false →
        ((core.num.U32.to_be_bytes addr).val.getD 0 0#u8).val / 16 ≠ 14 →
        (∀ n ∈ s.neighbours.val, n.address = addr → n.kept = .Empty) →
        (p, (core.num.U32.to_be_bytes addr).val) ≠ (p, octetsOf req.next_hop) := by
      intro addr hbh hmc hemp heq
      cases hnh : req.next_hop with
      | V4 a =>
        rw [hnh] at hdest heq
        exact places_dest_v4_ne_of_owed h heth hdest hbh hmc hemp (congrArg Prod.snd heq)
      | V6 a =>
        have h4 : (core.num.U32.to_be_bytes addr).val.length = 4 := (core.num.U32.to_be_bytes addr).property
        have h16 : a.val.length = 16 := a.property
        have h2 := congrArg Prod.snd heq; simp only [hnh, octetsOf] at h2; rw [h2] at h4; omega
    have hkept_v6 : ∀ addr, (core.num.U128.to_be_bytes addr).val.getD 0 0#u8 ≠ 255#u8 →
        (∀ n ∈ s.nd.cache.val, n.address = addr → n.failed = true) →
        (p, (core.num.U128.to_be_bytes addr).val) ≠ (p, octetsOf req.next_hop) := by
      intro addr hmc hf heq
      cases hnh : req.next_hop with
      | V4 a =>
        have h16 : (core.num.U128.to_be_bytes addr).val.length = 16 := (core.num.U128.to_be_bytes addr).property
        have h4 : a.val.length = 4 := a.property
        have h2 := congrArg Prod.snd heq; simp only [hnh, octetsOf] at h2; rw [h2] at h16; omega
      | V6 a =>
        rw [hnh] at hdest heq
        exact places_dest_v6_ne_of_owed hdest hmc hf (congrArg Prod.snd heq)
    cases LinkEffect.wrap_resolved_to_run placesMem hwrote with
    | bare hip => rw [hfr_next, heth] at hip; cases hip
    | @v4 a4 _ _ _ hhop _ _ =>
      intro k hk item hget
      rw [hfr_next] at hk hget
      have h1 := hou k hk item hget
      cases item with
      | Unreachable4 addr =>
        obtain ⟨⟨lk, hlk, hhopL, hleft, hlast⟩, hbh, hmc, hemp⟩ := h1
        refine ⟨⟨lk, List.mem_filter.mpr ⟨hlk, decide_eq_true (hhopL ▸ hkept_v4 addr hbh hmc hemp)⟩, hhopL, hleft, hlast⟩,
          by rw [hfr_next]; exact hbh, hmc, by rw [hfr_next]; exact hemp⟩
      | Unreachable addr =>
        obtain ⟨⟨lk, hlk, hhopL, hleft, hlast⟩, ha0, hmc, hf⟩ := h1
        refine ⟨⟨lk, List.mem_filter.mpr ⟨hlk, decide_eq_true (hhopL ▸ hkept_v6 addr hmc hf)⟩, hhopL, hleft, hlast⟩,
          ha0, hmc, by rw [hfr_next]; exact hf⟩
      | NoSource addr =>
        obtain ⟨hor, ha0, hmc⟩ := h1
        have hne_v4 : (p, (core.num.U128.to_be_bytes addr).val) ≠ (p, octetsOf req.next_hop) := by
          intro heq
          have h16 : (core.num.U128.to_be_bytes addr).val.length = 16 := (core.num.U128.to_be_bytes addr).property
          have h4 : a4.val.length = 4 := a4.property
          have h2 := congrArg Prod.snd heq
          simp only [hhop, octetsOf] at h2; rw [h2] at h16; omega
        refine ⟨hor.elim
          (fun himp => Or.inl fun hpkt => let ⟨lk, hlk, hhopL⟩ := himp hpkt
            ⟨lk, List.mem_filter.mpr ⟨hlk, decide_eq_true (hhopL ▸ hne_v4)⟩, hhopL⟩)
          (fun hr => Or.inr (by cases mode with | normal => rw [hfr_next]; exact hr | backed | snapshot _ => exact hr)),
          ha0, hmc⟩
      | Address _ | Parameters _ | GivenUp _ => trivial
    | @v6 a _ _ _ _ hhop hwrap6 _ _ =>
      have hdest6 : Link.destination placesMem s (.V6 a) = ok (some mac) := hhop ▸ hdest
      unfold Link.wrapping6 at hwrap6
      obtain ⟨sAdv, hadv, hwrap6⟩ := Library.bind_ok_inv hwrap6
      obtain ⟨_, _, hsend6⟩ := Library.bind_ok_inv hwrap6
      rw [LinkEffect.advance_eq] at hadv; obtain rfl := Library.ok_inj hadv
      have hNextInv : PlacesLinkInv next := Top.placesLinkInv_copy (s' := next) h.inv
        (by rw [hfr_next]) (by rw [hfr_next]) (by rw [hfr_next]) (by rw [hfr_next]) (by rw [hfr_next])
        (by rw [hfr_next]) (by rw [hfr_next]) (by rw [hfr_next]) (by rw [hfr_next]) (by rw [hfr_next])
        (by rw [hfr_next]) (by rw [hfr_next]) (by rw [hfr_next]) (by rw [hfr_next]) (by rw [hfr_next])
        (by rw [hfr_next]) (by rw [hfr_next]) (by rw [hfr_next]) (by rw [hfr_next])
      have hNextExt : Top.ExtraSettleInv next := by
        cases LinkEffect.destination_for_send_to_run placesMem hasked with
        | kept _ _ => exact h.extra
        | remembered _ _ hrem => exact Top.places_remember_neighbour_extra_inv h.extra hrem
      have hAdvInv := Effect.Interface.places_advance_inv hNextInv
        (LinkEffect.advance_eq placesMem next (Machines.callNow now))
      have hAdvExt := Top.places_advance_extra_inv hNextExt
        (LinkEffect.advance_eq placesMem next (Machines.callNow now))
      have hAdvEth : (LinkEffect.advancedLink next (Machines.callNow now)).medium = .Ethernet := by
        change next.medium = .Ethernet; rw [hfr_next]; exact heth
      have hk6 := places_sending6_preserves hAdvInv hAdvExt (by rw [hAdvEth]; simp)
        (by change ∀ n ∈ next.nd.cache.val, n.failed = true → n.entry.reach ≠ .Stale
            rw [hfr_next]; exact (h.coh heth).nd_failed_not_stale) hsend6
      intro k hk item hget
      rw [hk6.owed_up.1, hk6.owed_up.2.1] at hget; rw [hk6.owed_up.2.2] at hk
      change k < next.owed_up_len.val at hk
      change next.owed_up.val[(next.owed_up_start.val + k) % 32]? = some item at hget
      rw [hfr_next] at hk hget
      have h1 := hou k hk item hget
      cases item with
      | Unreachable4 addr =>
        obtain ⟨⟨lk, hlk, hhop, hleft, hlast⟩, hbh, hmc, hemp⟩ := h1
        refine ⟨⟨lk, List.mem_filter.mpr ⟨hlk, decide_eq_true (hhop ▸ hkept_v4 addr hbh hmc hemp)⟩, hhop, hleft, hlast⟩,
          by unfold Link.broadcast_hop4 Link.broadcast4 at hbh ⊢
             rw [hk6.v4.2.2.2.1, hk6.v4.2.2.2.2.1]; dsimp only [LinkEffect.advancedLink]
             rw [hfr_next]; exact hbh,
          hmc, by rw [hk6.v4.1]; change ∀ n ∈ next.neighbours.val, _; rw [hfr_next]; exact hemp⟩
      | Unreachable addr =>
        obtain ⟨⟨lk, hlk, hhop, hleft, hlast⟩, ha0, hmc, hf⟩ := h1
        refine ⟨⟨lk, List.mem_filter.mpr ⟨hlk, decide_eq_true (hhop ▸ hkept_v6 addr hmc hf)⟩, hhop, hleft, hlast⟩,
          ha0, hmc, fun n hn hna => ?_⟩
        rcases hk6.cache_step n hn (hna.symm ▸ ha0) with hmem | ⟨⟨old, hold, hoa, hof⟩, _⟩
        · change n ∈ next.nd.cache.val at hmem; rw [hfr_next] at hmem; exact hf n hmem hna
        · change old ∈ next.nd.cache.val at hold; rw [hfr_next] at hold
          have hft := hf old hold (hoa.trans hna); rw [hof] at hft; cases hft
      | NoSource addr =>
        obtain ⟨hor, ha0, hmc⟩ := h1
        refine ⟨?_, ha0, hmc⟩
        cases mode with
        | normal =>
          by_cases hsame : (core.num.U128.to_be_bytes addr).val = a.val
          · right
            have haeq : core.num.U128.to_be_bytes addr = a := (Std.Array.eq_iff _ _).mpr hsame
            have hna : addr = core.num.U128.from_be_bytes a := by rw [← haeq, AddressOctets.u128_from_to]
            obtain ⟨n0, hn0, hna0, hnf0, hnr0⟩ := places_dest_v6_live_of_some hdest6 (haeq ▸ hmc)
            have hn0_adv : n0 ∈ (LinkEffect.advancedLink next (Machines.callNow now)).nd.cache.val := by
              change n0 ∈ next.nd.cache.val; rw [hfr_next]; exact hn0
            obtain ⟨n', hn', ha', hf', hr'⟩ := hk6.live_pres n0 hn0_adv (hna0.symm ▸ hna ▸ ha0) hnf0 hnr0
            exact ⟨n', hn', ha'.trans (hna0.trans hna.symm), hf', hr'⟩
          · rcases hor with himp | ⟨n0, hn0, hna0, hnf0, hnr0⟩
            · left; intro hpkt
              obtain ⟨lk, hlk, hhopL⟩ := himp hpkt
              exact ⟨lk, List.mem_filter.mpr ⟨hlk, decide_eq_true (by
                rw [hhopL, hhop]; intro heq; exact hsame (congrArg Prod.snd heq))⟩, hhopL⟩
            · right
              have hn0_adv : n0 ∈ (LinkEffect.advancedLink next (Machines.callNow now)).nd.cache.val := by
                change n0 ∈ next.nd.cache.val; rw [hfr_next]; exact hn0
              obtain ⟨n', hn', ha', hf', hr'⟩ := hk6.live_pres n0 hn0_adv (hna0.symm ▸ ha0) hnf0 hnr0
              exact ⟨n', hn', ha'.trans hna0, hf', hr'⟩
        | backed | snapshot ks =>
          have hhf := (hguard.1 k hk addr hget).2
          have hne : (p, (core.num.U128.to_be_bytes addr).val) ≠ (p, octetsOf req.next_hop) := by
            rw [hhop]; intro heq; exact places_dest_v6_ne_of_owed hdest6 hmc hhf (congrArg Prod.snd heq)
          exact hor.elim
            (fun himp => Or.inl fun hpkt => let ⟨lk, hlk, hhopL⟩ := himp hpkt
              ⟨lk, List.mem_filter.mpr ⟨hlk, decide_eq_true (hhopL ▸ hne)⟩, hhopL⟩)
            Or.inr
      | Address _ | Parameters _ | GivenUp _ => trivial

/-! ## 2. Basic field and step preservation of `NoDueForgetNoSource` and `NoSourceNotInCache` -/

theorem instant_ms_add_5000_lt_u64_max (t : Instant) :
    t.micros.val.toNat / 1000 + 5000 < U64.max := by
  have hb := t.micros.hBounds; simp only [IScalarTy.numBits] at hb
  have hu : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  omega

theorem view_ms_add_5000_lt_u64_max {R : Type} (v : View R) : v.ms + 5000 < U64.max := by
  unfold View.ms msOf; have := instant_ms_add_5000_lt_u64_max v.now; omega

private theorem active_at_delay_gt {ms : Nat} {now dl : U64}
    (hle : ms ≤ now.val) (hlt : ms + 5000 < U64.max)
    (hact : discovery.active_at (core.num.U64.saturating_add now nd.DELAY_FIRST_PROBE_TIME_MS) = ok dl) :
    ms < dl.val := by
  have h5000 : nd.DELAY_FIRST_PROBE_TIME_MS.val = 5000 := by simp [nd.DELAY_FIRST_PROBE_TIME_MS]
  have hsat : (core.num.U64.saturating_add now nd.DELAY_FIRST_PROBE_TIME_MS).val = min (now.val + 5000) U64.max := by
    rw [Library.u64_saturating_add_val, h5000, Nat.min_comm]
  have hmax : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.rMax, U64.numBits, UScalarTy.numBits]
  unfold discovery.active_at at hact
  by_cases hne : core.num.U64.saturating_add now nd.DELAY_FIRST_PROBE_TIME_MS = core.num.U64.MAX
  · rw [ite_eq_left hne] at hact
    have hsub : (core.num.U64.MAX - 1#u64 : Result U64) = ok dl := hact
    have hv := Library.sub_val hsub
    have h1 : (1#u64 : U64).val = 1 := rfl
    omega
  · rw [ite_eq_right hne] at hact; obtain rfl := Library.ok_inj hact; omega

theorem assigned_source_eq_of_own {n1 n2 : Effect.Places.PNd}
    (ho : n1.own = n2.own) (hl : n1.own_len = n2.own_len) :
    nd.Nd.assigned_source placesMem n1 = nd.Nd.assigned_source placesMem n2 := by
  unfold nd.Nd.assigned_source nd.Nd.owned; rw [ho, hl]

theorem has_tentative_eq_of_own {n1 n2 : Effect.Places.PNd}
    (ho : n1.own = n2.own) (hl : n1.own_len = n2.own_len) :
    nd.Nd.has_tentative placesMem n1 = nd.Nd.has_tentative placesMem n2 := by
  unfold nd.Nd.has_tentative nd.Nd.owned; rw [ho, hl]

theorem noDueForgetNoSource_of_fields {ms : Nat} {s s' : PLink}
    (h : NoDueForgetNoSource ms s)
    (e1 : s'.owed_up = s.owed_up) (e2 : s'.owed_up_start = s.owed_up_start)
    (e3 : s'.owed_up_len = s.owed_up_len) (e4 : s'.nd.cache = s.nd.cache)
    (e5 : s'.nd.own = s.nd.own := by rfl) (e6 : s'.nd.own_len = s.nd.own_len := by rfl)
    (e7 : s'.nd.retrans_ms = s.nd.retrans_ms := by rfl) :
    NoDueForgetNoSource ms s' := fun k hk addr hg => by
  rw [e1, e2] at hg; rw [e3] at hk
  obtain ⟨ha0, hasrc, hdad, hc⟩ := h k hk addr hg
  exact ⟨ha0, (assigned_source_eq_of_own e5 e6).trans hasrc,
    by rw [e5, e6, e7]; exact hdad, by rw [e4]; exact hc⟩

theorem noSourceNotInCache_of_fields {s s' : PLink}
    (h : NoSourceNotInCache s)
    (e1 : s'.owed_up = s.owed_up) (e2 : s'.owed_up_start = s.owed_up_start)
    (e3 : s'.owed_up_len = s.owed_up_len) (e4 : s'.nd.cache = s.nd.cache) :
    NoSourceNotInCache s' := fun k hk addr hg => by
  rw [e1, e2] at hg; rw [e3] at hk; rw [e4]; exact h k hk addr hg

theorem sendGuardOfMode_of_fields {mode : NoSourceMode} {ms : Nat} {s s' : PLink}
    (h : SendGuardOfMode mode ms s)
    (e1 : s'.owed_up = s.owed_up) (e2 : s'.owed_up_start = s.owed_up_start)
    (e3 : s'.owed_up_len = s.owed_up_len) (e4 : s'.nd.cache = s.nd.cache)
    (e5 : s'.nd.own = s.nd.own) (e6 : s'.nd.own_len = s.nd.own_len)
    (e7 : s'.nd.retrans_ms = s.nd.retrans_ms := by rfl) :
    SendGuardOfMode mode ms s' := by
  cases mode with
  | normal => exact noDueForgetNoSource_of_fields h e1 e2 e3 e4 e5 e6 e7
  | backed | snapshot _ =>
    exact ⟨noSourceNotInCache_of_fields h.1 e1 e2 e3 e4, noDueForgetNoSource_of_fields h.2 e1 e2 e3 e4 e5 e6 e7⟩

theorem places_noDueForgetNoSource_header {ms : Nat} {s s' : PLink}
    {req : fictionet_interface_packets.Frame U32} {ans}
    (h : NoDueForgetNoSource ms s)
    (hrun : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header placesMem s req = ok (ans, s')) :
    NoDueForgetNoSource ms s' := by
  have hfr := LinkEffect.header_frame placesMem hrun
  exact noDueForgetNoSource_of_fields h (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])

theorem places_sendGuard_advance {mode : NoSourceMode} {ms : Nat} {s s' : PLink} {now : U64}
    (h : SendGuardOfMode mode ms s) (hrun : Link.advance placesMem s now = ok s') :
    SendGuardOfMode mode ms s' := by
  rw [LinkEffect.advance_eq] at hrun; obtain rfl := Library.ok_inj hrun; exact h

theorem places_sendGuard_deferred {mode : NoSourceMode} {ms : Nat} {s s' : PLink} {now : U64}
    (h : SendGuardOfMode mode ms s)
    (hrun : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred placesMem s now = ok s') :
    SendGuardOfMode mode ms s' := by
  rw [LinkEffect.deferred_eq] at hrun; obtain rfl := Library.ok_inj hrun; exact h

theorem places_sendGuard_unblocked {mode : NoSourceMode} {ms : Nat} {s s' : PLink}
    (h : SendGuardOfMode mode ms s)
    (hrun : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unblocked placesMem s = ok s') :
    SendGuardOfMode mode ms s' := by
  rw [LinkEffect.unblocked_eq] at hrun; obtain rfl := Library.ok_inj hrun; exact h

theorem places_sendGuard_header {mode : NoSourceMode} {ms : Nat} {s s' : PLink}
    {req : fictionet_interface_packets.Frame U32} {ans}
    (h : SendGuardOfMode mode ms s)
    (hrun : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header placesMem s req = ok (ans, s')) :
    SendGuardOfMode mode ms s' := by
  have hfr := LinkEffect.header_frame placesMem hrun
  exact sendGuardOfMode_of_fields h (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])

theorem places_noDueForgetNoSource_forget6 {ms : Nat} {s s' : PLink} {place : Usize}
    (h : NoDueForgetNoSource ms s) (hp : place.val < 8)
    (hrun : discovery.Link.forget6 placesMem s place = ok s') :
    NoDueForgetNoSource ms s' := by
  obtain ⟨hfr, hcache⟩ := places_forget6_cache_frame hp hrun
  intro k hk addr hg
  rw [show s'.owed_up = s.owed_up by rw [hfr], show s'.owed_up_start = s.owed_up_start by rw [hfr]] at hg
  rw [show s'.owed_up_len = s.owed_up_len by rw [hfr]] at hk
  obtain ⟨ha0, hasrc, hdad, hc⟩ := h k hk addr hg
  refine ⟨ha0, (assigned_source_eq_of_own (by rw [hfr]) (by rw [hfr])).trans hasrc,
    by rw [show s'.nd.own = s.nd.own by rw [hfr], show s'.nd.own_len = s.nd.own_len by rw [hfr],
      show s'.nd.retrans_ms = s.nd.retrans_ms by rw [hfr]]; exact hdad,
    fun n hn hna hnf hnr => ?_⟩
  rw [hcache] at hn
  rcases List.mem_or_eq_of_mem_set hn with hm | rfl
  · exact hc n hm hna hnf hnr
  · simp [LinkEffect.no_neighbour6_eq] at hnr

theorem places_noSourceNotInCache_forget6 {s s' : PLink} {place : Usize}
    (h : NoSourceNotInCache s) (hp : place.val < 8)
    (hrun : discovery.Link.forget6 placesMem s place = ok s') :
    NoSourceNotInCache s' := by
  obtain ⟨hfr, hcache⟩ := places_forget6_cache_frame hp hrun
  intro k hk addr hg
  rw [show s'.owed_up = s.owed_up by rw [hfr], show s'.owed_up_start = s.owed_up_start by rw [hfr]] at hg
  rw [show s'.owed_up_len = s.owed_up_len by rw [hfr]] at hk
  obtain ⟨ha0, hf⟩ := h k hk addr hg
  refine ⟨ha0, fun n hn hna => ?_⟩
  rw [hcache] at hn
  rcases List.mem_or_eq_of_mem_set hn with hm | rfl
  · exact hf n hm hna
  · simp [LinkEffect.no_neighbour6_eq] at hna; exact absurd hna.symm ha0

theorem places_noDueForgetNoSource_give_up_place {ms : Nat} {s s' : PLink}
    {evicted : nd.Neighbour6} {b : Bool}
    (hinv : PlacesLinkInv s) (h : NoDueForgetNoSource ms s)
    (hrun : discovery.Link.give_up_place placesMem s evicted = ok (b, s')) :
    NoDueForgetNoSource ms s' := by
  cases (LinkEffect.give_up_place_effect placesMem s evicted b s').mp hrun with
  | idle _ => exact h
  | resolving _ _ hcap hqu =>
    have hcap32 : _ = 32#usize := Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq s))
    have hkq := LinkEffect.queue_up_keeps_parts placesMem hqu
    obtain ⟨_, hpush⟩ := places_queue_up_push_item hinv.owed_up_start_lt hcap32 hqu
    intro k hk addr hg
    rcases hpush k hk (.NoSource addr) hg with ⟨hk0, hg0⟩ | ⟨_, _, hcontra⟩
    · obtain ⟨ha0, hasrc, hdad, hc⟩ := h k hk0 addr hg0
      exact ⟨ha0, (assigned_source_eq_of_own hkq.nd_own hkq.nd_own_len).trans hasrc,
        by rw [hkq.nd_own, hkq.nd_own_len, hkq.nd_retrans_ms]; exact hdad,
        by rw [hkq.nd_cache]; exact hc⟩
    · cases hcontra

theorem places_noSourceNotInCache_give_up_place {s s' : PLink}
    {evicted : nd.Neighbour6} {b : Bool}
    (hinv : PlacesLinkInv s) (h : NoSourceNotInCache s)
    (hrun : discovery.Link.give_up_place placesMem s evicted = ok (b, s')) :
    NoSourceNotInCache s' := by
  cases (LinkEffect.give_up_place_effect placesMem s evicted b s').mp hrun with
  | idle _ => exact h
  | resolving _ _ hcap hqu =>
    have hcap32 : _ = 32#usize := Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq s))
    have hkq := LinkEffect.queue_up_keeps_parts placesMem hqu
    obtain ⟨_, hpush⟩ := places_queue_up_push_item hinv.owed_up_start_lt hcap32 hqu
    intro k hk addr hg
    rcases hpush k hk (.NoSource addr) hg with ⟨hk0, hg0⟩ | ⟨_, _, hcontra⟩
    · obtain ⟨ha0, hf⟩ := h k hk0 addr hg0
      exact ⟨ha0, by rw [hkq .ndCache (by decide)]; exact hf⟩
    · cases hcontra

theorem places_noDueForgetNoSource_owe_up {ms : Nat} {s s' : PLink} {item : OwedUp} {b : Bool}
    (hinv : PlacesLinkInv s) (hnot : ∀ a, item ≠ .NoSource a) (h : NoDueForgetNoSource ms s)
    (howe : Link.owe_up placesMem s item = ok (b, s')) :
    NoDueForgetNoSource ms s' := by
  cases (LinkEffect.owe_up_effect placesMem s item b s').mp howe with
  | full _ => exact h
  | @queued cap place len ring ring' back hroom hcap hnext hread hwrite hcnt =>
    have hcap32 : cap = 32#usize := Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq s))
    subst hcap32
    have hlt32 : s.owed_up_len.val < 32 := by have h16 := hinv.upward_notices_eq; rw [h16] at hroom; scalar_tac
    obtain ⟨p0, hp0, hp0v⟩ := LinkLayerState.ring_at_spec s.owed_up_start s.owed_up_len 32#usize hinv.owed_up_start_lt hlt32
    have hpm : place.val = (s.owed_up_start.val + s.owed_up_len.val) % 32 := by rw [Library.ok_inj (hnext.symm.trans hp0), hp0v]; rfl
    have hplt : place.val < 32 := by omega
    have hring_val := places_array_update_val s.owed_up hplt hread hwrite
    intro k hk addr hg; dsimp only at hk hg; rw [hring_val] at hg
    by_cases hke : k = s.owed_up_len.val
    · subst hke; rw [← hpm, List.getElem?_set_self (by rw [s.owed_up.property]; exact hplt)] at hg
      exact absurd (Option.some.inj hg) (hnot addr)
    · have hne : (s.owed_up_start.val + k) % 32 ≠ place.val := by rw [hpm]; have : len.val = s.owed_up_len.val + 1 := hcnt; omega
      rw [List.getElem?_set_ne hne.symm] at hg
      exact h k (by have : len.val = s.owed_up_len.val + 1 := hcnt; omega) addr hg

theorem places_noSourceNotInCache_owe_up {s s' : PLink} {item : OwedUp} {b : Bool}
    (hinv : PlacesLinkInv s) (hnot : ∀ a, item ≠ .NoSource a) (h : NoSourceNotInCache s)
    (howe : Link.owe_up placesMem s item = ok (b, s')) :
    NoSourceNotInCache s' := by
  cases (LinkEffect.owe_up_effect placesMem s item b s').mp howe with
  | full _ => exact h
  | @queued cap place len ring ring' back hroom hcap hnext hread hwrite hcnt =>
    have hcap32 : cap = 32#usize := Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq s))
    subst hcap32
    have hlt32 : s.owed_up_len.val < 32 := by have h16 := hinv.upward_notices_eq; rw [h16] at hroom; scalar_tac
    obtain ⟨p0, hp0, hp0v⟩ := LinkLayerState.ring_at_spec s.owed_up_start s.owed_up_len 32#usize hinv.owed_up_start_lt hlt32
    have hpm : place.val = (s.owed_up_start.val + s.owed_up_len.val) % 32 := by rw [Library.ok_inj (hnext.symm.trans hp0), hp0v]; rfl
    have hplt : place.val < 32 := by omega
    have hring_val := places_array_update_val s.owed_up hplt hread hwrite
    intro k hk addr hg; dsimp only at hk hg; rw [hring_val] at hg
    by_cases hke : k = s.owed_up_len.val
    · subst hke; rw [← hpm, List.getElem?_set_self (by rw [s.owed_up.property]; exact hplt)] at hg
      exact absurd (Option.some.inj hg) (hnot addr)
    · have hne : (s.owed_up_start.val + k) % 32 ≠ place.val := by rw [hpm]; have : len.val = s.owed_up_len.val + 1 := hcnt; omega
      rw [List.getElem?_set_ne hne.symm] at hg
      exact h k (by have : len.val = s.owed_up_len.val + 1 := hcnt; omega) addr hg

theorem places_noDueForgetNoSource_wrap {ms : Nat} {s s' : PLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32} {out out1 : Slice U8}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s)
    (hndns : s.medium = .Ethernet → ∀ n ∈ s.nd.cache.val, n.failed = true → n.entry.reach ≠ .Stale)
    (h : NoDueForgetNoSource ms s) (hms : now.val = ms) (hms_lt : ms + 5000 < U64.max)
    (hwrap : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap placesMem s now req out = ok (s', out1)) :
    NoDueForgetNoSource ms s' := by
  rcases places_wrap_sending6_cases hinv hextra hndns hwrap with hfr | ⟨next, a, hfr_next, _, hk6⟩
  · exact noDueForgetNoSource_of_fields h (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
      (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
  · have hnext : NoDueForgetNoSource ms next :=
      noDueForgetNoSource_of_fields h (by rw [hfr_next]) (by rw [hfr_next]) (by rw [hfr_next])
        (by rw [hfr_next]) (by rw [hfr_next]) (by rw [hfr_next]) (by rw [hfr_next])
    have hcall_eq : (Machines.callNow now).val = ms := by
      unfold Machines.callNow; rw [ite_eq_left (by omega)]; exact hms
    intro k hk addr hg
    rw [hk6.owed_up.1, hk6.owed_up.2.1] at hg; rw [hk6.owed_up.2.2] at hk
    obtain ⟨ha0, hasrc, hdad, hc⟩ := hnext k hk addr hg
    refine ⟨ha0, (assigned_source_eq_of_own hk6.cfg.2.2.2.2.1 hk6.cfg.2.2.2.2.2).trans hasrc,
      by rw [hk6.cfg.2.2.2.2.1, hk6.cfg.2.2.2.2.2, hk6.own_cfg.2.2.2.1]; exact hdad,
      fun n hn hna hnf hnr => ?_⟩
    rcases hk6.cache_step n hn (hna.symm ▸ ha0) with hmem | ⟨_, _, hwn, hst | ⟨hd, _⟩⟩
    · exact hc n hmem hna hnf hnr
    · exact ⟨hwn, by rw [hst]; simp, fun hd => by rw [hst] at hd; cases hd⟩
    · refine ⟨hwn, by rw [hd]; simp, fun _ => ?_⟩
      rcases hk6.delay_dl n hn (hna.symm ▸ ha0) hd with hmem | hact
      · exact (hc n hmem hna hnf hnr).2.2 hd
      · have hadv_ge : ms ≤ (LinkEffect.advancedLink next (Machines.callNow now)).now.val := by
          change ms ≤ (LinkEffect.advancedNow next.now (Machines.callNow now)).val
          rw [LinkEffect.advancedNow_val]; omega
        exact active_at_delay_gt hadv_ge hms_lt hact

theorem places_noSourceNotInCache_wrap {s s' : PLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32} {out out1 : Slice U8}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s)
    (hndns : s.medium = .Ethernet → ∀ n ∈ s.nd.cache.val, n.failed = true → n.entry.reach ≠ .Stale)
    (h : NoSourceNotInCache s)
    (hwrap : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap placesMem s now req out = ok (s', out1)) :
    NoSourceNotInCache s' := by
  rcases places_wrap_sending6_cases hinv hextra hndns hwrap with hfr | ⟨next, _, hfr_next, _, hk6⟩
  · exact noSourceNotInCache_of_fields h (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
  · have hnext : NoSourceNotInCache next :=
      noSourceNotInCache_of_fields h (by rw [hfr_next]) (by rw [hfr_next]) (by rw [hfr_next]) (by rw [hfr_next])
    intro k hk addr hg
    rw [hk6.owed_up.1, hk6.owed_up.2.1] at hg; rw [hk6.owed_up.2.2] at hk
    obtain ⟨ha0, hf⟩ := hnext k hk addr hg
    refine ⟨ha0, fun n hn hna => ?_⟩
    rcases hk6.cache_step n hn (hna.symm ▸ ha0) with hmem | ⟨⟨old, hold, hoa, hof⟩, _⟩
    · exact hf n hmem hna
    · have hft := hf old hold (hoa.trans hna); rw [hof] at hft; cases hft

theorem places_sendGuard_wrap {mode : NoSourceMode} {ms : Nat} {s s' : PLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32} {out out1 : Slice U8}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s)
    (hndns : s.medium = .Ethernet → ∀ n ∈ s.nd.cache.val, n.failed = true → n.entry.reach ≠ .Stale)
    (h : SendGuardOfMode mode ms s) (hms : now.val = ms) (hms_lt : ms + 5000 < U64.max)
    (hwrap : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap placesMem s now req out = ok (s', out1)) :
    SendGuardOfMode mode ms s' := by
  cases mode with
  | normal => exact places_noDueForgetNoSource_wrap hinv hextra hndns h hms hms_lt hwrap
  | backed | snapshot _ =>
    exact ⟨places_noSourceNotInCache_wrap hinv hextra hndns h.1 hwrap,
      places_noDueForgetNoSource_wrap hinv hextra hndns h.2 hms hms_lt hwrap⟩

/-! ## 3. `fail_resolution6`, `apply6`, `timers`, `fail_due_arp`, `prepare`, `emit`, `want` -/

theorem places_noDueForgetNoSource_fail_resolution6 {ms : Nat} {s s' : PLink} {now : U64} {address : U128}
    (hinv : PlacesLinkInv s) (h : NoDueForgetNoSource ms s)
    (hrun : discovery.Link.fail_resolution6 placesMem s now address = ok s') :
    NoDueForgetNoSource ms s' := by
  unfold discovery.Link.fail_resolution6 at hrun
  obtain ⟨at_, _, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨cap, hcap, hrun⟩ := Library.bind_ok_inv hrun
  have hcap32 : cap = 32#usize := Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq s))
  subst hcap32
  obtain ⟨⟨b, s1⟩, hqu, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hrun; obtain rfl := Library.ok_inj hrun
    cases (LinkEffect.queue_up_effect placesMem s _ 32#usize false s1).mp hqu with | full => exact h
  | true =>
    simp only [↓reduceIte] at hrun
    obtain ⟨s2, hdrop, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨clen, hclen, hrun⟩ := Library.bind_ok_inv hrun
    rw [Effect.Interface.places_cache_len_eq] at hclen; obtain rfl := Library.ok_inj hclen
    obtain ⟨s3, hs3, hpass⟩ := Library.bind_ok_inv hrun
    have hkq := LinkEffect.queue_up_keeps_parts placesMem hqu
    have hinv1 := Effect.Interface.places_queue_up_inv hinv (by decide) hqu
    have hkdrop := LinkEffect.drop_owed_na_to_keeps_parts placesMem hdrop
    obtain ⟨_, hpush⟩ := places_queue_up_push_item hinv.owed_up_start_lt rfl hqu
    have hinv2 : PlacesLinkInv s2 := (Top.places_drop_owed_na_to_inv hinv1 hdrop).1
    have hs2 : NoDueForgetNoSource ms s2 := fun k hk addr hg => by
      rw [hkdrop.owed_up, hkdrop.owed_up_start] at hg; rw [hkdrop.owed_up_len] at hk
      rcases hpush k hk (.NoSource addr) hg with ⟨hk0, hg0⟩ | ⟨_, _, hc0⟩
      · obtain ⟨ha0, hasrc, hdad, hc⟩ := h k hk0 addr hg0
        exact ⟨ha0, (assigned_source_eq_of_own (hkdrop.nd_own.trans hkq.nd_own)
            (hkdrop.nd_own_len.trans hkq.nd_own_len)).trans hasrc,
          by rw [hkdrop.nd_own, hkq.nd_own, hkdrop.nd_own_len, hkq.nd_own_len,
            hkdrop.nd_retrans_ms, hkq.nd_retrans_ms]; exact hdad,
          by rw [hkdrop.nd_cache, hkq.nd_cache]; exact hc⟩
      · cases hc0
    have hs3_ok : NoDueForgetNoSource ms s3 ∧ PlacesLinkInv s3 := by
      by_cases hlt : at_ < 8#usize
      · rw [ite_eq_left hlt] at hs3
        obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3; obtain ⟨dl, _, hs3⟩ := Library.bind_ok_inv hs3
        obtain ⟨⟨_, _⟩, hmut, hs3⟩ := Library.bind_ok_inv hs3
        change Array.Insts.CoreConvertAsMutSlice.as_mut s2.nd.cache = ok (_, _) at hmut
        rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
        simp only [Std.uncurry_apply_pair] at hs3
        obtain ⟨⟨row, put⟩, himut, hs3⟩ := Library.bind_ok_inv hs3; simp only [Std.uncurry_apply_pair] at hs3
        obtain ⟨_, _, hback⟩ := places_slice_index_mut_set s2.nd.cache himut { row with deadline := dl, failed := true }
        have hks := LinkEffect.schedule_keeps_parts placesMem hs3
        have hinv3 : PlacesLinkInv s3 := Top.placesLinkInv_copy (s' := s3) hinv2
          hks.device_mtu hks.unreachable_ms hks.addresses_len hks.broadcasts_capacity hks.broadcasts_len
          hks.neighbours_used hks.owed_start hks.owed_len hks.owed_up_start hks.owed_up_len
          hks.upward_notices hks.nd_own_len hks.nd_router_next hks.nd_dest_next
          hks.nd_retrans_ms hks.nd_routers hks.nd_router_told hks.nd_random hks.nd_nonces
        refine ⟨fun k hk addr hg => ?_, hinv3⟩
        rw [hks.owed_up, hks.owed_up_start] at hg; rw [hks.owed_up_len] at hk
        obtain ⟨ha0, hasrc, hdad, hc⟩ := hs2 k hk addr hg
        refine ⟨ha0, (assigned_source_eq_of_own hks.nd_own hks.nd_own_len).trans hasrc,
          by rw [hks.nd_own, hks.nd_own_len, hks.nd_retrans_ms]; exact hdad,
          fun n hn hna hnf hnr => ?_⟩
        rw [hks.nd_cache, hback] at hn
        rcases List.mem_or_eq_of_mem_set hn with hm | rfl
        · exact hc n hm hna hnf hnr
        · cases hnf
      · rw [ite_eq_right hlt] at hs3; obtain rfl := Library.ok_inj hs3; exact ⟨hs2, hinv2⟩
    obtain rfl := Library.ok_inj (hpass.symm.trans (Top.places_pass_router_eq_self s3 address hs3_ok.2))
    exact hs3_ok.1

theorem places_noSourceNotInCache_fail_resolution6 {s s' : PLink} {now : U64} {address : U128}
    (hinv : PlacesLinkInv s) (h : NoSourceNotInCache s)
    (hrun : discovery.Link.fail_resolution6 placesMem s now address = ok s') :
    NoSourceNotInCache s' := by
  unfold discovery.Link.fail_resolution6 at hrun
  obtain ⟨at_, _, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨cap, hcap, hrun⟩ := Library.bind_ok_inv hrun
  have hcap32 : cap = 32#usize := Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq s))
  subst hcap32
  obtain ⟨⟨b, s1⟩, hqu, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hrun; obtain rfl := Library.ok_inj hrun
    cases (LinkEffect.queue_up_effect placesMem s _ 32#usize false s1).mp hqu with | full => exact h
  | true =>
    simp only [↓reduceIte] at hrun
    obtain ⟨s2, hdrop, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨clen, hclen, hrun⟩ := Library.bind_ok_inv hrun
    rw [Effect.Interface.places_cache_len_eq] at hclen; obtain rfl := Library.ok_inj hclen
    obtain ⟨s3, hs3, hpass⟩ := Library.bind_ok_inv hrun
    have hkq := LinkEffect.queue_up_keeps_parts placesMem hqu
    have hinv1 := Effect.Interface.places_queue_up_inv hinv (by decide) hqu
    have hkdrop := LinkEffect.drop_owed_na_to_keeps_parts placesMem hdrop
    obtain ⟨_, hpush⟩ := places_queue_up_push_item hinv.owed_up_start_lt rfl hqu
    have hinv2 : PlacesLinkInv s2 := (Top.places_drop_owed_na_to_inv hinv1 hdrop).1
    have hs2 : NoSourceNotInCache s2 := fun k hk addr hg => by
      rw [hkdrop.owed_up, hkdrop.owed_up_start] at hg; rw [hkdrop.owed_up_len] at hk
      rcases hpush k hk (.NoSource addr) hg with ⟨hk0, hg0⟩ | ⟨_, _, hc0⟩
      · obtain ⟨ha0, hf⟩ := h k hk0 addr hg0
        exact ⟨ha0, by rw [hkdrop.nd_cache, hkq .ndCache (by decide)]; exact hf⟩
      · cases hc0
    have hs3_ok : NoSourceNotInCache s3 ∧ PlacesLinkInv s3 := by
      by_cases hlt : at_ < 8#usize
      · rw [ite_eq_left hlt] at hs3
        obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3; obtain ⟨dl, _, hs3⟩ := Library.bind_ok_inv hs3
        obtain ⟨⟨_, _⟩, hmut, hs3⟩ := Library.bind_ok_inv hs3
        change Array.Insts.CoreConvertAsMutSlice.as_mut s2.nd.cache = ok (_, _) at hmut
        rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
        simp only [Std.uncurry_apply_pair] at hs3
        obtain ⟨⟨row, put⟩, himut, hs3⟩ := Library.bind_ok_inv hs3; simp only [Std.uncurry_apply_pair] at hs3
        obtain ⟨_, _, hback⟩ := places_slice_index_mut_set s2.nd.cache himut { row with deadline := dl, failed := true }
        have hks := LinkEffect.schedule_keeps_parts placesMem hs3
        have hinv3 : PlacesLinkInv s3 := Top.placesLinkInv_copy (s' := s3) hinv2
          hks.device_mtu hks.unreachable_ms hks.addresses_len hks.broadcasts_capacity hks.broadcasts_len
          hks.neighbours_used hks.owed_start hks.owed_len hks.owed_up_start hks.owed_up_len
          hks.upward_notices hks.nd_own_len hks.nd_router_next hks.nd_dest_next
          hks.nd_retrans_ms hks.nd_routers hks.nd_router_told hks.nd_random hks.nd_nonces
        refine ⟨fun k hk addr hg => ?_, hinv3⟩
        rw [hks.owed_up, hks.owed_up_start] at hg; rw [hks.owed_up_len] at hk
        obtain ⟨ha0, hf⟩ := hs2 k hk addr hg
        refine ⟨ha0, fun n hn hna => ?_⟩
        rw [hks.nd_cache, hback] at hn
        rcases List.mem_or_eq_of_mem_set hn with hm | rfl
        · exact hf n hm hna
        · rfl
      · rw [ite_eq_right hlt] at hs3; obtain rfl := Library.ok_inj hs3; exact ⟨hs2, hinv2⟩
    obtain rfl := Library.ok_inj (hpass.symm.trans (Top.places_pass_router_eq_self s3 address hs3_ok.2))
    exact hs3_ok.1

theorem places_noDueForgetNoSource_apply6 {ms : Nat} {s s' : PLink} {now : U64} {address : U128}
    {after : Option nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (hinv : PlacesLinkInv s) (h : NoDueForgetNoSource ms s)
    (hupd_hyp : ∀ en, after = some en →
      en.reach ≠ .Incomplete →
      (∃ k < s.owed_up_len.val, s.owed_up.val[(s.owed_up_start.val + k) % 32]? = some (.NoSource address)) →
      actions.solicit = .Nothing ∧ en.reach ≠ .Probe ∧
      (en.reach = .Delay → now.val = ms ∧ ms + 5000 < U64.max))
    (hrun : discovery.Link.apply6 placesMem s now address after actions confirmed = ok s') :
    NoDueForgetNoSource ms s' := by
  have hrouters : ∀ {r1 : PLink}, LinkEffect.Apply6Routers placesMem s address actions.routers r1 →
      PlacesLinkInv r1 ∧ NoDueForgetNoSource ms r1 ∧
      r1.owed_up = s.owed_up ∧ r1.owed_up_start = s.owed_up_start ∧ r1.owed_up_len = s.owed_up_len ∧ r1.nd.cache = s.nd.cache := by
    intro r1 hr
    cases hr with
    | keep => exact ⟨hinv, h, rfl, rfl, rfl, rfl⟩
    | remove _ hrem =>
      obtain ⟨hi1, hfr⟩ := places_remove_router_frame hinv hrem
      exact ⟨hi1, noDueForgetNoSource_of_fields h (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]),
        by rw [hfr], by rw [hfr], by rw [hfr], by rw [hfr]⟩
  cases (LinkEffect.apply6_effect placesMem s now address after actions confirmed s').mp hrun with
  | unreachable hrt _ hfail =>
    obtain ⟨hi1, h1, _⟩ := hrouters hrt
    exact places_noDueForgetNoSource_fail_resolution6 hi1 h1 hfail
  | @kept s1 pl len hsettle hrest =>
    obtain ⟨hi1, h1, how1, host1, holen1, hc1⟩ := hrouters hsettle.routers
    have hlen8 : len = 8#usize := Library.ok_inj (hsettle.size.symm.trans (Effect.Interface.places_cache_len_eq s1.nd))
    subst hlen8
    have hplace : ∀ {fresh : Bool} {slot : Usize} {sl : Slice nd.Neighbour6} {en : nd.Entry}
        {before : nd.Neighbour6} {s2 : PLink} {same : Bool} {since deadline : U64} {sent : U8} {spacedFrom : When},
        after = some en → (fresh = false → slot = pl ∧ pl ≠ 8#usize) →
        LinkEffect.Apply6Place placesMem s1 now address en actions confirmed fresh slot sl before s2 same since deadline sent spacedFrom s' →
        NoDueForgetNoSource ms s' := by
      intro fresh slot sl en before s2 same since deadline sent spacedFrom haeq hnf_slot hpl
      have h2 : NoDueForgetNoSource ms s2 := by
        cases hpl.evict with
        | keep _ => exact h1
        | note _ _ hgive hnote =>
          have hg1 := places_noDueForgetNoSource_give_up_place hi1 h1 hgive
          unfold discovery.Link.note_ns_evicted at hnote
          obtain ⟨_, _, hnote⟩ := Library.bind_ok_inv hnote; obtain rfl := Library.ok_inj hnote
          exact noDueForgetNoSource_of_fields hg1 rfl rfl rfl rfl rfl rfl
      have hsr := hpl.slice
      change Array.Insts.CoreConvertAsRefSlice.as_ref s1.nd.cache = ok sl at hsr
      rw [LinkLayerState.array_as_ref_eq] at hsr; obtain rfl := Library.ok_inj hsr
      obtain ⟨hslt', hget_bef⟩ := places_slice_get_eq s1.nd.cache hpl.row
      have hslt : slot.val < 8 := by rw [s1.nd.cache.property] at hslt'; exact hslt'
      obtain ⟨_, _, _, hmut, hupd, hkfin, _⟩ := LinkEffect.finish_apply6_writes placesMem hpl.finish
      change Array.Insts.CoreConvertAsMutSlice.as_mut s2.nd.cache = ok (_, _) at hmut
      rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
      obtain ⟨wr', hwr', hwr'v⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec s2.nd.cache.to_slice slot _ (by simp [Slice.length, Array.val_to_slice, s2.nd.cache.property]; exact hslt))
      obtain rfl := Library.ok_inj (hupd.symm.trans hwr')
      intro k hk addr hg
      rw [hkfin.owed_up, hkfin.owed_up_start] at hg; rw [hkfin.owed_up_len] at hk
      obtain ⟨ha0, hasrc, hdad, hc⟩ := h2 k hk addr hg
      refine ⟨ha0, (assigned_source_eq_of_own hkfin.nd_own hkfin.nd_own_len).trans hasrc,
        by rw [hkfin.nd_own, hkfin.nd_own_len, hkfin.nd_retrans_ms]; exact hdad,
        fun n hn hna hnf hnr => ?_⟩
      rw [hkfin.nd_cache] at hn; dsimp only at hn
      rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hwr'v, Slice.set_val_eq, List.length_set]; simp [Array.val_to_slice, s2.nd.cache.property]),
        hwr'v, Slice.set_val_eq, Array.val_to_slice] at hn
      rcases List.mem_or_eq_of_mem_set hn with hm | rfl
      · exact hc n hm hna hnf hnr
      · dsimp only at hna hnf hnr
        subst hna
        have hmem_s : ∃ k0 < s.owed_up_len.val, s.owed_up.val[(s.owed_up_start.val + k0) % 32]? = some (.NoSource address) := by
          cases hpl.evict with
          | keep _ => exact ⟨k, holen1 ▸ hk, by rw [← how1, ← host1]; exact hg⟩
          | note _ _ hgive hnote =>
            unfold discovery.Link.note_ns_evicted at hnote
            obtain ⟨_, _, hnote⟩ := Library.bind_ok_inv hnote; obtain rfl := Library.ok_inj hnote
            cases (LinkEffect.give_up_place_effect placesMem s1 _ true _).mp hgive with
            | idle _ => exact ⟨k, holen1 ▸ hk, by rw [← how1, ← host1]; exact hg⟩
            | resolving _ _ hcap hqu =>
              have hcap32 : _ = 32#usize := Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq s1))
              obtain ⟨_, hpush⟩ := places_queue_up_push_item hi1.owed_up_start_lt hcap32 hqu
              rcases hpush k hk (.NoSource address) hg with ⟨hk0, hg0⟩ | ⟨_, _, hc0⟩
              · exact ⟨k, holen1 ▸ hk0, by rw [← how1, ← host1]; exact hg0⟩
              · cases hc0
        obtain ⟨hsol, hnp, hdl_new⟩ := hupd_hyp en haeq hnr hmem_s
        have hnot_moved : LinkEffect.apply6Moved fresh before same = false →
            before.want_ns = .Nothing ∧ (en.reach = .Delay → ms < before.deadline.val) := by
          intro hm_f
          have hfr_f : fresh = false := by cases fresh <;> simp [LinkEffect.apply6Moved] at hm_f ⊢
          have hbf_f : before.failed = false := by cases hbf : before.failed <;> simp [LinkEffect.apply6Moved, hfr_f, hbf] at hm_f ⊢
          have hsm_t : same = true := by cases same <;> simp [LinkEffect.apply6Moved, hfr_f, hbf_f] at hm_f ⊢
          have hrc_eq : before.entry.reach = en.reach := by
            have hsr := hpl.sameReach; rw [hsm_t] at hsr
            cases h1 : before.entry.reach <;> cases h2 : en.reach <;> rw [h1, h2] at hsr <;>
              simp [discovery.same_reach] at hsr
          obtain ⟨hslot_pl, hpl_ne⟩ := hnf_slot hfr_f
          subst hslot_pl
          obtain ⟨_, hfound, _⟩ := Top.places_nd_place_spec hsettle.place
          obtain ⟨_, hmap⟩ := hfound hslt
          rw [hget_bef] at hmap
          have hbef_addr : before.address = address := Option.some.inj hmap
          obtain ⟨k0, hk0, hg0⟩ := hmem_s
          have hbef := (h k0 hk0 address hg0).2.2.2 before (hc1 ▸ List.mem_of_getElem? hget_bef) hbef_addr hbf_f (hrc_eq ▸ hnr)
          exact ⟨hbef.1, fun hdel => hbef.2.2 (hrc_eq.trans hdel)⟩
        refine ⟨?_, hnp, fun hdel => ?_⟩
        · cases hmv : LinkEffect.apply6Moved fresh before same with
          | true => simp [LinkEffect.apply6WantNs, LinkEffect.apply6Solicits, hsol]
          | false => simp [LinkEffect.apply6WantNs, LinkEffect.apply6Solicits, hsol, (hnot_moved hmv).1]
        · cases hpl.stamp with
          | stamp _ htim =>
            cases htim with
            | delay _ hact =>
              obtain ⟨hnow_eq, h5000⟩ := hdl_new hdel
              exact active_at_delay_gt (by omega) h5000 hact
            | incomplete h | reachable h _ | stale h | probe h => rw [hdel] at h; cases h
          | keep hkept =>
            have hm_f : LinkEffect.apply6Moved fresh before same = false := by
              cases hmv : LinkEffect.apply6Moved fresh before same with
              | false => rfl
              | true => rw [hmv] at hkept; simp [LinkEffect.apply6Restamp] at hkept
            exact (hnot_moved hm_f).2 hdel
    cases hrest with
    | absent _ | full _ _ _ => exact h1
    | evictRefused _ _ _ _ _ _ _ _ hgive => exact places_noDueForgetNoSource_give_up_place hi1 h1 hgive
    | forget hfound hforg => exact places_noDueForgetNoSource_forget6 h1 hfound.1 hforg
    | fresh _ _ _ _ hpl => exact hplace rfl (fun hf => by cases hf) hpl
    | update hfound hpl => exact hplace rfl (fun _ => ⟨rfl, hfound⟩) hpl

theorem places_noSourceNotInCache_apply6 {s s' : PLink} {now : U64} {address : U128}
    {after : Option nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (hinv : PlacesLinkInv s) (h : NoSourceNotInCache s)
    (hnot : ∀ en, after = some en → ∀ k < s.owed_up_len.val,
      s.owed_up.val[(s.owed_up_start.val + k) % 32]? ≠ some (.NoSource address))
    (hrun : discovery.Link.apply6 placesMem s now address after actions confirmed = ok s') :
    NoSourceNotInCache s' := by
  have hrouters : ∀ {r1 : PLink}, LinkEffect.Apply6Routers placesMem s address actions.routers r1 →
      PlacesLinkInv r1 ∧ NoSourceNotInCache r1 ∧
      r1.owed_up = s.owed_up ∧ r1.owed_up_start = s.owed_up_start ∧ r1.owed_up_len = s.owed_up_len := by
    intro r1 hr
    cases hr with
    | keep => exact ⟨hinv, h, rfl, rfl, rfl⟩
    | remove _ hrem =>
      obtain ⟨hi1, hfr⟩ := places_remove_router_frame hinv hrem
      exact ⟨hi1, noSourceNotInCache_of_fields h (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]),
        by rw [hfr], by rw [hfr], by rw [hfr]⟩
  cases (LinkEffect.apply6_effect placesMem s now address after actions confirmed s').mp hrun with
  | unreachable hrt _ hfail =>
    obtain ⟨hi1, h1, _⟩ := hrouters hrt
    exact places_noSourceNotInCache_fail_resolution6 hi1 h1 hfail
  | @kept s1 pl len hsettle hrest =>
    obtain ⟨hi1, h1, how1, host1, holen1⟩ := hrouters hsettle.routers
    have hlen8 : len = 8#usize := Library.ok_inj (hsettle.size.symm.trans (Effect.Interface.places_cache_len_eq s1.nd))
    subst hlen8
    have hplace : ∀ {fresh : Bool} {slot : Usize} {sl : Slice nd.Neighbour6} {en : nd.Entry}
        {before : nd.Neighbour6} {s2 : PLink} {same : Bool} {since deadline : U64} {sent : U8} {spacedFrom : When},
        after = some en →
        LinkEffect.Apply6Place placesMem s1 now address en actions confirmed fresh slot sl before s2 same since deadline sent spacedFrom s' →
        NoSourceNotInCache s' := by
      intro fresh slot sl en before s2 same since deadline sent spacedFrom haeq hpl
      have h2 : NoSourceNotInCache s2 := by
        cases hpl.evict with
        | keep _ => exact h1
        | note _ _ hgive hnote =>
          have hg1 := places_noSourceNotInCache_give_up_place hi1 h1 hgive
          unfold discovery.Link.note_ns_evicted at hnote
          obtain ⟨_, _, hnote⟩ := Library.bind_ok_inv hnote; obtain rfl := Library.ok_inj hnote
          exact noSourceNotInCache_of_fields hg1 rfl rfl rfl rfl
      have hsr := hpl.slice
      change Array.Insts.CoreConvertAsRefSlice.as_ref s1.nd.cache = ok sl at hsr
      rw [LinkLayerState.array_as_ref_eq] at hsr; obtain rfl := Library.ok_inj hsr
      obtain ⟨hslt', _⟩ := places_slice_get_eq s1.nd.cache hpl.row
      have hslt : slot.val < 8 := by rw [s1.nd.cache.property] at hslt'; exact hslt'
      obtain ⟨_, _, _, hmut, hupd, hkfin, _⟩ := LinkEffect.finish_apply6_writes placesMem hpl.finish
      change Array.Insts.CoreConvertAsMutSlice.as_mut s2.nd.cache = ok (_, _) at hmut
      rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
      obtain ⟨wr', hwr', hwr'v⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec s2.nd.cache.to_slice slot _ (by simp [Slice.length, Array.val_to_slice, s2.nd.cache.property]; exact hslt))
      obtain rfl := Library.ok_inj (hupd.symm.trans hwr')
      intro k hk addr hg
      rw [hkfin.owed_up, hkfin.owed_up_start] at hg; rw [hkfin.owed_up_len] at hk
      obtain ⟨ha0, hf⟩ := h2 k hk addr hg
      have hne : addr ≠ address := by
        intro heq; subst heq
        cases hpl.evict with
        | keep _ => exact hnot en haeq k (holen1 ▸ hk) (by rw [← how1, ← host1]; exact hg)
        | note _ _ hgive hnote =>
          unfold discovery.Link.note_ns_evicted at hnote
          obtain ⟨_, _, hnote⟩ := Library.bind_ok_inv hnote; obtain rfl := Library.ok_inj hnote
          cases (LinkEffect.give_up_place_effect placesMem s1 _ true _).mp hgive with
          | idle _ => exact hnot en haeq k (holen1 ▸ hk) (by rw [← how1, ← host1]; exact hg)
          | resolving _ _ hcap hqu =>
            have hcap32 : _ = 32#usize := Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq s1))
            obtain ⟨_, hpush⟩ := places_queue_up_push_item hi1.owed_up_start_lt hcap32 hqu
            rcases hpush k hk (.NoSource addr) hg with ⟨hk0, hg0⟩ | ⟨_, _, hc0⟩
            · exact hnot en haeq k (holen1 ▸ hk0) (by rw [← how1, ← host1]; exact hg0)
            · cases hc0
      refine ⟨ha0, fun n hn hna => ?_⟩
      rw [hkfin.nd_cache] at hn; dsimp only at hn
      rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hwr'v, Slice.set_val_eq, List.length_set]; simp [Array.val_to_slice, s2.nd.cache.property]),
        hwr'v, Slice.set_val_eq, Array.val_to_slice] at hn
      rcases List.mem_or_eq_of_mem_set hn with hm | rfl
      · exact hf n hm hna
      · exact absurd hna.symm hne
    cases hrest with
    | absent _ | full _ _ _ => exact h1
    | evictRefused _ _ _ _ _ _ _ _ hgive => exact places_noSourceNotInCache_give_up_place hi1 h1 hgive
    | forget hfound hforg => exact places_noSourceNotInCache_forget6 h1 hfound.1 hforg
    | fresh _ _ _ _ hpl => exact hplace rfl hpl
    | update _ hpl => exact hplace rfl hpl

end RouterProofs.Contained.Link
