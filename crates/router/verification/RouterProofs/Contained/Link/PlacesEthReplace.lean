import RouterProofs.Contained.Link.PlacesLinkHeader
import RouterProofs.Contained.Link.PlacesEthDad

/-! # Ethernet `Used::replace` on `Places`

Proves full Ethernet `Used::replace` preservation for `PlacesOwnInv` (including
unconditional `v6_mem`), `PlacesUntestedInv` (all six DAD sync invariants),
`PlacesOwedInv`, and all unchanged link state fields. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

attribute [local instance] Classical.propDecidable

/-- Complete Ethernet specification of `Used::replace` on a router `Places` link. -/
theorem places_used_replace_eth {D R : Type} {p : Nat} {set set' : PortSet} {v v' : View R}
    {used self1 : interface.Used D} {now : U64} {own : fictionet_layer_ip.given.GivenAddrs}
    (hat : v.At p set) (hat' : v'.At p set')
    (hheard : v'.heard = v.heard) (howed_v : v'.owed = v.owed)
    (huntested_keep : ∀ a, a ∈ v'.own p → (p, a) ∈ v.untested → (p, a) ∈ v'.untested)
    (huntested_new : ∀ a, a ∈ v'.own p → a ∉ v.own p → (p, a) ∈ v'.untested)
    (htested_iff : ∀ a t optN, (p, a, t, optN) ∈ v'.tested ↔ a ∈ v'.own p ∧ (p, a, t, optN) ∈ v.tested)
    (hfailed_iff : ∀ a, (p, a) ∈ v'.failed ↔ a ∈ v'.own p ∧ (p, a) ∈ v.failed)
    (hms_le : v.ms ≤ v'.ms)
    (hinv0 : PlacesLinkInv used.link) (hextra0 : Top.ExtraSettleInv used.link)
    (heth0 : used.link.medium = .Ethernet)
    (hown_old : used.own.list = set.addrs) (hown_new : own.list = set'.addrs)
    (hn4 : (IpGiven.fours set'.addrs).length ≤ 4)
    (hn6 : (IpGiven.sixes set'.addrs).length ≤ 4)
    (hmtu_v6 : 0 < (IpGiven.sixes set'.addrs).length → 1280 ≤ used.link.device_mtu.val)
    (hv6_valid : ∀ c ∈ set'.addrs, ∀ o : Std.Array U8 16#usize, c.address = .V6 o →
      let a := core.num.U128.from_be_bytes o
      a ≠ 0#u128 ∧ a ≠ 1#u128 ∧ (core.num.U128.to_be_bytes a).val.getD 0 0#u8 ≠ 255#u8)
    (hown0 : PlacesOwnInv p v used.link)
    (hunt0 : PlacesUntestedInv p v used.link)
    (howed0 : PlacesOwedInv p v used.link)
    (hnow0 : used.link.now.val ≤ v'.ms) (hnow_le : now.val ≤ v'.ms)
    (hrep : interface.Used.replace used now own = ok self1) :
    PlacesLinkInv self1.link ∧ Top.ExtraSettleInv self1.link ∧
    PlacesReplaceBase used.link self1.link ∧
    PlacesOwnInv p v' self1.link ∧
    PlacesUntestedInv p v' self1.link ∧
    PlacesOwedInv p v' self1.link ∧
    self1.link.now.val ≤ v'.ms := by
  have hadv_now_le : ∀ {l : PLink}, l.now.val ≤ v'.ms → (LinkEffect.advancedLink l now).now.val ≤ v'.ms := fun {l} hl => by
    change (LinkEffect.advancedNow l.now now).val ≤ v'.ms
    rw [LinkEffect.advancedNow_val]; omega
  unfold interface.Used.replace at hrep
  obtain ⟨old, hold_sl, hrep⟩ := Library.bind_ok_inv hrep
  obtain ⟨new, hnew_sl, hrep⟩ := Library.bind_ok_inv hrep
  obtain ⟨u1, hloop0, hrep⟩ := Library.bind_ok_inv hrep
  obtain ⟨u2, hloop1, hok⟩ := Library.bind_ok_inv hrep
  obtain rfl := Library.ok_inj hok
  obtain ⟨old0, hold0, hold0v⟩ := IpGiven.given_addrs_as_slice used.own
  obtain rfl := Library.ok_inj (hold_sl.symm.trans hold0)
  obtain ⟨new0, hnew0, hnew0v⟩ := IpGiven.given_addrs_as_slice own
  obtain rfl := Library.ok_inj (hnew_sl.symm.trans hnew0)
  have hold_val : old.val = set.addrs := hold0v.trans hown_old
  have hnew_val : new.val = set'.addrs := hnew0v.trans hown_new
  have hwd_step := fun {u u' : interface.Used D} {addr : fictionet_core.addresses.Address} =>
    places_used_withdraw_step (D := D) (l0 := used.link) (u := u) (u' := u') (now := now) (ms := v'.ms) (addr := addr) hnow_le
  -- Per-row DAD sync invariant (in `v` during loop 0; in `v'` during loop 1)
  let DadRowInv (w : View R) (x : nd.Own) : Prop := ReplaceDadRowInv p w x
  -- Loop 0 invariant
  let Loop0Inv (k : Nat) (l : PLink) : Prop :=
    PlacesLinkInv l ∧ Top.ExtraSettleInv l ∧ PlacesReplaceBase used.link l ∧ l.now.val ≤ v'.ms ∧
    (l.addresses.val.take l.addresses_len.val).Nodup ∧
    (∀ a ∈ l.addresses.val.take l.addresses_len.val, (core.num.U32.to_be_bytes a).val ∈ v.own p ∧
      (∀ c ∈ set.addrs.take k, octetsOf c.address = (core.num.U32.to_be_bytes a).val → (core.num.U32.to_be_bytes a).val ∈ v'.own p)) ∧
    (∀ o : Std.Array U8 4#usize, o.val ∈ v.own p → o.val ∈ v'.own p →
      core.num.U32.from_be_bytes o ∈ l.addresses.val.take l.addresses_len.val) ∧
    ((l.nd.own.val.take l.nd.own_len.val).map nd.Own.address).Nodup ∧
    (∀ o : Std.Array U8 16#usize, o.val ∈ v.own p → o.val ∈ v'.own p →
      ∃ x ∈ l.nd.own.val.take l.nd.own_len.val, x.address = core.num.U128.from_be_bytes o ∧ x.anycast = false) ∧
    (∀ x ∈ l.nd.own.val.take l.nd.own_len.val,
      (x.anycast = false → (core.num.U128.to_be_bytes x.address).val ∈ v.own p ∧
        (∀ c ∈ set.addrs.take k, octetsOf c.address = (core.num.U128.to_be_bytes x.address).val → (core.num.U128.to_be_bytes x.address).val ∈ v'.own p)) ∧
      v.AnswersFor p (core.num.U128.to_be_bytes x.address).val ∧
      (∀ c ∈ set.addrs.take k, octetsOf c.address = (core.num.U128.to_be_bytes x.address).val → (core.num.U128.to_be_bytes x.address).val ∈ v'.own p) ∧
      ((core.num.U128.to_be_bytes x.address).val ∉ v.own p →
        ∀ c ∈ set.addrs.take k, AnycastOf (octetsOf c.address) c.length.val (core.num.U128.to_be_bytes x.address).val →
          v'.AnswersFor p (core.num.U128.to_be_bytes x.address).val) ∧
      ((x.state = .Tentative → x.anycast = false) ∧ x.address ≠ 0#u128 ∧ x.address ≠ 1#u128 ∧
        (core.num.U128.to_be_bytes x.address).val.getD 0 0#u8 ≠ 255#u8) ∧
      DadRowInv v x) ∧
    (owedList l).Sublist (owedList used.link) ∧
    (∀ item ∈ owedList l,
      match item with
      | .Arp a => ∀ c ∈ set.addrs.take k, octetsOf c.address = (core.num.U32.to_be_bytes a.sender).val →
          (core.num.U32.to_be_bytes a.sender).val ∈ v'.own p
      | .Nd m => match m.header with
        | .NeighborAdvertisement _ _ _ tgt =>
            (∀ c ∈ set.addrs.take k, octetsOf c.address = (core.num.U128.to_be_bytes tgt).val → (core.num.U128.to_be_bytes tgt).val ∈ v'.own p) ∧
            ((core.num.U128.to_be_bytes tgt).val ∉ v.own p →
              ∀ c ∈ set.addrs.take k, AnycastOf (octetsOf c.address) c.length.val (core.num.U128.to_be_bytes tgt).val →
                v'.AnswersFor p (core.num.U128.to_be_bytes tgt).val)
        | _ => True)
  have hnodup0 := own_nodup_to_list hinv0 hown0
  have hinv_loop0_init : Loop0Inv 0 used.link := by
    refine ⟨hinv0, hextra0, PlacesReplaceBase.refl heth0, hnow0, hown0.v4_nodup,
      (fun a ha => ⟨hown0.v4_own a ha, fun _ hc => by cases hc⟩),
      (fun o ho _ => hown0.v4_mem o ho), hnodup0, (fun o ho _ => ?_), (fun x hx => ?_), .refl _, (fun item _ => ?_)⟩
    · obtain ⟨j, hj, x, hgx, hxa, hxna⟩ := hown0.v6_mem o ho
      exact ⟨x, List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hj]; exact hgx), hxa, hxna⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have h8 : used.link.nd.own.val.length = 8 := used.link.nd.own.property
      have hjlt : j < used.link.nd.own_len.val := by rw [List.length_take, h8] at hj; omega
      have hget : used.link.nd.own.val[j]? = some ((used.link.nd.own.val.take used.link.nd.own_len.val)[j]'hj) := by
        rw [List.getElem_take, List.getElem?_eq_getElem (by have := hinv0.own_len_le; omega)]
      exact ⟨(fun hna => ⟨hown0.v6_own j hjlt _ hget hna, fun _ hc => by cases hc⟩),
        hown0.v6_answers j hjlt _ hget, (fun _ hc => by cases hc), (fun _ _ hc => by cases hc),
        ⟨hown0.tentative_non_anycast j hjlt _ hget, hown0.v6_valid j hjlt _ hget⟩,
        ⟨hunt0.tentative_untested j hjlt _ hget, hunt0.tentative_tested j hjlt _ hget,
         hunt0.tested_nonce_eq j hjlt _ hget, hunt0.tentative_nonce_lt j hjlt _ hget,
         hunt0.duplicate_failed j hjlt _ hget, hunt0.non_duplicate_not_failed j hjlt _ hget,
         hunt0.assigned_tested j hjlt _ hget⟩⟩
    · cases item with
      | Arp _ => intro _ hc; cases hc
      | Nd m =>
        cases hm : m.header with
        | NeighborAdvertisement _ _ _ _ => dsimp only; rw [hm]; exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
        | _ => dsimp only; rw [hm]; trivial
  have hloop0_run : ∀ (m : Nat) (u ua : interface.Used D) (at_ : Usize),
      (Slice.len old).val - at_.val = m → at_.val ≤ (Slice.len old).val →
      Loop0Inv at_.val u.link → interface.Used.replace_loop0 u now old new at_ = ok ua →
      Loop0Inv set.addrs.length ua.link := by
    intro m; induction m with
    | zero =>
      intro u ua at_ hm hle hinv hr
      rw [interface.Used.replace_loop0.eq_1, ite_eq_right (by scalar_tac)] at hr
      obtain rfl := Library.ok_inj hr
      have hat_eq : at_.val = set.addrs.length := by
        simp only [Slice.len_val, Slice.length] at hm hle; rw [← hold_val]; omega
      exact hat_eq ▸ hinv
    | succ m ih =>
      intro u ua at_ hm hle hinv hr
      have hlt : at_ < Slice.len old := by scalar_tac
      have hlt' : at_.val < set.addrs.length := by
        have hlv : (Slice.len old).val = set.addrs.length := by simp only [Slice.len_val, Slice.length, hold_val]
        have : at_.val < (Slice.len old).val := hlt
        omega
      have hidx : Slice.index_usize old at_ = ok (old.val[at_.val]'(by rw [hold_val]; exact hlt')) := by
        simp [Slice.index_usize, hold_val, hlt']
      let c := old.val[at_.val]'(by rw [hold_val]; exact hlt')
      rw [interface.Used.replace_loop0.eq_1, ite_eq_left hlt, hidx, Std.bind_ok,
        fictionet_core.addresses.Cidr.impl.address, Std.bind_ok, listed_spec, Std.bind_ok] at hr
      obtain ⟨s1, hs1, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨o, ho, hosp⟩ := Packets.anycast_of_spec c
      rw [ho, Std.bind_ok] at hr
      obtain ⟨s2, hs2, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨at1, hat1, hat1v⟩ := Loop.loopIndex_next at_ (Slice.len old) hlt
      rw [hat1, Std.bind_ok] at hr
      obtain ⟨hi, hx, hb, hnowu, hv4nd, hv4o, hv4m, hv6nd, hv6m, hv6o, howsub, howf⟩ := hinv
      -- Step 1: withdraw `c.address` if not in `new`
      have hs1_inv : PlacesLinkInv s1.link ∧ Top.ExtraSettleInv s1.link ∧ PlacesReplaceBase used.link s1.link ∧
          s1.link.now.val ≤ v'.ms ∧
          (s1.link.addresses.val.take s1.link.addresses_len.val).Nodup ∧
          (∀ a ∈ s1.link.addresses.val.take s1.link.addresses_len.val, (core.num.U32.to_be_bytes a).val ∈ v.own p ∧
            (∀ c0 ∈ set.addrs.take (at_.val + 1), octetsOf c0.address = (core.num.U32.to_be_bytes a).val → (core.num.U32.to_be_bytes a).val ∈ v'.own p)) ∧
          (∀ o0 : Std.Array U8 4#usize, o0.val ∈ v.own p → o0.val ∈ v'.own p →
            core.num.U32.from_be_bytes o0 ∈ s1.link.addresses.val.take s1.link.addresses_len.val) ∧
          ((s1.link.nd.own.val.take s1.link.nd.own_len.val).map nd.Own.address).Nodup ∧
          (∀ o0 : Std.Array U8 16#usize, o0.val ∈ v.own p → o0.val ∈ v'.own p →
            ∃ x ∈ s1.link.nd.own.val.take s1.link.nd.own_len.val, x.address = core.num.U128.from_be_bytes o0 ∧ x.anycast = false) ∧
          (∀ x ∈ s1.link.nd.own.val.take s1.link.nd.own_len.val,
            (x.anycast = false → (core.num.U128.to_be_bytes x.address).val ∈ v.own p ∧
              (∀ c0 ∈ set.addrs.take (at_.val + 1), octetsOf c0.address = (core.num.U128.to_be_bytes x.address).val → (core.num.U128.to_be_bytes x.address).val ∈ v'.own p)) ∧
            v.AnswersFor p (core.num.U128.to_be_bytes x.address).val ∧
            (∀ c0 ∈ set.addrs.take (at_.val + 1), octetsOf c0.address = (core.num.U128.to_be_bytes x.address).val → (core.num.U128.to_be_bytes x.address).val ∈ v'.own p) ∧
            ((core.num.U128.to_be_bytes x.address).val ∉ v.own p →
              ∀ c0 ∈ set.addrs.take at_.val, AnycastOf (octetsOf c0.address) c0.length.val (core.num.U128.to_be_bytes x.address).val →
                v'.AnswersFor p (core.num.U128.to_be_bytes x.address).val) ∧
            ((x.state = .Tentative → x.anycast = false) ∧ x.address ≠ 0#u128 ∧ x.address ≠ 1#u128 ∧
              (core.num.U128.to_be_bytes x.address).val.getD 0 0#u8 ≠ 255#u8) ∧
            DadRowInv v x) ∧
          (owedList s1.link).Sublist (owedList used.link) ∧
          (∀ item ∈ owedList s1.link,
            match item with
            | .Arp a => ∀ c0 ∈ set.addrs.take (at_.val + 1), octetsOf c0.address = (core.num.U32.to_be_bytes a.sender).val →
                (core.num.U32.to_be_bytes a.sender).val ∈ v'.own p
            | .Nd m => match m.header with
              | .NeighborAdvertisement _ _ _ tgt =>
                  (∀ c0 ∈ set.addrs.take (at_.val + 1), octetsOf c0.address = (core.num.U128.to_be_bytes tgt).val → (core.num.U128.to_be_bytes tgt).val ∈ v'.own p) ∧
                  ((core.num.U128.to_be_bytes tgt).val ∉ v.own p →
                    ∀ c0 ∈ set.addrs.take at_.val, AnycastOf (octetsOf c0.address) c0.length.val (core.num.U128.to_be_bytes tgt).val →
                      v'.AnswersFor p (core.num.U128.to_be_bytes tgt).val)
              | _ => True) := by
        have htake_succ : set.addrs.take (at_.val + 1) = set.addrs.take at_.val ++ [c] := by
          rw [List.take_succ_eq_append_getElem hlt']; congr 2; simp only [c, hold_val]
        by_cases hmem_new : ∃ c1 ∈ new.val, c1.address = c.address
        · rw [decide_eq_true hmem_new, ite_eq_left rfl] at hs1; obtain rfl := Library.ok_inj hs1
          have hc_in_v' : octetsOf c.address ∈ v'.own p := by
            obtain ⟨c1, hc1, hca⟩ := hmem_new
            exact (mem_own_iff_exists_cidr hat' _).mpr ⟨c1, hnew_val ▸ hc1, by rw [hca]⟩
          refine ⟨hi, hx, hb, hnowu, hv4nd, fun a ha => ⟨(hv4o a ha).1, fun c0 hc0 heq => ?_⟩, hv4m, hv6nd, hv6m, fun x hx0 => ?_, howsub, fun item hitem => ?_⟩
          · rw [htake_succ, List.mem_append, List.mem_singleton] at hc0
            exact hc0.elim (fun h1 => (hv4o a ha).2 c0 h1 heq) (fun h1 => by rw [← heq, h1]; exact hc_in_v')
          · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv6o x hx0
            refine ⟨fun hna => ⟨(h1 hna).1, fun c0 hc0 heq => ?_⟩, h2, fun c0 hc0 heq => ?_, h4, h5, h6⟩
            · rw [htake_succ, List.mem_append, List.mem_singleton] at hc0
              exact hc0.elim (fun hl => (h1 hna).2 c0 hl heq) (fun hr => by rw [← heq, hr]; exact hc_in_v')
            · rw [htake_succ, List.mem_append, List.mem_singleton] at hc0
              exact hc0.elim (fun hl => h3 c0 hl heq) (fun hr => by rw [← heq, hr]; exact hc_in_v')
          · have hf := howf item hitem
            cases item with
            | Arp a =>
              intro c0 hc0 heq; rw [htake_succ, List.mem_append, List.mem_singleton] at hc0
              exact hc0.elim (fun hl => hf c0 hl heq) (fun hr => by rw [← heq, hr]; exact hc_in_v')
            | Nd m =>
              cases hm : m.header with
              | NeighborAdvertisement _ _ _ tgt =>
                dsimp only at hf ⊢; rw [hm] at hf ⊢
                refine ⟨fun c0 hc0 heq => ?_, hf.2⟩
                rw [htake_succ, List.mem_append, List.mem_singleton] at hc0
                exact hc0.elim (fun hl => hf.1 c0 hl heq) (fun hr => by rw [← heq, hr]; exact hc_in_v')
              | _ => dsimp only; rw [hm]; trivial
        · rw [decide_eq_false hmem_new, ite_eq_right Bool.false_ne_true] at hs1
          cases hcaddr : c.address with
          | V4 ob =>
            rw [hcaddr] at hs1 hmem_new
            obtain ⟨hi1, hx1, hb1, hnow1, hsub1, hspec1⟩ := hwd_step hi hx hb hnowu hv6nd hs1
            obtain ⟨h4eq, h6eq, howeq⟩ := hspec1
            have h4mem : ∀ a ∈ s1.link.addresses.val.take s1.link.addresses_len.val,
                a ∈ u.link.addresses.val.take u.link.addresses_len.val ∧ a ≠ core.num.U32.from_be_bytes ob := fun a ha => by
              rw [h4eq] at ha
              exact ⟨List.mem_of_mem_erase ha, fun heq => by
                subst heq; exact List.Nodup.not_mem_erase hv4nd ha⟩
            refine ⟨hi1, hx1, hb1, hnow1, h4eq ▸ List.Nodup.erase _ hv4nd, fun a ha => ?_, fun o0 ho0 ho0' => ?_,
              h6eq ▸ hv6nd, fun o0 ho0 ho0' => h6eq ▸ hv6m o0 ho0 ho0', fun x hx0 => ?_, hsub1.trans howsub, fun item hitem => ?_⟩
            · obtain ⟨ha0, hne⟩ := h4mem a ha
              refine ⟨(hv4o a ha0).1, fun c0 hc0 heq => ?_⟩
              rw [htake_succ, List.mem_append, List.mem_singleton] at hc0
              refine hc0.elim (fun hl => (hv4o a ha0).2 c0 hl heq) (fun hr => ?_)
              rw [hr, hcaddr] at heq
              have hbe : ob = core.num.U32.to_be_bytes a := (Array.eq_iff _ _).mpr heq
              exact absurd (by rw [hbe, AddressOctets.u32_from_to]) hne
            · have hne : core.num.U32.from_be_bytes o0 ≠ core.num.U32.from_be_bytes ob := fun heq => by
                have ho_eq : o0 = ob := AddressOctets.u32_from_be_bytes_inj o0 ob heq
                obtain ⟨c1, hc1, hc1o⟩ := (mem_own_iff_exists_cidr hat' _).mp ho0'
                have hc1v4 : c1.address = .V4 ob := by
                  subst ho_eq
                  have h := (v4_octets_eq_iff (core.num.U32.from_be_bytes o0) c1.address).mp (hc1o.trans (by rw [AddressOctets.u32_to_from]))
                  rwa [AddressOctets.u32_to_from] at h
                exact hmem_new ⟨c1, hnew_val.symm ▸ hc1, hc1v4⟩
              rw [h4eq]; exact (List.mem_erase_of_ne hne).mpr (hv4m o0 ho0 ho0')
            · rw [h6eq] at hx0; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv6o x hx0
              have hne_c : octetsOf c.address ≠ (core.num.U128.to_be_bytes x.address).val := fun heq => by
                rw [hcaddr] at heq; have hl := congrArg List.length heq
                simp [octetsOf, ob.property, (core.num.U128.to_be_bytes x.address).property] at hl
              refine ⟨fun hna => ⟨(h1 hna).1, fun c0 hc0 heq => ?_⟩, h2, fun c0 hc0 heq => ?_, h4, h5, h6⟩
              · rw [htake_succ, List.mem_append, List.mem_singleton] at hc0
                exact hc0.elim (fun hl => (h1 hna).2 c0 hl heq) (fun hr => absurd (hr ▸ heq) hne_c)
              · rw [htake_succ, List.mem_append, List.mem_singleton] at hc0
                exact hc0.elim (fun hl => h3 c0 hl heq) (fun hr => absurd (hr ▸ heq) hne_c)
            · rw [howeq, List.mem_filter] at hitem; obtain ⟨hitem0, hnotc⟩ := hitem
              have hf := howf item hitem0
              cases item with
              | Arp a =>
                have hne : a.sender ≠ core.num.U32.from_be_bytes ob := fun heq => by
                  simp [LinkEffect.claims] at hnotc; exact hnotc (congrArg UScalar.val heq)
                intro c0 hc0 heq; rw [htake_succ, List.mem_append, List.mem_singleton] at hc0
                refine hc0.elim (fun hl => hf c0 hl heq) (fun hr => ?_)
                rw [hr, hcaddr] at heq
                exact absurd (by rw [show ob = core.num.U32.to_be_bytes a.sender from (Array.eq_iff _ _).mpr heq, AddressOctets.u32_from_to]) hne
              | Nd m =>
                cases hm : m.header with
                | NeighborAdvertisement _ _ _ tgt =>
                  dsimp only at hf ⊢; rw [hm] at hf ⊢
                  have hne_c : octetsOf c.address ≠ (core.num.U128.to_be_bytes tgt).val := fun heq => by
                    rw [hcaddr] at heq; have hl := congrArg List.length heq
                    simp [octetsOf, ob.property, (core.num.U128.to_be_bytes tgt).property] at hl
                  refine ⟨fun c0 hc0 heq => ?_, hf.2⟩
                  rw [htake_succ, List.mem_append, List.mem_singleton] at hc0
                  exact hc0.elim (fun hl => hf.1 c0 hl heq) (fun hr => absurd (hr ▸ heq) hne_c)
                | _ => dsimp only; rw [hm]; trivial
          | V6 ob =>
            rw [hcaddr] at hs1 hmem_new
            obtain ⟨hi1, hx1, hb1, hnow1, hsub1, hspec1⟩ := hwd_step hi hx hb hnowu hv6nd hs1
            obtain ⟨h4eq, h6eq, howeq⟩ := hspec1
            have hne_v4 : ∀ a : U32, octetsOf c.address ≠ (core.num.U32.to_be_bytes a).val := fun a heq => by
              rw [hcaddr] at heq; have hl := congrArg List.length heq
              simp [octetsOf, ob.property, (core.num.U32.to_be_bytes a).property] at hl
            refine ⟨hi1, hx1, hb1, hnow1, h4eq ▸ hv4nd, fun a ha => ?_, fun o0 ho0 ho0' => h4eq ▸ hv4m o0 ho0 ho0',
              h6eq ▸ (List.filter_sublist.map _).nodup hv6nd, fun o0 ho0 ho0' => ?_, fun x hx0 => ?_, hsub1.trans howsub, fun item hitem => ?_⟩
            · rw [h4eq] at ha; refine ⟨(hv4o a ha).1, fun c0 hc0 heq => ?_⟩
              rw [htake_succ, List.mem_append, List.mem_singleton] at hc0
              exact hc0.elim (fun hl => (hv4o a ha).2 c0 hl heq) (fun hr => absurd (hr ▸ heq) (hne_v4 a))
            · obtain ⟨x, hx0, hxa, hxna⟩ := hv6m o0 ho0 ho0'
              have hne : core.num.U128.from_be_bytes o0 ≠ core.num.U128.from_be_bytes ob := fun heq => by
                have ho_eq : o0 = ob := by
                  have h1 := congrArg core.num.U128.to_be_bytes heq
                  rwa [AddressOctets.u128_to_from, AddressOctets.u128_to_from] at h1
                obtain ⟨c1, hc1, hc1o⟩ := (mem_own_iff_exists_cidr hat' _).mp ho0'
                have hc1v6 : c1.address = .V6 ob := by
                  subst ho_eq
                  have h := (v6_octets_eq_iff (core.num.U128.from_be_bytes o0) c1.address).mp (hc1o.trans (by rw [AddressOctets.u128_to_from]))
                  rwa [AddressOctets.u128_to_from] at h
                exact hmem_new ⟨c1, hnew_val.symm ▸ hc1, hc1v6⟩
              exact ⟨x, h6eq ▸ List.mem_filter.mpr ⟨hx0, bne_iff_ne.mpr (hxa ▸ hne)⟩, hxa, hxna⟩
            · rw [h6eq, List.mem_filter] at hx0; obtain ⟨hx0, hne⟩ := hx0
              have hne' : x.address ≠ core.num.U128.from_be_bytes ob := bne_iff_ne.mp hne
              have hne_c : octetsOf c.address ≠ (core.num.U128.to_be_bytes x.address).val := fun heq => by
                rw [hcaddr] at heq
                exact hne' (by rw [show ob = core.num.U128.to_be_bytes x.address from (Array.eq_iff _ _).mpr heq, AddressOctets.u128_from_to])
              obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv6o x hx0
              refine ⟨fun hna => ⟨(h1 hna).1, fun c0 hc0 heq => ?_⟩, h2, fun c0 hc0 heq => ?_, h4, h5, h6⟩
              · rw [htake_succ, List.mem_append, List.mem_singleton] at hc0
                exact hc0.elim (fun hl => (h1 hna).2 c0 hl heq) (fun hr => absurd (hr ▸ heq) hne_c)
              · rw [htake_succ, List.mem_append, List.mem_singleton] at hc0
                exact hc0.elim (fun hl => h3 c0 hl heq) (fun hr => absurd (hr ▸ heq) hne_c)
            · rw [howeq, List.mem_filter] at hitem; obtain ⟨hitem0, hnota⟩ := hitem
              have hf := howf item hitem0
              cases item with
              | Arp a =>
                intro c0 hc0 heq; rw [htake_succ, List.mem_append, List.mem_singleton] at hc0
                exact hc0.elim (fun hl => hf c0 hl heq) (fun hr => absurd (hr ▸ heq) (hne_v4 a.sender))
              | Nd m =>
                cases m with
                | mk hdr _ _ _ _ _ =>
                  cases hdr with
                  | NeighborAdvertisement _ _ _ tgt =>
                    dsimp only at hf ⊢
                    have hne' : tgt ≠ core.num.U128.from_be_bytes ob := by
                      simp [LinkEffect.advertises] at hnota; exact fun heq => hnota (congrArg UScalar.val heq)
                    have hne_c : octetsOf c.address ≠ (core.num.U128.to_be_bytes tgt).val := fun heq => by
                      rw [hcaddr] at heq
                      exact hne' (by rw [show ob = core.num.U128.to_be_bytes tgt from (Array.eq_iff _ _).mpr heq, AddressOctets.u128_from_to])
                    refine ⟨fun c0 hc0 heq => ?_, hf.2⟩
                    rw [htake_succ, List.mem_append, List.mem_singleton] at hc0
                    exact hc0.elim (fun hl => hf.1 c0 hl heq) (fun hr => absurd (hr ▸ heq) hne_c)
                  | _ => trivial
      -- Step 2: withdraw `anycast_of c` if not in `old` and not anycast of `new`
      have hs2_inv : Loop0Inv at1.val s2.link := by
        have hat1_eq : at1.val = at_.val + 1 := by scalar_tac
        rw [hat1_eq]
        have htake_succ : set.addrs.take (at_.val + 1) = set.addrs.take at_.val ++ [c] := by
          rw [List.take_succ_eq_append_getElem hlt']; congr 2; simp only [c, hold_val]
        obtain ⟨hi1, hx1, hb1, hnow1, hv4nd1, hv4o1, hv4m1, hv6nd1, hv6m1, hv6o1, howsub1, howf1⟩ := hs1_inv
        cases o with
        | none =>
          obtain rfl := Library.ok_inj hs2
          have hno_any : ∀ a : Octets, a.length = 16 → ¬ AnycastOf (octetsOf c.address) c.length.val a := fun a ha hany => by
            let arr := Std.Array.make 16#usize a (by simpa using ha)
            have harr : octetsOf (.V6 arr) = a := by simp [octetsOf, arr, Std.Array.make]
            have h1 := (hosp (.V6 arr)).mpr (by rw [packets_addrOctets_eq, packets_addrOctets_eq, harr]; exact hany)
            cases h1
          refine ⟨hi1, hx1, hb1, hnow1, hv4nd1, hv4o1, hv4m1, hv6nd1, hv6m1, fun x hx0 => ?_, howsub1, fun item hitem => ?_⟩
          · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv6o1 x hx0
            refine ⟨h1, h2, h3, fun hnot c0 hc0 hany => ?_, h5, h6⟩
            rw [htake_succ, List.mem_append, List.mem_singleton] at hc0
            exact hc0.elim (fun hl => h4 hnot c0 hl hany) (fun hr => absurd (hr ▸ hany) (hno_any _ (core.num.U128.to_be_bytes x.address).property))
          · have hf := howf1 item hitem
            cases item with
            | Arp a => exact hf
            | Nd m =>
              cases hm : m.header with
              | NeighborAdvertisement _ _ _ tgt =>
                dsimp only at hf ⊢; rw [hm] at hf ⊢
                refine ⟨hf.1, fun hnot c0 hc0 hany => ?_⟩
                rw [htake_succ, List.mem_append, List.mem_singleton] at hc0
                exact hc0.elim (fun hl => hf.2 hnot c0 hl hany) (fun hr => absurd (hr ▸ hany) (hno_any _ (core.num.U128.to_be_bytes tgt).property))
              | _ => dsimp only; rw [hm]; trivial
        | some anyc =>
          dsimp only at hs2; rw [listed_spec, Std.bind_ok] at hs2
          have hany_c : AnycastOf (octetsOf c.address) c.length.val (octetsOf anyc) := by
            have := (hosp anyc).mp rfl; rwa [packets_addrOctets_eq, packets_addrOctets_eq] at this
          have hany_uniq : ∀ a : Octets, a.length = 16 → AnycastOf (octetsOf c.address) c.length.val a → a = octetsOf anyc := fun a ha hany => by
            let arr := Std.Array.make 16#usize a (by simpa using ha)
            have harr : octetsOf (.V6 arr) = a := by simp [octetsOf, arr, Std.Array.make]
            have h1 := (hosp (.V6 arr)).mpr (by rw [packets_addrOctets_eq, packets_addrOctets_eq, harr]; exact hany)
            have h2 := Option.some.inj h1
            rw [← harr]; exact congrArg octetsOf h2.symm
          by_cases hin_old : ∃ c1 ∈ old.val, c1.address = anyc
          · rw [decide_eq_true hin_old, ite_eq_left rfl] at hs2; obtain rfl := Library.ok_inj hs2
            have hany_own : octetsOf anyc ∈ v.own p := by
              obtain ⟨c1, hc1, rfl⟩ := hin_old; exact (mem_own_iff_exists_cidr hat _).mpr ⟨c1, hold_val ▸ hc1, rfl⟩
            refine ⟨hi1, hx1, hb1, hnow1, hv4nd1, hv4o1, hv4m1, hv6nd1, hv6m1, fun x hx0 => ?_, howsub1, fun item hitem => ?_⟩
            · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv6o1 x hx0
              refine ⟨h1, h2, h3, fun hnot c0 hc0 hany => ?_, h5, h6⟩
              rw [htake_succ, List.mem_append, List.mem_singleton] at hc0
              refine hc0.elim (fun hl => h4 hnot c0 hl hany) (fun hr => ?_)
              have heq := hany_uniq _ (core.num.U128.to_be_bytes x.address).property (hr ▸ hany)
              exact absurd (heq ▸ hany_own) hnot
            · have hf := howf1 item hitem
              cases item with
              | Arp a => exact hf
              | Nd m =>
                cases hm : m.header with
                | NeighborAdvertisement _ _ _ tgt =>
                  dsimp only at hf ⊢; rw [hm] at hf ⊢
                  refine ⟨hf.1, fun hnot c0 hc0 hany => ?_⟩
                  rw [htake_succ, List.mem_append, List.mem_singleton] at hc0
                  refine hc0.elim (fun hl => hf.2 hnot c0 hl hany) (fun hr => ?_)
                  have heq := hany_uniq _ (core.num.U128.to_be_bytes tgt).property (hr ▸ hany)
                  exact absurd (heq ▸ hany_own) hnot
                | _ => dsimp only; rw [hm]; trivial
          · rw [decide_eq_false hin_old, ite_eq_right Bool.false_ne_true, lists_anycast_spec, Std.bind_ok] at hs2
            by_cases hin_new_any : ∃ c1 ∈ new.val, AnycastOf (octetsOf c1.address) c1.length.val (octetsOf anyc)
            · rw [decide_eq_true hin_new_any, ite_eq_left rfl] at hs2; obtain rfl := Library.ok_inj hs2
              have hany_v' : v'.AnswersFor p (octetsOf anyc) := by
                obtain ⟨c1, hc1, ha1⟩ := hin_new_any
                exact (answersFor_of_at hat' _).mpr ⟨c1, hnew_val ▸ hc1, Or.inr ha1⟩
              refine ⟨hi1, hx1, hb1, hnow1, hv4nd1, hv4o1, hv4m1, hv6nd1, hv6m1, fun x hx0 => ?_, howsub1, fun item hitem => ?_⟩
              · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv6o1 x hx0
                refine ⟨h1, h2, h3, fun hnot c0 hc0 hany => ?_, h5, h6⟩
                rw [htake_succ, List.mem_append, List.mem_singleton] at hc0
                refine hc0.elim (fun hl => h4 hnot c0 hl hany) (fun hr => ?_)
                rw [hany_uniq _ (core.num.U128.to_be_bytes x.address).property (hr ▸ hany)]; exact hany_v'
              · have hf := howf1 item hitem
                cases item with
                | Arp a => exact hf
                | Nd m =>
                  cases hm : m.header with
                  | NeighborAdvertisement _ _ _ tgt =>
                    dsimp only at hf ⊢; rw [hm] at hf ⊢
                    refine ⟨hf.1, fun hnot c0 hc0 hany => ?_⟩
                    rw [htake_succ, List.mem_append, List.mem_singleton] at hc0
                    refine hc0.elim (fun hl => hf.2 hnot c0 hl hany) (fun hr => ?_)
                    rw [hany_uniq _ (core.num.U128.to_be_bytes tgt).property (hr ▸ hany)]; exact hany_v'
                  | _ => dsimp only; rw [hm]; trivial
            · rw [decide_eq_false hin_new_any, ite_eq_right Bool.false_ne_true] at hs2
              cases hanyc : anyc with
              | V4 ob => have hl := hany_c.1; rw [hanyc] at hl; simp [octetsOf, ob.property] at hl
              | V6 ob =>
                rw [hanyc] at hs2 hany_uniq hin_old
                obtain ⟨hi2, hx2, hb2, hnow2, hsub2, hspec2⟩ := hwd_step hi1 hx1 hb1 hnow1 hv6nd1 hs2
                obtain ⟨h4eq, h6eq, howeq⟩ := hspec2
                refine ⟨hi2, hx2, hb2, hnow2, h4eq ▸ hv4nd1, h4eq ▸ hv4o1, fun o0 ho0 ho0' => h4eq ▸ hv4m1 o0 ho0 ho0',
                  h6eq ▸ (List.filter_sublist.map _).nodup hv6nd1, fun o0 ho0 ho0' => ?_, fun x hx0 => ?_, hsub2.trans howsub1, fun item hitem => ?_⟩
                · obtain ⟨x, hx0, hxa, hxna⟩ := hv6m1 o0 ho0 ho0'
                  have hne : core.num.U128.from_be_bytes o0 ≠ core.num.U128.from_be_bytes ob := fun heq => by
                    have ho_eq : o0 = ob := by
                      have h1 := congrArg core.num.U128.to_be_bytes heq
                      rwa [AddressOctets.u128_to_from, AddressOctets.u128_to_from] at h1
                    obtain ⟨c1, hc1, hc1o⟩ := (mem_own_iff_exists_cidr hat _).mp ho0
                    have hc1v6 : c1.address = .V6 ob := by
                      subst ho_eq
                      have h := (v6_octets_eq_iff (core.num.U128.from_be_bytes o0) c1.address).mp (hc1o.trans (by rw [AddressOctets.u128_to_from]))
                      rwa [AddressOctets.u128_to_from] at h
                    exact hin_old ⟨c1, hold_val.symm ▸ hc1, hc1v6⟩
                  exact ⟨x, h6eq ▸ List.mem_filter.mpr ⟨hx0, bne_iff_ne.mpr (hxa ▸ hne)⟩, hxa, hxna⟩
                · rw [h6eq, List.mem_filter] at hx0; obtain ⟨hx0, hne⟩ := hx0
                  have hne' : x.address ≠ core.num.U128.from_be_bytes ob := bne_iff_ne.mp hne
                  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv6o1 x hx0
                  refine ⟨h1, h2, h3, fun hnot c0 hc0 hany => ?_, h5, h6⟩
                  rw [htake_succ, List.mem_append, List.mem_singleton] at hc0
                  refine hc0.elim (fun hl => h4 hnot c0 hl hany) (fun hr => ?_)
                  have heq := hany_uniq _ (core.num.U128.to_be_bytes x.address).property (hr ▸ hany)
                  exact absurd (by rw [show ob = core.num.U128.to_be_bytes x.address from (Array.eq_iff _ _).mpr heq.symm, AddressOctets.u128_from_to]) hne'
                · rw [howeq, List.mem_filter] at hitem; obtain ⟨hitem0, hnota⟩ := hitem
                  have hf := howf1 item hitem0
                  cases item with
                  | Arp a => exact hf
                  | Nd m =>
                    cases m with
                    | mk hdr _ _ _ _ _ =>
                      cases hdr with
                      | NeighborAdvertisement _ _ _ tgt =>
                        dsimp only at hf ⊢
                        have hne' : tgt ≠ core.num.U128.from_be_bytes ob := by
                          simp [LinkEffect.advertises] at hnota; exact fun heq => hnota (congrArg UScalar.val heq)
                        refine ⟨hf.1, fun hnot c0 hc0 hany => ?_⟩
                        rw [htake_succ, List.mem_append, List.mem_singleton] at hc0
                        refine hc0.elim (fun hl => hf.2 hnot c0 hl hany) (fun hr => ?_)
                        have heq := hany_uniq _ (core.num.U128.to_be_bytes tgt).property (hr ▸ hany)
                        exact absurd (by rw [show ob = core.num.U128.to_be_bytes tgt from (Array.eq_iff _ _).mpr heq.symm, AddressOctets.u128_from_to]) hne'
                      | _ => trivial
      exact ih s2 ua at1 (by scalar_tac) (by scalar_tac) hs2_inv hr
  obtain ⟨hi1, hx1, hb1, hnow1, hv4nd1, hv4o1, hv4m1, hv6nd1, hv6m1, hv6o1, howsub1, howf1⟩ :=
    hloop0_run (Slice.len old).val used u1 0#usize (by simp) (Nat.zero_le _) hinv_loop0_init hloop0
  have howed_u1 : PlacesOwedInv p v' u1.link :=
    places_replace_loop0_owed hat hat' hheard howed_v howed0 howsub1 howf1
  -- Loop 1 invariant
  let Loop1Inv (k : Nat) (l : PLink) : Prop :=
    PlacesLinkInv l ∧ Top.ExtraSettleInv l ∧ PlacesReplaceBase used.link l ∧ l.now.val ≤ v'.ms ∧
    (l.addresses.val.take l.addresses_len.val).Nodup ∧
    (∀ a ∈ l.addresses.val.take l.addresses_len.val, (core.num.U32.to_be_bytes a).val ∈ v'.own p) ∧
    (∀ o : Std.Array U8 4#usize, o.val ∈ v.own p → o.val ∈ v'.own p →
      core.num.U32.from_be_bytes o ∈ l.addresses.val.take l.addresses_len.val) ∧
    (∀ c ∈ set'.addrs.take k, ∀ o : Std.Array U8 4#usize, c.address = .V4 o →
      core.num.U32.from_be_bytes o ∈ l.addresses.val.take l.addresses_len.val) ∧
    ((l.nd.own.val.take l.nd.own_len.val).map nd.Own.address).Nodup ∧
    (∀ o : Std.Array U8 16#usize, o.val ∈ v.own p → o.val ∈ v'.own p →
      ∃ x ∈ l.nd.own.val.take l.nd.own_len.val, x.address = core.num.U128.from_be_bytes o ∧ x.anycast = false) ∧
    (∀ c ∈ set'.addrs.take k, ∀ o : Std.Array U8 16#usize, c.address = .V6 o →
      ∃ x ∈ l.nd.own.val.take l.nd.own_len.val, x.address = core.num.U128.from_be_bytes o ∧ x.anycast = false) ∧
    (∀ c ∈ set'.addrs.take k, (octetsOf c.address).length = 16 → c.length.val < 127 →
      let anyc := subnetAnycast (octetsOf c.address) c.length.val
      anyc ∉ v'.own p → anyc ≠ Wire.beBytes 16 0 → anyc ≠ Wire.beBytes 16 1 → byte anyc 0 ≠ 0xff →
      ∃ x ∈ l.nd.own.val.take l.nd.own_len.val, (core.num.U128.to_be_bytes x.address).val = anyc ∧ x.state = .Assigned) ∧
    (∀ x ∈ l.nd.own.val.take l.nd.own_len.val,
      (x.anycast = false → (core.num.U128.to_be_bytes x.address).val ∈ v'.own p) ∧
      v'.AnswersFor p (core.num.U128.to_be_bytes x.address).val ∧
      ((x.state = .Tentative → x.anycast = false) ∧ x.address ≠ 0#u128 ∧ x.address ≠ 1#u128 ∧
        (core.num.U128.to_be_bytes x.address).val.getD 0 0#u8 ≠ 255#u8) ∧
      DadRowInv v' x) ∧
    PlacesOwedInv p v' l
  have hinv_loop1_init : Loop1Inv 0 u1.link := by
    refine ⟨hi1, hx1, hb1, hnow1, hv4nd1, (fun a ha => ?_), hv4m1, (fun _ hc => by cases hc), hv6nd1, hv6m1, (fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun x hx0 => ?_), howed_u1⟩
    · obtain ⟨h1, h2⟩ := hv4o1 a ha
      obtain ⟨c, hc, hce⟩ := (mem_own_iff_exists_cidr hat _).mp h1
      exact h2 c (by rw [List.take_length]; exact hc) hce
    · obtain ⟨h1, h2, h3, h4, h5, hd1, hd2, hd3, hd4, hd5, hd6, hd7⟩ := hv6o1 x hx0
      have hna_v' : x.anycast = false → (core.num.U128.to_be_bytes x.address).val ∈ v'.own p := fun hna => by
        obtain ⟨c, hc, hce⟩ := (mem_own_iff_exists_cidr hat _).mp (h1 hna).1
        exact (h1 hna).2 c (by rw [List.take_length]; exact hc) hce
      refine ⟨hna_v', ?_, h5,
        (fun ht h0 => huntested_keep _ (hna_v' (h5.1 ht)) (hd1 ht h0)),
        (fun ht hnz => (htested_iff ..).mpr ⟨hna_v' (h5.1 ht), hd2 ht hnz⟩),
        (fun ht t optN hmem => hd3 ht t optN ((htested_iff ..).mp hmem).2),
        hd4,
        (fun hdup => ⟨(hd5 hdup).1, (hfailed_iff _).mpr ⟨hna_v' (hd5 hdup).1, (hd5 hdup).2⟩⟩),
        (fun hnd hf => hd6 hnd ((hfailed_iff _).mp hf).2),
        (fun has hna =>
          let ⟨⟨t, on_, hm⟩, hle⟩ := hd7 has hna
          ⟨⟨t, on_, (htested_iff ..).mpr ⟨hna_v' hna, hm⟩⟩, fun t' on' hm' => Nat.le_trans (hle t' on' ((htested_iff ..).mp hm').2) hms_le⟩)⟩
      by_cases hin : (core.num.U128.to_be_bytes x.address).val ∈ v.own p
      · obtain ⟨c, hc, hce⟩ := (mem_own_iff_exists_cidr hat _).mp hin
        obtain ⟨c', hc', hce'⟩ := (mem_own_iff_exists_cidr hat' _).mp (h3 c (by rw [List.take_length]; exact hc) hce)
        exact (answersFor_of_at hat' _).mpr ⟨c', hc', Or.inl hce'⟩
      · obtain ⟨c, hc, hdisj⟩ := (answersFor_of_at hat _).mp h2
        rcases hdisj with hce | hany
        · exact absurd ((mem_own_iff_exists_cidr hat _).mpr ⟨c, hc, hce⟩) hin
        · exact h4 hin c (by rw [List.take_length]; exact hc) hany
  -- Helper: one `Used.install` step inside `replace_loop1`
  have hins_step : ∀ {u u' : interface.Used D} {addr : fictionet_core.addresses.Address} {anyc : Bool} {k : Nat},
      Loop1Inv k u.link →
      (anyc = false → octetsOf addr ∈ v'.own p ∧ octetsOf addr ∉ v.own p ∧
        ∀ c0 ∈ set'.addrs.take k, c0.address ≠ addr) →
      (anyc = true → v'.AnswersFor p (octetsOf addr) ∧ octetsOf addr ∉ v'.own p) →
      interface.Used.install u now addr anyc = ok u' →
      Loop1Inv k u'.link ∧
      (∀ o : Std.Array U8 4#usize, addr = .V4 o →
        core.num.U32.from_be_bytes o ∈ u'.link.addresses.val.take u'.link.addresses_len.val) ∧
      (anyc = false → ∀ o : Std.Array U8 16#usize, addr = .V6 o →
        ∃ x ∈ u'.link.nd.own.val.take u'.link.nd.own_len.val, x.address = core.num.U128.from_be_bytes o ∧ x.anycast = false) ∧
      (anyc = true → ∀ o : Std.Array U8 16#usize, addr = .V6 o →
        0 < (IpGiven.sixes set'.addrs).length →
        o.val ≠ Wire.beBytes 16 0 → o.val ≠ Wire.beBytes 16 1 → byte o.val 0 ≠ 0xff →
        ∃ x ∈ u'.link.nd.own.val.take u'.link.nd.own_len.val,
          (core.num.U128.to_be_bytes x.address).val = o.val ∧ x.state = .Assigned) := by
    intro u u' addr anyc k hinv hna hya hins
    obtain ⟨hi, hx, hb, hnowu, hv4nd, hv4o, hv4m, hv4k, hv6nd, hv6m, hv6k, hv6a, hv6o, howed⟩ := hinv
    unfold interface.Used.install at hins
    cases addr with
    | V4 ob =>
      simp only [Std.lift, Std.bind_ok] at hins
      obtain ⟨⟨_, l'⟩, hcall, hok2⟩ := Library.bind_ok_inv hins; obtain rfl := Library.ok_inj hok2
      have hi' := Top.places_call_inv now u.link _ _ l' hi hcall
      have hx' := Top.places_call_extra_inv hi hx hcall
      let s1 := LinkEffect.advancedLink u.link now
      have hadv : Link.advance Effect.Places.placesMem u.link now = ok s1 := LinkEffect.advance_eq _ _ _
      have ha4 : Link.address4 Effect.Places.placesMem s1 (.Install (core.num.U32.from_be_bytes ob)) = ok l' := by
        unfold Link.call at hcall; rw [hadv, Std.bind_ok] at hcall
        obtain ⟨l2, h2, hok3⟩ := Library.bind_ok_inv hcall; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok3; exact h2
      have hi1 := Effect.Interface.places_advance_inv hi hadv
      obtain ⟨hfr, hheld, howed_eq⟩ := places_address4_spec hi1.addresses_len_le hi1.owed_start_lt hi1.owed_len_le ha4
      dsimp only [s1, LinkEffect.advancedLink] at hheld
      have hb' : PlacesReplaceBase used.link l' := replaceBase_of_fields hb now (by rw [hfr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_refl _⟩)
      have hnd_same : l'.nd = u.link.nd := by rw [hfr]; rfl
      have howed' : PlacesOwedInv p v' l' := by
        obtain ⟨qs, hqs, hf2⟩ := howed; exact ⟨qs, hqs, howed_eq ▸ hf2⟩
      have hob_v' : (core.num.U32.to_be_bytes (core.num.U32.from_be_bytes ob)).val ∈ v'.own p := by
        rw [AddressOctets.u32_to_from]
        cases anyc with
        | false => exact (hna rfl).1
        | true =>
          obtain ⟨c, hc, hce | hany⟩ := (answersFor_of_at hat' _).mp (hya rfl).1
          · exact (mem_own_iff_exists_cidr hat' _).mpr ⟨c, hc, hce⟩
          · have h16 := hany.1; simp [octetsOf, ob.property] at h16
      have hheld_mem : ∀ x, x ∈ l'.addresses.val.take l'.addresses_len.val ↔
          x ∈ u.link.addresses.val.take u.link.addresses_len.val ∨ x = core.num.U32.from_be_bytes ob := by
        intro x; rw [hheld, LinkEffect.heldAfter]
        by_cases hmem : core.num.U32.from_be_bytes ob ∈ u.link.addresses.val.take u.link.addresses_len.val
        · rw [ite_eq_left hmem, List.mem_append, List.mem_singleton]
          constructor
          · rintro (h1 | rfl); exact Or.inl (List.mem_of_mem_erase h1); exact Or.inr rfl
          · rintro (h1 | rfl)
            · by_cases hx : x = core.num.U32.from_be_bytes ob; exact Or.inr hx; exact Or.inl ((List.mem_erase_of_ne hx).mpr h1)
            · exact Or.inr rfl
        · rw [ite_eq_right hmem]
          have hlt4 := held4_lt4 hat' hn4 _ _ hv4nd hv4o hob_v' hmem
          rw [ite_eq_right (by omega), List.mem_append, List.mem_singleton]
      have hnd4' : (l'.addresses.val.take l'.addresses_len.val).Nodup := by
        rw [hheld, LinkEffect.heldAfter]
        by_cases hmem : core.num.U32.from_be_bytes ob ∈ u.link.addresses.val.take u.link.addresses_len.val
        · rw [ite_eq_left hmem, List.nodup_append]
          exact ⟨List.Nodup.erase _ hv4nd, List.nodup_singleton _, fun x hx y hy hxy =>
            List.Nodup.not_mem_erase hv4nd (List.mem_singleton.mp hy ▸ hxy ▸ hx)⟩
        · rw [ite_eq_right hmem, ite_eq_right (by have := held4_lt4 hat' hn4 _ _ hv4nd hv4o hob_v' hmem; omega), List.nodup_append]
          exact ⟨hv4nd, List.nodup_singleton _, fun x hx y hy hxy => hmem (List.mem_singleton.mp hy ▸ hxy ▸ hx)⟩
      refine ⟨⟨hi', hx', hb', by rw [hfr]; exact hadv_now_le hnowu, hnd4',
        fun a ha => ((hheld_mem a).mp ha).elim (hv4o a) (fun heq => heq ▸ hob_v'),
        fun o0 ho0 ho0' => (hheld_mem _).mpr (Or.inl (hv4m o0 ho0 ho0')),
        fun c hc o0 hco => (hheld_mem _).mpr (Or.inl (hv4k c hc o0 hco)),
        by rw [hnd_same]; exact hv6nd, by rw [hnd_same]; exact hv6m,
        by rw [hnd_same]; exact hv6k, by rw [hnd_same]; exact hv6a,
        by rw [hnd_same]; exact hv6o, howed'⟩,
        (fun o0 ho0 => by cases ho0; exact (hheld_mem _).mpr (Or.inr rfl)),
        (fun _ _ h => by cases h), (fun _ _ h _ _ _ _ => by cases h)⟩
    | V6 ob =>
      simp only [Std.lift, Std.bind_ok] at hins
      obtain ⟨⟨_, l'⟩, hcall, hok2⟩ := Library.bind_ok_inv hins; obtain rfl := Library.ok_inj hok2
      have hi' := Top.places_call_inv now u.link _ _ l' hi hcall
      have hx' := Top.places_call_extra_inv hi hx hcall
      let s1 := LinkEffect.advancedLink u.link now
      have hadv : Link.advance Effect.Places.placesMem u.link now = ok s1 := LinkEffect.advance_eq _ _ _
      have hreq : discovery.Link.request Effect.Places.placesMem s1 s1.now (.Install (core.num.U128.from_be_bytes ob) anyc none none) = ok l' := by
        unfold Link.call at hcall; rw [hadv, Std.bind_ok] at hcall
        obtain ⟨l2, h2, hok3⟩ := Library.bind_ok_inv hcall; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok3; exact h2
      have hi1 := Effect.Interface.places_advance_inv hi hadv
      have hx1 := Top.places_advance_extra_inv hx hadv
      obtain ⟨hb_step, hnow_eq, ha_eq, hal_eq, how_sub, hrows⟩ := places_request_install_spec (show s1.medium = .Ethernet from hb.medium) hi1 hx1 hv6nd hreq
      have hb' : PlacesReplaceBase used.link l' := (hb.trans (PlacesReplaceBase.advance hb.medium now)).trans hb_step
      have h4_same : l'.addresses.val.take l'.addresses_len.val = u.link.addresses.val.take u.link.addresses_len.val := by
        rw [ha_eq, hal_eq]; rfl
      have howed' : PlacesOwedInv p v' l' := by
        obtain ⟨qs, hqs, hf2⟩ := howed
        obtain ⟨qs', hsub', hf2'⟩ := forall₂_sublist_left hf2 how_sub
        exact ⟨qs', (hsub'.map _).trans hqs, hf2'⟩
      have hne_prev_m : ∀ o0 : Std.Array U8 16#usize, o0.val ∈ v.own p → o0.val ∈ v'.own p →
          core.num.U128.from_be_bytes o0 ≠ core.num.U128.from_be_bytes ob := fun o0 ho0 ho0' heq => by
        have ho_eq : o0 = ob := by
          have h1 := congrArg core.num.U128.to_be_bytes heq
          rwa [AddressOctets.u128_to_from, AddressOctets.u128_to_from] at h1
        cases anyc with
        | false => exact (hna rfl).2.1 (ho_eq ▸ ho0)
        | true => exact (hya rfl).2 (ho_eq ▸ ho0')
      have hne_prev_k : ∀ c0 ∈ set'.addrs.take k, ∀ o0 : Std.Array U8 16#usize, c0.address = .V6 o0 →
          core.num.U128.from_be_bytes o0 ≠ core.num.U128.from_be_bytes ob := fun c0 hc0 o0 hco0 heq => by
        have ho_eq : o0 = ob := by
          have h1 := congrArg core.num.U128.to_be_bytes heq
          rwa [AddressOctets.u128_to_from, AddressOctets.u128_to_from] at h1
        cases anyc with
        | false => exact (hna rfl).2.2 c0 hc0 (ho_eq ▸ hco0)
        | true =>
          exact (hya rfl).2 ((mem_own_iff_exists_cidr hat' _).mpr ⟨c0, List.mem_of_mem_take hc0, by rw [hco0, ho_eq]⟩)
      have hv6_inv' : ((l'.nd.own.val.take l'.nd.own_len.val).map nd.Own.address).Nodup ∧
          (∀ o0 : Std.Array U8 16#usize, o0.val ∈ v.own p → o0.val ∈ v'.own p →
            ∃ x ∈ l'.nd.own.val.take l'.nd.own_len.val, x.address = core.num.U128.from_be_bytes o0 ∧ x.anycast = false) ∧
          (∀ c0 ∈ set'.addrs.take k, ∀ o0 : Std.Array U8 16#usize, c0.address = .V6 o0 →
            ∃ x ∈ l'.nd.own.val.take l'.nd.own_len.val, x.address = core.num.U128.from_be_bytes o0 ∧ x.anycast = false) ∧
          (∀ c0 ∈ set'.addrs.take k, (octetsOf c0.address).length = 16 → c0.length.val < 127 →
            let ac := subnetAnycast (octetsOf c0.address) c0.length.val
            ac ∉ v'.own p → ac ≠ Wire.beBytes 16 0 → ac ≠ Wire.beBytes 16 1 → byte ac 0 ≠ 0xff →
            ∃ x ∈ l'.nd.own.val.take l'.nd.own_len.val, (core.num.U128.to_be_bytes x.address).val = ac ∧ x.state = .Assigned) ∧
          (∀ x ∈ l'.nd.own.val.take l'.nd.own_len.val,
            (x.anycast = false → (core.num.U128.to_be_bytes x.address).val ∈ v'.own p) ∧
            v'.AnswersFor p (core.num.U128.to_be_bytes x.address).val ∧
            ((x.state = .Tentative → x.anycast = false) ∧ x.address ≠ 0#u128 ∧ x.address ≠ 1#u128 ∧
              (core.num.U128.to_be_bytes x.address).val.getD 0 0#u8 ≠ 255#u8) ∧
            DadRowInv v' x) ∧
          (anyc = false → ∃ x ∈ l'.nd.own.val.take l'.nd.own_len.val, x.address = core.num.U128.from_be_bytes ob ∧ x.anycast = false) ∧
          (anyc = true → 0 < (IpGiven.sixes set'.addrs).length →
            ob.val ≠ Wire.beBytes 16 0 → ob.val ≠ Wire.beBytes 16 1 → byte ob.val 0 ≠ 0xff →
            ∃ x ∈ l'.nd.own.val.take l'.nd.own_len.val, (core.num.U128.to_be_bytes x.address).val = ob.val ∧ x.state = .Assigned) := by
        rcases hrows with ⟨hguard, hsame⟩ | ⟨hlen8, hfilt⟩ | ⟨row, hra, hrany, hr0, hr1, hrm, hrfalse, hrtrue, hcons⟩
        · refine ⟨hsame ▸ hv6nd, fun o0 ho0 ho0' => by rw [hsame]; exact hv6m o0 ho0 ho0',
            fun c0 hc0 o0 hco0 => by rw [hsame]; exact hv6k c0 hc0 o0 hco0,
            fun c0 hc0 hl hlt hni h0 h1 hm => by rw [hsame]; exact hv6a c0 hc0 hl hlt hni h0 h1 hm,
            fun x hx => hv6o x (hsame ▸ hx), fun haf => ?_, fun hatr hsix hne0 hne1 hnm => ?_⟩
          · exfalso
            obtain ⟨c1, hc1, hc1o⟩ := (mem_own_iff_exists_cidr hat' _).mp (hna haf).1
            have hc1v6 : c1.address = .V6 ob := by
              have := (v6_octets_eq_iff (core.num.U128.from_be_bytes ob) c1.address).mp
                (hc1o.trans (congrArg Array.val (AddressOctets.u128_to_from ob).symm))
              rwa [AddressOctets.u128_to_from] at this
            have hsix_pos : 0 < (IpGiven.sixes set'.addrs).length :=
              List.length_pos_of_mem (a := ⟨core.num.U128.from_be_bytes ob, c1.length⟩)
                (List.mem_filterMap.mpr ⟨c1, hc1, by simp [hc1v6]⟩)
            have hmtu_ok : 1280 ≤ s1.device_mtu.val := by
              change 1280 ≤ u.link.device_mtu.val; rw [hb.device_mtu]; exact hmtu_v6 hsix_pos
            obtain ⟨hv0, hv1, hvm⟩ := hv6_valid c1 hc1 ob hc1v6
            rcases hguard with hlt1280 | h0 | h1 | hm
            · omega
            · exact hv0 h0
            · exact hv1 h1
            · exact hvm hm
          · exfalso
            have hmtu_ok : 1280 ≤ s1.device_mtu.val := by
              change 1280 ≤ u.link.device_mtu.val; rw [hb.device_mtu]; exact hmtu_v6 hsix
            rcases hguard with hlt1280 | h0 | h1 | hm
            · omega
            · exact hne0 (by have := congrArg (fun x => (core.num.U128.to_be_bytes x).val) h0
                             rwa [AddressOctets.u128_to_from, CodecMeaning.u128_to_be_bytes] at this)
            · exact hne1 (by have := congrArg (fun x => (core.num.U128.to_be_bytes x).val) h1
                             rwa [AddressOctets.u128_to_from, CodecMeaning.u128_to_be_bytes] at this)
            · rw [AddressOctets.u128_to_from] at hm
              exact hnm (by unfold byte; rw [hm]; rfl)
        · exfalso
          have hans_ob : v'.AnswersFor p (core.num.U128.to_be_bytes (core.num.U128.from_be_bytes ob)).val := by
            rw [AddressOctets.u128_to_from]
            cases anyc with
            | false =>
              obtain ⟨c1, hc1, hc1o⟩ := (mem_own_iff_exists_cidr hat' _).mp (hna rfl).1
              exact (answersFor_of_at hat' _).mpr ⟨c1, hc1, Or.inl hc1o⟩
            | true => exact (hya rfl).1
          have hlt8 := v6_own_len_lt8_of_answers hat' hn6
            ((s1.nd.own.val.take s1.nd.own_len.val).filter (fun o => o.address != core.num.U128.from_be_bytes ob))
            ((List.filter_sublist.map _).nodup hv6nd)
            (fun x hx => (hv6o x (List.mem_filter.mp hx).1).2.1)
            (core.num.U128.from_be_bytes ob) hans_ob
            (fun x hx => bne_iff_ne.mp (List.mem_filter.mp hx).2)
          omega
        · refine ⟨?_, fun o0 ho0 ho0' => ?_, fun c0 hc0 o0 hco0 => ?_, fun c0 hc0 hl hlt hni h0 h1 hm => ?_,
            fun x hx => ?_, fun haf => ?_, fun hatr _ _ _ _ => ?_⟩
          · rw [hcons, List.map_append, List.map_singleton, List.nodup_append]
            refine ⟨(List.filter_sublist.map _).nodup hv6nd, List.nodup_singleton _, fun a ha b hb hab => ?_⟩
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
            rw [List.mem_singleton.mp hb, hra] at hab
            exact bne_iff_ne.mp (List.mem_filter.mp hy).2 hab
          · obtain ⟨x, hx, hxa, hxna⟩ := hv6m o0 ho0 ho0'
            exact ⟨x, hcons ▸ List.mem_append_left _ (List.mem_filter.mpr ⟨hx, bne_iff_ne.mpr (hxa ▸ hne_prev_m o0 ho0 ho0')⟩), hxa, hxna⟩
          · obtain ⟨x, hx, hxa, hxna⟩ := hv6k c0 hc0 o0 hco0
            exact ⟨x, hcons ▸ List.mem_append_left _ (List.mem_filter.mpr ⟨hx, bne_iff_ne.mpr (hxa ▸ hne_prev_k c0 hc0 o0 hco0)⟩), hxa, hxna⟩
          · obtain ⟨x, hx, hxa, hxas⟩ := hv6a c0 hc0 hl hlt hni h0 h1 hm
            by_cases heq : x.address = core.num.U128.from_be_bytes ob
            · cases anyc with
              | false =>
                exfalso; apply hni; rw [← hxa, heq, AddressOctets.u128_to_from]; exact (hna rfl).1
              | true =>
                exact ⟨row, hcons ▸ List.mem_append_right _ (List.mem_singleton_self _),
                  by rw [hra, ← heq, hxa], hrtrue rfl⟩
            · exact ⟨x, hcons ▸ List.mem_append_left _ (List.mem_filter.mpr ⟨hx, bne_iff_ne.mpr heq⟩), hxa, hxas⟩
          · rw [hcons, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx1 | rfl
            · exact hv6o x (List.mem_filter.mp hx1).1
            · have hval_r : x.address ≠ 0#u128 ∧ x.address ≠ 1#u128 ∧ (core.num.U128.to_be_bytes x.address).val.getD 0 0#u8 ≠ 255#u8 := ⟨hr0, hr1, hrm⟩
              have hxb : (core.num.U128.to_be_bytes x.address).val = ob.val := by rw [hra, AddressOctets.u128_to_from]
              cases anyc with
              | false =>
                obtain ⟨hv'in, hvnot, _⟩ := hna rfl
                obtain ⟨hrst, hr0s, hrnlt⟩ := hrfalse rfl
                obtain ⟨c, hc, hce⟩ := (mem_own_iff_exists_cidr hat' _).mp hv'in
                exact ⟨fun _ => hxb.symm ▸ hv'in, hxb.symm ▸ (answersFor_of_at hat' _).mpr ⟨c, hc, Or.inl hce⟩,
                  ⟨fun _ => hrany, hval_r⟩,
                  ⟨fun _ _ => huntested_new _ (hxb.symm ▸ hv'in) (hxb.symm ▸ hvnot),
                   fun _ hnz => absurd hr0s hnz,
                   fun _ t optN hmem => absurd (hunt0.tested_in_own _ ((htested_iff ..).mp hmem).2 rfl) (hxb.symm ▸ hvnot),
                   fun _ => hrnlt,
                   (fun hdup => by rw [hrst] at hdup; cases hdup),
                   fun _ hfail => absurd (hunt0.failed_in_own _ ((hfailed_iff _).mp hfail).2 rfl) (hxb.symm ▸ hvnot),
                   (fun has _ => by rw [hrst] at has; cases has)⟩⟩
              | true =>
                have ht : x.state = .Assigned := hrtrue rfl
                exact ⟨(fun h => by rw [hrany] at h; cases h), hxb.symm ▸ (hya rfl).1,
                  ⟨(fun h => by rw [ht] at h; cases h), hval_r⟩,
                  ⟨(fun h => by rw [ht] at h; cases h), (fun h => by rw [ht] at h; cases h),
                   (fun h => by rw [ht] at h; cases h), (fun h => by rw [ht] at h; cases h),
                   (fun h => by rw [ht] at h; cases h),
                   fun _ hfail => absurd ((hfailed_iff _).mp hfail).1 (hxb.symm ▸ (hya rfl).2),
                   (fun _ hna => by rw [hrany] at hna; cases hna)⟩⟩
          · exact ⟨row, hcons ▸ List.mem_append_right _ (List.mem_singleton_self _), hra, hrany.trans haf⟩
          · exact ⟨row, hcons ▸ List.mem_append_right _ (List.mem_singleton_self _), by rw [hra, AddressOctets.u128_to_from], hrtrue hatr⟩
      refine ⟨⟨hi', hx', hb', by rw [hnow_eq]; exact hadv_now_le hnowu, h4_same ▸ hv4nd, h4_same ▸ hv4o,
        fun o0 ho0 ho0' => h4_same ▸ hv4m o0 ho0 ho0', fun c hc o0 hco => h4_same ▸ hv4k c hc o0 hco,
        hv6_inv'.1, hv6_inv'.2.1, hv6_inv'.2.2.1, hv6_inv'.2.2.2.1, hv6_inv'.2.2.2.2.1, howed'⟩,
        (fun _ h => by cases h), fun haf o0 ho0 => ?_, fun hatr o0 ho0 hsix h0 h1 hm => ?_⟩
      · cases ho0; exact hv6_inv'.2.2.2.2.2.1 haf
      · cases ho0; exact hv6_inv'.2.2.2.2.2.2 hatr hsix h0 h1 hm
  -- Run loop 1
  have hloop1_run : ∀ (m : Nat) (u ua : interface.Used D) (at_ : Usize),
      (Slice.len new).val - at_.val = m → at_.val ≤ (Slice.len new).val →
      Loop1Inv at_.val u.link → interface.Used.replace_loop1 u now old new at_ = ok ua →
      Loop1Inv set'.addrs.length ua.link := by
    intro m; induction m with
    | zero =>
      intro u ua at_ hm hle hinv hr
      rw [interface.Used.replace_loop1.eq_1, ite_eq_right (by scalar_tac)] at hr
      obtain rfl := Library.ok_inj hr
      have hat_eq : at_.val = set'.addrs.length := by
        simp only [Slice.len_val, Slice.length] at hm hle; rw [← hnew_val]; omega
      exact hat_eq ▸ hinv
    | succ m ih =>
      intro u ua at_ hm hle hinv hr
      have hlt : at_ < Slice.len new := by scalar_tac
      have hlt' : at_.val < set'.addrs.length := by
        have hlv : (Slice.len new).val = set'.addrs.length := by simp only [Slice.len_val, Slice.length, hnew_val]
        have : at_.val < (Slice.len new).val := hlt
        omega
      have hidx : Slice.index_usize new at_ = ok (new.val[at_.val]'(by rw [hnew_val]; exact hlt')) := by
        simp [Slice.index_usize, hnew_val, hlt']
      let c := new.val[at_.val]'(by rw [hnew_val]; exact hlt')
      have hc_mem : c ∈ set'.addrs := by rw [← hnew_val]; exact List.getElem_mem _
      have htake_succ : set'.addrs.take (at_.val + 1) = set'.addrs.take at_.val ++ [c] := by
        rw [List.take_succ_eq_append_getElem hlt']; congr 2; simp only [c, hnew_val]
      have hslice_pre : ∃ s_pre,
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice IpCidr) new { «end» := at_ } = ok s_pre ∧
          s_pre.val = set'.addrs.take at_.val := by
        have hl : at_.val ≤ new.length := by simp [Slice.length, hnew_val]; omega
        simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index, hl, ↓reduceIte,
          ok.injEq, exists_eq_left']
        simp [List.slice, hnew_val]
      obtain ⟨s_pre, hspre, hspre_val⟩ := hslice_pre
      rw [interface.Used.replace_loop1.eq_1, ite_eq_left hlt, hidx, Std.bind_ok,
        fictionet_core.addresses.Cidr.impl.address, Std.bind_ok, listed_spec, Std.bind_ok,
        hspre, Std.bind_ok, listed_spec, Std.bind_ok] at hr
      obtain ⟨s1, hs1, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨o, ho, hosp⟩ := Packets.anycast_of_spec c
      rw [ho, Std.bind_ok] at hr
      obtain ⟨s2, hs2, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨at1, hat1, hat1v⟩ := Loop.loopIndex_next at_ (Slice.len new) hlt
      rw [hat1, Std.bind_ok] at hr
      have hs1_inv : Loop1Inv at_.val s1.link ∧
          (∀ o0 : Std.Array U8 4#usize, c.address = .V4 o0 →
            core.num.U32.from_be_bytes o0 ∈ s1.link.addresses.val.take s1.link.addresses_len.val) ∧
          (∀ o0 : Std.Array U8 16#usize, c.address = .V6 o0 →
            ∃ x ∈ s1.link.nd.own.val.take s1.link.nd.own_len.val, x.address = core.num.U128.from_be_bytes o0 ∧ x.anycast = false) := by
        split at hs1
        · rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hc_in_v' : octetsOf c.address ∈ v'.own p := (mem_own_iff_exists_cidr hat' _).mpr ⟨c, hc_mem, rfl⟩
          have hc_not_v : octetsOf c.address ∉ v.own p := fun hmem => by
            obtain ⟨c1, hc1, hce⟩ := (mem_own_iff_exists_cidr hat _).mp hmem
            exact hcond.1 ⟨c1, hold_val.symm ▸ hc1, Ways.addrOctets_inj (by rw [places_addrOctets_eq, places_addrOctets_eq]; exact hce)⟩
          have hc_not_pre : ∀ c0 ∈ set'.addrs.take at_.val, c0.address ≠ c.address := fun c0 hc0 heq =>
            hcond.2 ⟨c0, hspre_val.symm ▸ hc0, heq⟩
          obtain ⟨hi1', hv4_new, hv6_new, _⟩ :=
            hins_step hinv (fun _ => ⟨hc_in_v', hc_not_v, hc_not_pre⟩) (fun h => by cases h) hs1
          exact ⟨hi1', hv4_new, hv6_new rfl⟩
        · rename_i hcond
          obtain rfl := Library.ok_inj hs1
          have hor : (∃ c1 ∈ old.val, c1.address = c.address) ∨ (∃ c1 ∈ s_pre.val, c1.address = c.address) := by
            by_contra hnor
            exact hcond (by
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨fun h1 => hnor (Or.inl h1), fun h2 => hnor (Or.inr h2)⟩)
          refine ⟨hinv, fun o0 hco => ?_, fun o0 hco => ?_⟩
          · rcases hor with ⟨c1, hc1, hc1e⟩ | ⟨c1, hc1, hc1e⟩
            · exact hinv.2.2.2.2.2.2.1 o0 ((mem_own_iff_exists_cidr hat _).mpr ⟨c1, hold_val ▸ hc1, by rw [hc1e, hco]; rfl⟩)
                ((mem_own_iff_exists_cidr hat' _).mpr ⟨c, hc_mem, by rw [hco]; rfl⟩)
            · exact hinv.2.2.2.2.2.2.2.1 c1 (hspre_val ▸ hc1) o0 (hc1e.trans hco)
          · rcases hor with ⟨c1, hc1, hc1e⟩ | ⟨c1, hc1, hc1e⟩
            · exact hinv.2.2.2.2.2.2.2.2.2.1 o0 ((mem_own_iff_exists_cidr hat _).mpr ⟨c1, hold_val ▸ hc1, by rw [hc1e, hco]; rfl⟩)
                ((mem_own_iff_exists_cidr hat' _).mpr ⟨c, hc_mem, by rw [hco]; rfl⟩)
            · exact hinv.2.2.2.2.2.2.2.2.2.2.1 c1 (hspre_val ▸ hc1) o0 (hc1e.trans hco)
      have hs1_next : Loop1Inv at_.val s1.link := hs1_inv.1
      have hs1_k : Loop1Inv (at_.val + 1) s2.link := by
        -- First fold `c`'s unicast into `hs1_inv.1`, then handle `o` (`anycast_of c`)
        have hc_anyc : ∀ (hi' : Loop1Inv at_.val s2.link),
            (∀ o0 : Std.Array U8 4#usize, c.address = .V4 o0 →
              core.num.U32.from_be_bytes o0 ∈ s2.link.addresses.val.take s2.link.addresses_len.val) →
            (∀ o0 : Std.Array U8 16#usize, c.address = .V6 o0 →
              ∃ x ∈ s2.link.nd.own.val.take s2.link.nd.own_len.val, x.address = core.num.U128.from_be_bytes o0 ∧ x.anycast = false) →
            ((octetsOf c.address).length = 16 → c.length.val < 127 →
              let ac := subnetAnycast (octetsOf c.address) c.length.val
              ac ∉ v'.own p → ac ≠ Wire.beBytes 16 0 → ac ≠ Wire.beBytes 16 1 → byte ac 0 ≠ 0xff →
              ∃ x ∈ s2.link.nd.own.val.take s2.link.nd.own_len.val, (core.num.U128.to_be_bytes x.address).val = ac ∧ x.state = .Assigned) →
            Loop1Inv (at_.val + 1) s2.link := fun hi' h4c h6c hac => by
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := hi'
          refine ⟨a1, a2, a3, a4, a5, a6, a7, fun c0 hc0 o0 hco => ?_, a9, a10,
            fun c0 hc0 o0 hco => ?_, fun c0 hc0 hl hlt hni h0 h1 hm => ?_, a13, a14⟩
          · rw [htake_succ, List.mem_append, List.mem_singleton] at hc0
            exact hc0.elim (fun h1 => a8 c0 h1 o0 hco) (fun h2 => h4c o0 (h2 ▸ hco))
          · rw [htake_succ, List.mem_append, List.mem_singleton] at hc0
            exact hc0.elim (fun h1 => a11 c0 h1 o0 hco) (fun h2 => h6c o0 (h2 ▸ hco))
          · rw [htake_succ, List.mem_append, List.mem_singleton] at hc0
            exact hc0.elim (fun h1c => a12 c0 h1c hl hlt hni h0 h1 hm) (fun h2 => h2 ▸ hac (h2 ▸ hl) (h2 ▸ hlt) (h2 ▸ hni) (h2 ▸ h0) (h2 ▸ h1) (h2 ▸ hm))
        cases o with
        | none =>
          obtain rfl := Library.ok_inj hs2
          refine hc_anyc hs1_next hs1_inv.2.1 hs1_inv.2.2 fun hl hlt _ _ _ _ => ?_
          exfalso
          have hany := subnetAnycast_anycastOf hl hlt
          let arr : Std.Array U8 16#usize := Std.Array.make 16#usize (subnetAnycast (octetsOf c.address) c.length.val) (by simp [subnetAnycast, Wire.beBytes])
          have hsome := (hosp (.V6 arr)).mpr (by rw [packets_addrOctets_eq, packets_addrOctets_eq]; exact hany)
          cases hsome
        | some anyc =>
          dsimp only at hs2; rw [listed_spec, Std.bind_ok] at hs2
          have hany_c : AnycastOf (octetsOf c.address) c.length.val (octetsOf anyc) := by
            have := (hosp anyc).mp rfl; rwa [packets_addrOctets_eq, packets_addrOctets_eq] at this
          have hany_eq : octetsOf anyc = subnetAnycast (octetsOf c.address) c.length.val :=
            (anycastOf_eq_subnetAnycast hany_c).2.2
          by_cases hin_new : ∃ c1 ∈ new.val, c1.address = anyc
          · rw [decide_eq_true hin_new, ite_eq_left rfl] at hs2; obtain rfl := Library.ok_inj hs2
            refine hc_anyc hs1_next hs1_inv.2.1 hs1_inv.2.2 fun _ _ hni => ?_
            obtain ⟨c1, hc1, hc1e⟩ := hin_new
            exact absurd ((mem_own_iff_exists_cidr hat' _).mpr ⟨c1, hnew_val ▸ hc1, by rw [hc1e, hany_eq]⟩) hni
          · rw [decide_eq_false hin_new, ite_eq_right Bool.false_ne_true] at hs2
            have hany_v' : v'.AnswersFor p (octetsOf anyc) :=
              (answersFor_of_at hat' _).mpr ⟨c, hc_mem, Or.inr hany_c⟩
            have hany_not_v' : octetsOf anyc ∉ v'.own p := fun hmem => by
              obtain ⟨c1, hc1, hce⟩ := (mem_own_iff_exists_cidr hat' _).mp hmem
              exact hin_new ⟨c1, hnew_val.symm ▸ hc1, Ways.addrOctets_inj (by rw [places_addrOctets_eq, places_addrOctets_eq]; exact hce)⟩
            obtain ⟨hi2', _, _, hany_ins⟩ := hins_step hs1_next (fun h => by cases h) (fun _ => ⟨hany_v', hany_not_v'⟩) hs2
            -- `c`'s unicast entry survives installing `anyc` since `anyc ∉ v'.own p` and `c.address ∈ v'.own p`
            have h4c' : ∀ o0 : Std.Array U8 4#usize, c.address = .V4 o0 →
                core.num.U32.from_be_bytes o0 ∈ s2.link.addresses.val.take s2.link.addresses_len.val := fun o0 hco => by
              have hl16 := (anycastOf_eq_subnetAnycast hany_c).1; rw [hco] at hl16; simp [octetsOf, o0.property] at hl16
            have h6c' : ∀ o0 : Std.Array U8 16#usize, c.address = .V6 o0 →
                ∃ x ∈ s2.link.nd.own.val.take s2.link.nd.own_len.val, x.address = core.num.U128.from_be_bytes o0 ∧ x.anycast = false := fun o0 hco => by
              obtain ⟨x, hx, hxa, hxna⟩ := hs1_inv.2.2 o0 hco
              cases hany_v6 : anyc with
              | V4 ob => have hl := hany_c.1; rw [hany_v6] at hl; simp [octetsOf, ob.property] at hl
              | V6 ob =>
                rw [hany_v6] at hs2 hany_not_v'
                have hne : x.address ≠ core.num.U128.from_be_bytes ob := fun heq => by
                  apply hany_not_v'; change ob.val ∈ v'.own p
                  have h1 : o0.val = ob.val := by
                    have := congrArg (fun a => (core.num.U128.to_be_bytes a).val) (hxa.symm.trans heq)
                    rwa [AddressOctets.u128_to_from, AddressOctets.u128_to_from] at this
                  exact h1 ▸ (mem_own_iff_exists_cidr hat' _).mpr ⟨c, hc_mem, by rw [hco]; rfl⟩
                exact ⟨x, places_used_install_v6_preserves_other hs1_next.2.2.1.medium hs1_next.1 hs1_next.2.1
                  hs1_next.2.2.2.2.2.2.2.2.1 hx hne hs2, hxa, hxna⟩
            refine hc_anyc hi2' h4c' h6c' fun hl hlt hni h0 h1 hm => ?_
            cases hany_v6 : anyc with
            | V4 ob => have hl16 := hany_c.1; rw [hany_v6] at hl16; simp [octetsOf, ob.property] at hl16
            | V6 ob =>
              have hsix_pos : 0 < (IpGiven.sixes set'.addrs).length := by
                cases hc6 : c.address with
                | V4 o4 => rw [hc6] at hl; simp [octetsOf, o4.property] at hl
                | V6 o6 =>
                  have hmem6 : ({ address := core.num.U128.from_be_bytes o6, «prefix» := c.length } : fictionet_layer_ip.Cidr6) ∈ IpGiven.sixes set'.addrs := by
                    unfold IpGiven.sixes; exact List.mem_filterMap.mpr ⟨c, hc_mem, by simp [hc6]⟩
                  exact List.length_pos_of_mem hmem6
              rw [hany_v6] at hany_eq
              have hob_eq : ob.val = subnetAnycast (octetsOf c.address) c.length.val := hany_eq
              rw [← hob_eq] at h0 h1 hm ⊢
              exact hany_ins rfl ob hany_v6 hsix_pos h0 h1 hm
      have hat1_eq : at1.val = at_.val + 1 := by scalar_tac
      exact ih s2 ua at1 (by scalar_tac) (by scalar_tac) (hat1_eq ▸ hs1_k) hr
  obtain ⟨hi2, hx2, hb2, hnow2, hv4nd2, hv4o2, _, hv4k2, hv6nd2, _, hv6k2, hv6a2, hv6o2, howed2⟩ :=
    hloop1_run (Slice.len new).val u1 u2 0#usize (by simp) (Nat.zero_le _) hinv_loop1_init hloop1
  have hown_mem : ∀ j < u2.link.nd.own_len.val, ∀ o, u2.link.nd.own.val[j]? = some o →
      o ∈ u2.link.nd.own.val.take u2.link.nd.own_len.val := fun j hj o hg =>
    List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hj]; exact hg)
  have h8 : u2.link.nd.own.val.length = 8 := u2.link.nd.own.property
  have hlen_l : (u2.link.nd.own.val.take u2.link.nd.own_len.val).length = u2.link.nd.own_len.val := by
    rw [List.length_take, h8, Nat.min_eq_left hi2.own_len_le]
  refine ⟨hi2, hx2, hb2,
    { v4_own := hv4o2
      v4_nodup := hv4nd2
      v4_mem := fun o ho => by
        obtain ⟨c, hc, hce⟩ := (mem_own_iff_exists_cidr hat' _).mp ho
        have hcv4 : c.address = .V4 o := by
          have := (v4_octets_eq_iff (core.num.U32.from_be_bytes o) c.address).mp (hce.trans (by rw [AddressOctets.u32_to_from]))
          rwa [AddressOctets.u32_to_from] at this
        exact hv4k2 c (by rw [List.take_length]; exact hc) o hcv4
      v6_own := fun j hj o hg hna => (hv6o2 o (hown_mem j hj o hg)).1 hna
      v6_mem := fun o ho => by
        obtain ⟨c, hc, hce⟩ := (mem_own_iff_exists_cidr hat' _).mp ho
        have hcv6 : c.address = .V6 o := by
          have := (v6_octets_eq_iff (core.num.U128.from_be_bytes o) c.address).mp (hce.trans (by rw [AddressOctets.u128_to_from]))
          rwa [AddressOctets.u128_to_from] at this
        obtain ⟨x, hx, hxa, hxna⟩ := hv6k2 c (by rw [List.take_length]; exact hc) o hcv6
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        have hjlt : j < u2.link.nd.own_len.val := by rw [← hlen_l]; exact hj
        exact ⟨j, hjlt, _, by dsimp only; rw [List.getElem_take, List.getElem?_eq_getElem (by rw [h8]; have := hi2.own_len_le; omega)], hxa, hxna⟩
      v6_anycast_mem := fun s' hats' c hc hl hlt hni h0 h1 hm => by
        unfold View.At at hat' hats'; rw [hat'] at hats'; obtain rfl := Option.some.inj (Option.some.inj hats')
        obtain ⟨x, hx, hxa, hxas⟩ := hv6a2 c (by rw [List.take_length]; exact hc) hl hlt hni h0 h1 hm
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        have hjlt : j < u2.link.nd.own_len.val := by rw [← hlen_l]; exact hj
        exact ⟨j, hjlt, _, by dsimp only; rw [List.getElem_take, List.getElem?_eq_getElem (by rw [h8]; have := hi2.own_len_le; omega)], hxa, hxas⟩
      v6_answers := fun j hj o hg => (hv6o2 o (hown_mem j hj o hg)).2.1
      v6_valid := fun j hj o hg => (hv6o2 o (hown_mem j hj o hg)).2.2.1.2
      tentative_non_anycast := fun j hj o hg ht => (hv6o2 o (hown_mem j hj o hg)).2.2.1.1 ht
      own_nodup := own_nodup_of_list hi2 hv6nd2
      retrans_ms_eq := hb2.nd_retrans_ms.trans hown0.retrans_ms_eq
      unreachable_ms_eq := hb2.unreachable_ms.trans hown0.unreachable_ms_eq
      receive_limit_eq := hb2.receive_limit.trans hown0.receive_limit_eq },
    { tentative_untested := fun j hj o hg => (hv6o2 o (hown_mem j hj o hg)).2.2.2.1
      tentative_tested := fun j hj o hg => (hv6o2 o (hown_mem j hj o hg)).2.2.2.2.1
      tested_in_own := fun x hx hxp => by
        rcases x with ⟨q, a, t, optN⟩; dsimp only at hxp ⊢; subst hxp
        exact ((htested_iff a t optN).mp hx).1
      tested_nonce_eq := fun j hj o hg => (hv6o2 o (hown_mem j hj o hg)).2.2.2.2.2.1
      tentative_nonce_lt := fun j hj o hg => (hv6o2 o (hown_mem j hj o hg)).2.2.2.2.2.2.1
      duplicate_failed := fun j hj o hg => (hv6o2 o (hown_mem j hj o hg)).2.2.2.2.2.2.2.1
      failed_in_own := fun x hx hxp => by
        rcases x with ⟨q, a⟩; dsimp only at hxp ⊢; subst hxp
        exact ((hfailed_iff a).mp hx).1
      non_duplicate_not_failed := fun j hj o hg => (hv6o2 o (hown_mem j hj o hg)).2.2.2.2.2.2.2.2.1
      assigned_tested := fun j hj o hg => (hv6o2 o (hown_mem j hj o hg)).2.2.2.2.2.2.2.2.2 },
    howed2, hnow2⟩

end RouterProofs.Contained.Link
