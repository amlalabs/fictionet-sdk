import RouterProofs.Contained.Link.PlacesCreditOps
import LinkLayer.Effect.Arrive
import LinkLayer.Effect.ArriveShort
import LinkLayer.Effect.Arp
import LinkLayer.Effect.Merge
import LinkLayer.Effect.ForgetFailure
import LinkLayer.Effect.Discovery.AdmitSolicited

/-! # Resolution credit bound across `Link::arrive` on `Places`

Proves `PlacesCreditBound` preservation across `Link::arp`, `Link::arp_frame`,
`discovery::Link::found_duplicate`, `discovery::Link::solicited`,
`discovery::Link::advertised`, `discovery::Link::discovery`, and `Link::arrive`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link
open RouterProofs.Effect.Places (PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. ARP arrival (`forget_failure`, `learn`, `arp`, `arp_frame`) -/

private theorem placesCreditBound_owe {s s' : PLink} {item : Owed} {b : Bool}
    (hcb : PlacesCreditBound s) (h : Link.owe Effect.Places.placesMem s item = ok (b, s')) :
    PlacesCreditBound s' := by
  unfold Link.owe at h
  obtain ⟨⟨places, back⟩, _, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  change (if _ then _ else _) = ok (b, s') at h
  split at h
  · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact hcb
  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact hcb

private theorem placesCreditBound_owe_nd {s s' : PLink} {out : ndwire.NdOut} {b : Bool}
    (hcb : PlacesCreditBound s) (h : discovery.Link.owe_nd Effect.Places.placesMem s out = ok (b, s')) :
    PlacesCreditBound s' := by
  unfold discovery.Link.owe_nd at h
  obtain ⟨bw, _, h⟩ := Library.bind_ok_inv h
  cases bw with
  | true => simp only [↓reduceIte] at h; exact placesCreditBound_owe hcb h
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact hcb

private theorem placesCreditBound_forget_failure {s s' : PLink} {addr : U32}
    (hcb : PlacesCreditBound s) (h : Link.forget_failure Effect.Places.placesMem s addr = ok s') :
    PlacesCreditBound s' := by
  have hloop : ∀ (k : Nat) (rows left : Slice Neighbour) (i : Usize),
      rows.val.length - i.val = k → i.val ≤ rows.val.length →
      Link.forget_failure_loop addr rows i = ok left →
      left.val.length = rows.val.length ∧
      left.val.countP (fun r => LinkEffect.isPending r.kept) = rows.val.countP (fun r => LinkEffect.isPending r.kept) := by
    intro k; induction k with
    | zero =>
      intro rows left i hk hle hr
      rw [Link.forget_failure_loop.eq_1, ite_eq_right (by scalar_tac)] at hr
      obtain rfl := Library.ok_inj hr; exact ⟨rfl, rfl⟩
    | succ k ih =>
      intro rows left i hk hle hr
      have hlt : i < Slice.len rows := by scalar_tac
      rw [Link.forget_failure_loop.eq_1, ite_eq_left hlt] at hr
      obtain ⟨r, hr0, hr⟩ := Library.bind_ok_inv hr
      split at hr
      · obtain ⟨⟨n1, put⟩, him, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
        obtain ⟨i1, hi1, hr⟩ := Library.bind_ok_inv hr
        have hi1v : i1.val = i.val + 1 := by rw [Library.add_val hi1]; rfl
        obtain ⟨⟨r0, put0⟩, him0, hr0v, hput0v⟩ := LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec rows i (by scalar_tac))
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (him.symm.trans him0)
        let r' : Neighbour := { n1 with failed := NO_NEIGHBOUR.failed }
        have hputval : (put r').val = rows.val.set i.val r' := by rw [hput0v]; simp [Slice.set, Slice.setAtNat]
        have hlen1 : (put r').val.length = rows.val.length := by rw [hputval, List.length_set]
        obtain ⟨hlenL, hcntL⟩ := ih (put r') left i1 (by omega) (by omega) hr
        have hget : rows.val[i.val]? = some n1 := by rw [List.getElem?_eq_getElem (by omega), ← hr0v]
        have hsp := countP_set_split rows.val i.val r' n1 (fun x => LinkEffect.isPending x.kept) hget
        have hkept_eq : LinkEffect.isPending r'.kept = LinkEffect.isPending n1.kept := rfl
        rw [hkept_eq] at hsp
        exact ⟨hlenL.trans hlen1, by rw [hcntL, hputval]; omega⟩
      · obtain ⟨i1, hi1, hr⟩ := Library.bind_ok_inv hr
        have hi1v : i1.val = i.val + 1 := by rw [Library.add_val hi1]; rfl
        exact ih rows left i1 (by omega) (by omega) hr
  cases (LinkEffect.forget_failure_effect Effect.Places.placesMem s s' addr).mp h with
  | @ran _ left _ _ asMut hforgets _ =>
    change Array.Insts.CoreConvertAsMutSlice.as_mut s.neighbours = ok (_, _) at asMut
    rw [LinkLayerState.array_as_mut_eq] at asMut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj asMut
    obtain ⟨hlenL, hcntL⟩ := hloop _ s.neighbours.to_slice left 0#usize rfl (Nat.zero_le _) hforgets
    have hback : (LinkLayerState.arrayMutBack s.neighbours left).val = left.val :=
      LinkLayerState.arrayMutBack_val _ _ (by rw [hlenL]; simp [Array.val_to_slice, s.neighbours.property])
    unfold PlacesCreditBound pending4Count pending6Count at hcb ⊢
    rw [hback, hcntL]; simpa [Array.val_to_slice] using hcb

private theorem placesCreditBound_learn {s s' : PLink} {addr : U32} {link : Std.Array U8 6#usize}
    {now : U64} {ins : Insert} {ann : Announced} {b : Bool}
    (hcb : PlacesCreditBound s) (h : Link.merge Effect.Places.placesMem s addr link now ins ann = ok (b, s')) :
    PlacesCreditBound s' := by
  cases (LinkEffect.merge_effect Effect.Places.placesMem s addr link now ins ann b s').mp h with
  | group _ | refused _ _ _ _ _ | locked _ _ _ _ _ _ _ => exact hcb
  | full _ _ _ _ _ hforg _ _ => exact placesCreditBound_forget_failure hcb hforg
  | @merged _ at_ _ _ _ _ n put _ _ _ _ _ _ _ _ asMut write hrem =>
    change Array.Insts.CoreConvertAsMutSlice.as_mut s.neighbours = ok (_, _) at asMut
    rw [LinkLayerState.array_as_mut_eq] at asMut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj asMut
    let n' : Neighbour := { n with link := link, «until» := LinkEffect.mergeUntil now s.keep_ms, updated := now }
    obtain ⟨_, hget, hback⟩ := places_slice_index_mut_set s.neighbours write n'
    have hfr := ((LinkEffect.remember_neighbour_effect Effect.Places.placesMem _ _ _).mp hrem).frame
    have hcb1 : PlacesCreditBound { s with neighbours := LinkLayerState.arrayMutBack s.neighbours (put n') } := by
      unfold PlacesCreditBound pending4Count pending6Count at hcb ⊢
      dsimp only
      have hle := countP_set_of_imp s.neighbours.val at_.val n' n (fun r => LinkEffect.isPending r.kept) hget id
      rw [hback]; omega
    exact placesCreditBound_frame hcb1 (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
  | @added _ _ at1 used1 before _ _ n put s1 _ _ _ _ _ _ hforg _ _ _ _ asMut write hrem =>
    have hcb1 := placesCreditBound_forget_failure hcb hforg
    change Array.Insts.CoreConvertAsMutSlice.as_mut s1.neighbours = ok (_, _) at asMut
    rw [LinkLayerState.array_as_mut_eq] at asMut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj asMut
    let n' : Neighbour := LinkEffect.mergedRow n addr link (LinkEffect.mergeUntil now s.keep_ms) now before.1 before.2
    obtain ⟨_, hget, hback⟩ := places_slice_index_mut_set s1.neighbours write n'
    have hfr := ((LinkEffect.remember_neighbour_effect Effect.Places.placesMem _ _ _).mp hrem).frame
    let s2 : PLink := { s1 with neighbours := LinkLayerState.arrayMutBack s1.neighbours (put n'), neighbours_used := LinkEffect.grownUsed s1.neighbours_used used1 }
    have hcb2 : PlacesCreditBound s2 := by
      unfold PlacesCreditBound pending4Count pending6Count at hcb1 ⊢
      dsimp only [s2]
      have hle := countP_set_of_imp s1.neighbours.val at1.val n' n (fun r => LinkEffect.isPending r.kept) hget
        (by intro hc; simp [n', LinkEffect.mergedRow, LinkEffect.isPending] at hc)
      rw [hback]; omega
    exact placesCreditBound_frame hcb2 (by rw [hfr]) (by rw [hfr]) (by rw [hfr])

private theorem placesCreditBound_arp {s s' : PLink} {now : U64} {p : Slice U8}
    (hcb : PlacesCreditBound s) (h : Link.arp Effect.Places.placesMem s now p = ok s') :
    PlacesCreditBound s' := by
  cases (LinkEffect.arp_effect Effect.Places.placesMem s now p s').mp h with
  | undecoded _ | refused _ _ _ _ | unaddressed _ _ _ _ _ | badSender _ _
  | groupSender _ _ _ _ _ | groupTarget _ _ _ _ _ _ => exact hcb
  | elsewhere _ _ _ _ _ _ hmerge _ => exact placesCreditBound_learn hcb hmerge
  | toUs _ _ _ _ _ _ hmerge _ hadd hans =>
    have h1 := placesCreditBound_learn hcb hmerge
    cases hadd with
    | merged =>
      cases hans with
      | request _ howe => exact placesCreditBound_owe h1 howe
      | other _ _ => exact h1
    | added hlearn =>
      have h2 := placesCreditBound_learn h1 hlearn
      cases hans with
      | request _ howe => exact placesCreditBound_owe h2 howe
      | other _ _ => exact h2

private theorem placesCreditBound_prune_owed {s s' : PLink} {now : U64}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (hmed : s.medium ≠ .Ip)
    (hcb : PlacesCreditBound s) (h : discovery.Link.prune_owed Effect.Places.placesMem s now = ok s') :
    PlacesLinkInv s' ∧ Top.ExtraSettleInv s' ∧ s'.medium ≠ .Ip ∧ PlacesCreditBound s' := by
  rw [LinkEffect.prune_owed_eq] at h
  obtain ⟨st, hst, hexp⟩ := Library.bind_ok_inv h
  have hst_inv : PlacesLinkInv st ∧ Top.ExtraSettleInv st ∧ st.medium ≠ .Ip ∧ PlacesCreditBound st := by
    split at hst
    · have hx := Top.places_timers_extra_inv hinv hextra hst
      exact ⟨(Top.places_timers_inv hinv hst).1, hx.1, hx.2.2.1.symm ▸ hmed,
        (placesCreditBound_timers_and_quiet hinv hextra hmed hcb hst).1⟩
    · obtain rfl := Library.ok_inj hst; exact ⟨hinv, hextra, hmed, hcb⟩
  have hk := LinkEffect.expire_anycast_owed_keeps_parts Effect.Places.placesMem hexp
  have hi' : PlacesLinkInv s' := (Top.places_expire_anycast_owed_inv hst_inv.1 hexp).1
  have hx' : Top.ExtraSettleInv s' := (Top.places_expire_anycast_owed_extra_inv hst_inv.2.1 hexp).1
  exact ⟨hi', hx', hk.medium.symm ▸ hst_inv.2.2.1,
    placesCreditBound_frame hst_inv.2.2.2 hk.neighbours (congrArg nd.Nd.cache hk.nd) (by rw [hk.owed_up_len])⟩

private theorem placesCreditBound_arp_frame {s s' : PLink} {p : Slice U8}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (hmed : s.medium ≠ .Ip)
    (hcb : PlacesCreditBound s) (h : Link.arp_frame Effect.Places.placesMem s p = ok s') :
    PlacesCreditBound s' := by
  unfold Link.arp_frame at h
  obtain ⟨sl0, hsl0, h⟩ := Library.bind_ok_inv h
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.owed = ok sl0 at hsl0
  rw [LinkLayerState.array_as_ref_eq] at hsl0; obtain rfl := Library.ok_inj hsl0
  obtain ⟨s1, hs1, h⟩ := Library.bind_ok_inv h
  have hcb1 : PlacesCreditBound s1 := by
    split at hs1
    · obtain ⟨st, hst, hpr⟩ := Library.bind_ok_inv hs1
      have hst_inv : PlacesLinkInv st ∧ Top.ExtraSettleInv st ∧ st.medium ≠ .Ip ∧ PlacesCreditBound st := by
        split at hst
        · have hx := Top.places_timers_extra_inv hinv hextra hst
          exact ⟨(Top.places_timers_inv hinv hst).1, hx.1, hx.2.2.1.symm ▸ hmed,
            (placesCreditBound_timers_and_quiet hinv hextra hmed hcb hst).1⟩
        · obtain rfl := Library.ok_inj hst; exact ⟨hinv, hextra, hmed, hcb⟩
      exact (placesCreditBound_prune_owed hst_inv.1 hst_inv.2.1 hst_inv.2.2.1 hst_inv.2.2.2 hpr).2.2.2
    · obtain rfl := Library.ok_inj hs1; exact hcb
  obtain ⟨sl1, hsl1, h⟩ := Library.bind_ok_inv h
  change (if _ then _ else _) = ok s' at h
  split at h
  · obtain ⟨ba, _, h⟩ := Library.bind_ok_inv h
    split at h
    · obtain rfl := Library.ok_inj h; exact hcb1
    · exact placesCreditBound_arp hcb1 h
  · exact placesCreditBound_arp hcb1 h

/-! ## 2. Neighbor Discovery arrival (`found_duplicate`, `solicited`, `advertised`, `discovery`) -/

private theorem placesCreditBound_found_duplicate {s s' : PLink} {at_ : Usize}
    (hinv : PlacesLinkInv s) (hcb : PlacesCreditBound s)
    (h : discovery.Link.found_duplicate Effect.Places.placesMem s at_ = ok s') :
    PlacesCreditBound s' := by
  unfold discovery.Link.found_duplicate at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨⟨b, s1⟩, howe, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain rfl := Library.ok_inj h
  have hu1 : s.upward_notices = 16#usize := hinv.upward_notices_eq
  cases (LinkEffect.owe_up_effect Effect.Places.placesMem _ _ b s1).mp howe with
  | full _ => exact hcb
  | @queued _ _ len _ _ _ hroom _ _ _ _ hcnt =>
    have hv : len.val ≤ 16 := by dsimp only at hroom; rw [hu1] at hroom; rw [hcnt]; scalar_tac
    exact placesCreditBound_of_owed_up_le_16 hv

private theorem places_nd_entry_some_pending {s : PLink} {addr : U128} {b : nd.Entry}
    (h : nd.Nd.entry Effect.Places.placesMem s.nd addr = ok (some b)) (hinc : b.reach = .Incomplete) :
    ∃ j < 8, ∃ nb, s.nd.cache.val[j]? = some nb ∧ isPending6 nb = true ∧ nb.address = addr := by
  unfold nd.Nd.entry at h
  obtain ⟨at_, hpl, h⟩ := Library.bind_ok_inv h
  obtain ⟨sl, hsl, h⟩ := Library.bind_ok_inv h
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok sl at hsl
  rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
  dsimp only at h
  rw [show Slice.len s.nd.cache.to_slice = 8#usize from
    UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, Array.val_to_slice, s.nd.cache.property])] at h
  by_cases h8 : at_ = 8#usize
  · rw [ite_eq_left h8] at h; cases Library.ok_inj h
  · rw [ite_eq_right h8] at h
    obtain ⟨row, hrow, h⟩ := Library.bind_ok_inv h
    obtain ⟨hlt, hget⟩ := places_slice_get_eq s.nd.cache hrow
    have hlt8 : at_.val < 8 := by rw [s.nd.cache.property] at hlt; scalar_tac
    obtain ⟨_, hfound, _⟩ := Top.places_nd_place_spec hpl
    obtain ⟨ha0, hmap⟩ := hfound hlt8
    rw [hget] at hmap; dsimp only [Option.map] at hmap
    have hna : row.address = addr := Option.some.inj hmap
    cases hrf : row.failed with
    | true => rw [hrf, ite_eq_left rfl] at h; cases Library.ok_inj h
    | false =>
      rw [hrf, ite_eq_right Bool.false_ne_true] at h
      obtain rfl := Option.some.inj (Library.ok_inj h)
      exact ⟨at_.val, hlt8, row, hget, (isPending6_eq_true row).mpr ⟨hna.symm ▸ ha0, hrf, hinc⟩, hna⟩

private theorem placesCreditBound_solicited {s s' : PLink} {now : U64}
    {env : ndwire.Envelope} {target : U128} {rd : ndwire.Read}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (hmed : s.medium ≠ .Ip)
    (hcb : PlacesCreditBound s)
    (h : discovery.Link.solicited Effect.Places.placesMem s now env target rd = ok s') :
    PlacesCreditBound s' := by
  have hns : ∀ bef aft, nd.ns_learn env.source rd.slla bef = ok aft →
      ∀ en, aft = some en → en.reach = .Incomplete → ∃ b, bef = some b ∧ b.reach = .Incomplete := by
    intro bef aft hlrn en heq hinc
    unfold nd.ns_learn at hlrn
    split at hlrn
    · obtain rfl := Library.ok_inj hlrn; exact ⟨en, heq, hinc⟩
    · cases hslla : rd.slla with
      | none => rw [hslla] at hlrn; obtain rfl := Library.ok_inj hlrn; exact ⟨en, heq, hinc⟩
      | some _ =>
        rw [hslla] at hlrn
        cases bef with
        | none => obtain rfl := Library.ok_inj hlrn; cases heq; cases hinc
        | some b =>
          dsimp only at hlrn
          obtain ⟨_, _, hlrn⟩ := Library.bind_ok_inv hlrn
          split at hlrn
          · obtain rfl := Library.ok_inj hlrn; obtain rfl := Option.some.inj heq; exact ⟨b, rfl, hinc⟩
          · obtain rfl := Library.ok_inj hlrn; cases heq; cases hinc
  unfold discovery.Link.solicited at h
  obtain ⟨at', _, h⟩ := Library.bind_ok_inv h
  by_cases heq : at' = s.nd.own_len
  · rw [ite_eq_left heq] at h; obtain rfl := Library.ok_inj h; exact hcb
  · rw [ite_eq_right heq] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨own, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨_, b0⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    cases b0 with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨b1, _, h⟩ := Library.bind_ok_inv h
      cases b1 with
      | true => simp only [↓reduceIte] at h; exact placesCreditBound_found_duplicate hinv hcb h
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; obtain rfl := Library.ok_inj h; exact hcb
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b1, _, h⟩ := Library.bind_ok_inv h
      cases b1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; obtain rfl := Library.ok_inj h; exact hcb
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨⟨b2, s1⟩, hadm, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
        have h1 : PlacesLinkInv s1 ∧ Top.ExtraSettleInv s1 ∧ s1.medium ≠ .Ip ∧ PlacesCreditBound s1 := by
          cases (LinkEffect.admit_solicited_effect Effect.Places.placesMem s now b2 s1).mp hadm with
          | run _ hpr _ =>
            cases hpr with
            | spare _ => exact ⟨hinv, hextra, hmed, hcb⟩
            | pruned _ hprune => exact placesCreditBound_prune_owed hinv hextra hmed hcb hprune
        cases b2 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; obtain rfl := Library.ok_inj h; exact h1.2.2.2
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨bef, hbef, h⟩ := Library.bind_ok_inv h
          obtain ⟨aft, hlrn, h⟩ := Library.bind_ok_inv h
          obtain ⟨s2d, happ, h⟩ := Library.bind_ok_inv h
          have hcb2d : PlacesCreditBound s2d :=
            placesCreditBound_apply6 h1.1 h1.2.1 h1.2.2.2 (fun hc => by simp [LinkEffect.no_actions_eq] at hc)
              (fun en hen hinc hno => by
                obtain ⟨b, rfl, hbinc⟩ := hns bef aft hlrn en hen hinc
                obtain ⟨j, hj, nb, hget, hp, hna⟩ := places_nd_entry_some_pending hbef hbinc
                have hpp := (isPending6_eq_true nb).mp hp
                exact (hno nb (List.mem_of_getElem? hget) hna hpp.2.1 hpp.2.2).elim) happ
          obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
          obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
          obtain ⟨o1, _, h⟩ := Library.bind_ok_inv h
          cases o1 with
          | none => obtain rfl := Library.ok_inj h; exact hcb2d
          | some _ =>
            dsimp only at h
            obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
            split at h
            · obtain ⟨⟨_, s3⟩, howe, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
              obtain rfl := Library.ok_inj h; exact placesCreditBound_owe_nd hcb2d howe
            · obtain ⟨⟨_, s3⟩, howe, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
              obtain rfl := Library.ok_inj h; exact placesCreditBound_owe_nd hcb2d howe

private theorem placesCreditBound_advertised {s s' : PLink} {now : U64}
    {target : U128} {flags : Bool × Bool × Bool} {tlla : Option (Std.Array U8 6#usize)}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (hcb : PlacesCreditBound s)
    (h : discovery.Link.advertised Effect.Places.placesMem s now target flags tlla = ok s') :
    PlacesCreditBound s' := by
  have hna : ∀ (r sol ov : Bool) (hcf : Result discovery.Confirmed),
      (do
        let before ← nd.Nd.entry Effect.Places.placesMem s.nd target
        let (after1, actions) ← nd.na_update r sol ov tlla before
        let confirmed ← hcf
        discovery.Link.apply6 Effect.Places.placesMem s now target after1 actions confirmed) = ok s' →
      PlacesCreditBound s' := by
    intro r sol ov hcf h1
    obtain ⟨before, hbef, h1⟩ := Library.bind_ok_inv h1
    obtain ⟨⟨aft, act⟩, hupd, h1⟩ := Library.bind_ok_inv h1; simp only [Std.uncurry_apply_pair] at h1
    obtain ⟨conf, _, h1⟩ := Library.bind_ok_inv h1
    have hprops : act.queued ≠ .Unreachable ∧
        (∀ en, aft = some en → en.reach = .Incomplete → ∃ b, before = some b ∧ b.reach = .Incomplete) := by
      unfold nd.na_update at hupd
      cases before with
      | none => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hupd; exact ⟨by simp [LinkEffect.no_actions_eq], fun _ hc => by cases hc⟩
      | some b =>
        dsimp only at hupd
        obtain ⟨⟨_, _⟩, _, hupd⟩ := Library.bind_ok_inv hupd; simp only [Std.uncurry_apply_pair] at hupd
        obtain ⟨_, _, hupd⟩ := Library.bind_ok_inv hupd
        obtain ⟨⟨_, b1⟩, hrc, hupd⟩ := Library.bind_ok_inv hupd; simp only [Std.uncurry_apply_pair] at hupd
        cases hbrc : b.reach with
        | Incomplete =>
          rw [hbrc] at hrc; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrc
          simp only [↓reduceIte] at hupd; unfold nd.na_incomplete at hupd
          cases tlla with
          | none => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hupd; exact ⟨by simp [LinkEffect.no_actions_eq], fun _ _ _ => ⟨b, rfl, hbrc⟩⟩
          | some _ =>
            dsimp only at hupd
            obtain ⟨_, _, hupd⟩ := Library.bind_ok_inv hupd
            obtain ⟨_, _, hupd⟩ := Library.bind_ok_inv hupd
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hupd
            exact ⟨(by intro hc; cases hc), fun _ _ _ => ⟨b, rfl, hbrc⟩⟩
        | Reachable | Stale | Delay | Probe =>
          rw [hbrc] at hrc; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrc
          simp only [Bool.false_eq_true, ↓reduceIte] at hupd; unfold nd.na_complete at hupd
          obtain ⟨⟨en1, ch1⟩, hen1, hupd⟩ := Library.bind_ok_inv hupd; simp only [Std.uncurry_apply_pair] at hupd
          have hen1_r : en1.reach = b.reach := by
            cases tlla with
            | none => obtain ⟨rfl, _⟩ := Library.ok_pair_inj hen1; exact hbrc.symm
            | some _ => dsimp only at hen1; obtain ⟨_, _, hen1⟩ := Library.bind_ok_inv hen1; obtain ⟨rfl, _⟩ := Library.ok_pair_inj hen1; exact hbrc.symm
          obtain ⟨⟨en2, _⟩, hen2, hupd⟩ := Library.bind_ok_inv hupd; simp only [Std.uncurry_apply_pair] at hupd
          have hen2_r : en2.reach = b.reach := by cases tlla <;> (obtain ⟨rfl, _⟩ := Library.ok_pair_inj hen2; exact hen1_r)
          obtain ⟨act1, hact1, hupd⟩ := Library.bind_ok_inv hupd
          have hno_u : act1.queued ≠ .Unreachable := by
            split at hact1
            · obtain rfl := Library.ok_inj hact1; simp [LinkEffect.no_actions_eq]
            · obtain rfl := Library.ok_inj hact1; intro hc; cases hc
          obtain ⟨⟨_, rch⟩, hrch, hupd⟩ := Library.bind_ok_inv hupd; simp only [Std.uncurry_apply_pair] at hupd
          have hrch_ni : rch ≠ .Incomplete := by
            split at hrch
            · obtain ⟨⟨r1, b2⟩, hr1, hrch⟩ := Library.bind_ok_inv hrch; simp only [Std.uncurry_apply_pair] at hrch
              have hr1_eq : r1 = en2.reach := by cases h2 : en2.reach <;> rw [h2] at hr1 <;> exact (Library.ok_pair_inj hr1).1.symm
              obtain ⟨r2, hr2, hrch⟩ := Library.bind_ok_inv hrch; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrch
              cases b2 with
              | true => simp only [↓reduceIte] at hr2; obtain rfl := Library.ok_inj hr2; intro hc; cases hc
              | false => simp only [Bool.false_eq_true, ↓reduceIte] at hr2; obtain rfl := Library.ok_inj hr2; rw [hr1_eq, hen2_r, hbrc]; intro hc; cases hc
            · cases sol with
              | true => simp only [↓reduceIte] at hrch; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrch; intro hc; cases hc
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hrch
                cases ch1 with
                | true => simp only [↓reduceIte] at hrch; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrch; intro hc; cases hc
                | false => simp only [Bool.false_eq_true, ↓reduceIte] at hrch; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrch; rw [hen2_r, hbrc]; intro hc; cases hc
          obtain ⟨⟨_, _⟩, _, hupd⟩ := Library.bind_ok_inv hupd; simp only [Std.uncurry_apply_pair] at hupd
          split at hupd
          · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hupd; exact ⟨hno_u, fun _ heq hinc => by cases heq; exact absurd hinc hrch_ni⟩
          · obtain ⟨_, _, hupd⟩ := Library.bind_ok_inv hupd; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hupd
            exact ⟨hno_u, fun _ heq hinc => by cases heq; exact absurd hinc hrch_ni⟩
    exact placesCreditBound_apply6 hinv hextra hcb (fun hc => absurd hc hprops.1) (fun en hen hinc hno => by
      obtain ⟨b, rfl, hbinc⟩ := hprops.2 en hen hinc
      obtain ⟨j, hj, nb, hget, hp, hna⟩ := places_nd_entry_some_pending hbef hbinc
      have hpp := (isPending6_eq_true nb).mp hp
      exact (hno nb (List.mem_of_getElem? hget) hna hpp.2.1 hpp.2.2).elim) h1
  unfold discovery.Link.advertised at h
  obtain ⟨at', _, h⟩ := Library.bind_ok_inv h
  rcases flags with ⟨r, sol, ov⟩
  by_cases hlt : at' < s.nd.own_len
  · rw [ite_eq_left hlt] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨_, b0⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    cases b0 with
    | true => simp only [↓reduceIte] at h; exact placesCreditBound_found_duplicate hinv hcb h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b1, _, h⟩ := Library.bind_ok_inv h
      cases b1 with
      | true => simp only [↓reduceIte] at h; obtain rfl := Library.ok_inj h; exact hcb
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact hna r sol ov _ h
  · rw [ite_eq_right hlt] at h; exact hna r sol ov _ h

private theorem placesCreditBound_discovery {s s' : PLink} {now : U64}
    {src : Std.Array U8 6#usize} {p : Slice U8} {b : Bool}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (hmed : s.medium ≠ .Ip)
    (hcb : PlacesCreditBound s)
    (h : discovery.Link.discovery Effect.Places.placesMem s now src p = ok (b, s')) :
    PlacesCreditBound s' := by
  unfold discovery.Link.discovery at h
  obtain ⟨bdis, _, h⟩ := Library.bind_ok_inv h
  cases bdis with
  | true => simp only [↓reduceIte] at h; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact hcb
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨o, _, h⟩ := Library.bind_ok_inv h
    cases o with
    | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact hcb
    | some env =>
      dsimp only at h
      obtain ⟨s1, hs1, h⟩ := Library.bind_ok_inv h
      have h1 : PlacesLinkInv s1 ∧ Top.ExtraSettleInv s1 ∧ s1.medium ≠ .Ip ∧ PlacesCreditBound s1 := by
        split at hs1
        · have hx := Top.places_timers_extra_inv hinv hextra hs1
          exact ⟨(Top.places_timers_inv hinv hs1).1, hx.1, hx.2.2.1.symm ▸ hmed,
            (placesCreditBound_timers_and_quiet hinv hextra hmed hcb hs1).1⟩
        · obtain rfl := Library.ok_inj hs1; exact ⟨hinv, hextra, hmed, hcb⟩
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact h1.2.2.2
      · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨ord, _, h⟩ := Library.bind_ok_inv h
        cases ord with
        | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact h1.2.2.2
        | some rd =>
          dsimp only at h
          obtain ⟨s2, hs2, h⟩ := Library.bind_ok_inv h
          have h2 : PlacesLinkInv s2 ∧ Top.ExtraSettleInv s2 ∧ s2.medium ≠ .Ip ∧ PlacesCreditBound s2 := by
            split at hs2
            · have hk := LinkEffect.expire_anycast_owed_keeps_parts Effect.Places.placesMem hs2
              exact ⟨(Top.places_expire_anycast_owed_inv h1.1 hs2).1,
                (Top.places_expire_anycast_owed_extra_inv h1.2.1 hs2).1,
                hk.medium.symm ▸ h1.2.2.1,
                placesCreditBound_frame h1.2.2.2 hk.neighbours (congrArg nd.Nd.cache hk.nd) (by rw [hk.owed_up_len])⟩
            · obtain rfl := Library.ok_inj hs2; exact h1
          cases hrh : rd.header with
          | RouterSolicitation =>
            rw [hrh] at h; dsimp only at h
            obtain ⟨s3, hrs, h⟩ := Library.bind_ok_inv h; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h
            unfold discovery.Link.router_solicited at hrs
            obtain ⟨_, _, hrs⟩ := Library.bind_ok_inv hrs
            split at hrs
            · obtain rfl := Library.ok_inj hrs; exact h2.2.2.2
            · obtain ⟨oent, hent, hrs⟩ := Library.bind_ok_inv hrs
              obtain ⟨o1, hlearn, hrs⟩ := Library.bind_ok_inv hrs
              cases o1 with
              | none => obtain rfl := Library.ok_inj hrs; exact h2.2.2.2
              | some entry =>
                refine placesCreditBound_apply6 h2.1 h2.2.1 h2.2.2.2 (by simp [LinkEffect.no_actions_eq]) ?_ hrs
                intro en hen hinc hno
                obtain rfl := Option.some.inj hen
                exfalso
                unfold nd.ns_learn at hlearn
                split at hlearn
                · have hbe := Library.ok_inj hlearn
                  obtain ⟨_, _, nb, hget, hp, hna⟩ := places_nd_entry_some_pending (b := entry) (hbe ▸ hent) hinc
                  have hpp := (isPending6_eq_true nb).mp hp
                  exact hno nb (List.mem_of_getElem? hget) hna hpp.2.1 hpp.2.2
                · cases hsll : rd.slla with
                  | none =>
                    rw [hsll] at hlearn; have hbe := Library.ok_inj hlearn
                    obtain ⟨_, _, nb, hget, hp, hna⟩ := places_nd_entry_some_pending (b := entry) (hbe ▸ hent) hinc
                    have hpp := (isPending6_eq_true nb).mp hp
                    exact hno nb (List.mem_of_getElem? hget) hna hpp.2.1 hpp.2.2
                  | some _ =>
                    rw [hsll] at hlearn
                    cases ho : oent with
                    | none => rw [ho] at hlearn; have := Option.some.inj (Library.ok_inj hlearn); rw [← this] at hinc; cases hinc
                    | some e0 =>
                      rw [ho] at hlearn; obtain ⟨_, _, hlearn⟩ := Library.bind_ok_inv hlearn
                      split at hlearn
                      · have hbe := Option.some.inj (Library.ok_inj hlearn)
                        obtain ⟨_, _, nb, hget, hp, hna⟩ := places_nd_entry_some_pending (b := e0) (ho ▸ hent) (hbe ▸ hinc)
                        have hpp := (isPending6_eq_true nb).mp hp
                        exact hno nb (List.mem_of_getElem? hget) hna hpp.2.1 hpp.2.2
                      · have := Option.some.inj (Library.ok_inj hlearn); rw [← this] at hinc; cases hinc
          | RouterAdvertisement _ _ _ _ _ _ =>
            rw [hrh] at h; dsimp only at h
            obtain ⟨s3, hra, h⟩ := Library.bind_ok_inv h; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h
            unfold discovery.Link.router_advertised at hra
            rw [Effect.Interface.places_is_router, Std.bind_ok, ite_eq_left rfl] at hra
            obtain rfl := Library.ok_inj hra; exact h2.2.2.2
          | Redirect _ _ =>
            rw [hrh] at h; dsimp only at h
            obtain ⟨s3, hred, h⟩ := Library.bind_ok_inv h; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h
            unfold discovery.Link.redirected at hred
            rw [Effect.Interface.places_is_router, Std.bind_ok, ite_eq_left rfl] at hred
            obtain rfl := Library.ok_inj hred; exact h2.2.2.2
          | NeighborSolicitation tgt =>
            rw [hrh] at h; dsimp only at h
            obtain ⟨s3, hsol, h⟩ := Library.bind_ok_inv h; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h
            exact placesCreditBound_solicited h2.1 h2.2.1 h2.2.2.1 h2.2.2.2 hsol
          | NeighborAdvertisement r sol ov tgt =>
            rw [hrh] at h; dsimp only at h
            obtain ⟨s3, hadv, h⟩ := Library.bind_ok_inv h; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h
            exact placesCreditBound_advertised h2.1 h2.2.1 h2.2.2.2 hadv

/-! ## 3. Top-level `Link::arrive` preservation -/

theorem placesCreditBound_arrive {s s' : PLink} {now : U64}
    {below : fictionet_interface_frames.Wire (Slice U8)} {a}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (hcb : PlacesCreditBound s)
    (hrun : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      Effect.Places.placesMem s now below = ok (a, s')) :
    PlacesCreditBound s' := by
  have hclient : ∀ {s1 : PLink} {src : Std.Array U8 6#usize} {kind : U16}
      {cast : fictionet_interface_packets.LinkCast} {bytes : Slice U8},
      PlacesLinkInv s1 → Top.ExtraSettleInv s1 → s1.medium ≠ .Ip → PlacesCreditBound s1 →
      Link.client Effect.Places.placesMem s1 src kind cast bytes = ok (a, s') →
      PlacesCreditBound s' := by
    intro s1 src kind cast bytes hi1 hx1 hm1 hc1 hcli
    unfold Link.client at hcli
    obtain ⟨bown, _, hcli⟩ := Library.bind_ok_inv hcli
    cases bown with
    | true => simp only [↓reduceIte] at hcli; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hcli; exact hc1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcli
      obtain ⟨o, _, hcli⟩ := Library.bind_ok_inv hcli
      cases o with
      | none =>
        dsimp only at hcli
        split at hcli
        · obtain ⟨s2, ha, hcli⟩ := Library.bind_ok_inv hcli; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hcli
          exact placesCreditBound_arp_frame hi1 hx1 hm1 hc1 ha
        · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hcli; exact hc1
      | some _ =>
        dsimp only at hcli
        split at hcli
        · obtain ⟨bdis, _, hcli⟩ := Library.bind_ok_inv hcli
          cases bdis with
          | true => simp only [↓reduceIte] at hcli; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hcli; exact hc1
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hcli
            obtain ⟨⟨_, s2⟩, hd, hcli⟩ := Library.bind_ok_inv hcli; simp only [Std.uncurry_apply_pair] at hcli
            split at hcli <;> (obtain ⟨_, rfl⟩ := Library.ok_pair_inj hcli; exact placesCreditBound_discovery hi1 hx1 hm1 hc1 hd)
        · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hcli; exact hc1
  cases LinkEffect.arrive_to_run Effect.Places.placesMem s now below (a, s') hrun with
  | overLimitIp _ _ _ | ip _ _ _ _ => exact hcb
  | overLimitEth _ hmed hadv _ | fast4 _ hmed hadv _ _ _ =>
    have hcopy : { s with medium := .Ethernet } = s := by cases s; simp only at hmed; subst hmed; rfl
    rw [hcopy] at hadv; exact placesCreditBound_advance hcb hadv
  | @short _ s1 _ _ hmed hadv _ _ _ hshort =>
    have hcopy : { s with medium := .Ethernet } = s := by cases s; simp only at hmed; subst hmed; rfl
    rw [hcopy] at hadv
    have hi1 := Effect.Interface.places_advance_inv hinv hadv
    have hx1 := Top.places_advance_extra_inv hextra hadv
    have hc1 := placesCreditBound_advance hcb hadv
    have hm1 : s1.medium ≠ .Ip := by rw [LinkEffect.advance_eq] at hadv; obtain rfl := Library.ok_inj hadv; dsimp only [LinkEffect.advancedLink]; rw [hmed]; intro hc; cases hc
    rcases LinkEffect.arrive_short_client_or_drop hshort with heq | ⟨_, _, _, _, hcli⟩
    · obtain ⟨_, rfl⟩ := Prod.mk.inj heq; exact hc1
    · exact hclient hi1 hx1 hm1 hc1 hcli
  | @eth _ s1 _ _ hmed hadv _ hethRun _ _ =>
    have hcopy : { s with medium := .Ethernet } = s := by cases s; simp only at hmed; subst hmed; rfl
    rw [hcopy] at hadv
    have hi1 := Effect.Interface.places_advance_inv hinv hadv
    have hx1 := Top.places_advance_extra_inv hextra hadv
    have hc1 := placesCreditBound_advance hcb hadv
    have hm1 : s1.medium ≠ .Ip := by rw [LinkEffect.advance_eq] at hadv; obtain rfl := Library.ok_inj hadv; dsimp only [LinkEffect.advancedLink]; rw [hmed]; intro hc; cases hc
    cases hethRun with
    | decodeErr _ | tagged _ _ | otherUnicast _ _ _ _ | llc _ _ _ _ _ _ => exact hc1
    | client _ _ _ _ _ _ _ hcli => exact hclient hi1 hx1 hm1 hc1 hcli

end RouterProofs.Contained.Link
