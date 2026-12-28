import RouterProofs.Top.GlueSettlePresOps
import LinkLayer.Effect.ForgetFailure
import LinkLayer.Effect.Owe
import LinkLayer.Effect.Arrive
import LinkLayer.Effect.Discovery.AdmitSolicited

/-! # `ExtraSettleInv` preservation for `Link::arrive` on router `Places`

Proves `ExtraSettleInv` preservation across `forget_failure`, `learn`,
`found_duplicate`, `discovery`, and `Link::arrive` on router `Places`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link
open RouterProofs.Effect.Interface (PlacesLinkInv)

open RouterProofs.Effect.Places (PLink)

set_option autoImplicit false

namespace RouterProofs.Top

theorem slice_index_mut_lt {α : Type} {sl : Slice α} {i : Usize} {v : α}
    {put : α → Slice α} (h : Slice.index_mut_usize sl i = ok (v, put)) :
    i.val < sl.length := by
  unfold Slice.index_mut_usize at h
  obtain ⟨_, hidx, _⟩ := Library.bind_ok_inv h
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at hidx
  cases hg : sl.val[i.val]? with
  | none => rw [hg] at hidx; simp at hidx
  | some _ => exact (List.getElem?_eq_some_iff.mp hg).1

private theorem places_forget_failure_extra_inv {s s' : PLink} {address : U32}
    (hextra : ExtraSettleInv s)
    (h : Link.forget_failure Effect.Places.placesMem s address = ok s') :
    ExtraSettleInv s' := by
  have hloop : ∀ (k : Nat) (sl sl' : Slice Neighbour) (at_ : Usize),
      sl.length - at_.val = k → at_.val ≤ sl.length →
      (∀ j < sl.length, ∀ n, sl.val[j]? = some n → n.sent.val ≤ 3) →
      (∀ j < sl.length, ∀ n, sl.val[j]? = some n → LinkEffect.isPending n.kept → 0 < n.sent.val → n.want = .Yes) →
      Link.forget_failure_loop address sl at_ = ok sl' →
      sl'.length = sl.length ∧
      (∀ j < sl'.length, ∀ n, sl'.val[j]? = some n → n.sent.val ≤ 3) ∧
      (∀ j < sl'.length, ∀ n, sl'.val[j]? = some n → LinkEffect.isPending n.kept → 0 < n.sent.val → n.want = .Yes) := by
    intro k; induction k with
    | zero =>
      intro sl sl' at_ _ _ hsent hsw hr
      rw [Link.forget_failure_loop.eq_1, ite_eq_right (by scalar_tac)] at hr
      obtain rfl := Library.ok_inj hr; exact ⟨rfl, hsent, hsw⟩
    | succ k ih =>
      intro sl sl' at_ _ _ hsent hsw hr
      rw [Link.forget_failure_loop.eq_1, ite_eq_left (by scalar_tac)] at hr
      obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
      split at hr
      · obtain ⟨⟨n1, put⟩, himut, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
        obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
        have hat1v := Library.add_val hat1; have hone : (1#usize).val = 1 := rfl
        obtain ⟨⟨n1', put'⟩, him', hn1'v, hput'v⟩ :=
          LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec sl at_ (by omega))
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (himut.symm.trans him')
        have hn1_get : sl.val[at_.val]? = some n1 := by
          rw [List.getElem?_eq_getElem (by rw [← Slice.length]; omega)]; exact congrArg some hn1'v.symm
        have hputval : (put { n1 with failed := NO_NEIGHBOUR.failed }).val =
            sl.val.set at_.val { n1 with failed := NO_NEIGHBOUR.failed } := by
          rw [hput'v]; simp [Slice.set, Slice.setAtNat]
        have hplen : (put { n1 with failed := NO_NEIGHBOUR.failed }).length = sl.length := by
          simp [Slice.length, hputval]
        have hpsent : ∀ j < (put { n1 with failed := NO_NEIGHBOUR.failed }).length, ∀ n,
            (put { n1 with failed := NO_NEIGHBOUR.failed }).val[j]? = some n → n.sent.val ≤ 3 := by
          intro j hj n hget; rw [hputval] at hget
          by_cases hja : j = at_.val
          · subst hja; rw [List.getElem?_set_self (by rw [← Slice.length]; omega)] at hget; obtain rfl := Option.some.inj hget
            exact hsent at_.val (by omega) n1 hn1_get
          · rw [List.getElem?_set_ne (Ne.symm hja)] at hget; exact hsent j (by omega) n hget
        have hpsw : ∀ j < (put { n1 with failed := NO_NEIGHBOUR.failed }).length, ∀ n,
            (put { n1 with failed := NO_NEIGHBOUR.failed }).val[j]? = some n →
            LinkEffect.isPending n.kept → 0 < n.sent.val → n.want = .Yes := by
          intro j hj n hget hp hpos; rw [hputval] at hget
          by_cases hja : j = at_.val
          · subst hja; rw [List.getElem?_set_self (by rw [← Slice.length]; omega)] at hget; obtain rfl := Option.some.inj hget
            exact hsw at_.val (by omega) n1 hn1_get hp hpos
          · rw [List.getElem?_set_ne (Ne.symm hja)] at hget; exact hsw j (by omega) n hget hp hpos
        obtain ⟨hl, hs, hsw'⟩ := ih _ sl' at1 (by omega) (by omega) hpsent hpsw hr
        exact ⟨hl.trans hplen, hs, hsw'⟩
      · obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
        have hat1v := Library.add_val hat1; have hone : (1#usize).val = 1 := rfl
        exact ih sl sl' at1 (by omega) (by omega) hsent hsw hr
  cases (LinkEffect.forget_failure_effect Effect.Places.placesMem s s' address).mp h with
  | @ran rows left back due hasMut hfl hnext =>
    change Array.Insts.CoreConvertAsMutSlice.as_mut s.neighbours = ok (rows, back) at hasMut
    rw [LinkLayerState.array_as_mut_eq] at hasMut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hasMut
    have hlen8 : s.neighbours.to_slice.length = 8 := by
      simp only [Slice.length, Array.val_to_slice, s.neighbours.property]; decide
    obtain ⟨hl, hs, hsw⟩ := hloop 8 s.neighbours.to_slice left 0#usize (by scalar_tac) (by scalar_tac)
      (fun j hj n hget => hextra.arp_sent_le j (by omega) n (by simpa [Array.val_to_slice] using hget))
      (fun j hj n hget => hextra.arp_sent_want j (by omega) n (by simpa [Array.val_to_slice] using hget)) hfl
    have hback : (LinkLayerState.arrayMutBack s.neighbours left).val = left.val :=
      LinkLayerState.arrayMutBack_val s.neighbours left (by rw [← Slice.length, hl, hlen8]; decide)
    have hdue_le : (if due < s.arp_due then due else s.arp_due).val ≤ due.val := by
      split
      · exact Nat.le_refl _
      · scalar_tac
    let sMid : PLink := { s with neighbours := LinkLayerState.arrayMutBack s.neighbours left }
    exact { hextra with
      arp_sent_le := fun j hj n hget => hs j (by omega) n (by rw [← hback]; exact hget)
      arp_sent_want := fun j hj n hget => hsw j (by omega) n (by rw [← hback]; exact hget)
      arp_due_le_pending := fun haddr j hj n hget hp hw =>
        Nat.le_trans hdue_le
          (Nat.le_trans (places_next_arp_le_pending (s := sMid) haddr hnext j hj n hget hp hw)
            (Nat.le_max_right _ _)) }

private theorem places_learn_extra_inv {s s' : PLink} {address : U32} {link : Std.Array U8 6#usize}
    {now : U64} {ins : Insert} {ann : Announced} {b : Bool}
    (hextra : ExtraSettleInv s)
    (h : Link.learn Effect.Places.placesMem s address link now ins ann = ok (b, s')) :
    ExtraSettleInv s' := by
  unfold Link.learn at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact hextra
  · simp only [lift, Std.bind_ok] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨at_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    split at h
    · obtain ⟨⟨_, back⟩, hmut, h⟩ := Library.bind_ok_inv h
      change Array.Insts.CoreConvertAsMutSlice.as_mut s.neighbours = ok _ at hmut
      rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
      simp only [Std.uncurry_apply_pair] at h
      obtain ⟨⟨n, put⟩, himut, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      have hlt := slice_index_mut_lt himut
      obtain ⟨⟨n', put'⟩, him', hn'v, hput'v⟩ :=
        LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec s.neighbours.to_slice at_ hlt)
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (himut.symm.trans him')
      have hn_get : s.neighbours.val[at_.val]? = some n := by
        have hl : at_.val < s.neighbours.val.length := by simpa [Slice.length, Array.val_to_slice] using hlt
        rw [List.getElem?_eq_getElem hl]; simpa [Array.val_to_slice] using congrArg some hn'v.symm
      have hn_sent : n.sent.val ≤ 3 :=
        hextra.arp_sent_le at_.val (by rw [Slice.length, Array.val_to_slice, s.neighbours.property] at hlt; scalar_tac) n hn_get
      have hupd : ∀ new : Neighbour,
          new.sent = n.sent → new.kept = n.kept → new.want = n.want →
          new.asked = n.asked → new.failed = n.failed →
          ExtraSettleInv { s with neighbours := LinkLayerState.arrayMutBack s.neighbours (put new) } := by
        intro new hsent hkept hwant hasked hfailed
        have hputval : (put new).val = s.neighbours.val.set at_.val new := by
          rw [hput'v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
        have hback : (LinkLayerState.arrayMutBack s.neighbours (put new)).val = s.neighbours.val.set at_.val new := by
          rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hputval, List.length_set]; exact s.neighbours.property), hputval]
        exact { hextra with
          arp_sent_le := by
            intro j hj r hget; rw [hback] at hget
            by_cases hja : j = at_.val
            · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)] at hget
              obtain rfl := Option.some.inj hget; rw [hsent]; exact hn_sent
            · rw [List.getElem?_set_ne (Ne.symm hja)] at hget; exact hextra.arp_sent_le j hj r hget
          arp_sent_want := by
            intro j hj r hget hp hpos; rw [hback] at hget
            by_cases hja : j = at_.val
            · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)] at hget
              obtain rfl := Option.some.inj hget
              rw [hkept] at hp; rw [hsent] at hpos; rw [hwant]
              exact hextra.arp_sent_want at_.val hj n hn_get hp hpos
            · rw [List.getElem?_set_ne (Ne.symm hja)] at hget; exact hextra.arp_sent_want j hj r hget hp hpos
          arp_due_le_pending := by
            intro haddr j hj r hget hp hw; rw [hback] at hget
            by_cases hja : j = at_.val
            · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)] at hget
              obtain rfl := Option.some.inj hget
              have hrt : LinkEffect.readyTime new = LinkEffect.readyTime n := by
                unfold LinkEffect.readyTime; rw [hasked]
              rw [hkept] at hp; rw [hwant] at hw; rw [hrt, hsent, hfailed]
              exact hextra.arp_due_le_pending haddr at_.val hj n hn_get hp hw
            · rw [List.getElem?_set_ne (Ne.symm hja)] at hget; exact hextra.arp_due_le_pending haddr j hj r hget hp hw }
      split at h
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact hupd n rfl rfl rfl rfl rfl
      · obtain ⟨s1, hrem, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj h
        exact places_remember_neighbour_extra_inv
          (hupd { n with link := link, «until» := core.num.U64.saturating_add now s.keep_ms, updated := now }
            rfl rfl rfl rfl rfl) hrem
    · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact hextra
      · obtain ⟨s1, hff, h⟩ := Library.bind_ok_inv h
        have hx1 := places_forget_failure_extra_inv hextra hff
        obtain ⟨⟨s2, asked, origin⟩, hs2, h2⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h2
        have hs2eq : s2 = s1 := by
          split at hs2
          · obtain ⟨_, _, hs2⟩ := Library.bind_ok_inv hs2
            obtain ⟨_, _, hs2⟩ := Library.bind_ok_inv hs2
            exact (Prod.mk.inj (Library.ok_inj hs2)).1.symm
          · exact (Prod.mk.inj (Library.ok_inj hs2)).1.symm
        subst s2
        obtain ⟨at1, _, h2⟩ := Library.bind_ok_inv h2
        split at h2
        · obtain ⟨_, rfl⟩ := Library.ok_pair_inj h2; exact hx1
        · obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h2
          obtain ⟨used1, _, h2⟩ := Library.bind_ok_inv h2
          obtain ⟨⟨_, back⟩, hmut, h2⟩ := Library.bind_ok_inv h2
          change Array.Insts.CoreConvertAsMutSlice.as_mut s1.neighbours = ok _ at hmut
          rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
          simp only [Std.uncurry_apply_pair] at h2
          obtain ⟨⟨n, put⟩, himut, h2⟩ := Library.bind_ok_inv h2; simp only [Std.uncurry_apply_pair] at h2
          obtain ⟨s3, hrem, h2⟩ := Library.bind_ok_inv h2
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj h2
          have hlt := slice_index_mut_lt himut
          obtain ⟨⟨_, put'⟩, him', _, hput'v⟩ :=
            LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec s1.neighbours.to_slice at1 hlt)
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (himut.symm.trans him')
          have hback : ∀ x : Neighbour, (LinkLayerState.arrayMutBack s1.neighbours (put x)).val =
              s1.neighbours.val.set at1.val x := by
            intro x
            have hputval : (put x).val = s1.neighbours.val.set at1.val x := by
              rw [hput'v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
            rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hputval, List.length_set]; exact s1.neighbours.property), hputval]
          let newRow : Neighbour :=
            { n with
              kept := .Resolved
              address := address
              link := link
              «until» := core.num.U64.saturating_add now s.keep_ms
              updated := now
              sent := 0#u8
              want := .No
              asked := asked
              origin := origin }
          have hxMid : ExtraSettleInv
              { s1 with
                neighbours := LinkLayerState.arrayMutBack s1.neighbours (put newRow)
                neighbours_used := used1 } :=
            { hx1 with
              arp_sent_le := by
                intro j hj r hget; rw [hback] at hget
                by_cases hja : j = at1.val
                · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)] at hget
                  obtain rfl := Option.some.inj hget; dsimp only [newRow]; decide
                · rw [List.getElem?_set_ne (Ne.symm hja)] at hget; exact hx1.arp_sent_le j hj r hget
              arp_sent_want := by
                intro j hj r hget hp hpos; rw [hback] at hget
                by_cases hja : j = at1.val
                · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)] at hget
                  obtain rfl := Option.some.inj hget; dsimp only [newRow] at hp; simp [LinkEffect.isPending] at hp
                · rw [List.getElem?_set_ne (Ne.symm hja)] at hget; exact hx1.arp_sent_want j hj r hget hp hpos
              arp_due_le_pending := by
                intro haddr j hj r hget hp hw; rw [hback] at hget
                by_cases hja : j = at1.val
                · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)] at hget
                  obtain rfl := Option.some.inj hget; dsimp only [newRow] at hp; simp [LinkEffect.isPending] at hp
                · rw [List.getElem?_set_ne (Ne.symm hja)] at hget; exact hx1.arp_due_le_pending haddr j hj r hget hp hw }
          exact places_remember_neighbour_extra_inv hxMid hrem

private theorem places_found_duplicate_extra_inv {s s' : PLink} {at_ : Usize}
    (hinv : PlacesLinkInv s) (hextra : ExtraSettleInv s)
    (h : discovery.Link.found_duplicate Effect.Places.placesMem s at_ = ok s') :
    ExtraSettleInv s' := by
  unfold discovery.Link.found_duplicate at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, back1⟩, hmut1, h⟩ := Library.bind_ok_inv h
  change Array.Insts.CoreConvertAsMutSlice.as_mut s.nd.own = ok _ at hmut1
  rw [LinkLayerState.array_as_mut_eq] at hmut1; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut1
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨⟨o1, put1⟩, him1, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨⟨_, back2⟩, hmut2, h⟩ := Library.bind_ok_inv h
  change Array.Insts.CoreConvertAsMutSlice.as_mut _ = ok _ at hmut2
  rw [LinkLayerState.array_as_mut_eq] at hmut2; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut2
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨⟨o2, put2⟩, him2, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨⟨_, s1⟩, howe, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨due', hnext, h⟩ := Library.bind_ok_inv h
  obtain rfl := Library.ok_inj h
  have hlt := slice_index_mut_lt him1
  obtain ⟨⟨_, put1'⟩, him1', _, hput1v⟩ := LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec s.nd.own.to_slice at_ hlt)
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (him1.symm.trans him1')
  let arr1 := LinkLayerState.arrayMutBack s.nd.own (put1 { o1 with state := .Duplicate })
  have ht1 : arr1.val = s.nd.own.val.set at_.val { o1 with state := .Duplicate } := by
    have hp : (put1 { o1 with state := .Duplicate }).val = s.nd.own.val.set at_.val { o1 with state := .Duplicate } := by
      rw [hput1v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
    rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hp, List.length_set]; exact s.nd.own.property), hp]
  have hlt2 : at_.val < arr1.to_slice.length := by
    simpa [Slice.length, Array.val_to_slice, arr1.property, s.nd.own.property] using hlt
  obtain ⟨⟨o2', put2'⟩, him2', ho2'v, hput2v⟩ := LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec arr1.to_slice at_ hlt2)
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (him2.symm.trans him2')
  have ho2_st : o2.state = .Duplicate := by
    have : o2 = { o1 with state := .Duplicate } := by
      simpa [Array.val_to_slice, ht1, List.getElem_set_self] using ho2'v
    rw [this]
  have ht2 : (LinkLayerState.arrayMutBack arr1 (put2 { o2 with deadline := core.num.U64.MAX })).val =
      s.nd.own.val.set at_.val { o2 with deadline := core.num.U64.MAX } := by
    have hp : (put2 { o2 with deadline := core.num.U64.MAX }).val =
        (s.nd.own.val.set at_.val { o1 with state := .Duplicate }).set at_.val { o2 with deadline := core.num.U64.MAX } := by
      rw [hput2v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice, ht1]
    rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hp, List.length_set, List.length_set]; exact s.nd.own.property),
      hp, List.set_set]
  have hq := (LinkEffect.queue_up_effect Effect.Places.placesMem _ _ _ _ _).mp
    ((LinkEffect.owe_up_run Effect.Places.placesMem).mp howe)
  have hs1_parts : s1.nd.own = LinkLayerState.arrayMutBack arr1 (put2 { o2 with deadline := core.num.U64.MAX }) ∧
      s1.nd.own_len = s.nd.own_len ∧ s1.nd.cache = s.nd.cache ∧ s1.nd.enabled = s.nd.enabled ∧
      s1.nd.solicit_at = s.nd.solicit_at ∧ s1.nd.dad_transmits = s.nd.dad_transmits ∧
      s1.nd.retrans_ms = s.nd.retrans_ms ∧ s1.nd.reachable_ms = s.nd.reachable_ms ∧
      s1.neighbours = s.neighbours ∧ s1.neighbour_hint = s.neighbour_hint ∧
      s1.medium = s.medium ∧ s1.now = s.now ∧ s1.addresses_len = s.addresses_len ∧ s1.arp_due = s.arp_due := by
    cases hq <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hdue_dad, hdue_cache, hdue_ns⟩ := places_next_due_le_dad_and_ns (hs1_parts.2.1 ▸ hinv.own_len_le) hnext
  exact {
    enabled_yes := hs1_parts.2.2.2.1 ▸ hextra.enabled_yes
    solicit_at_max := hs1_parts.2.2.2.2.1 ▸ hextra.solicit_at_max
    dad_transmits_eq := hs1_parts.2.2.2.2.2.1 ▸ hextra.dad_transmits_eq
    arp_sent_le := hs1_parts.2.2.2.2.2.2.2.2.1 ▸ hextra.arp_sent_le
    hint_at_lt := hs1_parts.2.2.2.2.2.2.2.2.2.1 ▸ hextra.hint_at_lt
    cache_nodup := hs1_parts.2.2.1 ▸ hextra.cache_nodup
    own_dad_inv := by
      intro j hj o hget hst
      rw [hs1_parts.2.1] at hj; rw [hs1_parts.1, ht2] at hget
      rw [hs1_parts.2.2.2.2.2.1, hs1_parts.2.2.2.2.2.2.1]
      by_cases hja : j = at_.val
      · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)] at hget
        obtain rfl := Option.some.inj hget; dsimp only at hst; rw [ho2_st] at hst; cases hst
      · rw [List.getElem?_set_ne (Ne.symm hja)] at hget; exact hextra.own_dad_inv j hj o hget hst
    cache_deadline_inv := by
      rw [hs1_parts.2.2.1, hs1_parts.2.2.2.2.2.2.1, hs1_parts.2.2.2.2.2.2.2.1]
      exact hextra.cache_deadline_inv
    ip_cache_empty := by
      rw [hs1_parts.2.2.2.2.2.2.2.2.2.2.1, hs1_parts.2.2.1]; exact hextra.ip_cache_empty
    own_dad_zero_deadline := by
      intro j hj o hget hst hz
      rw [hs1_parts.2.1] at hj; rw [hs1_parts.1, ht2] at hget; rw [hs1_parts.2.2.2.2.2.2.2.2.2.2.2.1]
      by_cases hja : j = at_.val
      · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)] at hget
        obtain rfl := Option.some.inj hget; dsimp only at hst; rw [ho2_st] at hst; cases hst
      · rw [List.getElem?_set_ne (Ne.symm hja)] at hget; exact hextra.own_dad_zero_deadline j hj o hget hst hz
    due_le_dad := hdue_dad
    due_le_cache := hdue_cache
    due_le_ns := hdue_ns
    arp_sent_want := hs1_parts.2.2.2.2.2.2.2.2.1 ▸ hextra.arp_sent_want
    arp_due_le_pending := by
      intro haddr j hj r hget hp hw
      rw [hs1_parts.2.2.2.2.2.2.2.2.2.2.2.2.1] at haddr; rw [hs1_parts.2.2.2.2.2.2.2.2.1] at hget
      rw [hs1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2, hs1_parts.2.2.2.2.2.2.2.2.2.2.2.1]
      exact hextra.arp_due_le_pending haddr j hj r hget hp hw
    now_lt_max := hs1_parts.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hextra.now_lt_max
    reachable_pos := hs1_parts.2.2.2.2.2.2.2.1 ▸ hextra.reachable_pos }

private theorem places_discovery_extra_inv {s s' : PLink} {now : U64}
    {from_ : Std.Array U8 6#usize} {p : Slice U8} {b : Bool}
    (hinv : PlacesLinkInv s) (hextra : ExtraSettleInv s) (hmed : s.medium ≠ .Ip)
    (h : discovery.Link.discovery Effect.Places.placesMem s now from_ p = ok (b, s')) :
    ExtraSettleInv s' := by
  unfold discovery.Link.discovery at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact hextra
  · obtain ⟨o, _, h⟩ := Library.bind_ok_inv h
    cases o with
    | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact hextra
    | some env =>
      obtain ⟨s1, hs1, h⟩ := Library.bind_ok_inv h
      have h1 : PlacesLinkInv s1 ∧ ExtraSettleInv s1 ∧ s1.medium ≠ .Ip := by
        split at hs1
        · obtain ⟨hx1, _, hmed1, _⟩ := places_timers_extra_inv hinv hextra hs1
          exact ⟨(places_timers_inv hinv hs1).1, hx1, hmed1.symm ▸ hmed⟩
        · obtain rfl := Library.ok_inj hs1; exact ⟨hinv, hextra, hmed⟩
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact h1.2.1
      · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨o1, _, h⟩ := Library.bind_ok_inv h
        cases o1 with
        | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact h1.2.1
        | some rd =>
          obtain ⟨s2, hs2, h⟩ := Library.bind_ok_inv h
          have h2 : PlacesLinkInv s2 ∧ ExtraSettleInv s2 ∧ s2.medium ≠ .Ip := by
            split at hs2
            · obtain ⟨hx2, _, _, _, hmed2⟩ := places_expire_anycast_owed_extra_inv h1.2.1 hs2
              exact ⟨(places_expire_anycast_owed_inv h1.1 hs2).1, hx2, hmed2.symm ▸ h1.2.2⟩
            · obtain rfl := Library.ok_inj hs2; exact h1
          cases hrh : rd.header with
          | RouterSolicitation =>
            rw [hrh] at h; dsimp only at h
            obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact h2.2.1
          | RouterAdvertisement _ _ _ _ _ _ =>
            rw [hrh] at h; dsimp only at h
            obtain ⟨s3, hra, h⟩ := Library.bind_ok_inv h; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h
            unfold discovery.Link.router_advertised at hra
            rw [Effect.Interface.places_is_router, Std.bind_ok, ite_eq_left rfl] at hra
            obtain rfl := Library.ok_inj hra; exact h2.2.1
          | Redirect _ _ =>
            rw [hrh] at h; dsimp only at h
            obtain ⟨s3, hred, h⟩ := Library.bind_ok_inv h; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h
            unfold discovery.Link.redirected at hred
            rw [Effect.Interface.places_is_router, Std.bind_ok, ite_eq_left rfl] at hred
            obtain rfl := Library.ok_inj hred; exact h2.2.1
          | NeighborSolicitation target =>
            rw [hrh] at h; dsimp only at h
            obtain ⟨s3, hsol, h⟩ := Library.bind_ok_inv h; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h
            unfold discovery.Link.solicited at hsol
            obtain ⟨_, _, hsol⟩ := Library.bind_ok_inv hsol
            split at hsol
            · obtain rfl := Library.ok_inj hsol; exact h2.2.1
            · obtain ⟨_, _, hsol⟩ := Library.bind_ok_inv hsol
              obtain ⟨_, _, hsol⟩ := Library.bind_ok_inv hsol
              obtain ⟨⟨_, _⟩, _, hsol⟩ := Library.bind_ok_inv hsol; simp only [Std.uncurry_apply_pair] at hsol
              split at hsol
              · obtain ⟨_, _, hsol⟩ := Library.bind_ok_inv hsol
                obtain ⟨_, _, hsol⟩ := Library.bind_ok_inv hsol
                split at hsol
                · exact places_found_duplicate_extra_inv h2.1 h2.2.1 hsol
                · obtain rfl := Library.ok_inj hsol; exact h2.2.1
              · obtain ⟨_, _, hsol⟩ := Library.bind_ok_inv hsol
                split at hsol
                · obtain ⟨⟨b2, sa⟩, hadm, hsol⟩ := Library.bind_ok_inv hsol; simp only [Std.uncurry_apply_pair] at hsol
                  have hxa : ExtraSettleInv sa ∧ sa.medium ≠ .Ip := by
                    cases (LinkEffect.admit_solicited_effect Effect.Places.placesMem s2 now b2 sa).mp hadm with
                    | run _ hpr _ =>
                      cases hpr with
                      | spare _ => exact ⟨h2.2.1, h2.2.2⟩
                      | pruned _ hprune =>
                        obtain ⟨hxp, _, hmp⟩ := places_prune_owed_extra_inv h2.1 h2.2.1 hprune
                        exact ⟨hxp, hmp.symm ▸ h2.2.2⟩
                  split at hsol
                  · obtain ⟨_, _, hsol⟩ := Library.bind_ok_inv hsol
                    obtain ⟨_, _, hsol⟩ := Library.bind_ok_inv hsol
                    obtain ⟨sb, happ, hsol⟩ := Library.bind_ok_inv hsol
                    have hxb := (places_apply6_extra_inv hxa.1 hxa.2
                      (fun hc => by simp [LinkEffect.no_actions_eq] at hc)
                      (fun hc => by simp [LinkEffect.no_actions_eq] at hc) happ).1
                    obtain ⟨_, _, hsol⟩ := Library.bind_ok_inv hsol
                    obtain ⟨_, _, hsol⟩ := Library.bind_ok_inv hsol
                    obtain ⟨o2, _, hsol⟩ := Library.bind_ok_inv hsol
                    cases o2 with
                    | none => obtain rfl := Library.ok_inj hsol; exact hxb
                    | some _ =>
                      obtain ⟨_, _, hsol⟩ := Library.bind_ok_inv hsol
                      split at hsol <;>
                        (obtain ⟨⟨_, sc⟩, howe, hsol⟩ := Library.bind_ok_inv hsol; simp only [Std.uncurry_apply_pair] at hsol;
                         obtain rfl := Library.ok_inj hsol;
                         have hk := LinkEffect.owe_nd_keeps_parts Effect.Places.placesMem howe;
                         exact extraSettleInv_copy hxb hk.nd_enabled hk.nd_solicit_at hk.nd_dad_transmits
                           hk.neighbours hk.neighbour_hint hk.nd_cache hk.nd_own hk.nd_own_len
                           hk.nd_retrans_ms hk.nd_reachable_ms hk.medium (by rw [hk.now]) (by rw [hk.due])
                           (hk.now ▸ hxb.now_lt_max) hk.addresses_len (by rw [hk.arp_due]))
                  · obtain rfl := Library.ok_inj hsol; exact hxa.1
                · obtain rfl := Library.ok_inj hsol; exact h2.2.1
          | NeighborAdvertisement router sol ov target =>
            rw [hrh] at h; dsimp only at h
            obtain ⟨s3, hadv, h⟩ := Library.bind_ok_inv h; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h
            have hna_ok : ∀ {e after actions},
                nd.na_update router sol ov rd.tlla e = ok (after, actions) →
                actions.queued ≠ .Unreachable ∧ actions.solicit = .Nothing := by
              intro e after actions hna
              unfold nd.na_update at hna
              cases e with
              | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj hna; simp [LinkEffect.no_actions_eq]
              | some en =>
                obtain ⟨⟨_, _⟩, _, hna⟩ := Library.bind_ok_inv hna; simp only [Std.uncurry_apply_pair] at hna
                obtain ⟨_, _, hna⟩ := Library.bind_ok_inv hna
                obtain ⟨⟨_, _⟩, _, hna⟩ := Library.bind_ok_inv hna; simp only [Std.uncurry_apply_pair] at hna
                split at hna
                · unfold nd.na_incomplete at hna
                  cases htlla : rd.tlla with
                  | none =>
                    rw [htlla] at hna; dsimp only at hna
                    obtain ⟨_, rfl⟩ := Library.ok_pair_inj hna; simp [LinkEffect.no_actions_eq]
                  | some _ =>
                    rw [htlla] at hna; dsimp only at hna
                    obtain ⟨_, _, hna⟩ := Library.bind_ok_inv hna
                    obtain ⟨_, _, hna⟩ := Library.bind_ok_inv hna
                    obtain ⟨_, rfl⟩ := Library.ok_pair_inj hna; exact ⟨by simp, rfl⟩
                · unfold nd.na_complete at hna
                  obtain ⟨⟨_, _⟩, _, hna⟩ := Library.bind_ok_inv hna; simp only [Std.uncurry_apply_pair] at hna
                  obtain ⟨⟨_, _⟩, _, hna⟩ := Library.bind_ok_inv hna; simp only [Std.uncurry_apply_pair] at hna
                  obtain ⟨act, hact, hna⟩ := Library.bind_ok_inv hna
                  have hact_ok : act.queued ≠ .Unreachable ∧ act.solicit = .Nothing := by
                    split at hact <;> obtain rfl := Library.ok_inj hact <;> simp [LinkEffect.no_actions_eq]
                  obtain ⟨⟨_, _⟩, _, hna⟩ := Library.bind_ok_inv hna; simp only [Std.uncurry_apply_pair] at hna
                  obtain ⟨⟨_, _⟩, _, hna⟩ := Library.bind_ok_inv hna; simp only [Std.uncurry_apply_pair] at hna
                  split at hna
                  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hna; exact hact_ok
                  · obtain ⟨_, _, hna⟩ := Library.bind_ok_inv hna
                    obtain ⟨_, rfl⟩ := Library.ok_pair_inj hna; exact hact_ok
            unfold discovery.Link.advertised at hadv
            obtain ⟨_, _, hadv⟩ := Library.bind_ok_inv hadv
            split at hadv
            · obtain ⟨_, _, hadv⟩ := Library.bind_ok_inv hadv
              obtain ⟨_, _, hadv⟩ := Library.bind_ok_inv hadv
              obtain ⟨⟨_, _⟩, _, hadv⟩ := Library.bind_ok_inv hadv; simp only [Std.uncurry_apply_pair] at hadv
              split at hadv
              · exact places_found_duplicate_extra_inv h2.1 h2.2.1 hadv
              · obtain ⟨_, _, hadv⟩ := Library.bind_ok_inv hadv
                split at hadv
                · obtain rfl := Library.ok_inj hadv; exact h2.2.1
                · obtain ⟨_, _, hadv⟩ := Library.bind_ok_inv hadv
                  obtain ⟨⟨_, _⟩, hna, hadv⟩ := Library.bind_ok_inv hadv; simp only [Std.uncurry_apply_pair] at hadv
                  obtain ⟨_, _, hadv⟩ := Library.bind_ok_inv hadv
                  obtain ⟨hnq, hns⟩ := hna_ok hna
                  exact (places_apply6_extra_inv h2.2.1 h2.2.2 (fun hc => absurd hc hnq) (fun hc => absurd hns hc) hadv).1
            · obtain ⟨_, _, hadv⟩ := Library.bind_ok_inv hadv
              obtain ⟨⟨_, _⟩, hna, hadv⟩ := Library.bind_ok_inv hadv; simp only [Std.uncurry_apply_pair] at hadv
              obtain ⟨_, _, hadv⟩ := Library.bind_ok_inv hadv
              obtain ⟨hnq, hns⟩ := hna_ok hna
              exact (places_apply6_extra_inv h2.2.1 h2.2.2 (fun hc => absurd hc hnq) (fun hc => absurd hns hc) hadv).1

/-- `Link::arrive` preserves `ExtraSettleInv`. -/
theorem places_arrive_extra_inv {s s' : PLink} {now : U64}
    {below : fictionet_interface_frames.Wire (Slice U8)}
    {a : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device}
    (hinv : PlacesLinkInv s) (hextra : ExtraSettleInv s)
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      Effect.Places.placesMem s now below = ok (a, s')) :
    ExtraSettleInv s' := by
  have harp_ex : ∀ {t u : PLink} {tm : U64} {p : Slice U8}, ExtraSettleInv t →
      Link.arp Effect.Places.placesMem t tm p = ok u → ExtraSettleInv u := by
    intro t u tm p hxt harp
    unfold Link.arp at harp
    obtain ⟨r, _, harp⟩ := Library.bind_ok_inv harp
    cases r with
    | Err _ => obtain rfl := Library.ok_inj harp; exact hxt
    | Ok _ =>
      obtain ⟨_, _, harp⟩ := Library.bind_ok_inv harp
      obtain ⟨_, _, harp⟩ := Library.bind_ok_inv harp
      split at harp
      · obtain rfl := Library.ok_inj harp; exact hxt
      · split at harp
        · obtain rfl := Library.ok_inj harp; exact hxt
        · obtain ⟨_, _, harp⟩ := Library.bind_ok_inv harp
          obtain ⟨_, _, harp⟩ := Library.bind_ok_inv harp
          simp only [lift, Std.bind_ok] at harp
          obtain ⟨_, _, harp⟩ := Library.bind_ok_inv harp
          obtain ⟨_, _, harp⟩ := Library.bind_ok_inv harp
          split at harp
          · obtain rfl := Library.ok_inj harp; exact hxt
          · obtain ⟨_, _, harp⟩ := Library.bind_ok_inv harp
            obtain ⟨_, _, harp⟩ := Library.bind_ok_inv harp
            obtain ⟨_, _, harp⟩ := Library.bind_ok_inv harp
            split at harp
            · obtain rfl := Library.ok_inj harp; exact hxt
            · obtain ⟨_, _, harp⟩ := Library.bind_ok_inv harp
              split at harp
              · obtain rfl := Library.ok_inj harp; exact hxt
              · obtain ⟨_, _, harp⟩ := Library.bind_ok_inv harp
                obtain ⟨⟨_, t1⟩, hl1, harp⟩ := Library.bind_ok_inv harp; simp only [Std.uncurry_apply_pair] at harp
                have hxt1 := places_learn_extra_inv hxt hl1
                obtain ⟨_, _, harp⟩ := Library.bind_ok_inv harp
                split at harp
                · obtain ⟨t2, ht2, harp⟩ := Library.bind_ok_inv harp
                  have hxt2 : ExtraSettleInv t2 := by
                    split at ht2
                    · obtain rfl := Library.ok_inj ht2; exact hxt1
                    · obtain ⟨⟨_, t3⟩, hl2, ht2⟩ := Library.bind_ok_inv ht2; simp only [Std.uncurry_apply_pair] at ht2
                      obtain rfl := Library.ok_inj ht2; exact places_learn_extra_inv hxt1 hl2
                  obtain ⟨_, _, harp⟩ := Library.bind_ok_inv harp
                  split at harp
                  · obtain ⟨⟨_, t3⟩, howe, harp⟩ := Library.bind_ok_inv harp; simp only [Std.uncurry_apply_pair] at harp
                    obtain rfl := Library.ok_inj harp
                    have hk := LinkEffect.owe_keeps_parts Effect.Places.placesMem howe
                    exact extraSettleInv_copy hxt2 hk.nd_enabled hk.nd_solicit_at hk.nd_dad_transmits
                      hk.neighbours hk.neighbour_hint hk.nd_cache hk.nd_own hk.nd_own_len
                      hk.nd_retrans_ms hk.nd_reachable_ms hk.medium (by rw [hk.now]) (by rw [hk.due])
                      (hk.now ▸ hxt2.now_lt_max) hk.addresses_len (by rw [hk.arp_due])
                  · obtain rfl := Library.ok_inj harp; exact hxt2
                · obtain rfl := Library.ok_inj harp; exact hxt1
  have hclient : ∀ {t u : PLink} {src kind cast data arr}, PlacesLinkInv t → ExtraSettleInv t →
      t.medium ≠ .Ip →
      Link.client Effect.Places.placesMem t src kind cast data = ok (arr, u) → ExtraSettleInv u := by
    intro t u src kind cast data arr hit hxt hmed hc
    unfold Link.client at hc
    obtain ⟨_, _, hc⟩ := Library.bind_ok_inv hc
    split at hc
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hc; exact hxt
    · obtain ⟨o, _, hc⟩ := Library.bind_ok_inv hc
      cases o with
      | none =>
        dsimp only at hc
        split at hc
        · obtain ⟨t1, haf, hc⟩ := Library.bind_ok_inv hc; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hc
          unfold Link.arp_frame at haf
          obtain ⟨_, _, haf⟩ := Library.bind_ok_inv haf
          obtain ⟨t2, ht2, haf⟩ := Library.bind_ok_inv haf
          have hxt2 : ExtraSettleInv t2 := by
            split at ht2
            · obtain ⟨t0, ht0, hpr⟩ := Library.bind_ok_inv ht2
              have h0 : PlacesLinkInv t0 ∧ ExtraSettleInv t0 := by
                split at ht0
                · exact ⟨(places_timers_inv hit ht0).1, (places_timers_extra_inv hit hxt ht0).1⟩
                · obtain rfl := Library.ok_inj ht0; exact ⟨hit, hxt⟩
              exact (places_prune_owed_extra_inv h0.1 h0.2 hpr).1
            · obtain rfl := Library.ok_inj ht2; exact hxt
          obtain ⟨_, _, haf⟩ := Library.bind_ok_inv haf
          dsimp only at haf
          split at haf
          · obtain ⟨_, _, haf⟩ := Library.bind_ok_inv haf
            split at haf
            · obtain rfl := Library.ok_inj haf; exact hxt2
            · exact harp_ex hxt2 haf
          · exact harp_ex hxt2 haf
        · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hc; exact hxt
      | some _ =>
        dsimp only at hc
        split at hc
        · obtain ⟨_, _, hc⟩ := Library.bind_ok_inv hc
          split at hc
          · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hc; exact hxt
          · obtain ⟨⟨_, t1⟩, hdisc, hc⟩ := Library.bind_ok_inv hc; simp only [Std.uncurry_apply_pair] at hc
            have hxt1 := places_discovery_extra_inv hit hxt hmed hdisc
            split at hc <;> (obtain ⟨_, rfl⟩ := Library.ok_pair_inj hc; exact hxt1)
        · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hc; exact hxt
  cases LinkEffect.arrive_to_run Effect.Places.placesMem s now below (a, s') h with
  | overLimitIp _ hmed _ | ip _ hmed _ _ =>
    exact extraSettleInv_copy hextra (h11 := hmed.symm) (h14 := hextra.now_lt_max)
  | overLimitEth _ hmed hadv _ | fast4 _ hmed hadv _ _ _ =>
    have hxe : ExtraSettleInv { s with medium := .Ethernet } :=
      extraSettleInv_copy hextra (h11 := hmed.symm) (h14 := hextra.now_lt_max)
    exact places_advance_extra_inv hxe hadv
  | @short _ s1 _ _ hmed hadv _ _ _ hsh =>
    have hi1 := Effect.Interface.places_advance_inv (placesLinkInv_copy hinv) hadv
    have hxe : ExtraSettleInv { s with medium := .Ethernet } :=
      extraSettleInv_copy hextra (h11 := hmed.symm) (h14 := hextra.now_lt_max)
    have hx1 := places_advance_extra_inv hxe hadv
    have hmed1 : s1.medium ≠ .Ip := by
      rw [LinkEffect.advance_eq] at hadv; obtain rfl := Library.ok_inj hadv; simp [LinkEffect.advancedLink]
    rcases LinkEffect.arrive_short_client_or_drop hsh with heq | ⟨_, _, _, _, hc⟩
    · obtain ⟨_, rfl⟩ := Prod.mk.inj heq; exact hx1
    · exact hclient hi1 hx1 hmed1 hc
  | @eth _ s1 _ _ hmed hadv _ heth _ _ =>
    have hi1 := Effect.Interface.places_advance_inv (placesLinkInv_copy hinv) hadv
    have hxe : ExtraSettleInv { s with medium := .Ethernet } :=
      extraSettleInv_copy hextra (h11 := hmed.symm) (h14 := hextra.now_lt_max)
    have hx1 := places_advance_extra_inv hxe hadv
    have hmed1 : s1.medium ≠ .Ip := by
      rw [LinkEffect.advance_eq] at hadv; obtain rfl := Library.ok_inj hadv; simp [LinkEffect.advancedLink]
    cases heth with
    | decodeErr _ | tagged _ _ | otherUnicast _ _ _ _ | llc _ _ _ _ _ _ => exact hx1
    | client _ _ _ _ _ _ _ hc => exact hclient hi1 hx1 hmed1 hc

end RouterProofs.Top
