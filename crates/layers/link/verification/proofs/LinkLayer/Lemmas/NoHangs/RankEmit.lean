import LinkLayer.Lemmas.NoHangs.RankNd
import LinkLayer.Lemmas.NoHangs.RankArp
import LinkLayer.Lemmas.Arp.Held
import LinkLayer.Lemmas.Arp.Request
import LinkLayer.Inv.State.NewTick

/-! # `emit` and `unsent` do not raise `nhRank`

`emit` writes the head owed frame (`pop_owed`: the core keeps or falls),
else the ND frame ready (`write_nd_ready_rank`, from `RankNd`), else the
ARP request that goes next (`write_request_rank`: one request less is
left, which outweighs the ARP flag). `unsent` notes a refused DAD probe (`dad_refused_rank`) or
drops the frame by writing it to scratch, after `request_header` for an ARP
request (`drop_unsent_rank`). None raises the rank (`emit_rank`,
`unsent_rank`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress LinkLayerProgress LinkLayerArp

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

/-- **Writing the ARP request lowers the rank**: one request less is left. -/
theorem write_request_rank {s s' : lm.State} {out out' : Slice U8}
    (run : fictionet_layer_link.Link.write_request lm.mem s out = ok (s', out')) :
    nhRank s' ≤ nhRank s := by
  unfold fictionet_layer_link.Link.write_request at run
  obtain ⟨idx, hidx, run⟩ := Library.bind_ok_inv run
  rw [neighbours_len_eq, Std.bind_ok] at run
  by_cases hne : idx = s.neighbours.to_slice.len
  · rw [ite_eq_left hne] at run
    cases (Prod.mk.inj (Result.ok_injective run)).1
    exact le_refl _
  rw [ite_eq_right hne] at run
  obtain ⟨idx', wpost⟩ := wanted_spec s s.now
  have same := wpost.run
  rw [hidx, ok.injEq] at same
  subst same
  have hlt : idx.val < s.neighbours.val.length := by
    have := wpost.idx_le
    have : idx.val ≠ s.neighbours.val.length := fun e => hne (UScalar.eq_of_val_eq (by rw [nb_slice_len]; exact e))
    omega
  simp only [link_places, Std.bind_ok, uncurry_apply_pair] at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨n1, back⟩, hmut, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨sent, counted, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, rearmed, run⟩ := Library.bind_ok_inv run
  obtain ⟨due, rfl⟩ := LinkLayerArp.rearm_arp_frame lm.mem rearmed
  obtain ⟨hs', -⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨hi, entry, put⟩ := nb_index_mut_bounds s.neighbours _ _ _ hmut
  have set := put { n1 with kept := .Unresolved, sent := sent, asked := .At s.now }
  have hget : s.neighbours.val[idx.val]'hi = n1 := by
    rw [List.getElem?_eq_getElem hi] at entry; exact Option.some.inj entry
  have fewer : arpAsksLeft s' < arpAsksLeft s := by
    rw [← hs']
    unfold arpAsksLeft
    dsimp only
    rw [set]
    have h := sum_map_set asksLeft s.neighbours.val idx.val
      { n1 with kept := .Unresolved, sent := sent, asked := .At s.now } hi
    obtain ⟨_, n, at_n, pending, _, less, _⟩ := wpost.found hlt
    obtain rfl := Option.some.inj (entry.symm.trans at_n)
    have before : asksLeft n1 = 4 - n1.sent.val := ite_eq_left pending
    have after : asksLeft { n1 with kept := .Unresolved, sent := sent, asked := .At s.now } = 4 - sent.val := rfl
    rw [hget, before, after, Library.add_val counted] at h
    scalar_tac
  exact le_of_lt (nhRank_lt_of_asks (le_of_eq (coreWakeRank_congr (by rw [← hs']) (by rw [← hs'])
    (by rw [← hs']) (by rw [← hs']))) fewer (le_of_eq (dueFlag_congr (by rw [← hs']) (by rw [← hs']))))

/-- **Popping the head owed frame keeps or lowers the core and nothing
else of the rank moves.** -/
theorem pop_owed_rank {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {item : Owed}
    (pos : 0 < s.owed_len.val)
    (run : fictionet_layer_link.Link.pop_owed lm.mem s 0#usize = ok (item, s')) :
    nhRank s' ≤ nhRank s := by
  obtain ⟨item', s2, post⟩ := pop_owed_spec s 0#usize inv.owed_start_lt inv.owed_len_le pos
  have same := post.run
  rw [run, ok.injEq] at same
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  have fr := post.frame
  have core : coreWakeRank s' ≤ coreWakeRank s := by
    have hkn : knownNdCount s' ≤ knownNdCount s := by
      unfold knownNdCount
      rw [post.ring]
      conv_rhs => rw [post.split]
      simp only [List.countP_append, List.countP_cons]
      omega
    have hnd : s'.nd = s.nd := by rw [fr]
    unfold coreWakeRank
    rw [hnd]; omega
  exact nhRank_le core (le_of_eq (arpAsksLeft_congr (by rw [fr])))
    (le_of_eq (arpFlag_congr (by rw [fr]) (by rw [fr]) (by rw [fr])))
    (le_of_eq (dueFlag_congr (by rw [fr]) (by rw [fr])))

/-- **Writing the ND frame ready keeps or lowers the rank**, and writing
none changes nothing. -/
theorem write_nd_ready_rank {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {b : Bool} {out out' : Slice U8}
    (run : discovery.Link.write_nd_ready lm.mem s s.now out = ok (b, s', out')) :
    nhRank s' ≤ nhRank s ∧ (b = false → s' = s) := by
  unfold discovery.Link.write_nd_ready at run
  obtain ⟨dad, hdad, run⟩ := Library.bind_ok_inv run
  by_cases hlt : dad < s.nd.own_len
  · rw [ite_eq_left hlt] at run
    obtain ⟨⟨t1, o1⟩, hem, run⟩ := Library.bind_ok_inv run
    have e := Result.ok_injective run
    simp only [Prod.mk.injEq] at e
    obtain ⟨hb, ht, -⟩ := e
    subst ht
    exact ⟨emit_dad_rank inv hlt hem, fun h => by rw [← hb] at h; cases h⟩
  rw [ite_eq_right hlt] at run
  obtain ⟨ns, hns, run⟩ := Library.bind_ok_inv run
  rw [LinkLayerNdCore.cache_len_eq, Std.bind_ok] at run
  by_cases inside : ns < s.nd.cache.to_slice.len
  · rw [ite_eq_left inside] at run
    obtain ⟨⟨t1, o1⟩, hem, run⟩ := Library.bind_ok_inv run
    have e := Result.ok_injective run
    simp only [Prod.mk.injEq] at e
    obtain ⟨hb, ht, -⟩ := e
    subst ht
    obtain ⟨ns', src, npost⟩ := LinkLayerNdWire.ready_ns_spec s s.now inv.own_len_le
    have same := npost.run
    rw [hns, ok.injEq] at same
    subst same
    have below : ns.val < s.nd.cache.val.length := by simpa [UScalar.lt_equiv] using inside
    obtain ⟨-, n, hn, ready⟩ := npost.found below
    exact ⟨emit_ns_rank inv below hn ready hem, fun h => by rw [← hb] at h; cases h⟩
  rw [ite_eq_right inside] at run
  obtain ⟨r, hr, run⟩ := Library.bind_ok_inv run
  obtain ⟨r', hr', iff⟩ := LinkLayerNdWire.ready_rs_spec s s.now
  rw [hr, ok.injEq] at hr'
  subst hr'
  cases r with
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨t1, o1⟩, hem, run⟩ := Library.bind_ok_inv run
    have e := Result.ok_injective run
    simp only [Prod.mk.injEq] at e
    obtain ⟨hb, ht, -⟩ := e
    subst ht
    exact ⟨emit_rs_rank inv (iff.mp rfl).1 hem, fun h => by rw [← hb] at h; cases h⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    have e := Result.ok_injective run
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, ht, -⟩ := e
    subst ht
    exact ⟨le_refl _, fun _ => rfl⟩

/-- `advance` moves only the clock, keeping the invariant. -/
theorem advance_inv {c : _root_.Link.Calls.Config} {s s1 : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) {now : U64} (run : fictionet_layer_link.Link.advance lm.mem s now = ok s1) :
    (∃ q1, StateInv c s1 q1) ∧ nhRank s1 = nhRank s ∧
      s1.now.val = max s.now.val (min now.val (U64.max - 1)) := by
  rw [advance_spec, ok.injEq] at run
  have hval := advance_now_val s now
  have hle : s.now.val ≤ (if callNow now > s.now then callNow now else s.now).val := by
    rw [hval]; omega
  subst run
  exact ⟨⟨_, inv.tick _ hle⟩, rfl, hval⟩

/-- **`emit` does not raise the rank.** -/
theorem emit_rank {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {now : U64} {out out' : Slice U8}
    (run : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
      lm.mem s now out = ok (s', out')) :
    nhRank s' ≤ nhRank s := by
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at run
  obtain ⟨s1, hadv, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨q1, inv1⟩, r1, -⟩ := advance_inv inv hadv
  rw [← r1]
  by_cases h0 : s1.owed_len = 0#usize
  · rw [ite_eq_left h0] at run
    obtain ⟨⟨b, s2, o1⟩, hw, tail⟩ := Library.bind_ok_inv run
    obtain ⟨r2, keep⟩ := write_nd_ready_rank inv1 hw
    cases b with
    | true =>
      have e : (s2, o1) = (s', out') := Result.ok_injective tail
      cases (Prod.mk.inj e).1
      exact r2
    | false =>
      have e : s2 = s1 := keep rfl
      subst e
      have tail' : fictionet_layer_link.Link.write_request lm.mem s2 o1 = ok (s', out') := tail
      exact write_request_rank tail'
  · rw [ite_eq_right h0] at run
    obtain ⟨⟨owed, s2⟩, hpop, run⟩ := Library.bind_ok_inv run
    try simp only [uncurry_apply_pair] at run
    have pos : 0 < s1.owed_len.val := by
      have : s1.owed_len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e)
      omega
    have r2 := pop_owed_rank inv1 pos hpop
    cases owed with
    | Arp arp =>
      try dsimp only at run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      cases (Prod.mk.inj (Result.ok_injective run)).1
      exact r2
    | Nd m =>
      try dsimp only at run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
      try simp only [uncurry_apply_pair] at run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      cases (Prod.mk.inj (Result.ok_injective run)).1
      exact r2

/-- **Dropping the offered frame does not raise the rank.** -/
theorem drop_unsent_rank {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {now : U64}
    (run : fictionet_layer_link.Link.drop_unsent lm.mem s now = ok s') :
    nhRank s' ≤ nhRank s := by
  unfold fictionet_layer_link.Link.drop_unsent at run
  by_cases h0 : s.owed_len = 0#usize
  · rw [ite_eq_left h0] at run
    obtain ⟨len, -, run⟩ := Library.bind_ok_inv run
    by_cases hpos : len > 0#usize
    · rw [ite_eq_left hpos] at run
      obtain ⟨sl, -, run⟩ := Library.bind_ok_inv run
      try dsimp only at run
      by_cases hle : len ≤ Slice.len sl
      · rw [ite_eq_left hle] at run
        obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
        try simp only [uncurry_apply_pair] at run
        obtain ⟨⟨s1, _⟩, hem, run⟩ := Library.bind_ok_inv run
        try simp only [uncurry_apply_pair] at run
        cases Result.ok_injective run
        exact emit_rank inv hem
      · rw [ite_eq_right hle] at run
        cases Result.ok_injective run
        exact le_refl _
    · rw [ite_eq_right hpos] at run
      obtain ⟨⟨o, s1⟩, hreq, run⟩ := Library.bind_ok_inv run
      try simp only [uncurry_apply_pair] at run
      have r1 := request_header_rank inv.owed_up_start_lt inv.owed_up_len_le hreq
      obtain ⟨o', s4, _, q4, post⟩ := request_header_spec inv
      have same := post.run
      rw [hreq, ok.injEq] at same
      simp only [Prod.mk.injEq] at same
      obtain ⟨-, rfl⟩ := same
      cases o with
      | none =>
        simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at run
        cases Result.ok_injective run
        exact r1
      | some h =>
        simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at run
        obtain ⟨sl, -, run⟩ := Library.bind_ok_inv run
        by_cases hle : MIN_FRAME ≤ Slice.len sl
        · rw [ite_eq_left hle] at run
          obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
          try simp only [uncurry_apply_pair] at run
          obtain ⟨⟨s2, _⟩, hem, run⟩ := Library.bind_ok_inv run
          try simp only [uncurry_apply_pair] at run
          cases Result.ok_injective run
          exact Nat.le_trans (emit_rank post.inv hem) r1
        · rw [ite_eq_right hle] at run
          cases Result.ok_injective run
          exact r1
  · rw [ite_eq_right h0] at run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨len, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨sl, -, run⟩ := Library.bind_ok_inv run
    try dsimp only at run
    by_cases hle : len ≤ Slice.len sl
    · rw [ite_eq_left hle] at run
      obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
      try simp only [uncurry_apply_pair] at run
      obtain ⟨⟨s1, _⟩, hem, run⟩ := Library.bind_ok_inv run
      try simp only [uncurry_apply_pair] at run
      cases Result.ok_injective run
      exact emit_rank inv hem
    · rw [ite_eq_right hle] at run
      cases Result.ok_injective run
      exact le_refl _

/-- **`unsent` does not raise the rank.** -/
theorem unsent_rank {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {now : U64}
    {f : fictionet_interface_datagrams.SendRefusal}
    (run : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent
      lm.mem s now f = ok s') :
    nhRank s' ≤ nhRank s := by
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent at run
  obtain ⟨s1, hadv, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨q1, inv1⟩, r1, -⟩ := advance_inv inv hadv
  rw [← r1]
  by_cases h0 : s1.owed_len = 0#usize
  · rw [ite_eq_left h0] at run
    obtain ⟨dad, -, run⟩ := Library.bind_ok_inv run
    by_cases hlt : dad < s1.nd.own_len
    · rw [ite_eq_left hlt] at run
      exact dad_refused_rank inv1 hlt run
    · rw [ite_eq_right hlt] at run
      exact drop_unsent_rank inv1 run
  · rw [ite_eq_right h0] at run
    exact drop_unsent_rank inv1 run

end LinkNoHangs
