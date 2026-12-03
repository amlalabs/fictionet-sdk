import DhcpEngineServerTableD
import DhcpEngineServerPlacesFrame

/-! # Holding an offer keeps the invariant

`Server::hold` (`engines/dhcp/src/server/receive.rs`) writes the held offer
through `table::hold`: the client's earlier offer and any other offer of
the address go (`drop_client_offers`, keeping the others in order), and the
new one is kept when there is room. So the held offers stay one per address
and each row stays one the server writes, and nothing the spec's leases
read changes (`sameLeases`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerPoolsD DhcpServerTableD
open DhcpServerPlacesFrame

namespace DhcpServerOfferD

/-- Whether offer row `o` stays when `key`'s offers on pool row `pool` and
the offers of `address` go. -/
def keptB (pool : Usize) (key : server.Key) (address : U32) (o : server.Offer) : Bool :=
  !(decide (o.address = address) || (decide (o.pool = pool) && decide (keyOf o.key = keyOf key)))

theorem replaced_spec (o : server.Offer) (pool : Usize) (key : server.Key) (address : U32)
    (ho : o.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    server.table.replaced o pool key address = ok (!keptB pool key address o) := by
  unfold server.table.replaced keptB
  by_cases ha : o.address = address
  · simp [ha]
  · by_cases hp : o.pool = pool
    · simp [ha, hp, same_key_spec _ _ ho hk]
    · have hne : (o.pool != pool) = true := by simpa using hp
      simp [ha, hp, hne]

theorem take_set_succ {α : Type} (l : List α) (k : Nat) (x : α) (hk : k < l.length) :
    (l.set k x).take (k + 1) = l.take k ++ [x] := by
  rw [List.take_add_one, List.take_set_of_le (Nat.le_refl k), List.getElem?_set_self hk]
  rfl

theorem take_succ_get {α : Type} (l : List α) (k : Nat) (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  rfl

theorem drop_client_offers_loop_spec (rows0 : Slice server.Offer) (len pool : Usize)
    (key : server.Key) (address : U32) (hlen : len.val ≤ rows0.val.length)
    (hrows : ∀ o ∈ rows0.val.take len.val, o.key.length.val ≤ 255)
    (hk : key.length.val ≤ 255) :
    ∀ n (rows : Slice server.Offer) (kept i : Usize), len.val - i.val = n →
      kept.val ≤ i.val → i.val ≤ len.val → rows.val.length = rows0.val.length →
      rows.val.take kept.val = (rows0.val.take i.val).filter (keptB pool key address) →
      rows.val.drop i.val = rows0.val.drop i.val →
      ∃ kept' rows', server.table.drop_client_offers_loop rows len pool key address kept i =
          ok (kept', rows') ∧
        rows'.val.length = rows0.val.length ∧ kept'.val ≤ len.val ∧
        rows'.val.take kept'.val = (rows0.val.take len.val).filter (keptB pool key address) := by
  intro n
  induction n with
  | zero =>
    intro rows kept i hn hki hi hl ht hd
    have hil : i.val = len.val := by omega
    refine ⟨kept, rows, ?_, hl, by omega, by rw [ht, hil]⟩
    rw [server.table.drop_client_offers_loop]
    have : ¬ (i < len) := by show ¬ (i.val < len.val); omega
    simp only [this, ↓reduceIte]
  | succ n ih =>
    intro rows kept i hn hki hi hl ht hd
    have hlt : i.val < len.val := by omega
    have hilt : i < len := hlt
    have hrl : i.val < rows.val.length := by omega
    have hrl0 : i.val < rows0.val.length := by omega
    have hr0 : rows.val[i.val] = rows0.val[i.val] := by
      have := congrArg List.head? hd
      rw [List.head?_drop, List.head?_drop, List.getElem?_eq_getElem hrl,
        List.getElem?_eq_getElem hrl0] at this
      exact Option.some.inj this
    obtain ⟨o, ho, hov⟩ := Library.ok_of_spec (Slice.index_usize_spec rows i hrl)
    have hov0 : o = rows0.val[i.val] := hov.trans hr0
    have hok : o.key.length.val ≤ 255 := by
      rw [hov0]
      exact hrows _ (getElem_mem_take _ _ _ hlt hrl0)
    have hfilt : (rows0.val.take (i.val + 1)).filter (keptB pool key address) =
        (rows0.val.take i.val).filter (keptB pool key address) ++
          [o].filter (keptB pool key address) := by
      rw [take_succ_get _ _ hrl0, List.filter_append, hov0]
    have hdrop : ∀ (l : List server.Offer), l.drop i.val = rows0.val.drop i.val →
        l.drop (i.val + 1) = rows0.val.drop (i.val + 1) := by
      intro l h
      rw [← List.drop_drop, h, List.drop_drop]
    obtain ⟨i2, hi2, hi2v⟩ := add_one i len hlt
    rw [server.table.drop_client_offers_loop]
    simp only [hilt, ↓reduceIte, ho, bind_ok, replaced_spec o pool key address hok hk]
    cases hkb : keptB pool key address o with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, hi2, bind_ok]
      apply ih rows kept i2 (by omega) (by omega) (by omega) hl
      · rw [ht, hi2v, hfilt]
        simp [hkb]
      · rw [hi2v]; exact hdrop _ hd
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hkl : kept.val < rows.val.length := by omega
      obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec (Slice.update_spec rows kept o hkl)
      obtain ⟨k2, hk2, hk2v⟩ := add_one kept len (by omega)
      rw [hs, bind_ok, hk2, bind_ok, hi2, bind_ok]
      have hsval : s.val = rows.val.set kept.val o := by rw [hsv, Slice.set_val_eq]
      apply ih s k2 i2 (by omega) (by omega) (by omega)
      · rw [hsval, List.length_set, hl]
      · rw [hsval, hk2v, take_set_succ _ _ _ hkl, ht, hi2v, hfilt]
        simp [hkb]
      · rw [hsval, hi2v, List.drop_set_of_lt (by omega)]
        exact hdrop _ hd

/-- `table::hold`: with room, the rows kept are some of the earlier ones,
none of the new offer's address or of its client, then the new offer;
without room, the rows in use are as they were. -/
theorem hold_table_spec (rows : Slice server.Offer) (len : Usize) (offer : server.Offer)
    (hlen : len.val ≤ rows.val.length)
    (hrows : ∀ o ∈ rows.val.take len.val, o.key.length.val ≤ 255)
    (hk : offer.key.length.val ≤ 255) :
    ∃ res rows', server.table.hold rows len offer = ok (res, rows') ∧
      rows'.val.length = rows.val.length ∧
      match res with
      | some n => n.val ≤ rows'.val.length ∧
        ∃ kept : List server.Offer, rows'.val.take n.val = kept ++ [offer] ∧
          kept.Sublist (rows.val.take len.val) ∧ ∀ o ∈ kept, keptB offer.pool offer.key offer.address o = true
      | none => rows'.val.take len.val = rows.val.take len.val := by
  obtain ⟨kept, rows1, h1, hl1, hkl, ht1⟩ := drop_client_offers_loop_spec rows len offer.pool
    offer.key offer.address hlen hrows hk _ rows 0#usize 0#usize rfl (by simp) (by simp) rfl
    (by simp) (by simp)
  unfold server.table.hold
  rw [server.table.drop_client_offers, h1, bind_ok]
  by_cases hroom : kept < Slice.len rows1
  · have hroom' : kept.val < rows1.val.length := (len_lt rows1 kept).mp hroom
    obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec (Slice.update_spec rows1 kept offer hroom')
    obtain ⟨k2, hk2, hk2v⟩ := add_one kept (Slice.len rows1) hroom
    have hsval : s.val = rows1.val.set kept.val offer := by rw [hsv, Slice.set_val_eq]
    refine ⟨some k2, s, by simp [hroom', hs, hk2], ?_, ?_, _, ?_, List.filter_sublist,
      fun o ho => (List.mem_filter.mp ho).2⟩
    · rw [hsval, List.length_set, hl1]
    · rw [hsval, List.length_set]; omega
    · rw [hsval, hk2v, take_set_succ _ _ _ hroom', ht1]
  · have hroom' : ¬ kept.val < rows1.val.length := fun h => hroom ((len_lt _ _).mpr h)
    refine ⟨none, rows1, by simp [hroom'], hl1, ?_⟩
    -- no row went: every row was kept
    have hkeq : kept.val = len.val := by omega
    have hlenf : ((rows.val.take len.val).filter (keptB offer.pool offer.key offer.address)).length =
        (rows.val.take len.val).length := by
      rw [← ht1, List.length_take, List.length_take]
      omega
    rw [← hkeq, ht1, List.filter_eq_self.mpr]
    · rw [hkeq]
    · intro o ho
      exact List.length_filter_eq_length_iff.mp hlenf o ho

/-- `Server::hold` keeps the invariant and the clock and changes only the
held offers: when it holds the offer, the rows are some of the earlier ones,
none of the offer's address or client, and the offer; when it does not,
the rows are as they were. -/
theorem hold_spec {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J)
    (config : server.config.Config) (s : server.Server M B O D Pl J) (laws : Laws inst)
    (inv : Inv inst config s) (offer : server.Offer) (hok : OfferOk config offer)
    (held : Bool) (s' : server.Server M B O D Pl J)
    (h : server.receive.Server.hold inst s offer = ok (held, s')) :
    Inv inst config s' ∧ s'.now_ms = s.now_ms ∧ (dbOf inst s).sameLeases (dbOf inst s') ∧
      (held = true → offer ∈ offersOf inst s' ∧ ∀ o ∈ offersOf inst s', o = offer ∨
        (o ∈ offersOf inst s ∧ keptB offer.pool offer.key offer.address o = true)) ∧
      (held = false → offersOf inst s' = offersOf inst s) := by
  unfold server.receive.Server.hold at h
  obtain ⟨s1, hs1, h⟩ := DhcpServerPoolsD.bind_eq_ok h
  have hp1 := unmark_replaced_frame inst s s1 offer hs1
  have inv1 := inv_places hp1 inv
  rw [← offersOf_places hp1, ← dbOf_places hp1, ← (now_places hp1).1]
  clear hs1 hp1 inv
  suffices key : ∃ s'' : server.Server M B O D Pl J, PlacesOnly s'' s' ∧ Inv inst config s'' ∧
      s''.now_ms = s1.now_ms ∧ (dbOf inst s1).sameLeases (dbOf inst s'') ∧
      (held = true → offer ∈ offersOf inst s'' ∧ ∀ o ∈ offersOf inst s'', o = offer ∨
        (o ∈ offersOf inst s1 ∧ keptB offer.pool offer.key offer.address o = true)) ∧
      (held = false → offersOf inst s'' = offersOf inst s1) by
    obtain ⟨s'', hp, hinv, hnow, hsame, hheld, hnot⟩ := key
    rw [offersOf_places hp, dbOf_places hp, (now_places hp).1]
    exact ⟨inv_places hp hinv, hnow, hsame, hheld, hnot⟩
  obtain ⟨so, back, href, hmut, hback⟩ := laws.offers s1.arenas.offers
  have hview : viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s1.arenas.offers = so.val := by
    simp [viewOf, href]
  have hrows : ∀ o ∈ so.val.take s1.offers_len.val, o.key.length.val ≤ 255 := by
    intro o ho
    apply (inv1.offers o _).key
    simp only [offersOf, hview]
    exact ho
  obtain ⟨res, rows', ht, hl', hres⟩ := hold_table_spec so s1.offers_len offer
    (by rw [← hview]; exact inv1.olen) hrows hok.key
  simp [hmut, ht] at h
  have hview' : viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst (back rows') =
      rows'.val := by
    simp [viewOf, hback rows' hl']
  have hold_ok : ∀ o ∈ so.val.take s1.offers_len.val, OfferOk config o := by
    intro o ho
    apply inv1.offers o
    simp only [offersOf, hview]
    exact ho
  have hold_pw : (so.val.take s1.offers_len.val).Pairwise
      (fun x y : server.Offer => x.address ≠ y.address) := by
    have := inv1.offerAddrs
    simp only [offersOf, hview] at this
    exact this
  cases res with
  | none =>
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hoffers : offersOf inst { s1 with arenas := { s1.arenas with offers := back rows' } } =
        offersOf inst s1 := by
      simp only [offersOf]
      rw [hview', hview]
      exact hres
    refine ⟨{ s1 with arenas := { s1.arenas with offers := back rows' } }, ⟨s1.arenas.places, rfl⟩,
      ⟨inv1.cfg, inv1.sound, inv1.now, inv1.blen, ?_, inv1.dlen, inv1.rows, ?_,
      inv1.keys, ?_, inv1.declAddrs, inv1.declTimes, inv1.joined, inv1.outsideMax,
      inv1.outsideRows⟩, rfl, ⟨rfl, rfl, rfl⟩, (fun h => by cases h), fun _ => hoffers⟩
    · show s1.offers_len.val ≤ (viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst (back rows')).length
      rw [hview', hl', ← hview]; exact inv1.olen
    · intro o ho
      rw [hoffers] at ho
      exact inv1.offers o ho
    · show (offersOf inst { s1 with arenas := { s1.arenas with offers := back rows' } }).Pairwise _
      rw [hoffers]; exact inv1.offerAddrs
  | some n =>
    obtain ⟨hn, kept, hkept, hsub, hka⟩ := hres
    have hoffers : offersOf inst
        { s1 with offers_len := n, arenas := { s1.arenas with offers := back rows' } } =
        kept ++ [offer] := by
      simp only [offersOf]
      rw [hview']
      exact hkept
    have hkept_ok : ∀ o ∈ kept, OfferOk config o := fun o ho => hold_ok o (hsub.subset ho)
    have hkept_pw : kept.Pairwise (fun x y : server.Offer => x.address ≠ y.address) :=
      hold_pw.sublist hsub
    have hka' : ∀ o ∈ kept, o.address ≠ offer.address := by
      intro o ho he
      have := hka o ho
      simp [keptB, he] at this
    have invX : Inv inst config
        { s1 with offers_len := n, arenas := { s1.arenas with offers := back rows' } } := by
      refine ⟨inv1.cfg, inv1.sound, inv1.now, inv1.blen, ?_, inv1.dlen, inv1.rows, ?_, inv1.keys,
        ?_, inv1.declAddrs, inv1.declTimes, inv1.joined, inv1.outsideMax, inv1.outsideRows⟩
      · show n.val ≤ (viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst (back rows')).length
        rw [hview']; exact hn
      · intro o ho
        rw [hoffers, List.mem_append, List.mem_singleton] at ho
        rcases ho with ho | rfl
        · exact hkept_ok o ho
        · exact hok
      · show (offersOf inst
          { s1 with offers_len := n, arenas := { s1.arenas with offers := back rows' } }).Pairwise _
        rw [hoffers, List.pairwise_append]
        refine ⟨hkept_pw, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
        rw [List.mem_singleton] at hy
        subst hy
        exact hka' x hx
    have heldX : offer ∈ offersOf inst
          { s1 with offers_len := n, arenas := { s1.arenas with offers := back rows' } } ∧
        ∀ o ∈ offersOf inst
          { s1 with offers_len := n, arenas := { s1.arenas with offers := back rows' } },
          o = offer ∨ (o ∈ offersOf inst s1 ∧ keptB offer.pool offer.key offer.address o = true) := by
      refine ⟨by rw [hoffers]; simp, ?_⟩
      intro o ho
      rw [hoffers, List.mem_append, List.mem_singleton] at ho
      rcases ho with ho | rfl
      · refine Or.inr ⟨?_, hka o ho⟩
        simp only [offersOf, hview]
        exact hsub.subset ho
      · exact Or.inl rfl
    have hfin : PlacesOnly
        { s1 with offers_len := n, arenas := { s1.arenas with offers := back rows' } } s' ∧
        held = true := by
      simp only at h
      split at h
      · obtain ⟨self2, hm, h⟩ := DhcpServerPoolsD.bind_eq_ok h
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨mark_frame inst _ _ _ _ hm, rfl⟩
      · simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨⟨s1.arenas.places, rfl⟩, rfl⟩
    obtain ⟨hfin, rfl⟩ := hfin
    exact ⟨_, hfin, invX, rfl, ⟨rfl, rfl, rfl⟩, fun _ => heldX, fun h => by cases h⟩

end DhcpServerOfferD
