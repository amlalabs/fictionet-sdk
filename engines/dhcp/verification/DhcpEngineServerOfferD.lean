import DhcpEngineServerTableD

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

/-- `table::hold`: the rows kept are some of the earlier ones, none of the
new offer's address, then the new offer when there is room. -/
theorem hold_table_spec (rows : Slice server.Offer) (len : Usize) (offer : server.Offer)
    (hlen : len.val ≤ rows.val.length)
    (hrows : ∀ o ∈ rows.val.take len.val, o.key.length.val ≤ 255)
    (hk : offer.key.length.val ≤ 255) :
    ∃ n rows', server.table.hold rows len offer = ok (n, rows') ∧
      rows'.val.length = rows.val.length ∧ n.val ≤ rows'.val.length ∧
      ∃ kept : List server.Offer,
        (rows'.val.take n.val = kept ∨ rows'.val.take n.val = kept ++ [offer]) ∧
        kept.Sublist (rows.val.take len.val) ∧ ∀ o ∈ kept, o.address ≠ offer.address := by
  obtain ⟨kept, rows1, h1, hl1, hkl, ht1⟩ := drop_client_offers_loop_spec rows len offer.pool
    offer.key offer.address hlen hrows hk _ rows 0#usize 0#usize rfl (by simp) (by simp) rfl
    (by simp) (by simp)
  have hfacts : ((rows.val.take len.val).filter (keptB offer.pool offer.key offer.address)).Sublist
      (rows.val.take len.val) ∧
      ∀ o ∈ (rows.val.take len.val).filter (keptB offer.pool offer.key offer.address),
        o.address ≠ offer.address := by
    refine ⟨List.filter_sublist, fun o ho => ?_⟩
    rw [List.mem_filter] at ho
    intro ha
    simp [keptB, ha] at ho
  unfold server.table.hold
  rw [server.table.drop_client_offers, h1, bind_ok]
  by_cases hroom : kept < Slice.len rows1
  · have hroom' : kept.val < rows1.val.length := (len_lt rows1 kept).mp hroom
    obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec (Slice.update_spec rows1 kept offer hroom')
    obtain ⟨k2, hk2, hk2v⟩ := add_one kept (Slice.len rows1) hroom
    have hsval : s.val = rows1.val.set kept.val offer := by rw [hsv, Slice.set_val_eq]
    refine ⟨k2, s, by simp [hroom', hs, hk2], ?_, ?_, _,
      Or.inr ?_, hfacts⟩
    · rw [hsval, List.length_set, hl1]
    · rw [hsval, List.length_set]; omega
    · rw [hsval, hk2v, take_set_succ _ _ _ hroom', ht1]
  · have hroom' : ¬ kept.val < rows1.val.length := fun h => hroom ((len_lt _ _).mpr h)
    refine ⟨kept, rows1, by simp [hroom'], hl1, by omega, _, Or.inl ht1, hfacts⟩

/-- `Server::hold` keeps the invariant and the clock, and changes only the
held offers. -/
theorem hold_spec {M B O D J : Type} (inst : server.Memory M B O D J)
    (config : server.config.Config) (s : server.Server M B O D J) (laws : Laws inst)
    (inv : Inv inst config s) (p : Usize) (key : server.Key) (a : U32)
    (hp : p.val < config.pools.val.length) (hk : key.length.val ≤ 255)
    (s' : server.Server M B O D J) (h : server.receive.Server.hold inst s p key a = ok s') :
    Inv inst config s' ∧ s'.now_ms = s.now_ms ∧ (dbOf inst s).sameLeases (dbOf inst s') := by
  unfold server.receive.Server.hold at h
  obtain ⟨i, _, h⟩ := bind_eq_ok h
  obtain ⟨so, back, href, hmut, hback⟩ := laws.offers s.arenas.offers
  rw [hmut, bind_ok] at h
  have hview : viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.arenas.offers = so.val := by
    simp [viewOf, href]
  have hrows : ∀ o ∈ so.val.take s.offers_len.val, o.key.length.val ≤ 255 := by
    intro o ho
    apply (inv.offers o _).key
    simp only [offersOf, hview]
    exact ho
  obtain ⟨n, rows', ht, hl', hn, kept, hkept, hsub, hka⟩ := hold_table_spec so s.offers_len
    { pool := p, key := key, address := a, held_until_ms := i }
    (by rw [← hview]; exact inv.olen) hrows hk
  simp [ht] at h
  subst h
  have hview' : viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst (back rows') =
      rows'.val := by
    simp [viewOf, hback rows' hl']
  have hold_ok : ∀ o ∈ kept, OfferOk config o := by
    intro o ho
    apply inv.offers o
    simp only [offersOf, hview]
    exact hsub.subset ho
  have hold_pw : kept.Pairwise (fun x y : server.Offer => x.address ≠ y.address) := by
    have := inv.offerAddrs
    simp only [offersOf, hview] at this
    exact this.sublist hsub
  refine ⟨⟨inv.cfg, inv.sound, inv.now, inv.blen, ?_, inv.dlen, inv.rows, ?_, inv.keys,
    ?_, inv.declAddrs, inv.declTimes, inv.joined, inv.outsideMax, inv.outsideRows⟩, rfl, rfl, rfl,
    rfl⟩
  · show n.val ≤ (viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst (back rows')).length
    rw [hview']; exact hn
  · show ∀ o ∈ (viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst (back rows')).take n.val,
      OfferOk config o
    rw [hview']
    intro o ho
    rcases hkept with he | he <;> rw [he] at ho
    · exact hold_ok o ho
    · rw [List.mem_append, List.mem_singleton] at ho
      rcases ho with ho | rfl
      · exact hold_ok o ho
      · exact ⟨hp, hk⟩
  · show ((viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst (back rows')).take n.val).Pairwise
      (fun x y : server.Offer => x.address ≠ y.address)
    rw [hview']
    rcases hkept with he | he <;> rw [he]
    · exact hold_pw
    · rw [List.pairwise_append]
      refine ⟨hold_pw, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
      rw [List.mem_singleton] at hy
      subst hy
      exact hka x hx

end DhcpServerOfferD
