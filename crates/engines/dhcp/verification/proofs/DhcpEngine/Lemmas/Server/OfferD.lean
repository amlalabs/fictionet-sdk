import DhcpEngine.Lemmas.Server.TableD
import DhcpEngine.Inv.Server.Frame
import DhcpEngine.Lemmas.Server.Places.Inv
import DhcpEngine.Effect.Server.Table.DropClientOffers
import DhcpEngine.Effect.Server.Table.Hold
import DhcpEngine.Effect.Server.Receive.ServerHold

/-! # Holding an offer keeps the invariant

`Server::hold` (`crates/engines/dhcp/src/server/receive.rs`) writes the held offer
through `table::hold`: the client's earlier offer and any other offer of
the address go (`drop_client_offers`, keeping the others in order), and the
new one is kept when there is room. So the held offers stay one per address
and each row stays one the server writes, and nothing the spec's leases
read changes (`sameLeases`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerPoolsD DhcpServerTableD
open DhcpAddress (num)

namespace DhcpServerOfferD

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

theorem take_set_succ {α : Type} (l : List α) (k : Nat) (x : α) (hk : k < l.length) :
    (l.set k x).take (k + 1) = l.take k ++ [x] := by
  rw [List.take_add_one, List.take_set_of_le (Nat.le_refl k), List.getElem?_set_self hk]
  rfl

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
          kept.Sublist (rows.val.take len.val) ∧
          ∀ o ∈ kept, DhcpServerEffect.replacedKept offer.pool offer.key
            (num offer.address) o = true
      | none => rows'.val.take len.val = rows.val.take len.val := by
  obtain ⟨kept, rows1, h1, hl1, hkl, ht1⟩ := DhcpServerDrop.drop_client_offers_spec rows len
    offer.pool offer.key (num offer.address) hlen hrows hk
  by_cases hroom' : kept.val < rows1.val.length
  · obtain ⟨k2, -, hk2v⟩ := DhcpServerEffect.next kept (by have := rows1.property; omega)
    have hrun := DhcpServerEffect.HoldRun.room kept rows1 h1 hroom' k2 hk2v
      (rows1.set kept offer) (by rw [Slice.set_val_eq])
    refine ⟨some k2, rows1.set kept offer, (DhcpServerEffect.hold_effect rows len offer _).2 hrun,
      ⟨?_, ?_, _, ⟨?_, List.filter_sublist, fun o ho => (List.mem_filter.mp ho).2⟩⟩⟩
    · rw [Slice.set_val_eq, List.length_set, hl1]
    · rw [Slice.set_val_eq, List.length_set]; omega
    · rw [Slice.set_val_eq, hk2v, take_set_succ _ _ _ hroom', ht1]
  · have hrun := DhcpServerEffect.HoldRun.full kept rows1 h1 (by omega)
    refine ⟨none, rows1, (DhcpServerEffect.hold_effect rows len offer _).2 hrun, ⟨hl1, ?_⟩⟩
    -- no row went: every row was kept
    have hkeq : kept.val = len.val := by omega
    have hlenf : ((rows.val.take len.val).filter
        (DhcpServerEffect.replacedKept offer.pool offer.key (num offer.address))).length =
        (rows.val.take len.val).length := by
      rw [← ht1, List.length_take, List.length_take]
      omega
    rw [← hkeq, ht1, List.filter_eq_self.mpr]
    · rw [hkeq]
    · intro o ho
      exact List.length_filter_eq_length_iff.mp hlenf o ho

/-- Postconditions of `Server::hold`: invariant preservation, unchanged leases,
and the updated held-offers table. -/
structure HoldSpec (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (offer : server.Offer) (held : Bool) (s' : server.State M B O D Pl J Po Va Pa Cl Cs Su) : Prop
        where
  inv : Inv inst config s'
  now_ms : s'.now_ms = s.now_ms
  same_leases : (dbOf inst s config).sameLeases (dbOf inst s' config)
  when_held : held = true → offer ∈ offersOf inst s' ∧ ∀ o ∈ offersOf inst s', o = offer ∨
    (o ∈ offersOf inst s ∧ DhcpServerEffect.replacedKept offer.pool offer.key
      (num offer.address) o = true)
  when_not_held : held = false → offersOf inst s' = offersOf inst s

/-- `Server::hold` keeps the invariant and the clock and changes only the
held offers: when it holds the offer, the rows are some of the earlier ones,
none of the offer's address or client, and the offer; when it does not,
the rows are as they were. -/
theorem hold_spec (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
        (laws : Laws inst)
    (inv : Inv inst config s) (offer : server.Offer) (hok : OfferOk config offer)
    (held : Bool) (s' : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (h : server.receive.State.hold inst s config offer = ok (held, s')) :
    HoldSpec inst config s offer held s' := by
  obtain ⟨p1, hunm, hpg1, hpc1⟩ := DhcpServerPlacesInv.unmark_replaced_inv inst laws s config offer
    inv.olen (fun o ho => (inv.offers o ho).key) hok.key inv.placesGeom inv.placesCounts
  obtain ⟨so, back, href, ⟨hmut, hback⟩⟩ := laws.offers s.offers
  have hview : viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.offers = so.val := by
    simp [viewOf, href]
  have hrows : ∀ o ∈ so.val.take s.offers_len.val, o.key.length.val ≤ 255 := by
    intro o ho
    apply (inv.offers o _).key
    simp only [offersOf, hview]
    exact ho
  obtain ⟨res, rows', ht, ⟨hl', hres⟩⟩ := hold_table_spec so s.offers_len offer
    (by rw [← hview]; exact inv.olen) hrows hok.key
  have hview' : viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst (back rows') =
      rows'.val := by
    simp [viewOf, hback rows' hl']
  have hold_ok : ∀ o ∈ so.val.take s.offers_len.val, OfferOk config o := by
    intro o ho
    apply inv.offers o
    simp only [offersOf, hview]
    exact ho
  have hold_pw : (so.val.take s.offers_len.val).Pairwise
      (fun x y : server.Offer => x.address ≠ y.address) := by
    have := inv.offerAddrs
    simp only [offersOf, hview] at this
    exact this
  cases res with
  | none =>
    rw [(DhcpServerRecv.hold_effect inst s config offer _).2 (.refused hunm hmut ht)] at h
    simp only [Result.ok.injEq, Prod.mk.injEq, DhcpServerRecv.withOffers] at h
    obtain ⟨rfl, rfl⟩ := h
    have hoffers : offersOf inst
        { s with offers := back rows', places := p1 } =
        offersOf inst s := by
      simp only [offersOf]
      rw [hview', hview]
      exact hres
    refine {
      inv := DhcpServerInvFrame.inv_frame inst inv [.offers, .places]
        (by intro p hp; cases p <;> first | exact absurd (by decide) hp | rfl)
        (by
          intro f hf
          cases f with
          | olen =>
            show s.offers_len.val ≤
              (viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst (back rows')).length
            rw [hview', hl', ← hview]; exact inv.olen
          | offers =>
            intro o ho
            rw [hoffers] at ho
            exact inv.offers o ho
          | offerAddrs =>
            show (offersOf inst
              { s with offers := back rows', places := p1 }).Pairwise _
            rw [hoffers]; exact inv.offerAddrs
          | placesGeom => exact ⟨hpg1.sum, hpg1.len, hpg1.links⟩
          | placesCounts => exact ⟨hpc1.recorded, hpc1.live⟩
          | _ => exact absurd hf (by decide))
      now_ms := rfl
      same_leases := ⟨rfl, rfl, rfl⟩
      when_held := fun h => by cases h
      when_not_held := fun _ => hoffers
    }
  | some n =>
    obtain ⟨hn, kept, hkept, ⟨hsub, hka⟩⟩ := hres
    let sMid : server.State M B O D Pl J Po Va Pa Cl Cs Su :=
      { s with offers_len := n, offers := back rows', places := p1 }
    have hkept_ok : ∀ o ∈ kept, OfferOk config o := fun o ho => hold_ok o (hsub.subset ho)
    have hkept_pw : kept.Pairwise (fun x y : server.Offer => x.address ≠ y.address) :=
      hold_pw.sublist hsub
    have hka' : ∀ o ∈ kept, o.address ≠ offer.address := by
      intro o ho he
      have := hka o ho
      simp [DhcpServerEffect.replacedKept, he] at this
    have hbuild : ∀ (pFin : Pl),
        let sFin : server.State M B O D Pl J Po Va Pa Cl Cs Su :=
          { s with offers_len := n, offers := back rows', places := pFin }
        PlacesGeom inst sFin config → PlacesCounts inst sFin config →
        HoldSpec inst config s offer true sFin := by
      intro pFin sFin hpgFin hpcFin
      have hoffers : offersOf inst sFin = kept ++ [offer] := by
        simp only [sFin, offersOf, hview']
        exact hkept
      refine {
        inv := DhcpServerInvFrame.inv_frame inst inv [.offersLen, .offers, .places]
          (by intro p hp; cases p <;> first | exact absurd (by decide) hp | rfl)
          (by
            intro f hf
            cases f with
            | olen =>
              show n.val ≤ (viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst
                  (back rows')).length
              rw [hview']; exact hn
            | offers =>
              intro o ho
              rw [hoffers, List.mem_append, List.mem_singleton] at ho
              rcases ho with ho | rfl
              · exact hkept_ok o ho
              · exact hok
            | offerAddrs =>
              show (offersOf inst sFin).Pairwise _
              rw [hoffers, List.pairwise_append]
              refine ⟨hkept_pw, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
              rw [List.mem_singleton] at hy
              subst hy
              exact hka' x hx
            | placesGeom => exact hpgFin
            | placesCounts => exact hpcFin
            | _ => exact absurd hf (by decide))
        now_ms := rfl
        same_leases := ⟨rfl, rfl, rfl⟩
        when_held := fun _ => ⟨by rw [hoffers]; simp, fun o ho => by
          rw [hoffers, List.mem_append, List.mem_singleton] at ho
          rcases ho with ho | rfl
          · refine Or.inr ⟨?_, hka o ho⟩
            simp only [offersOf, hview]
            exact hsub.subset ho
          · exact Or.inl rfl⟩
        when_not_held := fun h => by cases h
      }
    by_cases hlt : s.now_ms < offer.held_until_ms
    · obtain ⟨p2, hmk, hpg2, hpc2⟩ := DhcpServerPlacesInv.mark_noncount_inv inst laws sMid config
        (num offer.address) .Held (Or.inr (Or.inr (Or.inl rfl)))
        ⟨hpg1.sum, hpg1.len, hpg1.links⟩ ⟨hpc1.recorded, hpc1.live⟩
      rw [(DhcpServerRecv.hold_effect inst s config offer _).2 (.held_marked hunm hmut ht hlt hmk)]
          at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hbuild p2 hpg2 hpc2
    · rw [(DhcpServerRecv.hold_effect inst s config offer _).2 (.held_unmarked hunm hmut ht hlt)]
        at h
      simp only [Result.ok.injEq, Prod.mk.injEq, DhcpServerRecv.withHeld] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hbuild p1 ⟨hpg1.sum, hpg1.len, hpg1.links⟩ ⟨hpc1.recorded, hpc1.live⟩

end DhcpServerOfferD
