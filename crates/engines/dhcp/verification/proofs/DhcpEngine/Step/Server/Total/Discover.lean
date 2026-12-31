import DhcpEngine.Effect.Server.Receive.LeaseOf
import DhcpEngine.Lemmas.Server.Total.Available
import DhcpEngine.Lemmas.Server.Places.Inv
import DhcpEngine.Effect.Server.Receive.InRange
import DhcpEngine.Effect.Server.Receive.ServerHold
import DhcpEngine.Effect.Server.Request.AddressValid
import DhcpEngine.Lemmas.Server.Quota

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep DhcpServerPoolsD DhcpServerTableD
  DhcpServerDiscover DhcpServerTotalGrant
open DhcpAddress (num)

namespace DhcpServerTotalDiscover

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}
    (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)

theorem offer_address_total (laws : Laws inst) (config : server.config.Config)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (inv : Inv inst config s) (p : Usize)
    (hp : p.val < config.pools.val.length) (key : server.Key) (hk : key.length.val ≤ 255)
    (row : Option Usize) (hrowl : ∀ j, row = some j → j.val < s.bindings_len.val)
    (asked : Option U32) :
    ∃ r, server.receive.State.offer_address inst s config p key row asked = ok r := by
  obtain ⟨ff, hff⟩ := DhcpServerPlacesInv.first_free_inv_total inst laws s config p hp
      inv.placesGeom
  obtain ⟨oo, hoo⟩ := own_offer_total inst laws config s inv p key hk
  have hav := available_total inst laws config s inv p key hk
  have hown_tail : ∃ r,
      (do
        let o ← server.upkeep.State.own_offer inst s p key
        match (generalizing := false) o with
        | none => server.upkeep.State.first_free inst s p
        | some a =>
          let b ← server.receive.in_range (config.pools.val[p.val]'hp) a
          let b1 ← server.receive.State.available inst s p key a
          if b && b1 then ok o else server.upkeep.State.first_free inst s p) = ok r := by
    rw [hoo, bind_ok]
    cases oo with
    | none => exact ⟨ff, hff⟩
    | some a =>
      obtain ⟨b1, hb1⟩ := hav a
      simp only [DhcpServerRecv.in_range_eq, bind_ok, hb1]
      split
      · exact ⟨_, rfl⟩
      · exact ⟨ff, hff⟩
  have hasked_tail : ∃ r,
      (match (generalizing := false) asked with
      | none => do
        let o ← server.upkeep.State.own_offer inst s p key
        match (generalizing := false) o with
        | none => server.upkeep.State.first_free inst s p
        | some a =>
          let b ← server.receive.in_range (config.pools.val[p.val]'hp) a
          let b1 ← server.receive.State.available inst s p key a
          if b && b1 then ok o else server.upkeep.State.first_free inst s p
      | some a => do
        let b ← server.receive.in_range (config.pools.val[p.val]'hp) a
        let b1 ← server.receive.State.available inst s p key a
        if b && b1 then ok asked
        else do
          let o ← server.upkeep.State.own_offer inst s p key
          match (generalizing := false) o with
          | none => server.upkeep.State.first_free inst s p
          | some a1 =>
            let b2 ← server.receive.in_range (config.pools.val[p.val]'hp) a1
            let b3 ← server.receive.State.available inst s p key a1
            if b2 && b3 then ok o else server.upkeep.State.first_free inst s p) = ok r := by
    cases asked with
    | none => exact hown_tail
    | some a =>
      dsimp only
      obtain ⟨b1, hb1⟩ := hav a
      have hir := DhcpServerRecv.in_range_eq (config.pools.val[p.val]'hp) a
      rw [hir, bind_ok, hb1, bind_ok]
      split
      · exact ⟨_, rfl⟩
      · exact hown_tail
  unfold server.receive.State.offer_address
  simp only [DhcpAddress.to_bits_eq, bind_ok]
  rw [DhcpEncode.slice_idx _ _ hp, bind_ok]
  cases row with
  | none => exact hasked_tail
  | some j =>
    obtain ⟨b, hb, -⟩ := row_spec inst config s laws inv j (hrowl j rfl)
    obtain ⟨t, htt, -⟩ := DhcpServerRequestA.now_s_spec inst s
    simp only [hb, bind_ok, htt, active_spec]
    split
    · obtain ⟨g, hg, -⟩ := may_give_spec inst config s laws inv p key hk (num b.address)
      simp only [on_pool_spec, bind_ok, hg]
      split
      · exact ⟨_, rfl⟩
      · exact hasked_tail
    · obtain ⟨g, hg⟩ := hav (num b.address)
      have hir := DhcpServerRecv.in_range_eq (config.pools.val[p.val]'hp) (num b.address)
      rw [hir, bind_ok, hg, bind_ok]
      split
      · exact ⟨_, rfl⟩
      · exact hasked_tail

theorem hold_total (laws : Laws inst) (config : server.config.Config)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (inv : Inv inst config s)
        (offer : server.Offer)
    (hk : offer.key.length.val ≤ 255) :
    ∃ r, server.receive.State.hold inst s config offer = ok r := by
  obtain ⟨p1, hunm, hpg1, hpc1⟩ := DhcpServerPlacesInv.unmark_replaced_inv inst laws s config offer
    inv.olen (fun o ho => (inv.offers o ho).key) hk inv.placesGeom inv.placesCounts
  obtain ⟨so, back, href, ⟨hmut, -⟩⟩ := laws.offers s.offers
  have hview : viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.offers = so.val := by
    simp [viewOf, href]
  have hrows : ∀ o ∈ so.val.take s.offers_len.val, o.key.length.val ≤ 255 := by
    intro o ho
    apply (inv.offers o _).key
    simp only [offersOf, hview]
    exact ho
  obtain ⟨res, rows', ht, -⟩ := DhcpServerOfferD.hold_table_spec so s.offers_len offer
    (by rw [← hview]; exact inv.olen) hrows hk
  cases res with
  | none => exact ⟨_, (DhcpServerRecv.hold_effect inst s config offer _).2 (.refused hunm hmut ht)⟩
  | some n =>
    by_cases hlt : s.now_ms < offer.held_until_ms
    · let sMid : server.State M B O D Pl J Po Va Pa Cl Cs Su :=
        { s with offers_len := n, offers := back rows', places := p1 }
      obtain ⟨p2, hmk, -, -⟩ := DhcpServerPlacesInv.mark_noncount_inv inst laws sMid config
        (num offer.address) .Held (Or.inr (Or.inr (Or.inl rfl)))
        ⟨hpg1.sum, hpg1.len, hpg1.links⟩ ⟨hpc1.recorded, hpc1.live⟩
      exact ⟨_, (DhcpServerRecv.hold_effect inst s config offer _).2
          (.held_marked hunm hmut ht hlt hmk)⟩
    · exact ⟨_, (DhcpServerRecv.hold_effect inst s config offer _).2
        (.held_unmarked hunm hmut ht hlt)⟩

/-- DHCPDISCOVER returns from every invariant state. -/
theorem discover_total (config : server.config.Config)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (r : server.request.Request) (m : Dhcp.Message) (iface : U32) (out : Slice U8)
    (hpre : Premises inst config s r m out) :
    ∃ x, server.receive.State.discover inst s config r iface out = ok x := by
  have laws := hpre.laws
  have inv := hpre.inv
  have hreq := hpre.req
  have hroom := hpre.out_len
  have hkf := hpre.key_facts
  have hrf := hpre.reqs_facts
  unfold server.receive.State.discover
  simp only [DhcpAddress.from_bits_eq, bind_ok]
  obtain ⟨net, hnet⟩ : ∃ n, server.receive.net_of r iface = ok n :=
    DhcpServerDiscover.net_of_total r iface
  obtain ⟨po, hpo, hpov, hpol⟩ := pool_of_spec config.pools net
  rw [hnet, bind_ok, hpo, bind_ok]
  cases po with
  | none => exact ⟨_, rfl⟩
  | some p =>
    have hp := hpol p rfl
    simp only
    split
    · exact ⟨_, rfl⟩
    rename_i hlong
    obtain ⟨idn, hidn⟩ : ∃ b, server.request.Request.identified r = ok b := ⟨_, rfl⟩
    rw [hidn, bind_ok]
    cases idn
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩
    simp only [↓reduceIte]
    have hid : r.client_id.length.val ≤ config.rules.client_id_bytes.val := by
      have : ¬ config.rules.client_id_bytes.val < r.client_id.length.val := hlong
      omega
    have hidle : r.client_id.length.val ≤ 255 :=
      le_trans hid inv.sound.rules.clientIdBytes
    obtain ⟨jsl, jback, hjsl, ⟨-, -⟩⟩ := laws.joined s.joined
    have hjv : jsl.val = joinedOf inst s := (joinedOf_of hjsl).symm
    obtain ⟨key, hkey, hkeyOf, hklen⟩ := hkf jsl hjv hidle
    have hreqs := hrf jsl hjv
    obtain ⟨hw, hhw, -⟩ := DhcpServerReq.hardware_spec r
    obtain ⟨so, _, hso, -, -⟩ := laws.offers s.offers
    have hvo : viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.offers = so.val := by
      simp [viewOf, hso]
    obtain ⟨qroom, hqroom⟩ := DhcpServerQuota.offers_room_total inst s config p key hw so hso
      (by rw [← hvo]; exact inv.olen)
      (fun o ho =>
        let ho' := inv.offers o (by simpa [offersOf, hvo] using ho)
        ⟨ho'.hardware, ho'.key⟩) hklen
    rw [hjsl, bind_ok, hkey, bind_ok, hhw, bind_ok, hqroom, bind_ok]
    cases qroom
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩
    simp only [↓reduceIte]
    obtain ⟨row, hrow, -, hrowl⟩ := binding_of_spec inst config s laws inv p key hklen
    obtain ⟨o1, ho1⟩ : ∃ o1, server.request.Address.valid r.requested = ok o1 :=
      ⟨_, DhcpServerReq.valid_eq _⟩
    rw [hrow, bind_ok]
    obtain ⟨sl, hsl⟩ := slot_total inst laws config s inv row
    rw [hsl, bind_ok]
    cases sl with
    | none => exact ⟨_, rfl⟩
    | some _ =>
    simp only
    rw [ho1, bind_ok]
    obtain ⟨o2, ho2⟩ := offer_address_total inst laws config s inv p hp key hklen row hrowl o1
    rw [ho2, bind_ok]
    cases o2 with
    | none => exact ⟨_, rfl⟩
    | some a =>
      simp only
      obtain ⟨v, hv, -⟩ := grantable_spec inst config s laws inv p key hklen hp row hrowl a
      rw [hv, bind_ok]
      cases v with
      | false => exact ⟨_, rfl⟩
      | true =>
        simp only [↓reduceIte]
        obtain ⟨lease, hlease, hleaseok, -⟩ :=
          offer_duration_spec inst config s laws inv r row hrowl
            (DhcpServerRequestA.req_lease_lt r m hreq)
        obtain ⟨rprm⟩ := params_of_spec inst config s laws inv row hrowl
        let prm := rprm.params
        have hprm := rprm.result
        have hprmc := rprm.count_le
        have hprme := rprm.entries_ok
        rw [hlease, bind_ok, hprm, bind_ok]
        have hprem : Prem config p key r jsl m out :=
          { sound := inv.sound, pool := hp, req := hjv ▸ hreq,
            key := hkeyOf, keyLen := hklen, requests := hreqs, room := hroom }
        -- the selection context the code builds
        generalize hG : server.receive.grant _ .Offer a lease out = G
        obtain ⟨ctx, hG, hcx⟩ : ∃ ctx : server.select.Context,
            server.receive.grant ctx .Offer a lease out = G ∧
              DhcpServerChoice.CtxIs ctx config p key r jsl prm :=
            ⟨_, hG, DhcpServerChoice.CtxIs.self _⟩
        subst hG
        obtain ⟨⟨o3, out1⟩, hgr⟩ := grant_total (hprem.of_ctx hcx)
          (by rw [hcx.binding]; exact hprmc) (by rw [hcx.binding]; exact hprme) .Offer a lease
          hleaseok.ne_zero
        rw [hgr, bind_ok]
        cases o3 with
        | none => exact ⟨_, rfl⟩
        | some res3 =>
          obtain ⟨len, dest, params⟩ := res3
          have hset := inv.sound.rules
          obtain ⟨i, hi, -⟩ := Library.ok_of_spec
            (U64.add_spec (x := s.now_ms) (y := config.rules.offer_hold_ms) (by
              have := inv.now; have := hset.offerHold; scalar_tac))
          -- the offer the code holds
          obtain ⟨kept, hkept, -⟩ := DhcpServerEffect.seconds_of_eq lease
          simp only [hkept, hi, bind_ok]
          show ∃ x, (do
              let (b2, self1) ← server.receive.State.hold inst s config _
              if b2 = true then ok (server.Outcome.Reply len dest, self1, out1)
              else ok (server.Outcome.Silent, self1, out1)) = ok x
          generalize hH : server.receive.State.hold inst s config _ = H
          obtain ⟨offer, hH, hok⟩ : ∃ offer : server.Offer,
              server.receive.State.hold inst s config offer = H ∧ offer.key = key := ⟨_, hH, by rfl⟩
          subst hH
          obtain ⟨⟨b1, s1⟩, hh⟩ := hold_total inst laws config s inv offer
            (by rw [hok]; exact hklen)
          cases b1 <;> simp [hh]

end DhcpServerTotalDiscover
