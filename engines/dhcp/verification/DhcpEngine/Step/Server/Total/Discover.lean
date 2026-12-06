import DhcpEngine.Lemmas.Server.Total.Available
import DhcpEngine.Effect.Server.Receive.InRange
import DhcpEngine.Effect.Server.Request.AddressValid
import DhcpEngine.Effect.Server.Receive.ServerHold

set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep DhcpServerPoolsD DhcpServerTableD
  DhcpServerDiscover DhcpServerTotalGrant

namespace DhcpServerTotalDiscover

variable {M B O D J : Type} (inst : server.Memory M B O D J)

theorem offer_address_total (laws : Laws inst) (config : server.config.Config)
    (s : server.Server M B O D J) (inv : Inv inst config s) (p : Usize)
    (hp : p.val < s.config.pools.val.length) (key : server.Key) (hk : key.length.val ≤ 255)
    (row : Option Usize) (hrowl : ∀ j, row = some j → j.val < s.bindings_len.val)
    (asked : Option U32) :
    ∃ r, server.receive.Server.offer_address inst s p key row asked = ok r := by
  obtain ⟨fa, hfa⟩ := free_address_total inst laws config s inv p hp key hk
  have hav := available_total inst laws config s inv p key hk
  unfold server.receive.Server.offer_address
  rw [DhcpEncode.slice_idx _ _ hp, bind_ok]
  cases row with
  | none =>
    simp only
    (cases asked with
        | none => exact ⟨_, hfa⟩
        | some a =>
          obtain ⟨b1, hb1⟩ := hav a
          simp only [DhcpServerRecv.in_range_eq, bind_ok, hb1]
          split
          · exact ⟨_, rfl⟩
          · exact ⟨_, hfa⟩)
  | some j =>
    obtain ⟨b, hb, -⟩ := row_spec inst config s laws inv j (hrowl j rfl)
    obtain ⟨t, htt, -⟩ := DhcpServerRequestA.now_s_spec inst s
    simp only [hb, bind_ok, htt, active_spec]
    split
    · obtain ⟨g, hg, -⟩ := may_give_spec inst config s laws inv p key hk b.address
      simp only [on_pool_spec, bind_ok, hg]
      split
      · exact ⟨_, rfl⟩
      · (cases asked with
        | none => exact ⟨_, hfa⟩
        | some a =>
          obtain ⟨b1, hb1⟩ := hav a
          simp only [DhcpServerRecv.in_range_eq, bind_ok, hb1]
          split
          · exact ⟨_, rfl⟩
          · exact ⟨_, hfa⟩)
    · obtain ⟨g, hg⟩ := hav b.address
      simp only [DhcpServerRecv.in_range_eq, bind_ok, hg]
      split
      · exact ⟨_, rfl⟩
      · (cases asked with
        | none => exact ⟨_, hfa⟩
        | some a =>
          obtain ⟨b1, hb1⟩ := hav a
          simp only [DhcpServerRecv.in_range_eq, bind_ok, hb1]
          split
          · exact ⟨_, rfl⟩
          · exact ⟨_, hfa⟩)

theorem hold_total (laws : Laws inst) (config : server.config.Config)
    (s : server.Server M B O D J) (inv : Inv inst config s) (offer : server.Offer)
    (hk : offer.key.length.val ≤ 255) :
    ∃ r, server.receive.Server.hold inst s offer = ok r := by
  obtain ⟨so, back, href, ⟨hmut, -⟩⟩ := laws.offers s.arenas.offers
  have hview : viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.arenas.offers = so.val := by
    simp [viewOf, href]
  have hrows : ∀ o ∈ so.val.take s.offers_len.val, o.key.length.val ≤ 255 := by
    intro o ho
    apply (inv.offers o _).key
    simp only [offersOf, hview]
    exact ho
  obtain ⟨res, rows', ht, -⟩ := DhcpServerOfferD.hold_table_spec so s.offers_len offer
    (by rw [← hview]; exact inv.olen) hrows hk
  cases res with
  | none => exact ⟨_, (DhcpServerRecv.hold_effect inst s offer _).2 (.refused hmut ht)⟩
  | some n => exact ⟨_, (DhcpServerRecv.hold_effect inst s offer _).2 (.held hmut ht)⟩

/-- DHCPDISCOVER returns from every invariant state. -/
theorem discover_total (config : server.config.Config) (s : server.Server M B O D J)
    (r : server.request.Request) (m : Dhcp.Message) (iface : U32) (out : Slice U8)
    (hpre : Premises inst config s r m out) :
    ∃ x, server.receive.Server.discover inst s r iface out = ok x := by
  have laws := hpre.laws
  have inv := hpre.inv
  have hreq := hpre.req
  have hroom := hpre.out_len
  have hkf := hpre.key_facts
  have hrf := hpre.reqs_facts
  have hcfg := inv.cfg
  unfold server.receive.Server.discover
  obtain ⟨net, hnet⟩ : ∃ n, server.receive.net_of r iface = ok n :=
    DhcpServerDiscover.net_of_total r iface
  obtain ⟨po, hpo, hpov, hpol⟩ := pool_of_spec s.config.pools net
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
    have hid : r.client_id.length.val ≤ s.config.client_id_bytes_max.val := by
      have : ¬ s.config.client_id_bytes_max.val < r.client_id.length.val := hlong
      omega
    have hidle : r.client_id.length.val ≤ 255 :=
      le_trans hid (hcfg ▸ (DhcpServerSound.sound_settings _ inv.sound).clientIdMax)
    obtain ⟨jsl, jback, hjsl, ⟨-, -⟩⟩ := laws.joined s.arenas.joined
    have hjv : jsl.val = joinedOf inst s := (joinedOf_of hjsl).symm
    obtain ⟨key, hkey, hkeyOf, hklen⟩ := hkf jsl hjv hidle
    have hreqs := hrf jsl hjv
    obtain ⟨row, hrow, -, hrowl⟩ := binding_of_spec inst config s laws inv p key hklen
    obtain ⟨o1, ho1⟩ : ∃ o1, server.request.Address.valid r.requested = ok o1 :=
      ⟨_, DhcpServerReq.valid_eq _⟩
    rw [hjsl, bind_ok, hkey, bind_ok, hrow, bind_ok]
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
        have hprem : Prem s.config p key r jsl m out :=
          { sound := by rw [hcfg]; exact inv.sound, pool := hp, req := hjv ▸ hreq,
            key := hkeyOf, keyLen := hklen, requests := hreqs, room := hroom }
        -- the selection context the code builds
        generalize hG : server.receive.grant _ .Offer a lease out = G
        obtain ⟨ctx, hG, hcx⟩ : ∃ ctx : server.select.Context,
            server.receive.grant ctx .Offer a lease out = G ∧
              DhcpServerChoice.CtxIs ctx s.config p key r jsl prm :=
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
          have hset := DhcpServerSound.sound_settings config inv.sound
          obtain ⟨i, hi, -⟩ := Library.ok_of_spec
            (U64.add_spec (x := s.now_ms) (y := s.config.offer_hold_ms) (by
              have := inv.now; have := hset.offerHold; rw [hcfg]; scalar_tac))
          simp only [hi, bind_ok]
          -- the offer the code holds
          show ∃ x, (do
              let (b2, self1) ← server.receive.Server.hold inst s _
              if b2 = true then ok (server.Outcome.Reply len dest, self1, out1)
              else ok (server.Outcome.Silent, self1, out1)) = ok x
          generalize hH : server.receive.Server.hold inst s _ = H
          obtain ⟨offer, hH, hok⟩ : ∃ offer : server.Offer,
              server.receive.Server.hold inst s offer = H ∧ offer.key = key := ⟨_, hH, by rfl⟩
          subst hH
          obtain ⟨⟨b1, s1⟩, hh⟩ := hold_total inst laws config s inv offer
            (by rw [hok]; exact hklen)
          cases b1 <;> simp [hh]

end DhcpServerTotalDiscover
