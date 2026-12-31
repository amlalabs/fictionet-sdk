import DhcpEngine.Effect.Server.Receive.LeaseOf
import DhcpEngine.Lemmas.Server.Discover.Helpers
import DhcpEngine.Effect.Server.Request.AddressValid
import DhcpEngine.Lemmas.Server.Quota

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep DhcpServerPoolsD
open DhcpServerTableD DhcpServerOfferD DhcpServerRequestA DhcpServerShouldR DhcpServerSound
open DhcpAddress (num)

namespace DhcpServerDiscover

/-- The fields of the offer a DHCPDISCOVER holds. -/
structure OfferIs (o : server.Offer) (p : Usize) (key : server.Key) (hw : server.Hardware)
    (a xid : U32) (lease : Duration) (params : server.Params) (held : U64) : Prop where
  pool : o.pool = p
  key : o.key = key
  hardware : o.hardware = hw
  address : num o.address = a
  xid : o.xid = xid
  lease : leaseOf o.lease_s = lease
  params : o.params = params
  held_until_ms : o.held_until_ms = held

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- DHCPDISCOVER: `Server::discover` meets its contract, given the reply
contract of `grant`. -/
theorem discover_contract (hg : GrantContract) (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    :
    DiscoverContract inst := by
  intro config s r m iface out o s' out' hpre hk h
  have laws := hpre.laws
  have inv := hpre.inv
  have hreq := hpre.req
  have hroom := hpre.out_len
  have hkf := hpre.key_facts
  have hrf := hpre.reqs_facts
  have hty : m.msgType = some .discover := by rw [hreq.type, hk]; rfl
  have hop : m.op = .bootRequest := by
    have := hreq.direction
    rw [hk] at this
    simpa [DhcpDecode.typeOf, Dhcp.MessageType.fromClient] using this
  have silent : ∀ out1, s' = s → o = .Silent → out' = out1 →
      Answers inst config s m iface o s' out' ∧ Holds inst config s m iface o s' out' := by
    rintro out1 rfl rfl rfl
    refine ⟨⟨inv, rfl, (fun h => by cases h), fun _ => ⟨?_, fun x hx => by simp [replyOf] at hx⟩⟩,
      DhcpServerShouldR.holds_none inst _ _ m iface _ _ _ rfl (fun _ h => h)⟩
    simp only [replyOf, Option.map_none, Dhcp.ServerStep, hop, hty]
    exact ⟨⟨rfl, rfl, rfl⟩, Or.inl trivial⟩
  unfold server.receive.State.discover at h
  simp only [DhcpAddress.from_bits_eq, bind_ok] at h
  obtain ⟨net, hnet, hnetv⟩ := net_of_spec r m iface hreq hk
  obtain ⟨po, hpo, hpov, hpol⟩ := pool_of_spec config.pools net
  rw [hnet, bind_ok, hpo, bind_ok] at h
  cases po with
  | none =>
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact silent out rfl rfl rfl
  | some p =>
    have hp := hpol p rfl
    have hpoolAt : poolAt config.pools.val (Dhcp.netOf m (ip iface)) =
        some config.pools.val[p.val] := by
      rw [← hnetv, ← hpov]
      simp [hp]
    have hsub : subnetOf config.pools.val (Dhcp.netOf m (ip iface)) =
        ip config.pools.val[p.val].network := by
      simp [subnetOf, hpoolAt]
    -- a client identifier longer than the server keeps: silent (RFC 2131 section 4.3.1)
    simp only at h
    by_cases hlong : r.client_id.length > config.rules.client_id_bytes
    · simp only [hlong, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact silent out rfl rfl rfl
    simp only [hlong, ↓reduceIte] at h
    -- a request that names no client: silent
    obtain ⟨idn, -, h⟩ := bind_eq_ok h
    cases idn
    case false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact silent out rfl rfl rfl
    simp only [↓reduceIte] at h
    have hid : r.client_id.length.val ≤ config.rules.client_id_bytes.val := by
      have : ¬ config.rules.client_id_bytes.val < r.client_id.length.val := hlong
      omega
    have hidle : r.client_id.length.val ≤ 255 :=
      le_trans hid inv.sound.rules.clientIdBytes
    obtain ⟨jsl, jback, hjsl, ⟨-, -⟩⟩ := laws.joined s.joined
    have hjv : jsl.val = joinedOf inst s := (joinedOf_of hjsl).symm
    obtain ⟨key, hkey, hkeyOf, hklen⟩ := hkf jsl hjv hidle
    have hreqs := hrf jsl hjv
    have hK : (specCfg config).key m (ip iface) = scopedOf config.pools.val p key := by
      simp [Dhcp.ServerConfig.key, specCfg, hsub, scopedOf, networkOf, hp, hkeyOf]
    obtain ⟨hw, hhw, hhwlen⟩ := DhcpServerReq.hardware_spec r
    obtain ⟨row, hrow, hrowv, hrowl⟩ := binding_of_spec inst config s laws inv p key hklen
    have hbind : (dbOf inst s config).binding (scopedOf config.pools.val p key) =
        (row.bind fun j => (rowsOf inst s)[j.val]?).map bindingOf := by
      rw [dbOf_binding inst config s inv p key hp, hrowv]
    obtain ⟨o1, ho1⟩ : ∃ o1, server.request.Address.valid r.requested = ok o1 :=
      ⟨_, DhcpServerReq.valid_eq _⟩
    rw [hjsl, bind_ok, hkey, bind_ok, hhw, bind_ok] at h
    obtain ⟨qroom, -, h⟩ := bind_eq_ok h
    cases qroom
    case false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact silent out rfl rfl rfl
    simp only [↓reduceIte, hrow, bind_ok] at h
    -- no binding row for an offer to commit: silent
    obtain ⟨sl, -, h⟩ := bind_eq_ok h
    cases sl
    case none =>
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact silent out rfl rfl rfl
    simp only at h
    rw [ho1, bind_ok] at h
    obtain ⟨o2, _, h⟩ := bind_eq_ok h
    cases o2 with
    | none =>
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact silent out rfl rfl rfl
    | some a =>
      simp only at h
      obtain ⟨v, hv, hvv⟩ := grantable_spec inst config s laws inv p key hklen hp row hrowl a
      rw [hv, bind_ok] at h
      cases v with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact silent out rfl rfl rfl
      | true =>
        obtain ⟨hon, hrange, hdecl, hbound⟩ := hvv rfl
        simp only [↓reduceIte] at h
        obtain ⟨lease, hlease, hleaseok, hleasev⟩ :=
          offer_duration_spec inst config s laws inv r row hrowl
            (DhcpServerRequestA.req_lease_lt r m hreq)
        obtain ⟨rprm⟩ := params_of_spec inst config s laws inv row hrowl
        let prm := rprm.params
        have hprm := rprm.result
        have hprmv := rprm.lookup
        have hprmc := rprm.count_le
        have hprme := rprm.entries_ok
        have hprmk := rprm.codes_ok
        rw [hlease, bind_ok, hprm, bind_ok] at h
        obtain ⟨res, hgr, h⟩ := bind_eq_ok h
        obtain ⟨o3, out1⟩ := res
        cases o3 with
        | none =>
          simp at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact silent out1 rfl rfl rfl
        | some res3 =>
          obtain ⟨len, dest, params⟩ := res3
          have hgf : GrantFacts config m (ip iface) (dbOf inst s config) .Offer a lease out len dest
              params out1 :=
            hg _ m (ip iface)
            (dbOf inst s config) .Offer a lease out len dest params out1 hgr
            { sound := inv.sound, pool := hp, poolOf := by rw
                [hpoolAt, List.getElem?_eq_getElem hp],
              req := hjv ▸ hreq, idLen := hid, idLe := hidle, key := hkeyOf, keyLen := hklen,
              requests := hreqs, room := hroom }
            (fun code => by rw [hK, hbind]; exact hprmv code)
            hprmc hprme hprmk hleaseok.ne_zero hleaseok.ne_max (Or.inl ⟨rfl, hty⟩)
          have hfacts := hgf.facts
          have hyi := hgf.yiaddr
          have hdur := hgf.lease_dur
          have hpar := hgf.params_of_msg
          have hcount := hgf.count_le
          have hent := hgf.entries_ok
          have hcodes := hgf.codes_ok
          have h56 := hgf.has_56
          have htimes := hgf.timers
          obtain ⟨kept, hkept, hkeptOf⟩ := DhcpServerEffect.seconds_of_eq lease
          simp only [hkept, bind_ok] at h
          obtain ⟨i1, -, h⟩ := bind_eq_ok h
          obtain ⟨⟨b1, s1⟩, hh, h⟩ := bind_eq_ok h
          -- the offer the code holds
          obtain ⟨offer, hh, hof⟩ : ∃ offer : server.Offer,
              server.receive.State.hold inst s config offer = ok (b1, s1) ∧
                OfferIs offer p key hw a r.header.xid lease params i1 :=
            ⟨_, hh, {
              pool := rfl
              key := rfl
              hardware := rfl
              address := DhcpAddress.num_addr a
              xid := rfl
              lease := hkeptOf
              params := rfl
              held_until_ms := rfl }⟩
          have hok : OfferOk config offer := {
            pool := by rw [hof.pool]; exact hp
            key := by rw [hof.key]; exact hklen
            hardware := by rw [hof.hardware]; exact hhwlen
            count := by rw [hof.params]; exact hcount
            entries := by rw [hof.params]; exact hent
            codes := by rw [hof.params]; exact hcodes
            lease := by rw [hof.lease]; exact hleaseok }
          have hh_spec := hold_spec inst config s laws inv offer hok b1 s1 hh
          have inv1 := hh_spec.inv
          have hnow1 := hh_spec.now_ms
          have hsame := hh_spec.same_leases
          have hheld := hh_spec.when_held
          have hnot := hh_spec.when_not_held
          cases b1 with
          | false =>
            simp at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have hoff := hnot rfl
            refine ⟨⟨inv1, hnow1, (fun h => by cases h), fun _ => ⟨?_, fun x hx => by
              simp [replyOf] at hx⟩⟩,
              DhcpServerShouldR.holds_none inst _ s m iface _ s1 _ rfl
                (fun x hx => by rw [hoff] at hx; exact hx)⟩
            simp only [replyOf, Option.map_none, Dhcp.ServerStep, hop, hty]
            exact ⟨hsame, Or.inl trivial⟩
          | true =>
          simp at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨hmem, hrest⟩ := hheld rfl
          have hreply := hfacts.2.2
          have hsend : sendOf m (msgOf (octs (out1.val.take len.val))) = .offer m := by
            simp [sendOf, hty]
          obtain ⟨hmust, -⟩ := DhcpServerShouldR.must_of_facts hfacts
          refine ⟨⟨inv1, hnow1, (fun h => by cases h), fun _ => ⟨?_, ?_⟩⟩, ?_, ?_, ?_⟩
          · simp only [replyOf, hsend, Option.map_some, Dhcp.ServerStep, hop, hty]
            refine ⟨hsame, Or.inr ⟨_, rfl, ?_, ⟨?_, ?_, ?_⟩⟩⟩
            · show subnetOf config.pools.val (Dhcp.netOf m (ip iface)) =
                subnetOf config.pools.val (msgOf (octs (out1.val.take len.val))).yiaddr
              rw [hsub, hyi, subnetOf_of_on inv.sound p.val hp a hon]
            · rw [hyi]
              rcases hrange with hr | ⟨b, hb, hact, hba⟩
              · refine Or.inl ⟨config.pools.val[p.val], List.getElem_mem hp, ?_, ⟨?_, ?_⟩⟩
                · show _ = subnetOf config.pools.val (Dhcp.netOf m (ip iface))
                  rw [hsub]
                · rw [ip_toNat]; exact hr.1
                · rw [ip_toNat]; exact hr.2
              · refine Or.inr ⟨bindingOf b, ?_, by simp [bindingOf, hba]⟩
                rw [hK, dbActive inst s config (nowOf s) _ _ hbind, hb]
                simp [Option.filter, hact]
            · rw [hyi, hK]
              exact mayGive_of inst config s p key a hdecl hbound
            · refine ⟨durOf lease, hdur, fun hnone => ?_⟩
              have hrl : r.lease = none := by
                rw [hreq.lease] at hnone
                cases hl : r.lease <;> simp_all
              have hlm := hleasev hrl
              rw [hK, dbActive inst s config (nowOf s) _ _ hbind]
              cases hf : (row.bind fun j => (rowsOf inst s)[j.val]?).filter
                  (fun b => activeB b (nowOf s)) with
              | none =>
                rw [hf] at hlm
                simp only [Option.map_none, hlm]
                exact durLe_refl _
              | some b =>
                rw [hf] at hlm
                exact hlm
          · intro x hx
            simp only [replyOf, hsend, Option.some.injEq] at hx
            subst hx
            exact hreply
          -- `Holds`: the reply meets `ServerSendShould` with no earlier offer
          · intro x hx
            simp only [replyOf, hsend, Option.some.injEq] at hx
            subst hx
            refine ⟨fun want hw => DhcpServerShouldR.send_should _ want _ _ hmust h56
              (fun q hq => by cases hq) (fun q _ => htimes want hw), fun hq => by cases hq⟩
          -- the offer sent is held: the client's key, the address, the lease, the parameters
          · intro x hx _
            simp only [replyOf, hsend, Option.some.injEq] at hx
            subst hx
            refine ⟨offer, hmem, (by rw [hof.pool, hof.key]; exact hK.symm),
              ⟨?_, (by rw [hof.lease]; exact hdur),
                fun c v hc hv => (by rw [hof.params]; exact hpar c v hc hv), ?_⟩⟩
            · rw [hof.address]
              exact hyi.symm
            · intro o ho
              rcases hrest o ho with he | ⟨hold, hkept⟩
              · exact Or.inl he
              · refine Or.inr ⟨hold, fun hko => ?_⟩
                have hop : o.pool.val < config.pools.val.length := (inv.offers o hold).pool
                rw [hK, scopedOf, scopedOf, Dhcp.ClientKey.scoped.injEq] at hko
                have hpo : o.pool = p := networkOf_inj inv.sound o.pool p hop hp hko.1
                simp [DhcpServerEffect.replacedKept, hpo, hko.2, hof.pool, hof.key] at hkept
          · intro hno
            exact absurd hsend (hno _ rfl)

end DhcpServerDiscover
