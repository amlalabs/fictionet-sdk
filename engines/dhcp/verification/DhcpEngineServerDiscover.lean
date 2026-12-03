import DhcpEngineServerOfferD
import DhcpEngineServerRequestA
import DhcpEngineServerShouldR
import DhcpEngineValues
import DhcpEngineServerSound

/-! # DHCPDISCOVER (RFC 2131 section 4.3.1)

`discover_contract`: `Server::discover` (`engines/dhcp/src/server/receive.rs`)
meets `DiscoverContract`, given `GrantContract` (the reply `grant` builds).
It locates the client's pool (`net_of`, `pool_of`: the spec's `netOf` and
`subnetOf`), finds the client's binding row (`binding_of`: the spec's
`db.binding` of the scoped key), picks an address (`offer_address`) and
offers it only when `grantable` passes: on the client's subnet, in the pool
or the client's current lease, and `mayGive`. The lease (`offer_duration`)
is what `OfferLeaseMust` allows, at least a second and below the 0xffffffff
that means infinity (`LeaseOk`). Holding the offer
(`hold`) keeps the invariant and every lease (`sameLeases`); an offer that
cannot be held is not sent. The offer held is the one sent: the client's
key, the DHCPDISCOVER's 'xid' and the configuration parameters the reply
carries (`Holds`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep DhcpServerPoolsD
  DhcpServerTableD DhcpServerOfferD

namespace DhcpServerDiscover

theorem ip_eq_zero (x : U32) : ip x = 0 ↔ x = 0#u32 := by
  rw [← ip_zero, ip_eq_iff]

theorem durLe_refl (d : Dhcp.Duration) : Dhcp.durLe d d = true := by
  cases d <;> simp [Dhcp.durLe]

/-- `net_of` is the spec's `netOf` of a DHCPDISCOVER. -/
theorem net_of_spec (r : server.request.Request) (m : Dhcp.Message) (iface : U32)
    {j : List U8} (hreq : ReqOf r m j) (hk : r.kind = .Discover) :
    ∃ n, server.receive.net_of r iface = ok n ∧ ip n = Dhcp.netOf m (ip iface) := by
  have hty : m.msgType = some .discover := by rw [hreq.type, hk]; rfl
  have hg := hreq.giaddr
  have hc := hreq.ciaddr
  by_cases hg0 : r.header.giaddr = 0#u32
  · by_cases hc0 : r.header.ciaddr = 0#u32
    · refine ⟨iface, by simp [server.receive.net_of, hk, hg0, hc0], ?_⟩
      simp [Dhcp.netOf, hty, hg, hc, hg0, hc0, ip_zero]
    · refine ⟨r.header.ciaddr, by simp [server.receive.net_of, hk, hg0, hc0], ?_⟩
      simp [Dhcp.netOf, hty, hg, hc, hg0, ip_zero, ip_eq_zero, hc0]
  · refine ⟨r.header.giaddr, by simp [server.receive.net_of, hk, hg0], ?_⟩
    simp [Dhcp.netOf, hty, hg, ip_eq_zero, hg0]

/-- `Server::now_s` is the clock in whole seconds. -/
theorem now_s_spec {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J) :
    ∃ q, server.receive.Server.now_s inst s = ok q ∧ q.val = nowOf s := by
  obtain ⟨q, hq, hqv⟩ := UScalar.div_spec s.now_ms (y := 1000#u64) (by simp)
  exact ⟨q, hq, by simpa [nowOf] using hqv⟩

/-- `Server::row`: binding row `j` in use. -/
theorem row_spec {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J)
    (config : server.config.Config) (s : server.Server M B O D Pl J) (laws : Laws inst)
    (inv : Inv inst config s) (j : Usize) (hj : j.val < s.bindings_len.val) :
    ∃ b, server.receive.Server.row inst s j = ok b ∧ (rowsOf inst s)[j.val]? = some b := by
  obtain ⟨sb, hsb, hvb⟩ := as_ref_view laws.bindings s.arenas.bindings
  have hl : j.val < sb.val.length := by have := inv.blen; rw [hvb] at this; omega
  obtain ⟨b, hb, hbv⟩ := Library.ok_of_spec (Slice.index_usize_spec sb j hl)
  refine ⟨b, by simp only [server.receive.Server.row, hsb, bind_ok, hb], ?_⟩
  simp [rowsOf, hvb, hj, hbv, hl]

/-- `Server::binding_of` finds the first binding row of `key` on pool row
`p`. -/
theorem binding_of_spec {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J)
    (config : server.config.Config) (s : server.Server M B O D Pl J) (laws : Laws inst)
    (inv : Inv inst config s) (p : Usize) (key : server.Key) (hk : key.length.val ≤ 255) :
    ∃ row, server.receive.Server.binding_of inst s p key = ok row ∧
      (row.bind fun j => (rowsOf inst s)[j.val]?) = (rowsOf inst s).find? (clientB p key) ∧
      ∀ j, row = some j → j.val < s.bindings_len.val := by
  obtain ⟨sb, hsb, hvb⟩ := as_ref_view laws.bindings s.arenas.bindings
  have hrows : rowsOf inst s = sb.val.take s.bindings_len.val := by simp [rowsOf, hvb]
  obtain ⟨row, hrow, hrowv, hrowl⟩ := binding_for_spec sb s.bindings_len p key
    (by rw [← hvb]; exact inv.blen)
    (fun b hb => (inv.rows b (by rw [hrows]; exact hb)).key) hk
  refine ⟨row, by simp only [server.receive.Server.binding_of, hsb, bind_ok, hrow], ?_, hrowl⟩
  rw [hrows, ← hrowv]
  cases row with
  | none => rfl
  | some j =>
    have := hrowl j rfl
    simp [List.getElem?_take, this]

/-- `Server::params_of`: the parameters of the client's binding row, none
without one. -/
theorem params_of_spec {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J)
    (config : server.config.Config) (s : server.Server M B O D Pl J) (laws : Laws inst)
    (inv : Inv inst config s) (row : Option Usize)
    (hrowl : ∀ j, row = some j → j.val < s.bindings_len.val) :
    ∃ prm, server.receive.Server.params_of inst s row = ok prm ∧
      (∀ code, (((row.bind fun j => (rowsOf inst s)[j.val]?).map bindingOf).bind
        fun b => b.params code) = paramsOf prm code) ∧
      prm.count.val ≤ 154 ∧
      (∀ e ∈ prm.entries.val.take prm.count.val, e.start.val + e.length.val ≤ 308) ∧
      ∀ e ∈ prm.entries.val.take prm.count.val, Dhcp.isConfigParam (oct e.code) = true := by
  cases row with
  | none =>
    have hc : server.Params.EMPTY.count.val = 0 := by
      unfold server.Params.EMPTY
      rfl
    refine ⟨server.Params.EMPTY, rfl, fun code => ?_, by omega, fun e he => ?_, fun e he => ?_⟩
    · simp [paramsOf, hc]
    · rw [hc] at he
      simp at he
    · rw [hc] at he
      simp at he
  | some j =>
    obtain ⟨b, hb, hbv⟩ := row_spec inst config s laws inv j (hrowl j rfl)
    have hok := inv.rows b (List.mem_of_getElem? hbv)
    refine ⟨b.params, by simp [server.receive.Server.params_of, hb], fun code => ?_, hok.count,
      hok.entries, hok.codes⟩
    simp [hbv, bindingOf]

/-- `in_range`: the address is one pool `p` leases. -/
theorem in_range_spec (p : server.config.Pool) (a : U32) :
    server.receive.in_range p a = ok (decide (p.first ≤ a) && decide (a ≤ p.last)) := rfl

/-- `Server::grantable`: the address is on pool row `p`'s subnet, in the
pool or the client's current lease, and one the server may give. -/
theorem grantable_spec {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J)
    (config : server.config.Config) (s : server.Server M B O D Pl J) (laws : Laws inst)
    (inv : Inv inst config s) (p : Usize) (key : server.Key) (hk : key.length.val ≤ 255)
    (hp : p.val < s.config.pools.val.length) (row : Option Usize)
    (hrowl : ∀ j, row = some j → j.val < s.bindings_len.val) (a : U32) :
    ∃ v, server.receive.Server.grantable inst s p key row a = ok v ∧
      (v = true →
        (a &&& s.config.pools.val[p.val].mask) = s.config.pools.val[p.val].network ∧
        ((s.config.pools.val[p.val].first ≤ a ∧ a ≤ s.config.pools.val[p.val].last) ∨
          ∃ b, (row.bind fun j => (rowsOf inst s)[j.val]?) = some b ∧
            activeB b (nowOf s) = true ∧ b.address = a) ∧
        (∀ d ∈ declinedOf inst s, d.address ≠ a) ∧
        ∀ b ∈ rowsOf inst s, boundToOther p key a (nowOf s) b = false) := by
  obtain ⟨P, hP, hPv⟩ := Library.ok_of_spec (Slice.index_usize_spec s.config.pools p hp)
  obtain ⟨g, hg, hgv⟩ := may_give_spec inst config s laws inv p key hk a
  unfold server.receive.Server.grantable
  rw [hP, bind_ok, on_pool_spec, bind_ok]
  subst hPv
  by_cases hon : (a &&& s.config.pools.val[p.val].mask) = s.config.pools.val[p.val].network
  · simp only [decide_eq_true hon, ↓reduceIte]
    cases row with
    | none =>
      simp only [in_range_spec, bind_ok, Bool.or_false]
      by_cases hr : s.config.pools.val[p.val].first ≤ a ∧ a ≤ s.config.pools.val[p.val].last
      · have : (decide (s.config.pools.val[p.val].first ≤ a) &&
            decide (a ≤ s.config.pools.val[p.val].last)) = true := by simpa using hr
        rw [this]
        refine ⟨g, by simpa using hg, fun hv => ?_⟩
        obtain ⟨h1, h2⟩ := hgv hv
        exact ⟨hon, Or.inl hr, h1, h2⟩
      · have : (decide (s.config.pools.val[p.val].first ≤ a) &&
            decide (a ≤ s.config.pools.val[p.val].last)) = false := by
          rw [Bool.eq_false_iff]
          intro hc
          exact hr (by simpa using hc)
        rw [this]
        exact ⟨false, rfl, by simp⟩
    | some j =>
      obtain ⟨b, hb, hbv⟩ := row_spec inst config s laws inv j (hrowl j rfl)
      obtain ⟨q, hq, hqv⟩ := now_s_spec inst s
      simp only [hb, bind_ok, hq, active_spec, in_range_spec, hqv]
      by_cases hc : ((decide (s.config.pools.val[p.val].first ≤ a) &&
          decide (a ≤ s.config.pools.val[p.val].last)) ||
          (activeB b (nowOf s) && decide (b.address = a))) = true
      · simp only [hc, ↓reduceIte]
        refine ⟨g, hg, fun hv => ?_⟩
        obtain ⟨h1, h2⟩ := hgv hv
        refine ⟨hon, ?_, h1, h2⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases hc with hc | ⟨hc1, hc2⟩
        · exact Or.inl hc
        · exact Or.inr ⟨b, by simpa using hbv, hc1, hc2⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact ⟨false, rfl, by simp⟩
  · simp only [decide_eq_false hon, Bool.false_eq_true, ↓reduceIte]
    exact ⟨false, rfl, by simp⟩

/-- `remaining`: the seconds left of a lease that has not ended. -/
theorem remaining_spec (q : U64) (e : Option U64)
    (hlt : ∀ t, e = some t → q.val < t.val ∧ t.val < q.val + 4294967295) :
    ∃ d, server.receive.remaining q e = ok d ∧
      durOf d = Dhcp.relTo q.val (e.map (·.val)) ∧ DhcpServerConfigR.LeaseOk d := by
  unfold server.receive.remaining
  cases e with
  | none => exact ⟨.Infinity, rfl, rfl, trivial⟩
  | some t =>
    obtain ⟨h1, h2⟩ := hlt t rfl
    have hgt : t > q := h1
    obtain ⟨l, hl, hlv, _⟩ := Library.ok_of_spec (UScalar.sub_spec (x := t) (y := q) (by omega))
    have hc : (UScalar.cast .U32 l).val = t.val - q.val := by
      rw [UScalar.cast_val_eq, hlv]
      exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    refine ⟨.Seconds (UScalar.cast .U32 l), by simp [hgt, hl, lift], ?_, ?_⟩
    · simp [durOf, Dhcp.relTo, hc]
    · show 1 ≤ (UScalar.cast .U32 l).val ∧ (UScalar.cast .U32 l).val < 4294967295
      rw [hc]
      omega

/-- `policy_duration` never gives zero seconds on a sound configuration. -/
theorem policy_duration_spec (c : server.config.Config) (w : Option Duration)
    (hd : c.default_lease ≠ .Seconds 0#u32) (hm : c.maximum_lease ≠ .Seconds 0#u32) :
    ∃ d, server.receive.policy_duration c w = ok d ∧ d ≠ .Seconds 0#u32 := by
  unfold server.receive.policy_duration
  cases w with
  | none => exact ⟨_, rfl, hd⟩
  | some w =>
    cases hr : c.lease_requests with
    | Ignored => exact ⟨_, rfl, hd⟩
    | Honored =>
      simp only
      have hz : ∃ z, server.receive.zero_seconds w = ok z ∧ (z = false → w ≠ .Seconds 0#u32) := by
        cases w with
        | Infinity => exact ⟨false, rfl, fun _ => by simp⟩
        | Seconds n =>
          refine ⟨decide (n = 0#u32), rfl, fun h hw => ?_⟩
          simp only [Duration.Seconds.injEq] at hw
          simp [hw] at h
      obtain ⟨z, hz, hzw⟩ := hz
      rw [hz, bind_ok]
      cases z with
      | true => exact ⟨_, rfl, hd⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [DhcpEngineValues.dur_le_spec, bind_ok]
        by_cases hle : Dhcp.durLe (DhcpEngineValues.specDuration w)
            (DhcpEngineValues.specDuration c.maximum_lease) = true
        · exact ⟨w, by simp [hle], hzw rfl⟩
        · exact ⟨c.maximum_lease, by simp [hle], hm⟩

theorem activeB_lt {b : server.Binding} {n : Nat} (h : activeB b n = true) (t : U64)
    (ht : b.expires_s = some t) : n < t.val := by
  unfold activeB at h
  rw [ht] at h
  cases hs : b.state <;> simp_all

/-- `Server::offer_duration`: a lease `LeaseOk` allows, from a request whose
lease is below 0xffffffff seconds; with no lease asked for, what is left of
the client's current lease, else the default lease. -/
theorem offer_duration_spec {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J)
    (config : server.config.Config) (s : server.Server M B O D Pl J) (laws : Laws inst)
    (inv : Inv inst config s) (r : server.request.Request) (row : Option Usize)
    (hrowl : ∀ j, row = some j → j.val < s.bindings_len.val)
    (hw : ∀ n, r.lease = some (.Seconds n) → n.val < 4294967295) :
    ∃ d, server.receive.Server.offer_duration inst s r row = ok d ∧
      DhcpServerConfigR.LeaseOk d ∧
      (r.lease = none →
        match (row.bind fun j => (rowsOf inst s)[j.val]?).filter
            (fun b => activeB b (nowOf s)) with
        | some b => Dhcp.durLe (durOf d) (Dhcp.relTo (nowOf s) (bindingOf b).expiry) = true
        | none => d = s.config.default_lease) := by
  have hcfg := inv.cfg
  subst hcfg
  have hsf := DhcpServerConfigR.sound_facts s.config inv.sound
  have hdef := hsf.default
  unfold server.receive.Server.offer_duration
  cases hl : r.lease with
  | some w =>
    obtain ⟨d, hd, -⟩ := policy_duration_spec s.config (some w) hdef.ne_zero hsf.maximum.ne_zero
    exact ⟨d, hd, DhcpServerRequestA.policy_duration_spec s.config (some w) hdef hsf.maximum
      (by rw [← hl]; exact hw) d hd, fun h => by cases h⟩
  | none =>
    cases row with
    | none => exact ⟨_, rfl, hdef, fun _ => rfl⟩
    | some j =>
      obtain ⟨b, hb, hbv⟩ := row_spec inst s.config s laws inv j (hrowl j rfl)
      obtain ⟨q, hq, hqv⟩ := now_s_spec inst s
      simp only [hb, bind_ok, hq, active_spec, hqv, Option.bind_some, hbv]
      cases hact : activeB b (nowOf s) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, rfl, hdef, fun _ => by simp [Option.filter, hact]⟩
      | true =>
        simp only [↓reduceIte]
        have hok := inv.rows b (List.mem_of_getElem? hbv)
        obtain ⟨d, hd, hdv, hd0⟩ := remaining_spec q b.expires_s (fun t ht => by
          rw [hqv]
          exact ⟨activeB_lt hact t ht, hok.expiry t ht⟩)
        refine ⟨d, hd, hd0, fun _ => ?_⟩
        simp only [Option.filter, hact, ↓reduceIte, hdv, hqv, bindingOf]
        exact durLe_refl _

/-- The spec's current binding of the client is its binding row while that
row is active. -/
theorem dbActive {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J)
    (now : Nat) (k : Dhcp.ClientKey) (bo : Option server.Binding)
    (h : (dbOf inst s).binding k = bo.map bindingOf) :
    (dbOf inst s).active now k = (bo.filter (fun b => activeB b now)).map bindingOf := by
  unfold Dhcp.ServerDb.active
  rw [h]
  cases bo with
  | none => rfl
  | some b =>
    simp only [Option.map_some, Option.filter]
    by_cases hact : activeB b now = true
    · have := (activeB_iff b now).mp hact
      simp [hact, this.1, this.2]
    · have hn : ¬ ((!(bindingOf b).released && Dhcp.ltT (some now) (bindingOf b).expiry) = true) := by
        intro h'
        apply hact
        rw [activeB_iff]
        simpa using h'
      simp [hact, hn]

/-- DHCPDISCOVER: `Server::discover` meets its contract, given the reply
contract of `grant`. -/
theorem discover_contract (hg : GrantContract) {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J) :
    DiscoverContract inst := by
  intro config s r m iface out o s' out' hpre hk h
  obtain ⟨laws, inv, hreq, hroom, hkf, hrf⟩ := hpre
  have hcfg := inv.cfg
  subst hcfg
  have hty : m.msgType = some .discover := by rw [hreq.type, hk]; rfl
  have hop : m.op = .bootRequest := by
    have := hreq.direction
    rw [hk] at this
    simpa [DhcpDecode.typeOf, Dhcp.MessageType.fromClient] using this
  have silent : ∀ out1, s' = s → o = .Silent → out' = out1 →
      Answers inst s.config s m iface o s' out' ∧ Holds inst s.config s m iface o s' out' := by
    rintro out1 rfl rfl rfl
    refine ⟨⟨inv, rfl, (fun h => by cases h), fun _ => ⟨?_, fun x hx => by simp [replyOf] at hx⟩⟩,
      DhcpServerShouldR.holds_none inst _ _ m iface _ _ _ rfl (fun _ h => h)⟩
    simp only [replyOf, Option.map_none, Dhcp.ServerStep, hop, hty]
    exact ⟨⟨rfl, rfl, rfl⟩, Or.inl trivial⟩
  unfold server.receive.Server.discover at h
  obtain ⟨net, hnet, hnetv⟩ := net_of_spec r m iface hreq hk
  obtain ⟨po, hpo, hpov, hpol⟩ := pool_of_spec s.config.pools net
  rw [hnet, bind_ok, hpo, bind_ok] at h
  cases po with
  | none =>
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact silent out rfl rfl rfl
  | some p =>
    have hp := hpol p rfl
    have hpoolAt : poolAt s.config.pools.val (Dhcp.netOf m (ip iface)) =
        some s.config.pools.val[p.val] := by
      rw [← hnetv, ← hpov]
      simp [hp]
    have hsub : subnetOf s.config.pools.val (Dhcp.netOf m (ip iface)) =
        ip s.config.pools.val[p.val].network := by
      simp [subnetOf, hpoolAt]
    -- a client identifier longer than the server keeps: silent (RFC 2131 section 4.3.1)
    simp only at h
    by_cases hlong : r.client_id.length > s.config.client_id_bytes_max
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
    have hid : r.client_id.length.val ≤ s.config.client_id_bytes_max.val := by
      have : ¬ s.config.client_id_bytes_max.val < r.client_id.length.val := hlong
      omega
    have hidle : r.client_id.length.val ≤ 255 :=
      le_trans hid (DhcpServerSound.sound_settings _ inv.sound).clientIdMax
    obtain ⟨jsl, jback, hjsl, -, -⟩ := laws.joined s.arenas.joined
    have hjv : jsl.val = joinedOf inst s := (joinedOf_of hjsl).symm
    obtain ⟨key, hkey, hkeyOf, hklen⟩ := hkf jsl hjv hidle
    have hreqs := hrf jsl hjv
    have hK : (specCfg s.config).key m (ip iface) = scopedOf s.config.pools.val p key := by
      simp [Dhcp.ServerConfig.key, specCfg, hsub, scopedOf, networkOf, hp, hkeyOf]
    obtain ⟨row, hrow, hrowv, hrowl⟩ := binding_of_spec inst s.config s laws inv p key hklen
    have hbind : (dbOf inst s).binding (scopedOf s.config.pools.val p key) =
        (row.bind fun j => (rowsOf inst s)[j.val]?).map bindingOf := by
      rw [dbOf_binding inst s.config s inv p key hp, hrowv]
    obtain ⟨o1, ho1⟩ : ∃ o1, server.request.Address.valid r.requested = ok o1 := by
      cases r.requested <;> simp [server.request.Address.valid]
    rw [hjsl, bind_ok, hkey, bind_ok] at h
    -- the client's hardware has no room for another offer (`offers_room`): silent
    obtain ⟨hw1, -, h⟩ := bind_eq_ok h
    obtain ⟨room, -, h⟩ := bind_eq_ok h
    cases room
    case false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact silent out rfl rfl rfl
    simp only [↓reduceIte] at h
    rw [hrow, bind_ok] at h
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
      obtain ⟨v, hv, hvv⟩ := grantable_spec inst s.config s laws inv p key hklen hp row hrowl a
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
          offer_duration_spec inst s.config s laws inv r row hrowl
            (DhcpServerRequestA.req_lease_lt r m hreq)
        obtain ⟨prm, hprm, hprmv, hprmc, hprme, hprmk⟩ :=
          params_of_spec inst s.config s laws inv row hrowl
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
          obtain ⟨hfacts, hyi, hdur, hpar, -, hcount, hent, hcodes, h56, htimes, -⟩ :=
            hg s.config p key r jsl prm m (ip iface)
            (dbOf inst s) .Offer a lease out len dest params out1
            ⟨inv.sound, hp, by rw [hpoolAt, List.getElem?_eq_getElem hp], hjv ▸ hreq, hid, hidle,
              hkeyOf, hklen, hreqs, hroom⟩
            (fun code => by rw [hK, hbind]; exact hprmv code)
            hprmc hprme hprmk hleaseok.ne_zero hleaseok.ne_max (Or.inl ⟨rfl, hty⟩) hgr
          obtain ⟨i1, -, h⟩ := bind_eq_ok h
          obtain ⟨⟨b1, s1⟩, hh, h⟩ := bind_eq_ok h
          set offer : server.Offer :=
            { pool := p, key := key, hardware := hw1, address := a, xid := r.header.xid,
              lease := lease, params := params, held_until_ms := i1 } with hoffer
          have hok : OfferOk s.config offer :=
            ⟨hp, hklen, hcount, hent, hcodes, hleaseok.ne_zero, hleaseok.ne_max⟩
          obtain ⟨inv1, hnow1, hsame, hheld, hnot⟩ :=
            hold_spec inst s.config s laws inv offer hok b1 s1 hh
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
          obtain ⟨hmust, hxid⟩ := DhcpServerShouldR.must_of_facts hfacts
          refine ⟨⟨inv1, hnow1, (fun h => by cases h), fun _ => ⟨?_, ?_⟩⟩, ?_, ?_, ?_⟩
          · simp only [replyOf, hsend, Option.map_some, Dhcp.ServerStep, hop, hty]
            refine ⟨hsame, Or.inr ⟨_, rfl, ?_, ?_, ?_, ?_⟩⟩
            · show subnetOf s.config.pools.val (Dhcp.netOf m (ip iface)) =
                subnetOf s.config.pools.val (msgOf (octs (out1.val.take len.val))).yiaddr
              rw [hsub, hyi, subnetOf_of_on inv.sound p.val hp a hon]
            · rw [hyi]
              rcases hrange with hr | ⟨b, hb, hact, hba⟩
              · refine Or.inl ⟨s.config.pools.val[p.val], List.getElem_mem hp, ?_, ?_, ?_⟩
                · show _ = subnetOf s.config.pools.val (Dhcp.netOf m (ip iface))
                  rw [hsub]
                · rw [ip_toNat]; exact hr.1
                · rw [ip_toNat]; exact hr.2
              · refine Or.inr ⟨bindingOf b, ?_, by simp [bindingOf, hba]⟩
                rw [hK, dbActive inst s (nowOf s) _ _ hbind, hb]
                simp [Option.filter, hact]
            · rw [hyi, hK]
              exact mayGive_of inst s.config s inv p key a hdecl hbound
            · refine ⟨durOf lease, hdur, fun hnone => ?_⟩
              have hrl : r.lease = none := by
                rw [hreq.lease] at hnone
                cases hl : r.lease <;> simp_all
              have hlm := hleasev hrl
              rw [hK, dbActive inst s (nowOf s) _ _ hbind]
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
          -- the offer sent is held: the client's key, the 'xid', the parameters
          · intro x hx _
            simp only [replyOf, hsend, Option.some.injEq] at hx
            subst hx
            refine ⟨offer, hmem, hK.symm, ?_, fun c v hc hv => hpar c v hc hv, ?_⟩
            · show UInt32.ofNat r.header.xid.val = (msgOf (octs (out1.val.take len.val))).xid
              rw [hxid]
              exact hreq.xid.symm
            · intro o ho
              rcases hrest o ho with he | ⟨hold, hkept⟩
              · exact Or.inl he
              · refine Or.inr ⟨hold, fun hko => ?_⟩
                have hop : o.pool.val < s.config.pools.val.length := (inv.offers o hold).pool
                rw [hK, scopedOf, scopedOf, Dhcp.ClientKey.scoped.injEq] at hko
                have hpo : o.pool = p := networkOf_inj inv.sound o.pool p hop hp hko.1
                simp [keptB, hpo, hko.2, hoffer] at hkept
          · intro hno
            exact absurd hsend (hno _ rfl)

end DhcpServerDiscover
