import DhcpEngine.Lemmas.Server.OfferD
import DhcpEngine.Lemmas.Server.Request.A
import DhcpEngine.Lemmas.Server.ShouldR
import DhcpEngine.Effect.Values.Decode
import DhcpEngine.Effect.Values.Address
import DhcpEngine.Lemmas.Server.Sound
import DhcpEngine.Effect.Server.Top.ParamsEmpty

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

variable {M B O D J : Type}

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
theorem now_s_spec (inst : server.Memory M B O D J) (s : server.Server M B O D J) :
    ∃ q, server.receive.Server.now_s inst s = ok q ∧ q.val = nowOf s := by
  obtain ⟨q, hq, hqv⟩ := UScalar.div_spec s.now_ms (y := 1000#u64) (by simp)
  exact ⟨q, hq, by simpa [nowOf] using hqv⟩

/-- `Server::row`: binding row `j` in use. -/
theorem row_spec (inst : server.Memory M B O D J)
    (config : server.config.Config) (s : server.Server M B O D J) (laws : Laws inst)
    (inv : Inv inst config s) (j : Usize) (hj : j.val < s.bindings_len.val) :
    ∃ b, server.receive.Server.row inst s j = ok b ∧ (rowsOf inst s)[j.val]? = some b := by
  obtain ⟨sb, hsb, hvb⟩ := as_ref_view laws.bindings s.arenas.bindings
  have hl : j.val < sb.val.length := by have := inv.blen; rw [hvb] at this; omega
  obtain ⟨b, hb, hbv⟩ := Library.ok_of_spec (Slice.index_usize_spec sb j hl)
  refine ⟨b, by simp only [server.receive.Server.row, hsb, bind_ok, hb], ?_⟩
  simp [rowsOf, hvb, hj, hbv, hl]

/-- `Server::binding_of` finds the first binding row of `key` on pool row
`p`. -/
theorem binding_of_spec (inst : server.Memory M B O D J)
    (config : server.config.Config) (s : server.Server M B O D J) (laws : Laws inst)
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

/-- Result of `Server::params_of`: the binding's parameter table and its bounds. -/
structure ParamsOfResult (inst : server.Memory M B O D J)
    (s : server.Server M B O D J) (row : Option Usize) where
  params : server.Params
  result : server.receive.Server.params_of inst s row = ok params
  lookup : ∀ code, (((row.bind fun j => (rowsOf inst s)[j.val]?).map bindingOf).bind
    fun b => b.params code) = paramsOf params code
  count_le : params.count.val ≤ 154
  entries_ok : ∀ e ∈ params.entries.val.take params.count.val, e.start.val + e.length.val ≤ 308
  codes_ok : ∀ e ∈ params.entries.val.take params.count.val, Dhcp.isConfigParam (oct e.code) = true

/-- `Server::params_of`: the parameters of the client's binding row, none
without one. -/
theorem params_of_spec (inst : server.Memory M B O D J)
    (config : server.config.Config) (s : server.Server M B O D J) (laws : Laws inst)
    (inv : Inv inst config s) (row : Option Usize)
    (hrowl : ∀ j, row = some j → j.val < s.bindings_len.val) :
    Nonempty (ParamsOfResult inst s row) := by
  cases row with
  | none =>
    have hc : server.Params.EMPTY.count.val = 0 := DhcpServerEffect.Params_EMPTY_count
    refine ⟨{
      params := server.Params.EMPTY, result := rfl, lookup := fun code => ?_,
      count_le := by omega, entries_ok := fun e he => ?_, codes_ok := fun e he => ?_
    }⟩
    · simp [paramsOf, hc]
    · rw [hc] at he
      simp at he
    · rw [hc] at he
      simp at he
  | some j =>
    obtain ⟨b, hb, hbv⟩ := row_spec inst config s laws inv j (hrowl j rfl)
    have hok := inv.rows b (List.mem_of_getElem? hbv)
    refine ⟨{
      params := b.params, result := by simp [server.receive.Server.params_of, hb],
      lookup := fun code => ?_, count_le := hok.count, entries_ok := hok.entries,
      codes_ok := hok.codes
    }⟩
    simp [hbv, bindingOf]

/-- `in_range`: the address is one pool `p` leases. -/
theorem in_range_spec (p : server.config.Pool) (a : U32) :
    server.receive.in_range p a = ok (decide (p.first ≤ a) && decide (a ≤ p.last)) := rfl

/-- `Server::grantable`: the address is on pool row `p`'s subnet, in the
pool or the client's current lease, and one the server may give. -/
theorem grantable_spec (inst : server.Memory M B O D J)
    (config : server.config.Config) (s : server.Server M B O D J) (laws : Laws inst)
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
      | true =>
        simp only [↓reduceIte]
        exact ⟨_, rfl, hd⟩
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
theorem offer_duration_spec (inst : server.Memory M B O D J)
    (config : server.config.Config) (s : server.Server M B O D J) (laws : Laws inst)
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
theorem dbActive (inst : server.Memory M B O D J) (s : server.Server M B O D J)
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

end DhcpServerDiscover
