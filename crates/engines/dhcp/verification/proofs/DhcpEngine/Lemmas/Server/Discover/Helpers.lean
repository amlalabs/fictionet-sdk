import DhcpEngine.Lemmas.Server.OfferD
import DhcpEngine.Effect.Server.Receive.NetOf
import DhcpEngine.Effect.Server.Receive.Row
import DhcpEngine.Effect.Server.Receive.BindingOf
import DhcpEngine.Effect.Server.Receive.ParamsOf
import DhcpEngine.Effect.Server.Receive.InRange
import DhcpEngine.Effect.Server.Receive.Grantable
import DhcpEngine.Effect.Server.Receive.Remaining
import DhcpEngine.Effect.Server.Receive.PolicyDuration
import DhcpEngine.Effect.Server.Receive.ZeroSeconds
import DhcpEngine.Lemmas.Server.Request.A
import DhcpEngine.Lemmas.Server.ShouldR
import DhcpEngine.Effect.Values.Decode
import DhcpEngine.Effect.Values.Address
import DhcpEngine.Lemmas.Server.Sound
import DhcpEngine.Effect.Server.Top.ParamsEmpty

/-! # DHCPDISCOVER (RFC 2131 section 4.3.1)

`discover_contract`: `Server::discover` (`crates/engines/dhcp/src/server/receive.rs`)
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
open DhcpAddress (num)

namespace DhcpServerDiscover

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

theorem ip_eq_zero (x : U32) : ip x = 0 ↔ x = 0#u32 := by
  rw [← ip_zero, ip_eq_iff]

theorem durLe_refl (d : Dhcp.Duration) : Dhcp.durLe d d = true := by
  cases d <;> simp [Dhcp.durLe]

/-- `net_of` answers. -/
theorem net_of_total (r : server.request.Request) (iface : U32) :
    ∃ n, server.receive.net_of r iface = ok n := by
  have eff := DhcpServerRecv.net_of_effect r iface
  by_cases hg : r.header.giaddr = 0#u32
  · by_cases hc : r.header.ciaddr = 0#u32
    · exact ⟨_, (eff _).2 (.direct hg hc)⟩
    · by_cases hi : r.kind = .Inform
      · exact ⟨_, (eff _).2 (.inform hi hc)⟩
      · exact ⟨_, (eff _).2 (.renewing (fun h => hi h.1) hg hc)⟩
  · by_cases hi : r.kind = .Inform ∧ r.header.ciaddr ≠ 0#u32
    · exact ⟨_, (eff _).2 (.inform hi.1 hi.2)⟩
    · exact ⟨_, (eff _).2 (.relayed hi hg)⟩

/-- `net_of` is the spec's `netOf` of a DHCPDISCOVER. -/
theorem net_of_spec (r : server.request.Request) (m : Dhcp.Message) (iface : U32)
    {j : List U8} (hreq : ReqOf r m j) (hk : r.kind = .Discover) :
    ∃ n, server.receive.net_of r iface = ok n ∧ ip n = Dhcp.netOf m (ip iface) := by
  have hty : m.msgType = some .discover := by rw [hreq.type, hk]; rfl
  have hg := hreq.giaddr
  have hc := hreq.ciaddr
  by_cases hg0 : r.header.giaddr = 0#u32
  · by_cases hc0 : r.header.ciaddr = 0#u32
    · refine ⟨iface, (DhcpServerRecv.net_of_effect r iface _).2 (.direct hg0 hc0), ?_⟩
      simp [Dhcp.netOf, hty, hg, hc, hg0, hc0, ip_zero]
    · refine ⟨r.header.ciaddr, (DhcpServerRecv.net_of_effect r iface _).2
        (.renewing (fun h => by simp [hk] at h) hg0 hc0), ?_⟩
      simp [Dhcp.netOf, hty, hg, hc, hg0, ip_zero, ip_eq_zero, hc0]
  · refine ⟨r.header.giaddr, (DhcpServerRecv.net_of_effect r iface _).2
      (.relayed (fun h => by simp [hk] at h) hg0), ?_⟩
    simp [Dhcp.netOf, hty, hg, ip_eq_zero, hg0]

/-- `Server::now_s` is the clock in whole seconds. -/
theorem now_s_spec (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) :
    ∃ q, server.receive.State.now_s inst s = ok q ∧ q.val = nowOf s := by
  obtain ⟨q, hq, hqv⟩ := UScalar.div_spec s.now_ms (y := 1000#u64) (by simp)
  exact ⟨q, hq, by simpa [nowOf] using hqv⟩

/-- `Server::row`: binding row `j` in use. -/
theorem row_spec (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
        (laws : Laws inst)
    (inv : Inv inst config s) (j : Usize) (hj : j.val < s.bindings_len.val) :
    ∃ b, server.receive.State.row inst s j = ok b ∧ (rowsOf inst s)[j.val]? = some b := by
  obtain ⟨sb, hsb, hvb⟩ := as_ref_view laws.bindings s.bindings
  have hl : j.val < sb.val.length := by have := inv.blen; rw [hvb] at this; omega
  obtain ⟨b, hb, hbv⟩ := Library.ok_of_spec (Slice.index_usize_spec sb j hl)
  refine ⟨b, by rw [DhcpServerRecv.row_eq inst s j sb hsb, hb], ?_⟩
  simp [rowsOf, hvb, hj, hbv, hl]

/-- `Server::binding_of` finds the first binding row of `key` on pool row
`p`. -/
theorem binding_of_spec (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
        (laws : Laws inst)
    (inv : Inv inst config s) (p : Usize) (key : server.Key) (hk : key.length.val ≤ 255) :
    ∃ row, server.receive.State.binding_of inst s p key = ok row ∧
      (row.bind fun j => (rowsOf inst s)[j.val]?) = (rowsOf inst s).find? (clientB p key) ∧
      ∀ j, row = some j → j.val < s.bindings_len.val := by
  obtain ⟨sb, hsb, hvb⟩ := as_ref_view laws.bindings s.bindings
  have hrows : rowsOf inst s = sb.val.take s.bindings_len.val := by simp [rowsOf, hvb]
  obtain ⟨row, hrow, hrowv, hrowl⟩ := binding_for_spec sb s.bindings_len p key
    (by rw [← hvb]; exact inv.blen)
    (fun b hb => (inv.rows b (by rw [hrows]; exact hb)).key) hk
  refine ⟨row, by rw [DhcpServerRecv.binding_of_eq inst s p key sb hsb, hrow], ?_, hrowl⟩
  rw [hrows, ← hrowv]
  cases row with
  | none => rfl
  | some j =>
    have := hrowl j rfl
    simp [List.getElem?_take, this]

/-- Result of `Server::params_of`: the binding's parameter table and its bounds. -/
structure ParamsOfResult (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (row : Option Usize) where
  params : server.Params
  result : server.receive.State.params_of inst s row = ok params
  lookup : ∀ code, (((row.bind fun j => (rowsOf inst s)[j.val]?).map bindingOf).bind
    fun b => b.params code) = paramsOf params code
  count_le : params.count.val ≤ 154
  entries_ok : ∀ e ∈ params.entries.val.take params.count.val, e.start.val + e.length.val ≤ 308
  codes_ok : ∀ e ∈ params.entries.val.take params.count.val, Dhcp.isConfigParam (oct e.code) = true

/-- `Server::params_of`: the parameters of the client's binding row, none
without one. -/
theorem params_of_spec (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
        (laws : Laws inst)
    (inv : Inv inst config s) (row : Option Usize)
    (hrowl : ∀ j, row = some j → j.val < s.bindings_len.val) :
    Nonempty (ParamsOfResult inst s row) := by
  cases row with
  | none =>
    have hc : server.Params.EMPTY.count.val = 0 := DhcpServerEffect.Params_EMPTY_count
    refine ⟨{
      params := server.Params.EMPTY,
      result := (DhcpServerRecv.params_of_effect inst s none _).2 .empty,
      lookup := fun code => ?_,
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
      params := b.params, result := (DhcpServerRecv.params_of_effect inst s _ _).2 (.row hb),
      lookup := fun code => ?_, count_le := hok.count, entries_ok := hok.entries,
      codes_ok := hok.codes
    }⟩
    simp [hbv, bindingOf]

/-- `Server::grantable`: the address is on pool row `p`'s subnet, in the
pool or the client's current lease, and one the server may give. -/
theorem grantable_spec (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
        (laws : Laws inst)
    (inv : Inv inst config s) (p : Usize) (key : server.Key) (hk : key.length.val ≤ 255)
    (hp : p.val < config.pools.val.length) (row : Option Usize)
    (hrowl : ∀ j, row = some j → j.val < s.bindings_len.val) (a : U32) :
    ∃ v, server.receive.State.grantable inst s config p key row a = ok v ∧
      (v = true →
        (a &&& config.pools.val[p.val].mask) = config.pools.val[p.val].network ∧
        ((config.pools.val[p.val].first ≤ a ∧ a ≤ config.pools.val[p.val].last) ∨
          ∃ b, (row.bind fun j => (rowsOf inst s)[j.val]?) = some b ∧
            activeB b (nowOf s) = true ∧ num b.address = a) ∧
        (∀ d ∈ declinedOf inst s, num d.address ≠ a) ∧
        ∀ b ∈ rowsOf inst s, boundToOther p key a (nowOf s) b = false) := by
  obtain ⟨P, hP, hPv⟩ := Library.ok_of_spec (Slice.index_usize_spec config.pools p hp)
  obtain ⟨g, hg, hgv⟩ := may_give_spec inst config s laws inv p key hk a
  have eff := DhcpServerRecv.grantable_effect inst s config p key row a
  subst hPv
  by_cases hon : (a &&& config.pools.val[p.val].mask) = config.pools.val[p.val].network
  · have hon2 : server.config.on_pool config.pools.val[p.val] a = ok true := by
      rw [on_pool_spec, decide_eq_true hon]
    cases row with
    | none =>
      by_cases hr : config.pools.val[p.val].first ≤ a ∧ a ≤ config.pools.val[p.val].last
      · have hrng : server.receive.in_range config.pools.val[p.val] a = ok true := by
          rw [DhcpServerRecv.in_range_eq]; simpa using hr
        refine ⟨g, (eff _).2 (.new_in hP hon2 hrng hg), fun hv => ?_⟩
        obtain ⟨h1, h2⟩ := hgv hv
        exact ⟨hon, Or.inl hr, h1, h2⟩
      · have hrng : server.receive.in_range config.pools.val[p.val] a = ok false := by
          rw [DhcpServerRecv.in_range_eq]
          congr 1
          rw [Bool.eq_false_iff]
          intro hc
          exact hr (by simpa using hc)
        exact ⟨false, (eff _).2 (.new_out hP hon2 hrng), by simp⟩
    | some j =>
      obtain ⟨b, hb, hbv⟩ := row_spec inst config s laws inv j (hrowl j rfl)
      obtain ⟨q, hq, hqv⟩ := now_s_spec inst s
      by_cases hc : ((decide (config.pools.val[p.val].first ≤ a) &&
          decide (a ≤ config.pools.val[p.val].last)) ||
          (activeB b q.val && decide (num b.address = a))) = true
      · refine ⟨g, (eff _).2 (.row_in hP hon2 hb hq (active_spec _ _)
          (DhcpServerRecv.in_range_eq _ _) hc hg),
          fun hv => ?_⟩
        obtain ⟨h1, h2⟩ := hgv hv
        refine ⟨hon, ?_, h1, h2⟩
        rw [hqv] at hc
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases hc with hc | ⟨hc1, hc2⟩
        · exact Or.inl hc
        · exact Or.inr ⟨b, by simpa using hbv, hc1, hc2⟩
      · exact ⟨false, (eff _).2 (.row_out hP hon2 hb hq (active_spec _ _)
          (DhcpServerRecv.in_range_eq _ _)
          (by simpa using hc)), by simp⟩
  · exact ⟨false, (eff _).2 (.off_pool hP (by rw [on_pool_spec, decide_eq_false hon])), by simp⟩

/-- `remaining`: the seconds left of a lease that has not ended. -/
theorem remaining_spec (q : U64) (e : Option U64)
    (hlt : ∀ t, e = some t → q.val < t.val ∧ t.val < q.val + 4294967295) :
    ∃ d, server.receive.remaining q e = ok d ∧
      durOf d = Dhcp.relTo q.val (e.map (·.val)) ∧ DhcpServerReplyCfg.LeaseOk d := by
  cases e with
  | none => exact ⟨.Infinity, (DhcpServerRecv.remaining_effect q _ _).2 .infinite, rfl, trivial⟩
  | some t =>
    obtain ⟨h1, h2⟩ := hlt t rfl
    have hgt : t > q := h1
    obtain ⟨l, hl, hlv, _⟩ := Library.ok_of_spec (UScalar.sub_spec (x := t) (y := q) (by omega))
    have hc : (UScalar.cast .U32 l).val = t.val - q.val := by
      rw [UScalar.cast_val_eq, hlv]
      exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    refine ⟨.Seconds (UScalar.cast .U32 l),
      (DhcpServerRecv.remaining_effect q _ _).2 (.left hgt hl), ?_, ?_⟩
    · simp [durOf, Dhcp.relTo, hc]
    · show 1 ≤ (UScalar.cast .U32 l).val ∧ (UScalar.cast .U32 l).val < 4294967295
      rw [hc]
      omega

/-- `policy_duration` never gives zero seconds on a sound configuration. -/
theorem policy_duration_spec (c : server.config.Config) (w : Option Duration)
    (hd : c.rules.default_lease ≠ .Seconds 0#u32) (hm : c.rules.maximum_lease ≠ .Seconds 0#u32) :
    ∃ d, server.receive.policy_duration c w = ok d ∧ d ≠ .Seconds 0#u32 := by
  have eff := DhcpServerRecv.policy_duration_effect c w
  cases w with
  | none => exact ⟨_, (eff _).2 .no_ask, hd⟩
  | some w =>
    cases hr : c.rules.honors_requested_lease with
    | false => exact ⟨_, (eff _).2 (.ignored hr), hd⟩
    | true =>
      have hzc : server.receive.zero_seconds w = ok true ∨
          (server.receive.zero_seconds w = ok false ∧ w ≠ .Seconds 0#u32) := by
        cases w with
        | Infinity => exact Or.inr ⟨DhcpServerRecv.zero_seconds_infinity, by simp⟩
        | Seconds n =>
          rw [DhcpServerRecv.zero_seconds_seconds]
          by_cases hn : n = 0#u32
          · exact Or.inl (by simp [hn])
          · exact Or.inr ⟨by simp [hn], by simpa using hn⟩
      rcases hzc with hz | ⟨hz, hw0⟩
      · exact ⟨_, (eff _).2 (.zero hr hz), hd⟩
      · cases hle : Dhcp.durLe (DhcpEngineValues.specDuration w)
            (DhcpEngineValues.specDuration c.rules.maximum_lease) with
        | true =>
          have hb : dur_le w c.rules.maximum_lease = ok true := by
            rw [DhcpEngineValues.dur_le_spec, hle]
          exact ⟨_, (eff _).2 (.within hr hz hb), hw0⟩
        | false =>
          have hb : dur_le w c.rules.maximum_lease = ok false := by
            rw [DhcpEngineValues.dur_le_spec, hle]
          exact ⟨_, (eff _).2 (.capped hr hz hb), hm⟩

theorem activeB_lt {b : server.Binding} {n : Nat} (h : activeB b n = true) (t : U64)
    (ht : b.expires_s = some t) : n < t.val := by
  unfold activeB at h
  rw [ht] at h
  cases hs : b.state <;> simp_all

/-- `Server::offer_duration`: a lease `LeaseOk` allows, from a request whose
lease is below 0xffffffff seconds; with no lease asked for, what is left of
the client's current lease, else the default lease. -/
theorem offer_duration_spec (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
        (laws : Laws inst)
    (inv : Inv inst config s) (r : server.request.Request) (row : Option Usize)
    (hrowl : ∀ j, row = some j → j.val < s.bindings_len.val)
    (hw : ∀ n, r.lease = some (.Seconds n) → n.val < 4294967295) :
    ∃ d, server.receive.State.offer_duration inst s config r row = ok d ∧
      DhcpServerReplyCfg.LeaseOk d ∧
      (r.lease = none →
        match (row.bind fun j => (rowsOf inst s)[j.val]?).filter
            (fun b => activeB b (nowOf s)) with
        | some b => Dhcp.durLe (durOf d) (Dhcp.relTo (nowOf s) (bindingOf b).expiry) = true
        | none => d = config.rules.default_lease) := by
  have hsf := inv.sound.rules
  have hdef := hsf.defaultLease
  unfold server.receive.State.offer_duration
  cases hl : r.lease with
  | some w =>
    obtain ⟨d, hd, -⟩ := policy_duration_spec config (some w) hdef.ne_zero hsf.maximumLease.ne_zero
    exact ⟨d, hd, DhcpServerRequestA.policy_duration_spec config (some w) hdef hsf.maximumLease
      (by rw [← hl]; exact hw) d hd, fun h => by cases h⟩
  | none =>
    cases row with
    | none => exact ⟨_, rfl, hdef, fun _ => rfl⟩
    | some j =>
      obtain ⟨b, hb, hbv⟩ := row_spec inst config s laws inv j (hrowl j rfl)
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
theorem dbActive (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (now : Nat) (k : Dhcp.ClientKey) (bo : Option server.Binding)
    (h : (dbOf inst s config).binding k = bo.map bindingOf) :
    (dbOf inst s config).active now k = (bo.filter (fun b => activeB b now)).map bindingOf := by
  unfold Dhcp.ServerDb.active
  rw [h]
  cases bo with
  | none => rfl
  | some b =>
    simp only [Option.map_some, Option.filter]
    by_cases hact : activeB b now = true
    · have := (activeB_iff b now).mp hact
      simp [hact, this.1, this.2]
    · have hn : ¬ ((!(bindingOf b).released && Dhcp.ltT (some now) (bindingOf b).expiry) = true) :=
        by
        intro h'
        apply hact
        rw [activeB_iff]
        simpa using h'
      simp [hact, hn]

end DhcpServerDiscover
