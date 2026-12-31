import DhcpEngine.Lemmas.Server.ShouldR
import DhcpEngine.Effect.Server.Receive.NetOf
import DhcpEngine.Effect.Server.Receive.Row
import DhcpEngine.Lemmas.Server.Table
import DhcpEngine.Effect.Server.Top.KeyBytesMax
import DhcpEngine.Effect.Server.Notice.Named
import DhcpEngine.Effect.Server.Notice.ClientRow

/-! # The client's row in a DHCPDECLINE or DHCPRELEASE

The facts `DhcpEngineServerNotice.lean` and `DhcpEngineServerOwns.lean` read
the client's binding through: the request's network and scoped key as the
spec reads them (`net_of_spec`, `key_scoped`), `client_row` as the spec's
`db.binding` of that key (`client_row_spec`), a client identifier longer
than a key keeps (`binding_none_long`), and the bindings arena. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep DhcpServerTable

namespace DhcpServerNotice

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-! ## The request -/

theorem named_spec (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (r : server.request.Request) :
    server.notice.State.named inst s config r =
      ok (match r.server_id with
        | .Valid sid => decide (∃ p ∈ config.pools.val, ip p.server_address = ip sid)
        | _ => false) := by
  rw [named_eq]
  cases h : r.server_id <;> simp [own_address_self]

theorem net_of_spec {r : server.request.Request} {m : Dhcp.Message} {j : List U8}
    (req : ReqOf r m j) (iface : U32) :
    ∃ x, server.receive.net_of r iface = ok x ∧ ip x = Dhcp.netOf m (ip iface) := by
  have eff := DhcpServerRecv.net_of_effect r iface
  unfold Dhcp.netOf
  rw [req.type, req.ciaddr, req.giaddr]
  by_cases hc : r.header.ciaddr = 0#u32 <;> by_cases hg : r.header.giaddr = 0#u32
  · exact ⟨_, (eff _).2 (.direct hg hc), by
      cases hk : r.kind <;> simp [hc, hg, ip_eq_zero, DhcpDecode.typeOf]⟩
  · exact ⟨_, (eff _).2 (.relayed (fun h => h.2 hc) hg), by
      cases hk : r.kind <;> simp [hc, hg, ip_eq_zero, DhcpDecode.typeOf]⟩
  · by_cases hi : r.kind = .Inform
    · exact ⟨_, (eff _).2 (.inform hi hc), by simp [hc, hi, ip_eq_zero, DhcpDecode.typeOf]⟩
    · exact ⟨_, (eff _).2 (.renewing (fun h => hi h.1) hg hc), by
        cases hk : r.kind <;> simp_all [ip_eq_zero, DhcpDecode.typeOf]⟩
  · by_cases hi : r.kind = .Inform
    · exact ⟨_, (eff _).2 (.inform hi hc), by simp [hc, hi, ip_eq_zero, DhcpDecode.typeOf]⟩
    · exact ⟨_, (eff _).2 (.relayed (fun h => hi h.1) hg), by
        cases hk : r.kind <;> simp_all [ip_eq_zero, DhcpDecode.typeOf]⟩

/-- The scoped key of the request's client, as the spec reads it. -/
theorem key_scoped (config : server.config.Config) (m : Dhcp.Message) (rx : Dhcp.IPv4) :
    (specCfg config).key m rx = .scoped (subnetOf config.pools.val (Dhcp.netOf m rx)) m.key := rfl

/-- No binding row holds a client identifier longer than a key keeps. -/
theorem binding_none_long {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su}
    {config : server.config.Config} {s : server.State M B O D Pl J Po Va Pa Cl Cs Su}
        (hinv : Inv inst config s)
    (net : Dhcp.IPv4) (y : Dhcp.Bytes) (hy : 255 < y.length) :
    (dbOf inst s config).binding (.scoped net (.clientId y)) = none := by
  rw [dbOf_binding]
  unfold bindingIn
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro b hb
  have hk := (hinv.rows b hb).key
  simp only [scopedOf, keyOf, beq_iff_eq]
  cases b.key.kind with
  | Hardware => simp
  | ClientId =>
    simp only [Dhcp.ClientKey.scoped.injEq, Dhcp.ClientKey.clientId.injEq, not_and]
    intro _ he
    have := congrArg List.length he
    simp [octs] at this
    omega

/-- `client_row` finds the first row of the client's binding, the spec's
`db.binding` of the client's scoped key. -/
theorem client_row_spec {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su}
    {config : server.config.Config} {s : server.State M B O D Pl J Po Va Pa Cl Cs Su}
        (laws : Laws inst)
    (hinv : Inv inst config s) {r : server.request.Request} {m : Dhcp.Message}
    (req : ReqOf r m (joinedOf inst s)) (hkf : KeyFacts r m (joinedOf inst s)) (iface : U32) :
    ∃ row, server.notice.State.client_row inst s config r iface = ok row ∧
      match row with
      | none => (dbOf inst s config).binding ((specCfg config).key m (ip iface)) = none
      | some j => ∃ hj : j.val < (rowsOf inst s).length,
          scopedOf config.pools.val (rowsOf inst s)[j.val].pool (rowsOf inst s)[j.val].key =
            (specCfg config).key m (ip iface) ∧
          (∀ x ∈ (rowsOf inst s).take j.val,
            scopedOf config.pools.val x.pool x.key ≠ (specCfg config).key m (ip iface)) ∧
          (dbOf inst s config).binding ((specCfg config).key m (ip iface)) =
            some (bindingOf (rowsOf inst s)[j.val]) := by
  obtain ⟨x, hx, hxn⟩ := net_of_spec req iface
  obtain ⟨o, ho, hpo⟩ := pool_of_spec config.pools x
  have ho' : server.config.pool_of config.pools x = ok o := ho
  rw [key_scoped, ← hxn]
  cases o with
  | none =>
    refine ⟨none, client_row_none inst s config r iface hx ho', ?_⟩
    rw [subnetOf_of_poolAt_none hpo, dbOf_binding]
    unfold bindingIn
    rw [Option.map_eq_none_iff, List.find?_eq_none]
    intro b hb
    have hbp := (hinv.rows b hb).pool
    rw [scopedOf_row _ hbp]
    simp only [beq_iff_eq, Dhcp.ClientKey.scoped.injEq, not_and]
    intro he
    exact absurd he (network_off_pools hinv.sound hpo b.pool.val hbp)
  | some p =>
    obtain ⟨hp, hpp⟩ := hpo
    rw [subnetOf_of_poolAt hpp]
    have hkmax : server.KEY_BYTES_MAX = 255#usize := DhcpServerEffect.KEY_BYTES_MAX_eq
    by_cases hlong : r.client_id.length > 255#usize
    · have hl : 255 < r.client_id.length.val := hlong
      refine ⟨none, client_row_long inst s config r iface hx ho' (by rw [hkmax]; exact hlong), ?_⟩
      have hpres : r.client_id.present = true := by
        cases hpc : r.client_id.present
        · have := req.clientIdAbsent hpc; omega
        · rfl
      have hkey : m.key = .clientId (octs (valueOf (joinedOf inst s) r.client_id)) := by
        simp [Dhcp.Message.key, req.clientId, octetsOf, hpres]
      rw [hkey]
      apply binding_none_long hinv
      have := req.clientIdIn
      simp [octs, valueOf]
      omega
    · obtain ⟨jsl, back, hjsl, ⟨-, -⟩⟩ := laws.joined s.joined
      have hjv : jsl.val = joinedOf inst s := (joinedOf_of hjsl).symm
      obtain ⟨k, hk, hkm, hkl⟩ := hkf jsl hjv
          (by have : ¬ 255 < r.client_id.length.val := hlong; omega)
      rw [← hkm]
      obtain ⟨sb, back, hsb, ⟨-, -, -⟩⟩ := lawful_view laws.bindings s.bindings
      obtain ⟨o', hbo, hdb⟩ := binding_for_db hinv hsb hp k hkl
      exact ⟨o', (client_row_find inst s config r iface hx ho' (by rw [hkmax]; exact hlong) hjsl hk
        hsb).trans hbo, hdb⟩

/-- `row` reads row `j` of the bindings arena. -/
theorem row_eq {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su} {sb : Slice server.Binding}
    (x : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (hx : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_BindingsSliceBindingInst
      x.bindings = ok sb)
    (j : Usize) (hj : j.val < sb.val.length) :
    server.receive.State.row inst x j = ok sb.val[j.val] := by
  rw [DhcpServerRecv.row_eq inst x j sb hx, index_ok sb j hj]

/-- Slice view and write-back handle for a server's bindings arena. -/
structure BindingsView (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) where
  slice : Slice server.Binding
  back : Slice server.Binding → B
  as_ref : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_BindingsSliceBindingInst
    s.bindings = ok slice
  as_mut : core.convert.AsMut.as_mut inst.coreconvertAsMutSelf_BindingsSliceBindingInst
    s.bindings = ok (slice, back)
  view : viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.bindings = slice.val
  back_view : ∀ t : Slice server.Binding, t.val.length = slice.val.length →
    viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst (back t) = t.val
  rows : rowsOf inst s = slice.val.take s.bindings_len.val
  len_le : s.bindings_len.val ≤ slice.val.length

/-- The bindings arena of a state the invariant holds in. -/
theorem bindings_view {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su}
    {config : server.config.Config} {s : server.State M B O D Pl J Po Va Pa Cl Cs Su}
        (laws : Laws inst)
    (hinv : Inv inst config s) :
    Nonempty (BindingsView inst s) := by
  obtain ⟨sb, back, h1, ⟨h2, h3, h4⟩⟩ := lawful_view laws.bindings s.bindings
  refine ⟨{
    slice := sb, back := back, as_ref := h1, as_mut := h2, view := h3, back_view := h4,
    rows := by simp only [rowsOf, h3], len_le := ?_
  }⟩
  have := hinv.blen; rwa [h3] at this

theorem now_s_spec (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) :
    ∃ ns : U64, server.receive.State.now_s inst s = ok ns ∧ ns.val = nowOf s := by
  obtain ⟨ns, hns, hnsv⟩ := ok_of_spec (U64.div_spec (x := s.now_ms) (y := 1000#u64) (by decide))
  exact ⟨ns, hns, by rw [hnsv]; rfl⟩

end DhcpServerNotice
