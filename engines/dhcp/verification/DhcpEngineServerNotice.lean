import DhcpEngineServerShouldR
import DhcpEngineServerTable

/-! # DHCPDECLINE and DHCPRELEASE against the RFC

`decline_contract` and `release_contract`: the translated
`Server::decline` and `Server::release` (`engines/dhcp/src/server/notice.rs`)
make, from every invariant state, steps the `.decline` and `.release` cases
of `Dhcp.ServerStep` (`rfc/dhcp/DhcpBehavior.lean`) allow, with no reply,
and keep the invariant.

Both answer only a message whose option 54 names one of the server's
addresses (`named` is `selfOf`, RFC 2131 sections 4.1 and 4.3.3). The
client's binding is the row `client_row` finds: the client's key on the
pool of its network (`netOf`), which is the spec's scoped key
`cfg.key m rx` (`client_row_spec`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep DhcpServerTable

namespace DhcpServerNotice

/-! ## The request -/

theorem named_spec {M B O D : Type} (inst : server.Memory M B O D) {config : server.config.Config}
    {s : server.Server M B O D} (hinv : Inv inst config s) (r : server.request.Request) :
    server.notice.Server.named inst s r =
      ok (match r.server_id with
        | .Valid sid => decide (∃ p ∈ config.pools.val, ip p.server_address = ip sid)
        | _ => false) := by
  unfold server.notice.Server.named
  cases h : r.server_id <;> simp [own_address_self, hinv.cfg]

theorem net_of_spec {r : server.request.Request} {m : Dhcp.Message} (req : ReqOf r m)
    (iface : U32) :
    ∃ x, server.receive.net_of r iface = ok x ∧ ip x = Dhcp.netOf m (ip iface) := by
  unfold server.receive.net_of Dhcp.netOf
  rw [req.type, req.ciaddr, req.giaddr]
  by_cases hc : r.header.ciaddr = 0#u32 <;> by_cases hg : r.header.giaddr = 0#u32 <;>
    cases hk : r.kind <;> simp [hc, hg, ip_eq_zero, DhcpDecode.typeOf]

/-- The scoped key of the request's client, as the spec reads it. -/
theorem key_scoped (config : server.config.Config) (m : Dhcp.Message) (rx : Dhcp.IPv4) :
    (specCfg config).key m rx = .scoped (subnetOf config.pools.val (Dhcp.netOf m rx)) m.key := rfl

/-- `client_row` finds the first row of the client's binding, the spec's
`db.binding` of the client's scoped key. -/
theorem client_row_spec {M B O D : Type} {inst : server.Memory M B O D}
    {config : server.config.Config} {s : server.Server M B O D} (laws : Laws inst)
    (hinv : Inv inst config s) {r : server.request.Request} {m : Dhcp.Message} (req : ReqOf r m)
    (iface : U32) {k : server.Key} (hk : server.request.Request.key r = ok k)
    (hkm : keyOf k = m.key) (hkl : k.length.val ≤ 255) :
    ∃ row, server.notice.Server.client_row inst s r iface = ok row ∧
      match row with
      | none => (dbOf inst s).binding ((specCfg config).key m (ip iface)) = none
      | some j => ∃ hj : j.val < (rowsOf inst s).length,
          scopedOf config.pools.val (rowsOf inst s)[j.val].pool (rowsOf inst s)[j.val].key =
            (specCfg config).key m (ip iface) ∧
          (∀ x ∈ (rowsOf inst s).take j.val,
            scopedOf config.pools.val x.pool x.key ≠ (specCfg config).key m (ip iface)) ∧
          (dbOf inst s).binding ((specCfg config).key m (ip iface)) =
            some (bindingOf (rowsOf inst s)[j.val]) := by
  obtain ⟨x, hx, hxn⟩ := net_of_spec req iface
  obtain ⟨o, ho, hpo⟩ := pool_of_spec config.pools x
  unfold server.notice.Server.client_row
  rw [hinv.cfg, hx, bind_ok, ho, bind_ok]
  rw [key_scoped, ← hxn, ← hkm]
  cases o with
  | none =>
    refine ⟨none, rfl, ?_⟩
    rw [subnetOf_of_poolAt_none hpo, dbOf_binding, hinv.cfg]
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
    obtain ⟨sb, back, hsb, -, -, -⟩ := lawful_view laws.bindings s.arenas.bindings
    obtain ⟨o', ho', hdb⟩ := binding_for_db hinv hsb hp k hkl
    simp only [hk, bind_ok, hsb, ho']
    exact ⟨o', rfl, hdb⟩

/-! ## Steps that change nothing -/

/-- The message types the methods are called on. -/
theorem msg_kind {r : server.request.Request} {m : Dhcp.Message} (req : ReqOf r m) :
    m.op = .bootRequest ↔ (DhcpDecode.typeOf r.kind).fromClient = true := by
  rw [← req.direction]

/-- A DHCPDECLINE that marks nothing: none names this server, or it names
no address. -/
theorem decline_step_same (self : Dhcp.IPv4 → Prop) (cfg : Dhcp.ServerConfig) (now : Nat)
    (rx : Dhcp.IPv4) (db : Dhcp.ServerDb) (m : Dhcp.Message) (hop : m.op = .bootRequest)
    (ht : m.msgType = some .decline)
    (h : (∀ sid, m.serverId = some sid → ¬ self sid) ∨ m.requestedIp = none) :
    Dhcp.ServerStep self cfg now rx db m none db := by
  unfold Dhcp.ServerStep
  rw [hop, ht]
  dsimp only
  refine ⟨rfl, ?_⟩
  cases hs : m.serverId with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some sid =>
    refine ⟨fun hself => ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
    have hr : m.requestedIp = none := by
      rcases h with h | h
      · exact absurd hself (h sid hs)
      · exact h
    refine ⟨fun a => by simp [hr], fun a => by simp [hr], ?_, fun _ _ => rfl⟩
    cases hb : db.binding (cfg.key m rx) <;> simp [hr]

/-- A DHCPRELEASE that releases nothing: none names this server, or the
client has no binding of 'ciaddr'. -/
theorem release_step_same (self : Dhcp.IPv4 → Prop) (cfg : Dhcp.ServerConfig) (now : Nat)
    (rx : Dhcp.IPv4) (db : Dhcp.ServerDb) (m : Dhcp.Message) (hop : m.op = .bootRequest)
    (ht : m.msgType = some .release)
    (h : (∀ sid, m.serverId = some sid → ¬ self sid) ∨
      ∀ b, db.binding (cfg.key m rx) = some b → b.addr ≠ m.ciaddr) :
    Dhcp.ServerStep self cfg now rx db m none db := by
  unfold Dhcp.ServerStep
  rw [hop, ht]
  dsimp only
  refine ⟨rfl, ?_⟩
  cases hs : m.serverId with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some sid =>
    refine ⟨fun hself => ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
    refine ⟨rfl, rfl, ?_, fun _ _ => rfl⟩
    cases hb : db.binding (cfg.key m rx) with
    | none => rfl
    | some b =>
      have hne : b.addr ≠ m.ciaddr := by
        rcases h with h | h
        · exact absurd hself (h sid hs)
        · exact h b hb
      simp [hne]

/-- No reply. -/
theorem step_ok_of_step {self : Dhcp.IPv4 → Prop} {cfg : Dhcp.ServerConfig} {now : Nat}
    {rx : Dhcp.IPv4} {db db' : Dhcp.ServerDb} {m : Dhcp.Message}
    (h : Dhcp.ServerStep self cfg now rx db m none db') :
    Dhcp.ServerStepOk self cfg now rx db m none db' :=
  ⟨h, fun _ hx => by simp at hx⟩

/-- An unchanged state answers. -/
theorem answers_same {M B O D : Type} {inst : server.Memory M B O D}
    {config : server.config.Config} {s : server.Server M B O D} {m : Dhcp.Message} {iface : U32}
    {o : server.Outcome} {out : Slice U8} (hinv : Inv inst config s) (ho : replyOf m o out = none)
    (hstep : Dhcp.ServerStep (selfOf config) (specCfg config) (nowOf s) (ip iface) (dbOf inst s) m
      none (dbOf inst s)) :
    Answers inst config s m iface o s out ∧ Holds inst config s m iface o s out :=
  ⟨⟨hinv, rfl, fun _ => rfl, fun _ => by rw [ho]; exact step_ok_of_step hstep⟩,
    DhcpServerShouldR.holds_none inst config s m iface o s out ho (fun _ h => h)⟩

/-- `row` reads row `j` of the bindings arena. -/
theorem row_eq {M B O D : Type} {inst : server.Memory M B O D} {sb : Slice server.Binding}
    (x : server.Server M B O D)
    (hx : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_BindingsSliceBindingInst
      x.arenas.bindings = ok sb)
    (j : Usize) (hj : j.val < sb.val.length) :
    server.receive.Server.row inst x j = ok sb.val[j.val] := by
  unfold server.receive.Server.row
  rw [hx, bind_ok, index_ok sb j hj]

/-- The bindings arena of a state the invariant holds in. -/
theorem bindings_view {M B O D : Type} {inst : server.Memory M B O D}
    {config : server.config.Config} {s : server.Server M B O D} (laws : Laws inst)
    (hinv : Inv inst config s) :
    ∃ sb back,
      core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_BindingsSliceBindingInst
        s.arenas.bindings = ok sb ∧
      core.convert.AsMut.as_mut inst.coreconvertAsMutSelf_BindingsSliceBindingInst
        s.arenas.bindings = ok (sb, back) ∧
      viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.arenas.bindings = sb.val ∧
      (∀ t : Slice server.Binding, t.val.length = sb.val.length →
        viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst (back t) = t.val) ∧
      rowsOf inst s = sb.val.take s.bindings_len.val ∧ s.bindings_len.val ≤ sb.val.length := by
  obtain ⟨sb, back, h1, h2, h3, h4⟩ := lawful_view laws.bindings s.arenas.bindings
  refine ⟨sb, back, h1, h2, h3, h4, by simp only [rowsOf, h3], ?_⟩
  have := hinv.blen; rwa [h3] at this

/-- Row `j`'s state written back: the client's binding is released, every
other key's binding unchanged, and the invariant kept. -/
theorem release_row {M B O D : Type} {inst : server.Memory M B O D}
    {config : server.config.Config} {s s' : server.Server M B O D}
    (hinv : Inv inst config s) {sb : Slice server.Binding} {back : Slice server.Binding → B}
    (hview : viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.arenas.bindings = sb.val)
    (hback : ∀ t : Slice server.Binding, t.val.length = sb.val.length →
      viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst (back t) = t.val)
    (hrows : rowsOf inst s = sb.val.take s.bindings_len.val) {j : Usize}
    (hj : j.val < (rowsOf inst s).length) {K : Dhcp.ClientKey}
    (hsc : scopedOf config.pools.val (rowsOf inst s)[j.val].pool (rowsOf inst s)[j.val].key = K)
    (hfirst : ∀ x ∈ (rowsOf inst s).take j.val, scopedOf config.pools.val x.pool x.key ≠ K)
    (h' : s'.arenas.bindings = back (sb.set j { sb.val[j.val]'(by
      rw [hrows] at hj; simp at hj; omega) with state := .Released }))
    (hl : s'.bindings_len = s.bindings_len) (hc : s'.config = s.config) :
    rowsOf inst s' = (rowsOf inst s).set j.val { (rowsOf inst s)[j.val] with state := .Released } ∧
    (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s'.arenas.bindings).length =
      (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.arenas.bindings).length ∧
    (dbOf inst s').binding K = some { bindingOf (rowsOf inst s)[j.val] with released := true } ∧
    ∀ k', k' ≠ K → (dbOf inst s').binding k' = (dbOf inst s).binding k' := by
  have hget : (rowsOf inst s)[j.val] = sb.val[j.val]'(by rw [hrows] at hj; simp at hj; omega) := by
    simp [hrows]
  obtain ⟨hr, hlen⟩ := rowsOf_write hview hback j _ h' hl
  rw [← hget] at hr
  have hcfg : s.config = config := hinv.cfg
  have hset := bindingIn_set (pools := config.pools.val) hj (v := { (rowsOf inst s)[j.val] with
    state := .Released }) rfl (by rw [hsc]; exact hfirst)
  refine ⟨hr, hlen, ?_, ?_⟩
  · rw [dbOf_binding, hc, hcfg, hr, hset, ite_eq_left hsc.symm, bindingOf_released]
  · intro k' hk'
    rw [dbOf_binding, dbOf_binding, hc, hcfg, hr, hset, ite_eq_right (by rw [hsc]; exact hk')]

/-! ## DHCPRELEASE -/

/-- RFC 2131 section 4.3.4: the server named by option 54 marks the
client's lease of 'ciaddr' released; anything else is silent. -/
theorem release_contract {M B O D : Type} (inst : server.Memory M B O D) :
    ReleaseContract inst := by
  intro config s r m iface out o s' hp hkind h
  obtain ⟨laws, hinv, req, -, -, ⟨k, hk, hkm, hkl⟩, -⟩ := hp
  have hop : m.op = .bootRequest := (msg_kind req).mpr (by rw [hkind]; rfl)
  have ht : m.msgType = some .release := by rw [req.type, hkind]; rfl
  have hsrv := req.serverId
  unfold server.notice.Server.release at h
  rw [named_spec inst hinv r, bind_ok] at h
  cases hsid : r.server_id with
  | Absent =>
    simp only [hsid, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hsid] at hsrv
    exact answers_same hinv (by simp [replyOf]) (release_step_same _ _ _ _ _ m hop ht
      (Or.inl fun sid h => by simp [hsrv.2] at h))
  | Invalid =>
    simp only [hsid, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hsid] at hsrv
    exact answers_same hinv (by simp [replyOf]) (release_step_same _ _ _ _ _ m hop ht
      (Or.inl fun sid h => by simp [hsrv.2] at h))
  | Valid sid =>
    rw [hsid] at hsrv
    have hms : m.serverId = some (ip sid) := hsrv.2
    by_cases hself : selfOf config (ip sid)
    swap
    · have hd : decide (∃ p ∈ config.pools.val, ip p.server_address = ip sid) = false :=
        decide_eq_false hself
      simp only [hsid, hd, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact answers_same hinv (by simp [replyOf]) (release_step_same _ _ _ _ _ m hop ht
        (Or.inl fun sid' h => by rw [hms] at h; cases h; exact hself))
    have hd : decide (∃ p ∈ config.pools.val, ip p.server_address = ip sid) = true :=
      decide_eq_true hself
    simp only [hsid, hd, ↓reduceIte] at h
    obtain ⟨row, hrow, hrs⟩ := client_row_spec laws hinv req iface hk hkm hkl
    rw [hrow, bind_ok] at h
    cases row with
    | none =>
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact answers_same hinv (by simp [replyOf]) (release_step_same _ _ _ _ _ m hop ht
        (Or.inr fun b hb => by rw [hrs] at hb; cases hb))
    | some j =>
      obtain ⟨hj, hsc, hfirst, hdb⟩ := hrs
      obtain ⟨sb, back, hsb, hmut, hview, hback, hrows, hlen⟩ := bindings_view laws hinv
      have hjs : j.val < sb.val.length := by rw [hrows] at hj; simp at hj; omega
      have hget : (rowsOf inst s)[j.val] = sb.val[j.val] := by simp [hrows]
      dsimp only at h
      rw [row_eq s hsb j hjs, bind_ok] at h
      by_cases ha : sb.val[j.val].address = r.header.ciaddr
      swap
      · have hne : (sb.val[j.val].address != r.header.ciaddr) = true := by simpa using ha
        simp only [hne, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine answers_same hinv (by simp [replyOf]) (release_step_same _ _ _ _ _ m hop ht
          (Or.inr fun b hb => ?_))
        rw [hdb] at hb
        cases hb
        rw [req.ciaddr, hget]
        exact fun he => ha (ip_inj.mp he)
      have hne : (sb.val[j.val].address != r.header.ciaddr) = false := by simpa using ha
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨d, ib⟩, hidx, hd, hib⟩ := ok_of_spec (Slice.index_mut_usize_spec sb j hjs)
      simp only [hmut, hidx, bind_ok, uncurry_apply_pair] at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      subst hd; subst hib
      obtain ⟨hr, hvlen, hK, hother⟩ := release_row (s' := { s with arenas :=
        { s.arenas with bindings := back (sb.set j { sb.val[j.val] with state := .Released }) } })
        hinv hview hback hrows hj hsc hfirst rfl rfl rfl
      have hinv' : Inv inst config { s with arenas :=
          { s.arenas with bindings := back (sb.set j { sb.val[j.val] with state := .Released }) } } :=
        inv_update hinv rfl rfl (Or.inr ⟨j.val, hj, .Released, hr⟩)
          (by rw [hvlen]; exact hinv.blen) rfl hinv.olen (Or.inl rfl) hinv.dlen
      refine ⟨⟨hinv', rfl, (fun h => by cases h), fun _ => step_ok_of_step ?_⟩,
        DhcpServerShouldR.holds_none inst _ _ m iface _ _ _ rfl (fun _ h => h)⟩
      unfold Dhcp.ServerStep
      rw [hop, ht, hms]
      dsimp only
      refine ⟨rfl, fun _ => ⟨rfl, rfl, ?_, hother⟩, fun hn => absurd hself hn⟩
      rw [hdb]
      dsimp only
      have haddr : (bindingOf (rowsOf inst s)[j.val]).addr = m.ciaddr := by
        rw [req.ciaddr, hget]; simp [bindingOf, ha]
      split
      · exact Or.inr hK
      · rename_i hc; exact absurd haddr hc

/-! ## DHCPDECLINE -/

theorem valid_spec (x : server.request.Address) :
    server.request.Address.valid x =
      ok (match x with
        | .Valid a => some a
        | _ => none) := by
  cases x <;> rfl

theorem now_s_spec {M B O D : Type} (inst : server.Memory M B O D) (s : server.Server M B O D) :
    ∃ ns : U64, server.receive.Server.now_s inst s = ok ns ∧ ns.val = nowOf s := by
  obtain ⟨ns, hns, hnsv⟩ := ok_of_spec (U64.div_spec (x := s.now_ms) (y := 1000#u64) (by decide))
  exact ⟨ns, hns, by rw [hnsv]; rfl⟩

/-- The declined rows in use after the declined arena is written back. -/
theorem declinedOf_write {M B O D : Type} {inst : server.Memory M B O D}
    {s' : server.Server M B O D} {sd : Slice server.Declined} {back : Slice server.Declined → D}
    (hback : ∀ t : Slice server.Declined, t.val.length = sd.val.length →
      viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst (back t) = t.val)
    {t : Slice server.Declined} (ht : t.val.length = sd.val.length)
    (h' : s'.arenas.declined = back t) :
    declinedOf inst s' = t.val.take s'.declined_len.val ∧
      (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s'.arenas.declined).length =
        sd.val.length := by
  unfold declinedOf
  rw [h', hback t ht]
  exact ⟨rfl, ht⟩

/-- RFC 2131 section 4.3.3: the server named by option 54 marks the
requested address not available, at the current second, and the client's
binding of that address ends; refused, changing nothing, when the declined
table is full; anything else is silent. -/
theorem decline_contract {M B O D : Type} (inst : server.Memory M B O D) :
    DeclineContract inst := by
  intro config s r m iface out o s' hp hkind h
  obtain ⟨laws, hinv, req, -, -, ⟨k, hk, hkm, hkl⟩, -⟩ := hp
  have hop : m.op = .bootRequest := (msg_kind req).mpr (by rw [hkind]; rfl)
  have ht : m.msgType = some .decline := by rw [req.type, hkind]; rfl
  have hsrv := req.serverId
  have hreq := req.requested
  unfold server.notice.Server.decline at h
  rw [named_spec inst hinv r, bind_ok] at h
  cases hsid : r.server_id with
  | Absent =>
    simp only [hsid, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hsid] at hsrv
    exact answers_same hinv (by simp [replyOf]) (decline_step_same _ _ _ _ _ m hop ht
      (Or.inl fun sid h => by simp [hsrv.2] at h))
  | Invalid =>
    simp only [hsid, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hsid] at hsrv
    exact answers_same hinv (by simp [replyOf]) (decline_step_same _ _ _ _ _ m hop ht
      (Or.inl fun sid h => by simp [hsrv.2] at h))
  | Valid sid =>
    rw [hsid] at hsrv
    have hms : m.serverId = some (ip sid) := hsrv.2
    by_cases hself : selfOf config (ip sid)
    swap
    · have hd : decide (∃ p ∈ config.pools.val, ip p.server_address = ip sid) = false :=
        decide_eq_false hself
      simp only [hsid, hd, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact answers_same hinv (by simp [replyOf]) (decline_step_same _ _ _ _ _ m hop ht
        (Or.inl fun sid' h => by rw [hms] at h; cases h; exact hself))
    have hd : decide (∃ p ∈ config.pools.val, ip p.server_address = ip sid) = true :=
      decide_eq_true hself
    simp only [hsid, hd, ↓reduceIte] at h
    rw [valid_spec, bind_ok] at h
    cases hra : r.requested with
    | Absent =>
      simp only [hra, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hra] at hreq
      exact answers_same hinv (by simp [replyOf]) (decline_step_same _ _ _ _ _ m hop ht
        (Or.inr hreq.2))
    | Invalid =>
      simp only [hra, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hra] at hreq
      exact answers_same hinv (by simp [replyOf]) (decline_step_same _ _ _ _ _ m hop ht
        (Or.inr hreq.2))
    | Valid a =>
      rw [hra] at hreq
      have hmr : m.requestedIp = some (ip a) := hreq.2
      simp only [hra] at h
      obtain ⟨row, hrow, hrs⟩ := client_row_spec laws hinv req iface hk hkm hkl
      obtain ⟨ns, hns, hnsv⟩ := now_s_spec inst s
      obtain ⟨sd, backd, hsdref, hsdmut, hviewd, hbackd⟩ :=
        lawful_view laws.declined s.arenas.declined
      have hdlen : s.declined_len.val ≤ sd.val.length := by
        have := hinv.dlen; rwa [hviewd] at this
      have hdecl : declinedOf inst s = sd.val.take s.declined_len.val := by
        simp only [declinedOf, hviewd]
      obtain ⟨o1, s1, hmark, hs1len, hcase⟩ := mark_declined_spec sd s.declined_len a ns hdlen
      simp only [hrow, hns, hsdmut, hmark, bind_ok, uncurry_apply_pair] at h
      cases o1 with
      | none =>
        -- the declined table is full: refused, nothing the spec sees changes
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        subst hcase
        obtain ⟨hd', hdl'⟩ := declinedOf_write (s' := { s with arenas :=
          { s.arenas with declined := backd s1 } }) hbackd rfl rfl
        have hd'' : declinedOf inst { s with arenas := { s.arenas with declined := backd s1 } } =
            declinedOf inst s := by rw [hd', hdecl]
        refine ⟨⟨inv_update hinv rfl rfl (Or.inl rfl) hinv.blen rfl hinv.olen (Or.inl hd'')
            (by rw [hdl']; exact hdlen), rfl, fun _ => dbOf_congr rfl rfl rfl hd'',
          fun hn => absurd rfl hn⟩,
            DhcpServerShouldR.holds_none inst _ _ m iface _ _ _ rfl (fun _ h => h)⟩
      | some n =>
        obtain ⟨hnl, hm⟩ := hcase
        rw [← hdecl] at hm
        -- the declined arena after the mark, whatever happens to the bindings
        have hdw : ∀ (x : server.Server M B O D), x.arenas.declined = backd s1 →
            x.declined_len = n →
            declinedOf inst x = s1.val.take n.val ∧
            (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst x.arenas.declined).length =
              sd.val.length := by
          intro x hx hxn
          obtain ⟨h1, h2⟩ := declinedOf_write hbackd hs1len hx
          rw [hxn] at h1
          exact ⟨h1, h2⟩
        -- the unavailable addresses and decline times the step makes
        have hdb : ∀ (x : server.Server M B O D), declinedOf inst x = s1.val.take n.val →
            (∀ y, (dbOf inst x).unavailable y ↔
              ((dbOf inst s).unavailable y ∨ m.requestedIp = some y)) ∧
            (∀ y, (dbOf inst x).declinedAt y =
              if m.requestedIp = some y then some (nowOf s) else (dbOf inst s).declinedAt y) := by
          intro x hx
          rw [dbOf_unavailable, dbOf_unavailable, dbOf_declinedAt, dbOf_declinedAt, hx, hmr]
          refine ⟨fun y => ?_, fun y => ?_⟩
          · rw [marked_unavailable hm y]; simp
          · rw [marked_declinedAt hm y, ← hnsv]; simp
        cases row with
        | none =>
          simp only [Result.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hd', hdl'⟩ := hdw { s with declined_len := n, arenas :=
            { s.arenas with declined := backd s1 } } rfl rfl
          obtain ⟨hun, hat⟩ := hdb _ hd'
          refine ⟨⟨inv_update hinv rfl rfl (Or.inl rfl) hinv.blen rfl hinv.olen
              (Or.inr ⟨a, ns, by rw [hnsv], hd' ▸ hm⟩) (by rw [hdl']; exact hnl), rfl, (fun h => by cases h),
            fun _ => step_ok_of_step ?_⟩,
              DhcpServerShouldR.holds_none inst _ _ m iface _ _ _ rfl (fun _ h => h)⟩
          unfold Dhcp.ServerStep
          rw [hop, ht, hms]
          dsimp only
          refine ⟨rfl, fun _ => ⟨hun, hat, ?_, fun _ _ => rfl⟩, fun hn => absurd hself hn⟩
          rw [hrs]
          exact hrs
        | some j =>
          obtain ⟨hj, hsc, hfirst, hdbj⟩ := hrs
          obtain ⟨sb, back, hsb, hmut, hview, hback, hrows, hlen⟩ := bindings_view laws hinv
          have hjs : j.val < sb.val.length := by rw [hrows] at hj; simp at hj; omega
          have hget : (rowsOf inst s)[j.val] = sb.val[j.val] := by simp [hrows]
          simp only [row_eq (sb := sb) (j := j) (hj := hjs), hsb, bind_ok] at h
          by_cases ha : sb.val[j.val].address = a
          swap
          · -- the client's binding is of another address: it stays
            simp only [ha, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hd', hdl'⟩ := hdw { s with declined_len := n, arenas :=
              { s.arenas with declined := backd s1 } } rfl rfl
            obtain ⟨hun, hat⟩ := hdb _ hd'
            refine ⟨⟨inv_update hinv rfl rfl (Or.inl rfl) hinv.blen rfl hinv.olen
                (Or.inr ⟨a, ns, by rw [hnsv], hd' ▸ hm⟩) (by rw [hdl']; exact hnl), rfl, (fun h => by cases h),
              fun _ => step_ok_of_step ?_⟩,
                DhcpServerShouldR.holds_none inst _ _ m iface _ _ _ rfl (fun _ h => h)⟩
            unfold Dhcp.ServerStep
            rw [hop, ht, hms]
            dsimp only
            refine ⟨rfl, fun _ => ⟨hun, hat, ?_, fun _ _ => rfl⟩, fun hn => absurd hself hn⟩
            rw [hdbj]
            dsimp only
            have hne : ¬ m.requestedIp = some (bindingOf (rowsOf inst s)[j.val]).addr := by
              rw [hmr, hget]
              simp only [bindingOf, Option.some.injEq, ip_inj]
              exact fun he => ha he.symm
            split
            · rename_i hc; exact absurd hc hne
            · exact hdbj
          -- the client's binding is of the declined address: it is released
          simp only [ha, ↓reduceIte] at h
          obtain ⟨⟨d, ib⟩, hidx, hd, hib⟩ := ok_of_spec (Slice.index_mut_usize_spec sb j hjs)
          simp only [hmut, hidx, bind_ok, uncurry_apply_pair] at h
          simp only [Result.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          subst hd; subst hib
          obtain ⟨hr, hvlen, hK, hother⟩ := release_row (s' := { s with
              declined_len := n
              arenas := { s.arenas with
                bindings := back (sb.set j { sb.val[j.val] with state := .Released })
                declined := backd s1 } })
            hinv hview hback hrows hj hsc hfirst rfl rfl rfl
          obtain ⟨hd', hdl'⟩ := hdw { s with
              declined_len := n
              arenas := { s.arenas with
                bindings := back (sb.set j { sb.val[j.val] with state := .Released })
                declined := backd s1 } } rfl rfl
          obtain ⟨hun, hat⟩ := hdb _ hd'
          refine ⟨⟨inv_update hinv rfl rfl (Or.inr ⟨j.val, hj, .Released, hr⟩)
              (by rw [hvlen]; exact hinv.blen) rfl hinv.olen (Or.inr ⟨a, ns, by rw [hnsv], hd' ▸ hm⟩)
              (by rw [hdl']; exact hnl), rfl, (fun h => by cases h),
            fun _ => step_ok_of_step ?_⟩,
              DhcpServerShouldR.holds_none inst _ _ m iface _ _ _ rfl (fun _ h => h)⟩
          unfold Dhcp.ServerStep
          rw [hop, ht, hms]
          dsimp only
          refine ⟨rfl, fun _ => ⟨hun, hat, ?_, hother⟩, fun hn => absurd hself hn⟩
          rw [hdbj]
          dsimp only
          have hpos : m.requestedIp = some (bindingOf (rowsOf inst s)[j.val]).addr := by
            rw [hmr, hget]
            simp only [bindingOf, Option.some.injEq, ip_inj]
            exact ha.symm
          split
          · exact Or.inr hK
          · rename_i hc; exact absurd hpos hc

end DhcpServerNotice
