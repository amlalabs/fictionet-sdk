import DhcpEngineServerShouldR
import DhcpEngineServerTable
import DhcpEngineServerCount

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
`cfg.key m rx` (`client_row_spec`); a client identifier longer than a key
keeps is no row's (`binding_none_long`).

A DHCPDECLINE of an address no pool leases is refused, changing nothing,
when the rows for such addresses are all in use (`MsgRefusal`); every other
DHCPDECLINE naming this server finds a row to mark (`room_inside`,
`room_outside`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep DhcpServerTable

namespace DhcpServerNotice

/-! ## The request -/

theorem named_spec {M B O D J : Type} (inst : server.Memory M B O D J) {config : server.config.Config}
    {s : server.Server M B O D J} (hinv : Inv inst config s) (r : server.request.Request) :
    server.notice.Server.named inst s r =
      ok (match r.server_id with
        | .Valid sid => decide (∃ p ∈ config.pools.val, ip p.server_address = ip sid)
        | _ => false) := by
  unfold server.notice.Server.named
  cases h : r.server_id <;> simp [own_address_self, hinv.cfg]

theorem net_of_spec {r : server.request.Request} {m : Dhcp.Message} {j : List U8}
    (req : ReqOf r m j) (iface : U32) :
    ∃ x, server.receive.net_of r iface = ok x ∧ ip x = Dhcp.netOf m (ip iface) := by
  unfold server.receive.net_of Dhcp.netOf
  rw [req.type, req.ciaddr, req.giaddr]
  by_cases hc : r.header.ciaddr = 0#u32 <;> by_cases hg : r.header.giaddr = 0#u32 <;>
    cases hk : r.kind <;> simp [hc, hg, ip_eq_zero, DhcpDecode.typeOf]

/-- The scoped key of the request's client, as the spec reads it. -/
theorem key_scoped (config : server.config.Config) (m : Dhcp.Message) (rx : Dhcp.IPv4) :
    (specCfg config).key m rx = .scoped (subnetOf config.pools.val (Dhcp.netOf m rx)) m.key := rfl

/-- No binding row holds a client identifier longer than a key keeps. -/
theorem binding_none_long {M B O D J : Type} {inst : server.Memory M B O D J}
    {config : server.config.Config} {s : server.Server M B O D J} (hinv : Inv inst config s)
    (net : Dhcp.IPv4) (y : Dhcp.Bytes) (hy : 255 < y.length) :
    (dbOf inst s).binding (.scoped net (.clientId y)) = none := by
  rw [dbOf_binding, hinv.cfg]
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
theorem client_row_spec {M B O D J : Type} {inst : server.Memory M B O D J}
    {config : server.config.Config} {s : server.Server M B O D J} (laws : Laws inst)
    (hinv : Inv inst config s) {r : server.request.Request} {m : Dhcp.Message}
    (req : ReqOf r m (joinedOf inst s)) (hkf : KeyFacts r m (joinedOf inst s)) (iface : U32) :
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
  rw [key_scoped, ← hxn]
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
    have hkmax : server.KEY_BYTES_MAX = 255#usize := by
      unfold server.KEY_BYTES_MAX; rfl
    rw [hkmax]
    by_cases hlong : r.client_id.length > 255#usize
    · have hl : 255 < r.client_id.length.val := hlong
      simp only [hlong, ↓reduceIte]
      refine ⟨none, rfl, ?_⟩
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
    · simp only [hlong, ↓reduceIte]
      obtain ⟨jsl, back, hjsl, -, -⟩ := laws.joined s.arenas.joined
      have hjv : jsl.val = joinedOf inst s := (joinedOf_of hjsl).symm
      obtain ⟨k, hk, hkm, hkl⟩ := hkf jsl hjv (by have : ¬ 255 < r.client_id.length.val := hlong; omega)
      rw [hjsl, bind_ok, hk, bind_ok, ← hkm]
      obtain ⟨sb, back, hsb, -, -, -⟩ := lawful_view laws.bindings s.arenas.bindings
      obtain ⟨o', ho', hdb⟩ := binding_for_db hinv hsb hp k hkl
      simp only [hsb, ho', bind_ok]
      exact ⟨o', rfl, hdb⟩

/-! ## Steps that change nothing -/

/-- The message types the methods are called on. -/
theorem msg_kind {r : server.request.Request} {m : Dhcp.Message} {j : List U8}
    (req : ReqOf r m j) :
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
theorem answers_same {M B O D J : Type} {inst : server.Memory M B O D J}
    {config : server.config.Config} {s : server.Server M B O D J} {m : Dhcp.Message} {iface : U32}
    {o : server.Outcome} {out : Slice U8} (hinv : Inv inst config s) (hno : o ≠ .Refused)
    (ho : replyOf m o out = none)
    (hstep : Dhcp.ServerStep (selfOf config) (specCfg config) (nowOf s) (ip iface) (dbOf inst s) m
      none (dbOf inst s)) :
    Answers inst config s m iface o s out ∧ Holds inst config s m iface o s out :=
  ⟨⟨hinv, rfl, fun h => absurd h hno, fun _ => by rw [ho]; exact step_ok_of_step hstep⟩,
    DhcpServerShouldR.holds_none inst config s m iface o s out ho (fun _ h => h)⟩

/-- `row` reads row `j` of the bindings arena. -/
theorem row_eq {M B O D J : Type} {inst : server.Memory M B O D J} {sb : Slice server.Binding}
    (x : server.Server M B O D J)
    (hx : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_BindingsSliceBindingInst
      x.arenas.bindings = ok sb)
    (j : Usize) (hj : j.val < sb.val.length) :
    server.receive.Server.row inst x j = ok sb.val[j.val] := by
  unfold server.receive.Server.row
  rw [hx, bind_ok, index_ok sb j hj]

/-- The bindings arena of a state the invariant holds in. -/
theorem bindings_view {M B O D J : Type} {inst : server.Memory M B O D J}
    {config : server.config.Config} {s : server.Server M B O D J} (laws : Laws inst)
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
theorem release_row {M B O D J : Type} {inst : server.Memory M B O D J}
    {config : server.config.Config} {s s' : server.Server M B O D J}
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
theorem release_contract {M B O D J : Type} (inst : server.Memory M B O D J) :
    ReleaseContract inst := by
  intro config s r m iface out o s' hp hkind h
  obtain ⟨laws, hinv, req, -, hkf, -⟩ := hp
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
    exact answers_same hinv (fun h => by cases h) (by simp [replyOf]) (release_step_same _ _ _ _ _ m hop ht
      (Or.inl fun sid h => by simp [hsrv.2] at h))
  | Invalid =>
    simp only [hsid, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hsid] at hsrv
    exact answers_same hinv (fun h => by cases h) (by simp [replyOf]) (release_step_same _ _ _ _ _ m hop ht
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
      exact answers_same hinv (fun h => by cases h) (by simp [replyOf]) (release_step_same _ _ _ _ _ m hop ht
        (Or.inl fun sid' h => by rw [hms] at h; cases h; exact hself))
    have hd : decide (∃ p ∈ config.pools.val, ip p.server_address = ip sid) = true :=
      decide_eq_true hself
    simp only [hsid, hd, ↓reduceIte] at h
    obtain ⟨row, hrow, hrs⟩ := client_row_spec laws hinv req hkf iface
    rw [hrow, bind_ok] at h
    cases row with
    | none =>
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact answers_same hinv (fun h => by cases h) (by simp [replyOf]) (release_step_same _ _ _ _ _ m hop ht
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
        refine answers_same hinv (fun h => by cases h) (by simp [replyOf]) (release_step_same _ _ _ _ _ m hop ht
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
          (by rw [hvlen]; exact hinv.blen) rfl hinv.olen (Or.inl rfl) hinv.dlen rfl rfl rfl
          hinv.outsideRows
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

theorem now_s_spec {M B O D J : Type} (inst : server.Memory M B O D J) (s : server.Server M B O D J) :
    ∃ ns : U64, server.receive.Server.now_s inst s = ok ns ∧ ns.val = nowOf s := by
  obtain ⟨ns, hns, hnsv⟩ := ok_of_spec (U64.div_spec (x := s.now_ms) (y := 1000#u64) (by decide))
  exact ⟨ns, hns, by rw [hnsv]; rfl⟩

/-- The declined rows in use after the declined arena is written back. -/
theorem declinedOf_write {M B O D J : Type} {inst : server.Memory M B O D J}
    {s' : server.Server M B O D J} {sd : Slice server.Declined} {back : Slice server.Declined → D}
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

/-- Marking `a` keeps the rows outside the pools at most `max` when `a` is
inside them, already had a row, or fewer than `max` were. -/
theorem marked_count {old new : List server.Declined} {a : U32} {t : U64}
    (pools : List server.config.Pool) (max : Nat) (hm : Marked old new a t)
    (h : old.countP (fun d => outside pools (ip d.address)) ≤ max)
    (hroom : outside pools (ip a) = false ∨ (∃ d ∈ old, d.address = a) ∨
      old.countP (fun d => outside pools (ip d.address)) < max) :
    new.countP (fun d => outside pools (ip d.address)) ≤ max := by
  rcases hm with ⟨i, hi, -, -, hn⟩ | ⟨hnone, hn⟩
  · have hmap : new.map (fun d => d.address) = old.map (fun d => d.address) := by
      rw [hn, List.map_set]
      have : ({ old[i] with at_s := t } : server.Declined).address =
          (old.map (fun d => d.address))[i]'(by simpa using hi) := by simp
      rw [this, List.set_getElem_self]
    have e : ∀ l : List server.Declined, l.countP (fun d => outside pools (ip d.address)) =
        (l.map (fun d => d.address)).countP (fun x => outside pools (ip x)) := by
      intro l; rw [List.countP_map]; rfl
    rw [e, hmap, ← e]
    exact h
  · rw [hn, List.countP_append]
    rcases hroom with hr | ⟨d, hd, hda⟩ | hr
    · simp [hr]; exact h
    · exact absurd hda (hnone d hd)
    · have : List.countP (fun d => outside pools (ip d.address))
          [({ address := a, at_s := t } : server.Declined)] ≤ 1 := by
        simp only [List.countP_singleton]; split <;> omega
      omega

/-- RFC 2131 section 4.3.3: the server named by option 54 marks the
requested address not available, at the current second, and the client's
binding of that address ends; refused, changing nothing, for an address no
pool leases when the rows for such addresses are all in use; anything else
is silent. -/
theorem decline_contract {M B O D J : Type} (inst : server.Memory M B O D J) :
    DeclineContract inst := by
  intro config s r m iface out o s' hp hkind h
  obtain ⟨laws, hinv, req, -, hkf, -⟩ := hp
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
    exact answers_same hinv (fun h => by cases h) (by simp [replyOf]) (decline_step_same _ _ _ _ _ m hop ht
      (Or.inl fun sid h => by simp [hsrv.2] at h))
  | Invalid =>
    simp only [hsid, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hsid] at hsrv
    exact answers_same hinv (fun h => by cases h) (by simp [replyOf]) (decline_step_same _ _ _ _ _ m hop ht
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
      exact answers_same hinv (fun h => by cases h) (by simp [replyOf]) (decline_step_same _ _ _ _ _ m hop ht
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
      exact answers_same hinv (fun h => by cases h) (by simp [replyOf]) (decline_step_same _ _ _ _ _ m hop ht
        (Or.inr hreq.2))
    | Invalid =>
      simp only [hra, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hra] at hreq
      exact answers_same hinv (fun h => by cases h) (by simp [replyOf]) (decline_step_same _ _ _ _ _ m hop ht
        (Or.inr hreq.2))
    | Valid a =>
      rw [hra] at hreq
      have hmr : m.requestedIp = some (ip a) := hreq.2
      simp only [hra] at h
      obtain ⟨sd, backd, hsdref, hsdmut, hviewd, hbackd⟩ :=
        lawful_view laws.declined s.arenas.declined
      have hdlen : s.declined_len.val ≤ sd.val.length := by
        have := hinv.dlen; rwa [hviewd] at this
      have hdecl : declinedOf inst s = sd.val.take s.declined_len.val := by
        simp only [declinedOf, hviewd]
      obtain ⟨room, hrs, hrfalse, hrtrue⟩ :=
        DhcpServerCount.room_to_decline_spec inst s sd hsdref hdlen a
      rw [hinv.cfg] at hrfalse hrtrue
      rw [hrs, bind_ok] at h
      have harena : s.declined_outside_max.val + poolCount config.pools.val = sd.val.length := by
        have := hinv.outsideMax; rwa [hviewd] at this
      have hout : (sd.val.take s.declined_len.val).countP
          (fun d => outside config.pools.val (ip d.address)) ≤ s.declined_outside_max.val := by
        have := hinv.outsideRows; rwa [hdecl] at this
      cases room
      case false =>
        -- no row for an unmarked address outside every pool: refused,
        -- nothing changes
        simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hoa, hnone, hcnt⟩ := hrfalse rfl
        refine ⟨⟨hinv, rfl, fun _ => ⟨rfl, Or.inr ⟨hop, ht, ⟨ip sid, hms, hself⟩, ip a, hmr,
          hoa, ?_, ?_⟩⟩, fun hn => absurd rfl hn⟩, DhcpServerShouldR.holds_none inst _ _ m iface _ _ _ rfl (fun _ h => h)⟩
        · rw [dbOf_unavailable, hdecl]
          rintro ⟨d, hd, hda⟩
          exact hnone d hd (ip_inj.mp hda)
        · rw [hviewd]
          omega
      have hroom' := hrtrue rfl
      simp only [↓reduceIte] at h
      obtain ⟨row, hrow, hrs⟩ := client_row_spec laws hinv req hkf iface
      obtain ⟨ns, hns, hnsv⟩ := now_s_spec inst s
      obtain ⟨o1, s1, hmark, hs1len, hcase⟩ := mark_declined_spec sd s.declined_len a ns hdlen
      simp only [hrow, hns, hsdmut, hmark, bind_ok, uncurry_apply_pair] at h
      cases o1 with
      | none =>
        -- the table always has a row for it
        exfalso
        obtain ⟨-, hfull, hnone⟩ := hcase
        have hl : (sd.val.take s.declined_len.val).length = sd.val.length := by
          simp; omega
        have hpair : (sd.val.take s.declined_len.val).Pairwise
            (fun a b => a.address ≠ b.address) := by
          have := hinv.declAddrs; rwa [hdecl] at this
        rcases hroom' with hin | ⟨d, hd, hda⟩ | hlt
        · have := DhcpServerCount.room_inside config.pools.val _ _ _ hpair harena hout a hin hnone
          omega
        · exact hnone d hd hda
        · have := DhcpServerCount.room_outside config.pools.val _ _ _ hpair harena hlt
          omega
      | some n =>
        obtain ⟨hnl, hm⟩ := hcase
        rw [← hdecl] at hm
        -- the declined arena after the mark, whatever happens to the bindings
        have hdw : ∀ (x : server.Server M B O D J), x.arenas.declined = backd s1 →
            x.declined_len = n →
            declinedOf inst x = s1.val.take n.val ∧
            (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst x.arenas.declined).length =
              sd.val.length := by
          intro x hx hxn
          obtain ⟨h1, h2⟩ := declinedOf_write hbackd hs1len hx
          rw [hxn] at h1
          exact ⟨h1, h2⟩
        -- the unavailable addresses and decline times the step makes
        have hdb : ∀ (x : server.Server M B O D J), declinedOf inst x = s1.val.take n.val →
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
              (Or.inr ⟨a, ns, by rw [hnsv], hd' ▸ hm⟩) (by rw [hdl']; exact hnl) rfl rfl
                (by rw [hdl', hviewd])
                (by rw [hd']; exact marked_count _ _ hm (hdecl ▸ hout) (hdecl ▸ hroom')), rfl,
                (fun h => by cases h), fun _ => step_ok_of_step ?_⟩,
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
                (Or.inr ⟨a, ns, by rw [hnsv], hd' ▸ hm⟩) (by rw [hdl']; exact hnl) rfl rfl
                (by rw [hdl', hviewd])
                (by rw [hd']; exact marked_count _ _ hm (hdecl ▸ hout) (hdecl ▸ hroom')), rfl,
                (fun h => by cases h), fun _ => step_ok_of_step ?_⟩,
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
              (by rw [hdl']; exact hnl) rfl rfl (by rw [hdl', hviewd])
              (by rw [hd']; exact marked_count _ _ hm (hdecl ▸ hout) (hdecl ▸ hroom')), rfl,
              (fun h => by cases h),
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
