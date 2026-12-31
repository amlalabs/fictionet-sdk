import DhcpEngine.Effect.Server.State.BuildIn
import DhcpEngine.Top.Server.Statement
import DhcpEngine.Lemmas.Server.Pools
import DhcpEngine.Lemmas.Server.Setup.Rows
import DhcpEngine.Effect.Server.Setup.Codes
import DhcpEngine.Effect.Server.Setup.Layout
import DhcpEngine.Effect.Server.Setup.Pool
import DhcpEngine.Effect.Server.Setup.Rules

/-! # The spec's reading of the settings and of what the server keeps of them

The top statements read the settings that the program gave (`srvCfg`, `srvSelf`, `srvDb` of
`DhcpEngine.Top.Server.Statement`), the proofs the configuration the server runs on (`specCfg`,
`selfOf`, `dbOf`). They are the same when the configuration has the lists and the rules of the
settings (`KeptRows`, `RulesOf`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView DhcpServerSetup
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpEngineRfc

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}
variable {s : server.setup.Settings} {c : server.config.Config}

/-! ## A row -/

theorem mask_of {p : server.setup.Pool} {r : server.config.PoolRow} (row : RowOf p r) :
    ip r.mask = srvMask p := by
  rw [ip, row.mask]

theorem subnet_of {p : server.setup.Pool} {r : server.config.PoolRow} (row : RowOf p r) :
    ip r.network = srvSubnet p := by
  obtain ⟨octets, address, network⟩ := row.network
  rw [network, DhcpServerTable.ip_and, mask_of row, address]
  rfl

theorem holds_of {p : server.setup.Pool} {r : server.config.PoolRow} (row : RowOf p r)
    (a : Dhcp.IPv4) : (((a) &&& srvMask p) == srvSubnet p) = ((a &&& ip r.mask) == ip r.network) :=
      by
  rw [mask_of row, subnet_of row]

theorem leases_of {p : server.setup.Pool} {r : server.config.PoolRow} (row : RowOf p r)
    (a : Dhcp.IPv4) : srvLeases p a ↔ leasedBy r a := by
  rw [leasedBy, row.first, row.last]
  rfl

theorem server_of {p : server.setup.Pool} {r : server.config.PoolRow} (row : RowOf p r) :
    srvAddr p.server_address = ip r.server_address := by
  rw [row.server]
  rfl

theorem octets_of {values : Slice U8} {x : List U8} {sp : server.config.Span}
    (kept : Kept values x sp) : srvOcts x = spanOf values.val sp :=
  congrArg octs kept.octets.symm

theorem client_of {values : Slice U8} {k : server.setup.ClientKey} {r : server.config.KeySpan} :
    KeyKept values k r → srvClient k = keySpanOf values.val r := by
  intro kept
  rcases k with x | ⟨_⟩ | ⟨_, _⟩
  · obtain ⟨kind, octets⟩ := kept
    simp only [keySpanOf, kind, ← octets_of octets]
  · obtain ⟨kind, htype, octets⟩ := kept
    simp only [keySpanOf, kind, htype, ← octets_of octets]
    rfl
  · obtain ⟨kind, htype, octets⟩ := kept
    simp only [keySpanOf, kind, htype, ← octets_of octets]
    rfl

theorem lease_of {t : Option setup.TimeSpan} {d : Duration} :
    DhcpEffect.Lasts t d → durOf d = srvLease t := by
  intro told
  cases t <;> cases d
  · exact told.elim
  · rfl
  · exact congrArg Dhcp.Duration.seconds told.1
  · exact told.elim

/-! ## The lists -/

theorem pools_of (rows : KeptRows s c) : List.Forall₂ RowOf s.pools.val c.pools.val :=
  rows.pools.imp fun _ _ run => row_ok run

theorem networkOf_eq (rows : KeptRows s c) (i : Usize) :
    networkOf c.pools.val i = srvNetworkOf s.pools.val i :=
  (rel_map (rows_at (pools_of rows) i.val) fun _ _ row => (subnet_of row).symm).symm

theorem poolAt_rel (rows : KeptRows s c) (a : Dhcp.IPv4) :
    Option.Rel RowOf (srvPoolAt s.pools.val a) (poolAt c.pools.val a) :=
  rows_find (pools_of rows) fun _ _ row => holds_of row a

theorem subnet_rel (rows : KeptRows s c) (n : Dhcp.IPv4) :
    Option.Rel RowOf (s.pools.val.find? fun p : server.setup.Pool => srvSubnet p == n)
      (c.pools.val.find? fun p => ip p.network == n) :=
  rows_find (pools_of rows) fun _ _ row => by rw [subnet_of row]

theorem selfOf_eq (rows : KeptRows s c) : selfOf c = srvSelf s := by
  funext a
  exact propext (rows_exists (pools_of rows) fun _ _ row => by rw [server_of row]).symm

theorem outside_eq (rows : KeptRows s c) (a : Dhcp.IPv4) :
    outside c.pools.val a = srvOutside s.pools.val a := by
  refine congrArg not (rows_any (pools_of rows) fun _ _ row => ?_).symm
  exact decide_eq_decide.2 (leases_of row a)

/-- The spec's configuration. -/
theorem specCfg_eq (rows : KeptRows s c) (rules : RulesOf s c.rules) : specCfg c = srvCfg s := by
  have net : networkOf c.pools.val = fun i : Usize => srvNetworkOf s.pools.val i :=
    funext (networkOf_eq rows)
  have explicit : (specCfg c).explicit = (srvCfg s).explicit := funext fun code =>
    (rel_map (rows_find rows.explicit fun p r row => by rw [row.code]; rfl) fun p r row =>
      octets_of row.value).symm
  have recognizes : (specCfg c).recognizesHostParameter = (srvCfg s).recognizesHostParameter :=
    funext (codes_ok rules.recognized)
  have host : (specCfg c).hostContext = (srvCfg s).hostContext := congrArg ctxOf rules.host
  have perClient : (specCfg c).perClient = (srvCfg s).perClient := by
    funext k code
    rcases k with _ | _ | ⟨n, key⟩
    · rfl
    · rfl
    · exact (rel_map (rows_find rows.clients fun p r row => by
        rw [networkOf_eq rows, row.pool, client_of row.key, row.code]; rfl) fun p r row =>
        octets_of row.value).symm
  have perClass : (specCfg c).perClass = (srvCfg s).perClass := by
    funext cls code
    exact (rel_map (rows_find rows.classes fun p r row => by
      rw [octets_of row.class_, row.code]; rfl) fun p r row => octets_of row.value).symm
  have perSubnet : (specCfg c).perSubnet = (srvCfg s).perSubnet := by
    funext n code
    refine congrArg₂ (fun a b : Option Dhcp.Bytes => a <|> if code == 1 then b else none) ?_ ?_
    · exact (rel_map (rows_find rows.subnets fun p r row => by
        rw [networkOf_eq rows, row.pool, row.code]; rfl) fun p r row => octets_of row.value).symm
    · exact (rel_map (subnet_rel rows n) fun p r row => by rw [mask_of row]).symm
  have pool : (specCfg c).pool = (srvCfg s).pool := by
    funext n a
    exact propext (rows_exists (pools_of rows) fun p r row => by
      rw [subnet_of row, leases_of row a]).symm
  have subnetOf_ : (specCfg c).subnetOf = (srvCfg s).subnetOf := by
    funext a
    have rel := poolAt_rel rows a
    simp only [specCfg, subnetOf]
    generalize srvPoolAt s.pools.val a = p, poolAt c.pools.val a = r at rel ⊢
    cases rel with
    | none => rfl
    | some row => exact subnet_of row
  have subnetMask : (specCfg c).subnetMask = (srvCfg s).subnetMask := by
    funext n
    have rel := subnet_rel rows n
    simp only [specCfg]
    generalize s.pools.val.find? _ = p, c.pools.val.find? _ = r at rel ⊢
    cases rel with
    | none => rfl
    | some row => exact mask_of row
  have reachable : (specCfg c).reachable = (srvCfg s).reachable := by
    funext n a
    exact propext (rows_exists (pools_of rows) fun p r row => by
      rw [subnet_of row, server_of row]).symm
  have understands : (specCfg c).understandsClass = (srvCfg s).understandsClass := by
    funext cls
    exact (rows_any rows.classes fun p r row => by rw [octets_of row.class_]).symm
  have unicast : (specCfg c).canUnicast = (srvCfg s).canUnicast := by
    simp only [specCfg, rules.unicasts]
  have default_ : (specCfg c).defaultLease = (srvCfg s).defaultLease := lease_of rules.default_lease
  have authority : (specCfg c).authority = (srvCfg s).authority := by
    funext a
    have rel := poolAt_rel rows a
    simp only [specCfg]
    generalize srvPoolAt s.pools.val a = p, poolAt c.pools.val a = r at rel ⊢
    cases rel with
    | none => simp
    | some row => simp [row.authority]
  have probation : (specCfg c).declineProbation = (srvCfg s).declineProbation := rules.probation
  rw [Dhcp.ServerConfig.mk.injEq]
  exact ⟨explicit, recognizes, host, perClient, perClass, perSubnet, pool, subnetOf_, subnetMask,
    reachable, understands, rfl, unicast, default_, authority, probation⟩

/-- The spec's database. -/
theorem dbOf_eq (rows : KeptRows s c) (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (x : server.Server M B O D Pl J Po Va Pa Cl Cs Su) :
    dbOf inst x.state c = srvDb inst s.pools.val x := by
  have net : networkOf c.pools.val = fun i : Usize => srvNetworkOf s.pools.val i :=
    funext (networkOf_eq rows)
  simp only [dbOf, scopedOf, net]
  rfl

/-- The laws of the statements, as the lemmas name them. -/
theorem laws_of {M B O D Pl J Po Va Pa Cl Cs Su : Type}
    {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su} (lawful : srvLawful inst) :
    DhcpServerBuild.MemoryLaws inst := by
  obtain ⟨bindings, offers, declined, places, joined, pools, values, parameters, clients, classes,
    subnets⟩ := lawful
  exact {
    bindings, offers, declined, places, joined, pools, values, parameters, clients, classes,
    subnets }

end DhcpEngineRfc
