import DhcpEngine.Lemmas.Server.MaskR
import DhcpEngine.Effect.Server.Receive.Authority
import DhcpEngine.Effect.Server.Receive.NetOf
import DhcpEngine.Effect.Server.Config.OwnAddress
import DhcpEngine.Effect.Server.Config.PoolOf

/-! # What a sound configuration gives the server

The pool lookups as the spec's `ServerConfig` sees them: `pool_of_spec` (`poolAt`, so
`subnetOf`), `own_address_spec` (`self`), `authority_spec` (`authority`),
and `net_of_spec` (`netOf`); and the subnets of a sound configuration, each named by its number
(`distinct`) and sharing no address (`poolAt_of_on`, `off_subnet`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerStep DhcpServerTableR DhcpServerMaskR DhcpServerReplyCfg
open DhcpServerEffect (on_pool_eq pool_of_ok own_address_eq)

namespace DhcpServerConfigR

/-! ## Pool lookups -/

theorem on_pool_spec (p : server.config.PoolRow) (a : U32) :
    server.config.on_pool p a = ok (decide ((a &&& p.mask) = p.network)) :=
  on_pool_eq p a

theorem on_pool_ip (p : server.config.PoolRow) (a : U32) :
    ((ip a &&& ip p.mask) == ip p.network) = decide ((a &&& p.mask) = p.network) := by
  rw [← ip_and]
  by_cases h : (a &&& p.mask) = p.network
  · simp [h]
  · have : ip (a &&& p.mask) ≠ ip p.network := fun h' => h ((ip_inj _ _).1 h')
    simp [h, this]

theorem pool_of_spec (pools : Slice server.config.PoolRow) (a : U32) :
    ∃ r, server.config.pool_of pools a = ok r ∧
      poolAt pools.val (ip a) = r.bind (fun j => pools.val[j.val]?) ∧
      ∀ j, r = some j → j.val < pools.val.length := by
  obtain ⟨r, hr, hf⟩ := pool_of_ok pools a
  refine ⟨r, hr, ?_, fun j hj => ?_⟩
  · rw [hf.find]
    unfold poolAt
    congr 1
    funext p
    exact on_pool_ip p a
  · subst hj
    exact hf.lt

theorem own_address_spec (pools : Slice server.config.PoolRow) (a : U32) :
    ∃ b, server.config.own_address pools a = ok b ∧
      (b = true ↔ ∃ p ∈ pools.val, ip p.server_address = ip a) := by
  refine ⟨_, own_address_eq pools a, ?_⟩
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨p, hp, he⟩
    exact ⟨p, hp, by rw [he]⟩
  · rintro ⟨p, hp, he⟩
    exact ⟨p, hp, (ip_inj _ _).1 he⟩

theorem authority_spec (c : server.config.Config) (a : U32) :
    ∃ b, server.receive.authority c a = ok b ∧ (b = true ↔ (specCfg c).authority (ip a)) := by
  obtain ⟨r, hr, hat, hlt⟩ := pool_of_spec c.pools a
  have eff := DhcpServerRecv.authority_effect c a
  cases r with
  | none =>
    refine ⟨false, (eff _).2 (.no_pool hr), ?_⟩
    simp only [Option.bind_none] at hat
    simp only [specCfg, hat, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro p hp
    cases hp
  | some j =>
    have hj := hlt j rfl
    simp only [Option.bind_some] at hat
    have hidx := index_of c.pools j _ (List.getElem?_eq_getElem hj)
    rw [List.getElem?_eq_getElem hj] at hat
    cases ha : c.pools.val[j.val].authority with
    | Extends =>
      refine ⟨true, (eff _).2 (.extends_ hr hidx ha), ?_⟩
      simp only [specCfg, true_iff]
      exact ⟨_, hat, ha⟩
    | Defers =>
      refine ⟨false, (eff _).2 (.defers hr hidx ha), ?_⟩
      simp only [specCfg, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro p hp hpa
      rw [hat] at hp
      cases hp
      rw [ha] at hpa
      cases hpa

theorem net_of_spec (r : server.request.Request) (m : Dhcp.Message) (iface : U32)
    {j : List U8} (hr : ReqOf r m j) (hk : r.kind = .Request) :
    ∃ n, server.receive.net_of r iface = ok n ∧ ip n = Dhcp.netOf m (ip iface) := by
  have htype : m.msgType = some .request := by rw [hr.type, hk]; rfl
  have hinf : (m.msgType == some Dhcp.MessageType.inform) = false := by rw [htype]; rfl
  have eff := DhcpServerRecv.net_of_effect r iface
  have hni : ¬ (r.kind = .Inform ∧ r.header.ciaddr ≠ 0#u32) := fun h => by
    rw [hk] at h
    cases h.1
  unfold Dhcp.netOf
  rw [hinf, Bool.false_and]
  simp only [Bool.false_eq_true, ↓reduceIte, hr.giaddr, hr.ciaddr, ne_eq, ip_eq_zero]
  by_cases hg : r.header.giaddr = 0#u32
  · by_cases hc : r.header.ciaddr = 0#u32
    · exact ⟨_, (eff _).2 (.direct hg hc), by simp [hg, hc]⟩
    · exact ⟨_, (eff _).2 (.renewing hni hg hc), by simp [hg, hc]⟩
  · exact ⟨_, (eff _).2 (.relayed hni hg), by simp [hg]⟩

/-! ## Subnets -/

/-- A pool row is named by its subnet number. -/
theorem distinct {c : server.config.Config} (h : CfgOk c) : Distinct c.pools.val := by
  intro i j p q hp hq hpq
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hp
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hq
  exact h.network_inj hi hj hpq

/-- An address of pool `p`'s subnet is in no other pool's: the spec's
`poolAt` finds `p`. -/
theorem poolAt_of_on (c : server.config.Config) (hf : CfgOk c) (pool : Usize)
    (p : server.config.PoolRow) (hpp : c.pools.val[pool.val]? = some p) (a : U32)
    (hon : (a &&& p.mask) = p.network) : poolAt c.pools.val (ip a) = some p := by
  unfold poolAt
  apply find_eq_of _ _ pool.val p hpp (by simp only [on_pool_ip, hon, decide_true])
  intro i q hi hq
  simp only [on_pool_ip, decide_eq_false_iff_not]
  intro hne
  obtain ⟨hil, rfl⟩ := List.getElem?_eq_some_iff.1 hq
  obtain ⟨hpl, rfl⟩ := List.getElem?_eq_some_iff.1 hpp
  exact Nat.ne_of_lt hi (on_one_pool hf hil hpl hne hon)

/-- `onSubnet net a` for an address of the pool `net` is on. -/
theorem on_subnet_of (c : server.config.Config) (hf : CfgOk c) (pool : Usize)
    (p : server.config.PoolRow) (hpp : c.pools.val[pool.val]? = some p) (net : Dhcp.IPv4)
    (hnet : poolAt c.pools.val net = some p) (a : U32) (hon : (a &&& p.mask) = p.network) :
    (specCfg c).onSubnet net (ip a) := by
  unfold Dhcp.ServerConfig.onSubnet
  simp only [specCfg, subnetOf, hnet, poolAt_of_on c hf pool p hpp a hon]

/-- An address off the subnet of the pool `net` is on is not `onSubnet`. -/
theorem off_subnet (c : server.config.Config) (hf : CfgOk c) (pool : Usize)
    (p : server.config.PoolRow) (hpp : c.pools.val[pool.val]? = some p) (net : Dhcp.IPv4)
    (hnet : poolAt c.pools.val net = some p) (a : U32) (hoff : ¬ (a &&& p.mask) = p.network) :
    ¬ (specCfg c).onSubnet net (ip a) := by
  unfold Dhcp.ServerConfig.onSubnet
  simp only [specCfg, subnetOf, hnet]
  intro heq
  cases hq : poolAt c.pools.val (ip a) with
  | none =>
    rw [hq] at heq
    simp only at heq
    have ha : p.network = a := (ip_inj _ _).1 heq
    apply hoff
    rw [← ha]
    exact (hf.pools p (List.mem_of_getElem? hpp)).network
  | some q =>
    rw [hq] at heq
    simp only at heq
    have hqn : p.network = q.network := (ip_inj _ _).1 heq
    unfold poolAt at hq
    rw [List.find?_eq_some_iff_getElem] at hq
    obtain ⟨hpq, j, hj, ⟨hjq, _⟩⟩ := hq
    rw [on_pool_ip, decide_eq_true_eq] at hpq
    have := distinct hf pool.val j p q hpp (by rw [List.getElem?_eq_getElem hj, hjq]) hqn
    subst this
    rw [List.getElem?_eq_getElem hj, hjq] at hpp
    cases hpp
    exact hoff hpq

/-- The spec's binding key of a request on the pool `net` is on. -/
theorem key_of_pool (c : server.config.Config) (pool : Usize) (p : server.config.PoolRow)
    (hpp : c.pools.val[pool.val]? = some p) (m : Dhcp.Message) (rx : Dhcp.IPv4)
    (hnet : poolAt c.pools.val (Dhcp.netOf m rx) = some p) (key : server.Key)
    (hk : keyOf key = m.key) :
    (specCfg c).key m rx = scopedOf c.pools.val pool key := by
  simp only [Dhcp.ServerConfig.key, specCfg, subnetOf, hnet, scopedOf, networkOf, hpp,
    Option.map_some, Option.getD_some, hk]

end DhcpServerConfigR
