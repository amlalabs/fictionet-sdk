import DhcpEngine.Lemmas.Server.MaskR
import DhcpEngine.Effect.Server.Receive.Authority
import DhcpEngine.Effect.Server.Receive.NetOf
import DhcpEngine.Effect.Server.Config.LeaseSound
import DhcpEngine.Effect.Server.Config.OwnAddress
import DhcpEngine.Effect.Server.Config.PoolOf
import DhcpEngine.Effect.Server.Config.PoolSound
import DhcpEngine.Effect.Server.Config.PoolsSound
import DhcpEngine.Effect.Server.Config.SettingsSound
import DhcpEngine.Effect.Server.Config.Sound

/-! # What a sound configuration gives the server

From `config::sound` (`crates/engines/dhcp/src/server/config.rs`): pools that
share no address, each subnet number under its mask, and leases of at
least a second and below 0xffffffff (`sound_facts`). The pool lookups as
the spec's `ServerConfig` sees them: `pool_of_spec` (`poolAt`, so
`subnetOf`), `own_address_spec` (`self`), `authority_spec` (`authority`),
and `net_of_spec` (`netOf`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerStep DhcpServerTableR DhcpServerMaskR
open DhcpServerEffect (pool_sound_true pools_sound_rows overlap_false lease_sound_eq leaseOk
  settings_sound_true sound_true on_pool_eq overlap_eq pool_of_ok own_address_eq)

namespace DhcpServerConfigR

/-- A lease the configuration may hold: at least a second, below the
0xffffffff that means infinity. -/
def LeaseOk : Duration → Prop
  | .Seconds n => 1 ≤ n.val ∧ n.val < 4294967295
  | .Infinity => True

theorem LeaseOk.ne_zero {d : Duration} (h : LeaseOk d) : d ≠ .Seconds 0#u32 := by
  rintro rfl
  have := h.1
  simp at this

theorem LeaseOk.ne_max {d : Duration} (h : LeaseOk d) : d ≠ .Seconds 4294967295#u32 := by
  rintro rfl
  have := h.2
  simp at this

/-- Pool rows that share no address. -/
def Disjoint (pools : List server.config.Pool) : Prop :=
  ∀ (i j : Nat) (p q : server.config.Pool) (a : U32), pools[i]? = some p → pools[j]? = some q →
    (a &&& p.mask) = p.network → (a &&& q.mask) = q.network → i = j

/-- What `sound` gives. -/
structure SoundFacts (c : server.config.Config) : Prop where
  disjoint : Disjoint c.pools.val
  net : ∀ p ∈ c.pools.val, (p.network &&& p.mask) = p.network
  default : LeaseOk c.default_lease
  maximum : LeaseOk c.maximum_lease

theorem SoundFacts.distinct {c : server.config.Config} (h : SoundFacts c) :
    Distinct c.pools.val := by
  intro i j p q hp hq hpq
  apply h.disjoint i j p q p.network hp hq (h.net p (List.mem_of_getElem? hp))
  rw [hpq]
  exact h.net q (List.mem_of_getElem? hq)

theorem pool_sound_net (p : server.config.Pool) (h : server.config.pool_sound p = ok true) :
    server.config.contiguous p.mask = ok true ∧ (p.network &&& p.mask) = p.network :=
  ⟨((pool_sound_true p).1 h).contiguous, ((pool_sound_true p).1 h).network⟩

theorem overlap_spec (a b : server.config.Pool) :
    server.config.overlap a b = ok (decide ((a.network &&& b.mask) = b.network) ||
      decide ((b.network &&& a.mask) = a.network)) :=
  overlap_eq a b

theorem disjoint_of (pools : Slice server.config.Pool)
    (h : server.config.pools_sound pools = ok true) :
    Disjoint pools.val ∧ ∀ p ∈ pools.val, (p.network &&& p.mask) = p.network := by
  have hpool : ∀ (k : Nat) p, pools.val[k]? = some p →
      server.config.contiguous p.mask = ok true ∧ (p.network &&& p.mask) = p.network := by
    intro k p hp
    obtain ⟨hk, hkp⟩ := List.getElem?_eq_some_iff.1 hp
    subst hkp
    exact pool_sound_net _ (pools_sound_rows h k hk).1
  have hlt : ∀ (i j : Nat) p q (a : U32), i < j → pools.val[i]? = some p → pools.val[j]? = some q →
      (a &&& p.mask) = p.network → (a &&& q.mask) = q.network → False := by
    intro i j p q a hij hp hq hap haq
    obtain ⟨hi, hip⟩ := List.getElem?_eq_some_iff.1 hp
    obtain ⟨hj, hjq⟩ := List.getElem?_eq_some_iff.1 hq
    obtain ⟨h1, h2⟩ := overlap_false ((pools_sound_rows h i hi).2 j hj hij)
    rw [hip, hjq] at h1 h2
    rcases shared_overlap p.network p.mask q.network q.mask a (hpool _ p hp).1 (hpool _ q hq).1
      hap haq with h | h
    · exact h1 h
    · exact h2 h
  refine ⟨?_, ?_⟩
  · intro i j p q a hp hq hap haq
    rcases Nat.lt_trichotomy i j with hij | hij | hij
    · exact (hlt i j p q a hij hp hq hap haq).elim
    · exact hij
    · exact (hlt j i q p a hij hq hp haq hap).elim
  · intro p hp
    obtain ⟨k, hk, hkp⟩ := List.getElem_of_mem hp
    exact (hpool k p (by rw [List.getElem?_eq_getElem hk, hkp])).2

theorem lease_ok_of (d : Duration) (h : server.config.lease_sound d = ok true) : LeaseOk d := by
  rw [lease_sound_eq, ok.injEq] at h
  cases d with
  | Infinity => trivial
  | Seconds n => simpa [leaseOk, LeaseOk] using h

theorem settings_leases (c : server.config.Config) (h : server.config.settings_sound c = ok true) :
    LeaseOk c.default_lease ∧ LeaseOk c.maximum_lease :=
  ⟨lease_ok_of _ ((settings_sound_true c).1 h).defaultLease,
    lease_ok_of _ ((settings_sound_true c).1 h).maximumLease⟩

theorem sound_facts (c : server.config.Config) (h : server.config.sound c = ok true) :
    SoundFacts c := by
  have r := (sound_true c).1 h
  obtain ⟨hd, hn⟩ := disjoint_of c.pools r.pools
  obtain ⟨h1, h2⟩ := settings_leases c r.settings
  exact ⟨hd, hn, h1, h2⟩

/-! ## Pool lookups -/

theorem on_pool_spec (p : server.config.Pool) (a : U32) :
    server.config.on_pool p a = ok (decide ((a &&& p.mask) = p.network)) :=
  on_pool_eq p a

theorem on_pool_ip (p : server.config.Pool) (a : U32) :
    ((ip a &&& ip p.mask) == ip p.network) = decide ((a &&& p.mask) = p.network) := by
  rw [← ip_and]
  by_cases h : (a &&& p.mask) = p.network
  · simp [h]
  · have : ip (a &&& p.mask) ≠ ip p.network := fun h' => h ((ip_inj _ _).1 h')
    simp [h, this]

theorem pool_of_spec (pools : Slice server.config.Pool) (a : U32) :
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

theorem own_address_spec (pools : Slice server.config.Pool) (a : U32) :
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

/-- An address of pool `p`'s subnet is in no other pool's: the spec's
`poolAt` finds `p`. -/
theorem poolAt_of_on (c : server.config.Config) (hf : SoundFacts c) (pool : Usize)
    (p : server.config.Pool) (hpp : c.pools.val[pool.val]? = some p) (a : U32)
    (hon : (a &&& p.mask) = p.network) : poolAt c.pools.val (ip a) = some p := by
  unfold poolAt
  apply find_eq_of _ _ pool.val p hpp (by simp only [on_pool_ip, hon, decide_true])
  intro i q hi hq
  simp only [on_pool_ip, decide_eq_false_iff_not]
  intro hne
  have := hf.disjoint i pool.val q p a hq hpp hne hon
  omega

/-- `onSubnet net a` for an address of the pool `net` is on. -/
theorem on_subnet_of (c : server.config.Config) (hf : SoundFacts c) (pool : Usize)
    (p : server.config.Pool) (hpp : c.pools.val[pool.val]? = some p) (net : Dhcp.IPv4)
    (hnet : poolAt c.pools.val net = some p) (a : U32) (hon : (a &&& p.mask) = p.network) :
    (specCfg c).onSubnet net (ip a) := by
  unfold Dhcp.ServerConfig.onSubnet
  simp only [specCfg, subnetOf, hnet, poolAt_of_on c hf pool p hpp a hon]

/-- An address off the subnet of the pool `net` is on is not `onSubnet`. -/
theorem off_subnet (c : server.config.Config) (hf : SoundFacts c) (pool : Usize)
    (p : server.config.Pool) (hpp : c.pools.val[pool.val]? = some p) (net : Dhcp.IPv4)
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
    exact hf.net p (List.mem_of_getElem? hpp)
  | some q =>
    rw [hq] at heq
    simp only at heq
    have hqn : p.network = q.network := (ip_inj _ _).1 heq
    unfold poolAt at hq
    rw [List.find?_eq_some_iff_getElem] at hq
    obtain ⟨hpq, j, hj, ⟨hjq, _⟩⟩ := hq
    rw [on_pool_ip, decide_eq_true_eq] at hpq
    have := hf.distinct pool.val j p q hpp (by rw [List.getElem?_eq_getElem hj, hjq]) hqn
    subst this
    rw [List.getElem?_eq_getElem hj, hjq] at hpp
    cases hpp
    exact hoff hpq

/-- The spec's binding key of a request on the pool `net` is on. -/
theorem key_of_pool (c : server.config.Config) (pool : Usize) (p : server.config.Pool)
    (hpp : c.pools.val[pool.val]? = some p) (m : Dhcp.Message) (rx : Dhcp.IPv4)
    (hnet : poolAt c.pools.val (Dhcp.netOf m rx) = some p) (key : server.Key)
    (hk : keyOf key = m.key) :
    (specCfg c).key m rx = scopedOf c.pools.val pool key := by
  simp only [Dhcp.ServerConfig.key, specCfg, subnetOf, hnet, scopedOf, networkOf, hpp,
    Option.map_some, Option.getD_some, hk]

end DhcpServerConfigR
