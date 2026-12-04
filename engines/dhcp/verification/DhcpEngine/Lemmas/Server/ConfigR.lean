import DhcpEngine.Lemmas.Server.MaskR

/-! # What a sound configuration gives the server

From `config::sound` (`engines/dhcp/src/server/config.rs`): pools that
share no address, each subnet number under its mask, and leases of at
least a second and below 0xffffffff (`sound_facts`). The pool lookups as
the spec's `ServerConfig` sees them: `pool_of_spec` (`poolAt`, so
`subnetOf`), `own_address_spec` (`self`), `authority_spec` (`authority`),
and `net_of_spec` (`netOf`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerStep DhcpServerTableR DhcpServerMaskR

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
    server.config.contiguous p.mask = ok true ∧ (p.network &&& p.mask) = p.network := by
  unfold server.config.pool_sound at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok.1 h
  split at h
  · rename_i hbt
    rw [hbt] at hb
    simp only [lift, bind_ok] at h
    split at h
    · simp at h
    · rename_i hne
      exact ⟨hb, by simpa only [bne_iff_ne, ne_eq, not_not] using hne⟩
  · simp at h

theorem overlap_spec (a b : server.config.Pool) :
    server.config.overlap a b = ok (decide ((a.network &&& b.mask) = b.network) ||
      decide ((b.network &&& a.mask) = a.network)) := by
  simp [server.config.overlap, lift]

theorem overlaps_later_false (pools : Slice server.config.Pool) (i : Usize) (p : server.config.Pool)
    (hp : pools.val[i.val]? = some p) (h : server.config.overlaps_later pools i = ok false) :
    ∀ j q, i.val < j → pools.val[j]? = some q →
      ¬ ((p.network &&& q.mask) = q.network) ∧ ¬ ((q.network &&& p.mask) = p.network) := by
  have hi : i.val < pools.val.length := (List.getElem?_eq_some_iff.1 hp).1
  unfold server.config.overlaps_later at h
  obtain ⟨j0, hj0, h⟩ := bind_eq_ok.1 h
  obtain ⟨j1, hj1, hv⟩ := succ_of i (Slice.len pools) (by rw [len_eq]; exact hi)
  rw [hj0] at hj1
  simp only [ok.injEq] at hj1
  subst hj1
  obtain ⟨e, he, hno, _⟩ := any_loop
    (fun q => decide ((p.network &&& q.mask) = q.network) ||
      decide ((q.network &&& p.mask) = p.network))
    pools.val (Slice.len pools) (server.config.overlaps_later_loop pools i)
    (by
      intro j hj
      rw [len_eq] at hj
      refine ⟨pools.val[j.val], List.getElem?_eq_getElem hj, ?_⟩
      have hlt : j < Slice.len pools := (UScalar.lt_equiv _ _).2 (by rw [len_eq]; exact hj)
      rw [server.config.overlaps_later_loop]; rw [ite_eq_left hlt]
      simp only [index_of pools i p hp, index_of pools j _ (List.getElem?_eq_getElem hj), bind_ok,
        overlap_spec])
    (by
      intro j hj
      have hnlt : ¬ (j < Slice.len pools) := fun h => by
        have := (UScalar.lt_equiv _ _).1 h
        omega
      rw [server.config.overlaps_later_loop]; rw [ite_eq_right hnlt])
    j0 (by rw [len_eq, hv]; omega)
  rw [he] at h
  simp only [ok.injEq] at h
  subst h
  intro j q hij hq
  have hjl : j < pools.val.length := (List.getElem?_eq_some_iff.1 hq).1
  have := hno rfl j q (by omega) (by rw [len_eq]; exact hjl) hq
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at this
  exact this

theorem pools_sound_loop_true (pools : Slice server.config.Pool) :
    ∀ n (i : Usize), pools.val.length - i.val = n →
      server.config.pools_sound_loop pools i = ok true →
      ∀ (k : Nat) p, i.val ≤ k → pools.val[k]? = some p →
        server.config.pool_sound p = ok true ∧
        ∃ ku : Usize, ku.val = k ∧ server.config.overlaps_later pools ku = ok false := by
  intro n
  induction n with
  | zero =>
    intro i hn _ k p hik hp
    have := (List.getElem?_eq_some_iff.1 hp).1
    omega
  | succ n ih =>
    intro i hn h k p hik hp
    have hil : i.val < pools.val.length := by omega
    have hlt : i < Slice.len pools := (UScalar.lt_equiv _ _).2 (by rw [len_eq]; exact hil)
    rw [server.config.pools_sound_loop] at h; rw [ite_eq_left hlt,
      index_of pools i _ (List.getElem?_eq_getElem hil), bind_ok] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok.1 h
    cases b with
    | false => simp at h
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok.1 h
      cases b1 with
      | true => simp at h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨b2, -, h⟩ := bind_eq_ok.1 h
        cases b2
        case true => simp at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨i1, hi1, hv⟩ := succ_of i (Slice.len pools) hlt
        rw [hi1, bind_ok] at h
        by_cases hki : k = i.val
        · subst hki
          rw [List.getElem?_eq_getElem hil] at hp
          cases hp
          exact ⟨hb, i, rfl, hb1⟩
        · exact ih i1 (by omega) h k p (by omega) hp

theorem disjoint_of (pools : Slice server.config.Pool)
    (h : server.config.pools_sound pools = ok true) :
    Disjoint pools.val ∧ ∀ p ∈ pools.val, (p.network &&& p.mask) = p.network := by
  have hall := pools_sound_loop_true pools _ 0#usize rfl h
  have hpool : ∀ (k : Nat) p, pools.val[k]? = some p →
      server.config.contiguous p.mask = ok true ∧ (p.network &&& p.mask) = p.network :=
    fun k p hp => pool_sound_net p (hall k p (Nat.zero_le _) hp).1
  have hlt : ∀ (i j : Nat) p q (a : U32), i < j → pools.val[i]? = some p → pools.val[j]? = some q →
      (a &&& p.mask) = p.network → (a &&& q.mask) = q.network → False := by
    intro i j p q a hij hp hq hap haq
    obtain ⟨_, ku, hku, hov⟩ := hall i p (Nat.zero_le _) hp
    subst hku
    obtain ⟨h1, h2⟩ := overlaps_later_false pools ku p hp hov j q hij hq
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
  cases d with
  | Infinity => trivial
  | Seconds n =>
    simp only [server.config.lease_sound, ok.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : (1#u32).val = 1 := rfl
    have e2 : (4294967295#u32).val = 4294967295 := rfl
    have := (UScalar.le_equiv _ _).1 h1
    have := (UScalar.lt_equiv _ _).1 h2
    exact ⟨by omega, by omega⟩

theorem settings_leases (c : server.config.Config) (h : server.config.settings_sound c = ok true) :
    LeaseOk c.default_lease ∧ LeaseOk c.maximum_lease := by
  unfold server.config.settings_sound at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok.1 h
  cases b with
  | false => simp at h
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok.1 h
    cases b1 with
    | false => simp at h
    | true => exact ⟨lease_ok_of _ hb, lease_ok_of _ hb1⟩

theorem sound_facts (c : server.config.Config) (h : server.config.sound c = ok true) :
    SoundFacts c := by
  unfold server.config.sound at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok.1 h
  cases b with
  | false => simp at h
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok.1 h
    cases b1 with
    | false => simp at h
    | true =>
      obtain ⟨hd, hn⟩ := disjoint_of c.pools hb
      obtain ⟨h1, h2⟩ := settings_leases c hb1
      exact ⟨hd, hn, h1, h2⟩

/-! ## Pool lookups -/

theorem on_pool_spec (p : server.config.Pool) (a : U32) :
    server.config.on_pool p a = ok (decide ((a &&& p.mask) = p.network)) := by
  simp [server.config.on_pool, lift]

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
  unfold server.config.pool_of
  obtain ⟨r, hr, hfound⟩ := search_loop (fun p => decide ((a &&& p.mask) = p.network)) pools.val
    (Slice.len pools) (server.config.pool_of_loop pools a)
    (by
      intro i hi
      rw [len_eq] at hi
      refine ⟨pools.val[i.val], List.getElem?_eq_getElem hi, ?_⟩
      have hlt : i < Slice.len pools := (UScalar.lt_equiv _ _).2 (by rw [len_eq]; exact hi)
      rw [server.config.pool_of_loop]; rw [ite_eq_left hlt]
      simp only [index_of pools i _ (List.getElem?_eq_getElem hi), bind_ok, on_pool_spec])
    (by
      intro i hi
      have hnlt : ¬ (i < Slice.len pools) := fun h => by
        have := (UScalar.lt_equiv _ _).1 h
        omega
      rw [server.config.pool_of_loop]; rw [ite_eq_right hnlt])
    0#usize (Nat.zero_le _)
  refine ⟨r, hr, ?_, ?_⟩
  · have hf := found_find _ pools.val _ r (le_of_eq (len_eq _)) hfound
    rw [len_eq, List.take_length] at hf
    unfold poolAt
    rw [← hf]
    congr 1
    funext p
    exact on_pool_ip p a
  · intro j hj
    have := (hfound.hit j hj).2.1
    rw [len_eq] at this
    exact this

theorem own_address_spec (pools : Slice server.config.Pool) (a : U32) :
    ∃ b, server.config.own_address pools a = ok b ∧
      (b = true ↔ ∃ p ∈ pools.val, ip p.server_address = ip a) := by
  unfold server.config.own_address
  obtain ⟨b, hb, hno, hyes⟩ := any_loop (fun p => p.server_address == a) pools.val
    (Slice.len pools) (server.config.own_address_loop pools a)
    (by
      intro i hi
      rw [len_eq] at hi
      refine ⟨pools.val[i.val], List.getElem?_eq_getElem hi, ?_⟩
      have hlt : i < Slice.len pools := (UScalar.lt_equiv _ _).2 (by rw [len_eq]; exact hi)
      rw [server.config.own_address_loop]; rw [ite_eq_left hlt]
      simp only [index_of pools i _ (List.getElem?_eq_getElem hi), bind_ok]
      simp)
    (by
      intro i hi
      have hnlt : ¬ (i < Slice.len pools) := fun h => by
        have := (UScalar.lt_equiv _ _).1 h
        omega
      rw [server.config.own_address_loop]; rw [ite_eq_right hnlt])
    0#usize (Nat.zero_le _)
  refine ⟨b, hb, ?_⟩
  constructor
  · intro hbt
    obtain ⟨k, x, _, ⟨_, hx, hpx⟩⟩ := hyes hbt
    refine ⟨x, List.mem_of_getElem? hx, ?_⟩
    simp only [beq_iff_eq] at hpx
    rw [hpx]
  · intro ⟨p, hp, hpa⟩
    cases b with
    | true => rfl
    | false =>
      obtain ⟨k, hk, hkp⟩ := List.getElem_of_mem hp
      have := hno rfl k p (Nat.zero_le _) (by rw [len_eq]; exact hk)
        (by rw [List.getElem?_eq_getElem hk, hkp])
      rw [(ip_inj _ _).1 hpa] at this
      simp at this

theorem authority_spec (c : server.config.Config) (a : U32) :
    ∃ b, server.receive.authority c a = ok b ∧ (b = true ↔ (specCfg c).authority (ip a)) := by
  obtain ⟨r, hr, hat, hlt⟩ := pool_of_spec c.pools a
  unfold server.receive.authority
  rw [hr, bind_ok]
  cases r with
  | none =>
    refine ⟨false, rfl, ?_⟩
    simp only [Option.bind_none] at hat
    simp only [specCfg, hat, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro p hp
    cases hp
  | some j =>
    have hj := hlt j rfl
    simp only [Option.bind_some] at hat
    simp only
    rw [index_of c.pools j _ (List.getElem?_eq_getElem hj), bind_ok]
    rw [List.getElem?_eq_getElem hj] at hat
    cases ha : c.pools.val[j.val].authority with
    | Extends =>
      refine ⟨true, rfl, ?_⟩
      simp only [specCfg, true_iff]
      exact ⟨_, hat, ha⟩
    | Defers =>
      refine ⟨false, rfl, ?_⟩
      simp only [specCfg, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro p hp hpa
      rw [hat] at hp
      cases hp
      rw [ha] at hpa
      cases hpa

theorem net_of_spec (r : server.request.Request) (m : Dhcp.Message) (iface : U32)
    {j : List U8} (hr : ReqOf r m j) (hk : r.kind = .Request) :
    ∃ n, server.receive.net_of r iface = ok n ∧ ip n = Dhcp.netOf m (ip iface) := by
  unfold server.receive.net_of
  rw [hk]
  simp only [bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have htype : m.msgType = some .request := by rw [hr.type, hk]; rfl
  have hinf : (m.msgType == some Dhcp.MessageType.inform) = false := by rw [htype]; rfl
  unfold Dhcp.netOf
  rw [hinf, Bool.false_and]
  simp only [Bool.false_eq_true, ↓reduceIte, hr.giaddr, hr.ciaddr, ne_eq, ip_eq_zero]
  by_cases hg : r.header.giaddr = 0#u32
  · by_cases hc : r.header.ciaddr = 0#u32
    · simp [hg, hc]
    · simp [hg, hc]
  · simp [hg]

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
