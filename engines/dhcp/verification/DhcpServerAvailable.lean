import DhcpServerSteps
import DhcpClientIdentified
import DhcpClientAccept

/-! # The client key, registration, the pool and availability

The first decisions of a received message, for the translated
`engines/dhcp/src/server/receive.rs`, each against its spec function:

* `same_key_spec`, `listed_key_spec`: `ClientKey` equality and
  `List.contains` on the views (`key`);
* `registered_spec`: `registered` (RFC 2131 section 4.2);
* `on_subnet_spec`, `receive_pool_spec`: `onSubnet` and `receivePool`
  (RFC 2131 sections 3.4, 4.3.1 and 4.3.5), the INFORM case by its own
  address and every other message by its interface or relay;
* `available_spec`: `available` (RFC 2131 sections 3.1 and 4.3.1) of the
  state a related server stands for, through the four tests
  `contains`, `bound_elsewhere`, `offered_elsewhere` and
  `checked_elsewhere`. The check test reads each check's stored key, which
  `Related.keys` makes its request's client key. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)
open DhcpClient (w8 w32 octs w32_eq_iff octets_eq_iff same_spec contains_spec)

namespace DhcpServer

/-! ## Keys -/

theorem w8_eq_iff (x y : U8) : w8 x = w8 y ↔ x = y := by
  constructor
  · intro h
    have := congrArg DhcpRead.toW h
    simpa [w8] using this
  · rintro rfl
    rfl

theorem octs_eq_iff (x y : alloc.vec.Vec U8) : octs x = octs y ↔ x.val = y.val := by
  simp only [octs]
  exact octets_eq_iff _ _

/-- `same_key`: the two keys are the same spec key. -/
theorem same_key_spec (a b : server.ClientKey) :
    server.receive.same_key a b = ok (key a == key b) := by
  cases a <;> cases b <;>
    simp [server.receive.same_key, key, same_spec, alloc.vec.Vec.deref] <;>
    (rw [Bool.eq_iff_iff]; simp [octs_eq_iff, w8_eq_iff])

theorem key_beq_comm (a b : DhcpEngineSpec.ClientKey) : (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; rfl
  · have h' : b ≠ a := fun e => h e.symm
    simp [h, h']

/-- The loop of `listed_key` from row `i`. -/
theorem listed_key_loop_spec (l : Slice server.ClientKey) (k : server.ClientKey) :
    ∀ (n : Nat) (found : Bool) (i : Usize), l.val.length - i.val ≤ n → i.val ≤ l.val.length →
      server.receive.listed_key_loop l k found i =
        ok (found || ((l.val.drop i.val).map key).contains (key k)) := by
  have hlen : (Slice.len l).val = l.val.length := by simp
  intro n
  induction n with
  | zero =>
    intro found i hk hle
    have hge : ¬ i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; omega
    rw [server.receive.listed_key_loop]
    simp only [hge, ↓reduceIte]
    have : l.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [this]
  | succ n ih =>
    intro found i hk hle
    by_cases hi : i.val < l.val.length
    · have hlt : i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; exact hi
      obtain ⟨y, hy, hyv⟩ := ok_of_spec (Slice.index_usize_spec l i hi)
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
      have hdrop : l.val.drop i.val = y :: l.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi, ← hyv]
      rw [server.receive.listed_key_loop]
      simp only [hlt, ↓reduceIte, hy, bind_ok, same_key_spec, hi2]
      rw [ih _ i2 (by omega) (by omega), hdrop, hi2', List.map_cons, List.contains_cons,
        Bool.or_assoc]
      rw [key_beq_comm (key y) (key k)]
    · have hge : ¬ i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; omega
      rw [server.receive.listed_key_loop]
      simp only [hge, ↓reduceIte]
      have : l.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [this]

/-- `listed_key`: `List.contains` on the spec keys. -/
theorem listed_key_spec (l : Slice server.ClientKey) (k : server.ClientKey) :
    server.receive.listed_key l k = ok ((l.val.map key).contains (key k)) := by
  unfold server.receive.listed_key
  rw [listed_key_loop_spec l k l.val.length false 0#usize (by simp) (by simp)]
  simp

/-- `registered`: RFC 2131 section 4.2 filtering of the message whose
client key `k` is. -/
theorem registered_spec {OUT : Usize} {cfg : server.ServerConfig}
    {c : DhcpEngineSpec.ServerConfig} (hc : Corresponds OUT cfg c) (k : server.ClientKey)
    (m : DhcpEngineSpec.Message) (hk : key k = DhcpEngineSpec.clientKey m) :
    server.receive.registered cfg k = ok (DhcpEngineSpec.registered c m) := by
  unfold server.receive.registered DhcpEngineSpec.registered
  rw [hc.registeredClients, ← hk]
  cases cfg.registered_clients <;> simp [listed_key_spec, alloc.vec.Vec.deref]

/-! ## Pools -/

theorem w32_and (x y : U32) : w32 (x &&& y) = w32 x &&& w32 y := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, DhcpClient.w32_toNat, DhcpClient.w32_toNat, DhcpClient.w32_toNat,
    UScalar.val_and]

theorem w32_zero_iff (x : U32) : (w32 x == 0) = decide (x = 0#u32) := by
  rw [← DhcpClient.w32_zero]
  by_cases h : x = 0#u32
  · subst h; simp
  · have : w32 x ≠ w32 0#u32 := fun e => h ((w32_eq_iff _ _).mp e)
    simp [h, this]

/-- `on_subnet` is `onSubnet` (RFC 2131 section 4.3.1). -/
theorem on_subnet_spec (p : server.Pool) (a : U32) :
    server.receive.on_subnet p a = ok (DhcpEngineSpec.onSubnet (pool p) (w32 a)) := by
  unfold server.receive.on_subnet DhcpEngineSpec.onSubnet
  simp only [lift, bind_ok, pool, ← w32_and, ok.injEq]
  by_cases h : (a &&& p.mask) = (p.network &&& p.mask)
  · rw [h]; simp
  · have : w32 (a &&& p.mask) ≠ w32 (p.network &&& p.mask) := fun e => h ((w32_eq_iff _ _).mp e)
    simp [h, this]

/-- The loop of `subnet_pool` from row `i`: the first pool on from `i`
whose subnet holds `a`, numbered from `i`. -/
theorem subnet_pool_loop_spec (l : Slice server.Pool) (a : U32) :
    ∀ (n : Nat) (i : Usize), l.val.length - i.val ≤ n → i.val ≤ l.val.length →
      ∃ res, server.receive.subnet_pool_loop l a i = ok res ∧
        res.map (·.val) = ((((l.val.drop i.val).map pool).zipIdx i.val).find?
          (fun e => DhcpEngineSpec.onSubnet e.1 (w32 a))).map (·.2) := by
  have hlen : (Slice.len l).val = l.val.length := by simp
  intro n
  induction n with
  | zero =>
    intro i hk hle
    have hge : ¬ i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; omega
    refine ⟨none, ?_, ?_⟩
    · rw [server.receive.subnet_pool_loop]; simp only [hge, ↓reduceIte]
    · have : l.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [this]
  | succ n ih =>
    intro i hk hle
    by_cases hi : i.val < l.val.length
    · have hlt : i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; exact hi
      obtain ⟨y, hy, hyv⟩ := ok_of_spec (Slice.index_usize_spec l i hi)
      have hdrop : l.val.drop i.val = y :: l.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi, ← hyv]
      by_cases hs : DhcpEngineSpec.onSubnet (pool y) (w32 a) = true
      · refine ⟨some i, ?_, ?_⟩
        · rw [server.receive.subnet_pool_loop]
          simp only [hlt, ↓reduceIte, hy, bind_ok, on_subnet_spec, hs]
        · rw [hdrop, List.map_cons, List.zipIdx_cons, List.find?_cons]
          simp [hs]
      · obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
          (by scalar_tac))
        have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
        obtain ⟨res, hres, hv⟩ := ih i2 (by omega) (by omega)
        refine ⟨res, ?_, ?_⟩
        · rw [server.receive.subnet_pool_loop]
          have hs' : DhcpEngineSpec.onSubnet (pool y) (w32 a) = false := by simpa using hs
          simp only [hlt, ↓reduceIte, hy, bind_ok, on_subnet_spec, hs', Bool.false_eq_true, hi2]
          exact hres
        · rw [hv, hdrop, List.map_cons, List.zipIdx_cons, List.find?_cons, hi2']
          simp [hs]
    · have hge : ¬ i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; omega
      refine ⟨none, ?_, ?_⟩
      · rw [server.receive.subnet_pool_loop]; simp only [hge, ↓reduceIte]
      · have : l.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
        simp [this]

/-- The loop of `pool_of` from row `i`: the pool of the first row on from
`i` naming `a`. -/
theorem pool_of_loop_spec (l : Slice (U32 × Usize)) (a : U32) :
    ∀ (n : Nat) (i : Usize), l.val.length - i.val ≤ n → i.val ≤ l.val.length →
      ∃ res, server.receive.pool_of_loop l a i = ok res ∧
        res.map (·.val) = (((l.val.drop i.val).map fun e => (w32 e.1, e.2.val)).find?
          (fun x => x.1 == w32 a)).map (·.2) := by
  have hlen : (Slice.len l).val = l.val.length := by simp
  intro n
  induction n with
  | zero =>
    intro i hk hle
    have hge : ¬ i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; omega
    refine ⟨none, ?_, ?_⟩
    · rw [server.receive.pool_of_loop]; simp only [hge, ↓reduceIte]
    · have : l.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [this]
  | succ n ih =>
    intro i hk hle
    by_cases hi : i.val < l.val.length
    · have hlt : i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; exact hi
      obtain ⟨y, hy, hyv⟩ := ok_of_spec (Slice.index_usize_spec l i hi)
      have hdrop : l.val.drop i.val = y :: l.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi, ← hyv]
      obtain ⟨y1, y2⟩ := y
      by_cases hs : y1 = a
      · subst hs
        refine ⟨some y2, ?_, ?_⟩
        · rw [server.receive.pool_of_loop]
          simp [hlt, hy]
        · rw [hdrop]
          simp
      · obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
          (by scalar_tac))
        have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
        obtain ⟨res, hres, hv⟩ := ih i2 (by omega) (by omega)
        refine ⟨res, ?_, ?_⟩
        · rw [server.receive.pool_of_loop]
          simpa [hlt, hy, hs, hi2] using hres
        · have hne : (w32 y1 == w32 a) = false := by
            simpa [w32_eq_iff] using hs
          rw [hv, hdrop, List.map_cons, List.find?_cons, hi2']
          simp only [hne]
    · have hge : ¬ i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; omega
      refine ⟨none, ?_, ?_⟩
      · rw [server.receive.pool_of_loop]; simp only [hge, ↓reduceIte]
      · have : l.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
        simp [this]

theorem pool_of_spec (l : alloc.vec.Vec (U32 × Usize)) (a : U32) :
    ∃ res, server.receive.pool_of (alloc.vec.Vec.deref l) a = ok res ∧
      res.map (·.val) = ((l.val.map fun e => (w32 e.1, e.2.val)).find?
        (fun x => x.1 == w32 a)).map (·.2) := by
  obtain ⟨res, h, hv⟩ := pool_of_loop_spec (alloc.vec.Vec.deref l) a l.val.length 0#usize
    (by simp [alloc.vec.Vec.deref]) (by simp [alloc.vec.Vec.deref])
  exact ⟨res, h, by simpa [alloc.vec.Vec.deref] using hv⟩

/-- `allocation_pool`: `receivePool`'s allocation branch. -/
theorem allocation_pool_spec {OUT : Usize} {cfg : server.ServerConfig}
    {c : DhcpEngineSpec.ServerConfig} (hc : Corresponds OUT cfg c) (giaddr ifa : U32) :
    ∃ res, server.receive.allocation_pool cfg giaddr ifa = ok res ∧
      res.map (·.val) =
        (((if w32 giaddr == 0 then c.interfacePools else c.relayPools).find?
          (fun x => x.1 == if w32 giaddr == 0 then w32 ifa else w32 giaddr)).map (·.2)) := by
  unfold server.receive.allocation_pool
  rw [w32_zero_iff, hc.interfacePools, hc.relayPools]
  by_cases hg : giaddr = 0#u32
  · simp only [hg, ↓reduceIte, decide_true]
    exact pool_of_spec _ _
  · simp only [hg, ↓reduceIte, decide_false, Bool.false_eq_true]
    exact pool_of_spec _ _

/-- `receive_pool` is `receivePool` of a received message whose type,
'ciaddr', 'giaddr' and receiving interface are the arguments. -/
theorem receive_pool_spec {OUT : Usize} {cfg : server.ServerConfig}
    {c : DhcpEngineSpec.ServerConfig} (hc : Corresponds OUT cfg c)
    (kind : fictionet_proto_dhcp.dhcp.MessageType) (ciaddr giaddr ifa : U32)
    (r : DhcpEngineSpec.Received) (ht : r.message.msgType = DhcpDecode.typeOf kind)
    (hci : r.message.ciaddr = w32 ciaddr) (hgi : r.message.giaddr = w32 giaddr)
    (hif : r.interfaceAddress = w32 ifa) :
    ∃ res, server.receive.receive_pool cfg kind ciaddr giaddr ifa = ok res ∧
      res.map (·.val) = DhcpEngineSpec.receivePool c r := by
  have halloc := allocation_pool_spec hc giaddr ifa
  unfold server.receive.receive_pool DhcpEngineSpec.receivePool
  rw [ht, hci, hgi, hif]
  cases kind
  case Inform =>
    by_cases hz : ciaddr = 0#u32
    · subst hz
      simp only [DhcpClient.w32_zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        Bool.and_false]
      exact halloc
    · have h1 : (w32 ciaddr != 0) = true := by
        simp only [bne, w32_zero_iff, hz, decide_false, Bool.not_false]
      have hne : ciaddr != 0#u32 := by simpa using hz
      simp only [hne, ↓reduceIte]
      simp only [DhcpDecode.typeOf, beq_self_eq_true, Bool.true_and, h1, ↓reduceIte]
      obtain ⟨res, hres, hv⟩ := subnet_pool_loop_spec (alloc.vec.Vec.deref cfg.pools) ciaddr
        cfg.pools.val.length 0#usize (by simp [alloc.vec.Vec.deref])
        (by simp [alloc.vec.Vec.deref])
      refine ⟨res, hres, ?_⟩
      rw [hv, hc.pools]
      simp [alloc.vec.Vec.deref]
  all_goals
    simp only [DhcpDecode.typeOf]
    simpa using halloc

/-! ## Availability -/

theorem any_congr_mem {α : Type} (l : List α) (f g : α → Bool) (h : ∀ x ∈ l, f x = g x) :
    l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- `bound_to_other`: a live lease of `a` to another client. -/
theorem bound_to_other_spec (b : server.Binding) (k : server.ClientKey) (a : U32) :
    server.receive.bound_to_other b k a =
      ok ((binding b).active && (binding b).address == w32 a && (binding b).key != key k) := by
  unfold server.receive.bound_to_other
  cases hb : b.activity
  · by_cases ha : b.address = a
    · simp [hb, ha, binding, active, same_key_spec, bne]
    · have : w32 b.address ≠ w32 a := fun e => ha ((w32_eq_iff _ _).mp e)
      simp [hb, ha, binding, active, this]
  · simp [binding, active, hb]

/-- `offered_to_other`: a reserving offer of `a`, held at `now`, to another
client. -/
theorem offered_to_other_spec (o : server.HeldOffer) (now : U64) (k : server.ClientKey)
    (a : U32) :
    server.receive.offered_to_other o now k a =
      ok ((offer o).reserves && decide (now.val < (offer o).heldUntil) &&
        (offer o).address == w32 a && (offer o).key != key k) := by
  unfold server.receive.offered_to_other
  cases hh : o.hold
  · by_cases hn : now.val < o.held_until.val
    · have hge : ¬ now ≥ o.held_until := by rw [ge_iff_le, UScalar.le_equiv]; omega
      by_cases ha : o.address = a
      · simp [hh, hge, hn, ha, offer, hold, same_key_spec, bne]
      · have : w32 o.address ≠ w32 a := fun e => ha ((w32_eq_iff _ _).mp e)
        simp [hh, hge, hn, ha, offer, hold, this]
    · have hge : now ≥ o.held_until := by rw [ge_iff_le, UScalar.le_equiv]; omega
      simp [hh, hge, hn, offer, hold]
  · simp [offer, hold, hh]

/-- `checked_for_other`: a check of `a` whose stored key is another
client's. -/
theorem checked_for_other_spec {B : Type} (p : server.PendingOffer B) (k : server.ClientKey)
    (a : U32) :
    server.receive.checked_for_other p k a = ok (w32 p.address == w32 a && key p.key != key k) := by
  unfold server.receive.checked_for_other
  by_cases ha : p.address = a
  · simp [ha, same_key_spec, bne]
  · have : w32 p.address ≠ w32 a := fun e => ha ((w32_eq_iff _ _).mp e)
    simp [ha, this]

/-- The loop of `bound_elsewhere` from row `i`. -/
theorem bound_loop_spec (l : Slice server.Binding) (k : server.ClientKey) (a : U32) :
    ∀ (n : Nat) (found : Bool) (i : Usize), l.val.length - i.val ≤ n → i.val ≤ l.val.length →
      server.receive.bound_elsewhere_loop l k a found i =
        ok (found || ((l.val.drop i.val).map binding).any
          (fun b => b.active && b.address == w32 a && b.key != key k)) := by
  have hlen : (Slice.len l).val = l.val.length := by simp
  intro n
  induction n with
  | zero =>
    intro found i hk hle
    have hge : ¬ i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; omega
    rw [server.receive.bound_elsewhere_loop]
    simp only [hge, ↓reduceIte]
    have : l.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [this]
  | succ n ih =>
    intro found i hk hle
    by_cases hi : i.val < l.val.length
    · have hlt : i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; exact hi
      obtain ⟨y, hy, hyv⟩ := ok_of_spec (Slice.index_usize_spec l i hi)
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
      have hdrop : l.val.drop i.val = y :: l.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi, ← hyv]
      rw [server.receive.bound_elsewhere_loop]
      simp only [hlt, ↓reduceIte, hy, bind_ok, bound_to_other_spec, hi2]
      rw [ih _ i2 (by omega) (by omega), hdrop, hi2', List.map_cons, List.any_cons,
        Bool.or_assoc]
    · have hge : ¬ i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; omega
      rw [server.receive.bound_elsewhere_loop]
      simp only [hge, ↓reduceIte]
      have : l.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [this]

/-- The loop of `offered_elsewhere` from row `i`. -/
theorem offered_loop_spec (l : Slice server.HeldOffer) (now : U64) (k : server.ClientKey)
    (a : U32) :
    ∀ (n : Nat) (found : Bool) (i : Usize), l.val.length - i.val ≤ n → i.val ≤ l.val.length →
      server.receive.offered_elsewhere_loop l now k a found i =
        ok (found || ((l.val.drop i.val).map offer).any
          (fun o => o.reserves && decide (now.val < o.heldUntil) && o.address == w32 a &&
            o.key != key k)) := by
  have hlen : (Slice.len l).val = l.val.length := by simp
  intro n
  induction n with
  | zero =>
    intro found i hk hle
    have hge : ¬ i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; omega
    rw [server.receive.offered_elsewhere_loop]
    simp only [hge, ↓reduceIte]
    have : l.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [this]
  | succ n ih =>
    intro found i hk hle
    by_cases hi : i.val < l.val.length
    · have hlt : i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; exact hi
      obtain ⟨y, hy, hyv⟩ := ok_of_spec (Slice.index_usize_spec l i hi)
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
      have hdrop : l.val.drop i.val = y :: l.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi, ← hyv]
      rw [server.receive.offered_elsewhere_loop]
      simp only [hlt, ↓reduceIte, hy, bind_ok, offered_to_other_spec, hi2]
      rw [ih _ i2 (by omega) (by omega), hdrop, hi2', List.map_cons, List.any_cons,
        Bool.or_assoc]
    · have hge : ¬ i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; omega
      rw [server.receive.offered_elsewhere_loop]
      simp only [hge, ↓reduceIte]
      have : l.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [this]

/-- The loop of `checked_elsewhere` from row `i`, over the stored keys. -/
theorem checked_loop_spec {B : Type} (l : Slice (server.PendingOffer B)) (k : server.ClientKey)
    (a : U32) :
    ∀ (n : Nat) (found : Bool) (i : Usize), l.val.length - i.val ≤ n → i.val ≤ l.val.length →
      server.receive.checked_elsewhere_loop l k a found i =
        ok (found || (l.val.drop i.val).any
          (fun p => w32 p.address == w32 a && key p.key != key k)) := by
  have hlen : (Slice.len l).val = l.val.length := by simp
  intro n
  induction n with
  | zero =>
    intro found i hk hle
    have hge : ¬ i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; omega
    rw [server.receive.checked_elsewhere_loop]
    simp only [hge, ↓reduceIte]
    have : l.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [this]
  | succ n ih =>
    intro found i hk hle
    by_cases hi : i.val < l.val.length
    · have hlt : i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; exact hi
      obtain ⟨y, hy, hyv⟩ := ok_of_spec (Slice.index_usize_spec l i hi)
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
      have hdrop : l.val.drop i.val = y :: l.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi, ← hyv]
      rw [server.receive.checked_elsewhere_loop]
      simp only [hlt, ↓reduceIte, hy, bind_ok, checked_for_other_spec, hi2]
      rw [ih _ i2 (by omega) (by omega), hdrop, hi2', List.any_cons, Bool.or_assoc]
    · have hge : ¬ i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; omega
      rw [server.receive.checked_elsewhere_loop]
      simp only [hge, ↓reduceIte]
      have : l.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [this]

section Server

variable {B : Type} {OUT : Usize} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ServerConfig}

/-- `available` of a related server is `available` of the state it
stands for (RFC 2131 sections 3.1 and 4.3.1). -/
theorem available_spec {s : server.Server B OUT} {a : DhcpEngineSpec.ServerState}
    (h : Related msg c s a) (k : server.ClientKey) (addr : U32) :
    server.receive.Server.available s k addr =
      ok (DhcpEngineSpec.available a (key k) (w32 addr)) := by
  have hkeys := h.keys
  obtain ⟨xs, -, rfl⟩ := h.queue
  have hb := bound_loop_spec (alloc.vec.Vec.deref s.bindings) k addr s.bindings.val.length
    false 0#usize (by simp [alloc.vec.Vec.deref]) (by simp [alloc.vec.Vec.deref])
  have ho := offered_loop_spec (alloc.vec.Vec.deref s.offers) s.now k addr s.offers.val.length
    false 0#usize (by simp [alloc.vec.Vec.deref]) (by simp [alloc.vec.Vec.deref])
  have hc := checked_loop_spec (alloc.vec.Vec.deref s.checks) k addr s.checks.val.length
    false 0#usize (by simp [alloc.vec.Vec.deref]) (by simp [alloc.vec.Vec.deref])
  have hcheck : (s.checks.val.map (pending msg)).any
      (fun o => o.address == w32 addr && DhcpEngineSpec.clientKey o.request != key k) =
      s.checks.val.any (fun p => w32 p.address == w32 addr && key p.key != key k) := by
    rw [List.any_map]
    apply any_congr_mem
    intro p hp
    simp only [Function.comp, pending, hkeys p hp]
  have h0 : (0#usize : Usize).val = 0 := rfl
  have hd : ∀ {α : Type} (v : alloc.vec.Vec α), (alloc.vec.Vec.deref v).val = v.val :=
    fun _ => by simp [alloc.vec.Vec.deref]
  rw [h0, List.drop_zero, hd, Bool.false_or] at hb ho hc
  have hu := contains_spec (alloc.vec.Vec.deref s.unavailable) addr
  rw [hd] at hu
  have hoff : (view msg s xs).offers.any (fun o => o.reserves &&
      decide ((view msg s xs).now < o.heldUntil) && o.address == w32 addr && o.key != key k) =
      (s.offers.val.map offer).any (fun o => o.reserves &&
        decide (s.now.val < o.heldUntil) && o.address == w32 addr && o.key != key k) := rfl
  unfold server.receive.Server.available DhcpEngineSpec.available
  rw [hoff]
  dsimp only [server.receive.bound_elsewhere, server.receive.offered_elsewhere,
    server.receive.checked_elsewhere, view]
  rw [hcheck, hu, bind_ok]
  rw [hb, ho, hc]
  generalize (s.unavailable.val.map w32).contains (w32 addr) = u
  generalize (s.bindings.val.map binding).any
    (fun b => b.active && b.address == w32 addr && b.key != key k) = v
  generalize (s.offers.val.map offer).any (fun o => o.reserves &&
    decide (s.now.val < o.heldUntil) && o.address == w32 addr && o.key != key k) = w
  generalize s.checks.val.any (fun p => w32 p.address == w32 addr && key p.key != key k) = x
  cases u <;> cases v <;> cases w <;> cases x <;> simp

end Server

end DhcpServer

#print axioms DhcpServer.same_key_spec
#print axioms DhcpServer.listed_key_spec
#print axioms DhcpServer.registered_spec
#print axioms DhcpServer.on_subnet_spec
#print axioms DhcpServer.receive_pool_spec
#print axioms DhcpServer.available_spec
