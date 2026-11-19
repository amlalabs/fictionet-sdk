import DhcpServerPolicy

/-! # The address and the lease time of an offer

For the translated `engines/dhcp/src/server/receive.rs`:

* `offer_address_spec`: `offer_address` is the head of `offerAddresses`
  (RFC 2131 section 4.3.1: an administrator's assignment, else the
  current or previous address, else the requested address, else the
  first free address of the pool), in the state a related server stands
  for; `offer_address_mem` (a returned address is one `offerAddresses`
  lists) and `offer_address_none` (`None` exactly when it lists none);
* `remaining_spec`: `remaining` (RFC 2131 section 3.3) when the seconds
  left fit 32 bits;
* `offer_duration_spec`: `offer_duration` is `offerDuration` (RFC 2131
  section 4.3.1) at every state the invariant holds in (`Inv.remaining`
  keeps every binding's seconds left within 32 bits). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)
open DhcpClient (w32 dur w32_eq_iff contains_spec)

namespace DhcpServer

/-! ## List facts -/

/-- The head of a filtered map of a filter is a `find?`. -/
theorem head_filter_map_filter {α β : Type} (xs : List α) (P : α → Bool) (g : α → β)
    (Q : β → Bool) :
    (((xs.filter P).map g).filter Q).head? = (xs.find? (fun x => P x && Q (g x))).map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hp : P x = true
    · by_cases hq : Q (g x) = true
      · simp [hp, hq]
      · have hq' : Q (g x) = false := by simpa using hq
        simp only [List.filter_cons, hp, ↓reduceIte, List.map_cons, hq', Bool.false_eq_true,
          List.find?_cons, Bool.and_false]
        exact ih
    · have hp' : P x = false := by simpa using hp
      simp only [List.filter_cons, hp', Bool.false_eq_true, ↓reduceIte, List.find?_cons,
        Bool.false_and]
      exact ih

theorem vlen {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.len v).val = v.val.length := by
  simp

/-- The head of `offerAddresses`' choice between a list and the rest. -/
theorem head_ite {α : Type} (L R : List α) :
    (if !L.isEmpty then L else R).head? = L.head?.or R.head? := by
  cases L <;> simp

/-- A filtered map of a map is empty exactly when no element passes. -/
theorem isEmpty_map_filter_map {α β γ : Type} (l : List α) (f : α → β) (P : β → Bool)
    (g : β → γ) : (((l.map f).filter P).map g).isEmpty = !l.any (fun e => P (f e)) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    by_cases hp : P (f e) = true
    · simp [hp]
    · have hp' : P (f e) = false := by simpa using hp
      simpa [List.filter_cons, hp'] using ih

/-- The head of a filter is a `find?`. -/
theorem head_filter {α : Type} (xs : List α) (Q : α → Bool) :
    (xs.filter Q).head? = xs.find? Q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hq : Q x = true
    · simp [hq]
    · have hq' : Q x = false := by simpa using hq
      simp only [List.filter_cons, hq', Bool.false_eq_true, ↓reduceIte, List.find?_cons]
      exact ih

section Server

variable {B : Type} {OUT : Usize} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ServerConfig}

/-- `offerAddresses`' `usable` in the state `a`, for the client `k` and
the pool `p`. -/
def Usable (a : DhcpEngineSpec.ServerState) (k : DhcpEngineSpec.ClientKey)
    (p : DhcpEngineSpec.Pool) (x : UInt32) : Bool :=
  p.addresses.contains x && DhcpEngineSpec.available a k x

/-- `usable` is `offerAddresses`' `usable`. -/
theorem usable_spec {s : server.Server B OUT} {a : DhcpEngineSpec.ServerState}
    (h : Related msg c s a) (p : server.Pool) (k : server.ClientKey) (x : U32) :
    server.receive.Server.usable s p k x = ok (Usable a (key k) (pool p) (w32 x)) := by
  unfold server.receive.Server.usable Usable
  have hc := contains_spec (alloc.vec.Vec.deref p.addresses) x
  have hd : (alloc.vec.Vec.deref p.addresses).val = p.addresses.val := by
    simp [alloc.vec.Vec.deref]
  rw [hd] at hc
  dsimp only
  rw [hc, bind_ok]
  have hpa : (pool p).addresses = p.addresses.val.map w32 := rfl
  rw [hpa]
  cases (p.addresses.val.map w32).contains (w32 x)
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, available_spec h]

/-! ## Overrides -/

/-- The loop of `overridden` from row `i`. -/
theorem overridden_loop_spec (l : Slice (server.ClientKey × U32)) (k : server.ClientKey) :
    ∀ (n : Nat) (found : Bool) (i : Usize), l.val.length - i.val ≤ n → i.val ≤ l.val.length →
      server.receive.overridden_loop l k found i =
        ok (found || (l.val.drop i.val).any (fun e => key e.1 == key k)) := by
  have hlen : (Slice.len l).val = l.val.length := by simp
  intro n
  induction n with
  | zero =>
    intro found i hk hle
    have hge : ¬ i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; omega
    rw [server.receive.overridden_loop]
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
      obtain ⟨y1, y2⟩ := y
      have e : server.receive.overridden_loop l k found i =
          server.receive.overridden_loop l k (found || key y1 == key k) i2 := by
        rw [server.receive.overridden_loop]
        simp [hlt, hy, same_key_spec, hi2]
      rw [e, ih _ i2 (by omega) (by omega), hdrop, hi2', List.any_cons, Bool.or_assoc]
    · have hge : ¬ i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; omega
      rw [server.receive.overridden_loop]
      simp only [hge, ↓reduceIte]
      have : l.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [this]

/-- `override_at`: row `i`'s key test and address. -/
theorem override_at_spec (s : server.Server B OUT) (i : Usize) (k : server.ClientKey)
    (hi : i.val < s.config.address_overrides.val.length) :
    server.receive.Server.override_at s i k =
      ok (key (s.config.address_overrides.val[i.val]).1 == key k,
        (s.config.address_overrides.val[i.val]).2) := by
  obtain ⟨y, hy, hyv⟩ := ok_of_spec (alloc.vec.Vec.index_usize_spec
    s.config.address_overrides i hi)
  unfold server.receive.Server.override_at
  simp only [alloc.vec.Vec.index_slice_index, hy, bind_ok]
  rw [hyv]
  obtain ⟨y1, y2⟩ := s.config.address_overrides.val[i.val]
  simp [same_key_spec]

/-- The loop of `override_address` from row `i`: the first override on
from `i` that names `k` and is usable. -/
theorem override_address_loop_spec {s : server.Server B OUT} {a : DhcpEngineSpec.ServerState}
    (h : Related msg c s a) (p : server.Pool) (k : server.ClientKey) :
    ∀ (n : Nat) (i : Usize), s.config.address_overrides.val.length - i.val ≤ n →
      i.val ≤ s.config.address_overrides.val.length →
      ∃ res, server.receive.Server.override_address_loop s p k i = ok res ∧
        res.map w32 = (((s.config.address_overrides.val.drop i.val).map
          fun e => (key e.1, w32 e.2)).find?
            (fun x => x.1 == key k && Usable a (key k) (pool p) x.2)).map (·.2) := by
  intro n
  induction n with
  | zero =>
    intro i hk hle
    have hge : ¬ i < alloc.vec.Vec.len s.config.address_overrides := by
      rw [UScalar.lt_equiv, vlen]; omega
    refine ⟨none, ?_, ?_⟩
    · rw [server.receive.Server.override_address_loop]; simp only [hge, ↓reduceIte]
    · have : s.config.address_overrides.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [this]
  | succ n ih =>
    intro i hk hle
    by_cases hi : i.val < s.config.address_overrides.val.length
    · have hlt : i < alloc.vec.Vec.len s.config.address_overrides := by
        rw [UScalar.lt_equiv, vlen]; exact hi
      have hdrop : s.config.address_overrides.val.drop i.val =
          s.config.address_overrides.val[i.val] ::
            s.config.address_overrides.val.drop (i.val + 1) :=
        List.drop_eq_getElem_cons hi
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
      obtain ⟨res, hres, hv⟩ := ih i2 (by omega) (by omega)
      have hat := override_at_spec s i k hi
      generalize s.config.address_overrides.val[i.val] = y at hdrop hat
      obtain ⟨y1, y2⟩ := y
      rw [hdrop, List.map_cons, List.find?_cons]
      have hu := usable_spec h p k y2
      by_cases hn : (key y1 == key k) = true
      · have hn2 : key y1 = key k := by simpa using hn
        by_cases hus : Usable a (key k) (pool p) (w32 y2) = true
        · refine ⟨some y2, ?_, ?_⟩
          · rw [server.receive.Server.override_address_loop]
            simp [hlt, hat, hn2, hu, hus]
          · simp [hn, hus]
        · have hus' : Usable a (key k) (pool p) (w32 y2) = false := by simpa using hus
          refine ⟨res, ?_, ?_⟩
          · rw [server.receive.Server.override_address_loop]
            simpa [hlt, hat, hn2, hu, hus', hi2] using hres
          · simp only [hn, hus', Bool.and_false]
            rw [hv, hi2']
      · have hn' : (key y1 == key k) = false := by simpa using hn
        have hn2 : ¬ key y1 = key k := by simpa using hn
        refine ⟨res, ?_, ?_⟩
        · rw [server.receive.Server.override_address_loop]
          simpa [hlt, hat, hn2, hi2] using hres
        · simp only [hn', Bool.false_and]
          rw [hv, hi2']
    · have hge : ¬ i < alloc.vec.Vec.len s.config.address_overrides := by
        rw [UScalar.lt_equiv, vlen]; omega
      refine ⟨none, ?_, ?_⟩
      · rw [server.receive.Server.override_address_loop]; simp only [hge, ↓reduceIte]
      · have : s.config.address_overrides.val.drop i.val = [] :=
          List.drop_eq_nil_of_le (by omega)
        simp [this]

/-! ## The pool's addresses -/

/-- The loop of `pool_address` from row `i`: the first usable address of
the pool on from `i`. -/
theorem pool_address_loop_spec {s : server.Server B OUT} {a : DhcpEngineSpec.ServerState}
    (h : Related msg c s a) (p : server.Pool) (k : server.ClientKey) :
    ∀ (n : Nat) (i : Usize), p.addresses.val.length - i.val ≤ n →
      i.val ≤ p.addresses.val.length →
      ∃ res, server.receive.Server.pool_address_loop s p k i = ok res ∧
        res.map w32 = ((p.addresses.val.drop i.val).map w32).find?
          (Usable a (key k) (pool p)) := by
  intro n
  induction n with
  | zero =>
    intro i hk hle
    have hge : ¬ i < alloc.vec.Vec.len p.addresses := by
      rw [UScalar.lt_equiv, vlen]; omega
    refine ⟨none, ?_, ?_⟩
    · rw [server.receive.Server.pool_address_loop]; simp only [hge, ↓reduceIte]
    · have : p.addresses.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [this]
  | succ n ih =>
    intro i hk hle
    by_cases hi : i.val < p.addresses.val.length
    · have hlt : i < alloc.vec.Vec.len p.addresses := by
        rw [UScalar.lt_equiv, vlen]; exact hi
      obtain ⟨y, hy, hyv⟩ := ok_of_spec (alloc.vec.Vec.index_usize_spec p.addresses i hi)
      have hdrop : p.addresses.val.drop i.val = y :: p.addresses.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi, ← hyv]
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
      obtain ⟨res, hres, hv⟩ := ih i2 (by omega) (by omega)
      -- The address is the pool's own, so `Usable` is availability alone.
      have hu : server.receive.Server.available s k y = ok (Usable a (key k) (pool p) (w32 y)) := by
        have hin : (pool p).addresses.contains (w32 y) = true := by
          rw [List.contains_iff_mem]
          exact List.mem_map_of_mem (by rw [hyv]; exact List.getElem_mem hi)
        rw [available_spec h, Usable, hin, Bool.true_and]
      rw [hdrop, List.map_cons, List.find?_cons]
      by_cases hus : Usable a (key k) (pool p) (w32 y) = true
      · refine ⟨some y, ?_, by simp [hus]⟩
        rw [server.receive.Server.pool_address_loop]
        simp only [hlt, ↓reduceIte, alloc.vec.Vec.index_slice_index, hy, bind_ok, hu, hus]
      · have hus' : Usable a (key k) (pool p) (w32 y) = false := by simpa using hus
        refine ⟨res, ?_, ?_⟩
        · rw [server.receive.Server.pool_address_loop]
          simp only [hlt, ↓reduceIte, alloc.vec.Vec.index_slice_index, hy, bind_ok, hu, hus',
            Bool.false_eq_true, hi2]
          exact hres
        · simp only [hus']
          rw [hv, hi2']
    · have hge : ¬ i < alloc.vec.Vec.len p.addresses := by
        rw [UScalar.lt_equiv, vlen]; omega
      refine ⟨none, ?_, ?_⟩
      · rw [server.receive.Server.pool_address_loop]; simp only [hge, ↓reduceIte]
      · have : p.addresses.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
        simp [this]

/-! ## The remembered and the requested address -/

/-- `binding_at`: row `j`'s pool test and address. -/
theorem binding_at_spec (s : server.Server B OUT) (j index : Usize)
    (hj : j.val < s.bindings.val.length) :
    server.receive.Server.binding_at s j index =
      ok ((binding (s.bindings.val[j.val])).pool == index.val,
        (s.bindings.val[j.val]).address) := by
  obtain ⟨y, hy, hyv⟩ := ok_of_spec (alloc.vec.Vec.index_usize_spec s.bindings j hj)
  unfold server.receive.Server.binding_at
  simp only [alloc.vec.Vec.index_slice_index, hy, bind_ok]
  rw [hyv]
  congr 2
  simp only [binding]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, beq_iff_eq]
  exact ⟨fun e => by rw [e], fun e => UScalar.eq_of_val_eq e⟩

/-- `remembered_address`: the head of `offerAddresses`' `old`, the
address of `k`'s binding when it is in pool `index` and usable. -/
theorem remembered_address_spec {s : server.Server B OUT} {a : DhcpEngineSpec.ServerState}
    (h : Related msg c s a) (index : Usize) (p : server.Pool) (k : server.ClientKey) :
    ∃ res, server.receive.Server.remembered_address s index p k = ok res ∧
      res.map w32 = ((((DhcpEngineSpec.bindingFor a (key k)).filter
        (fun b => b.pool == index.val)).toList.map (·.address)).filter
          (Usable a (key k) (pool p))).head? := by
  obtain ⟨j?, hj, hv, hr⟩ := binding_for_spec h k
  unfold server.receive.Server.remembered_address
  simp only [hj, bind_ok]
  cases j? with
  | none =>
    rw [hv]
    exact ⟨none, rfl, rfl⟩
  | some j =>
    have hjl := hr j rfl
    simp only [List.getElem?_eq_getElem hjl, Option.map_some] at hv
    rw [hv]
    simp only
    rw [binding_at_spec s j index hjl, bind_ok]
    cases hpool : (binding (s.bindings.val[j.val])).pool == index.val
    · exact ⟨none, by simp, by simp [Option.filter, hpool]⟩
    · have hu := usable_spec h p k (s.bindings.val[j.val]).address
      cases hus : Usable a (key k) (pool p) (w32 (s.bindings.val[j.val]).address)
      · exact ⟨none, by simp [hu, hus], by simp [Option.filter, binding, hus]⟩
      · have hp2 : (s.bindings.val[j.val]).pool.val = index.val := by simpa [binding] using hpool
        have hp3 : (binding (s.bindings.val[j.val])).pool = index.val := hp2
        have hba : (binding (s.bindings.val[j.val])).address =
            w32 (s.bindings.val[j.val]).address := rfl
        exact ⟨some (s.bindings.val[j.val]).address, by simp [hu, hus],
          by simp [Option.filter, hp3, hba, hus]⟩

/-- `requested_address`: the head of `offerAddresses`' `wanted`. -/
theorem requested_address_spec {s : server.Server B OUT} {a : DhcpEngineSpec.ServerState}
    (h : Related msg c s a) (p : server.Pool) (k : server.ClientKey) (req : Option U32) :
    ∃ res, server.receive.Server.requested_address s p k req = ok res ∧
      res.map w32 = (((req.map w32).toList).filter (Usable a (key k) (pool p))).head? := by
  unfold server.receive.Server.requested_address
  cases req with
  | none => exact ⟨none, rfl, rfl⟩
  | some x =>
    simp only [usable_spec h, bind_ok]
    cases hus : Usable a (key k) (pool p) (w32 x)
    · exact ⟨none, by simp, by simp [hus]⟩
    · exact ⟨some x, by simp, by simp [hus]⟩

/-! ## The offered address -/

/-- `offer_address` is the head of `offerAddresses` of a message whose
client key is `k`'s and whose requested address is `req`, in the state a
related server stands for. -/
theorem offer_address_spec {s : server.Server B OUT} {a : DhcpEngineSpec.ServerState}
    (h : Related msg c s a) (index : Usize) (k : server.ClientKey) (req : Option U32)
    (m : DhcpEngineSpec.Message) (hk : key k = DhcpEngineSpec.clientKey m)
    (hr : req.map w32 = m.requestedIp) :
    ∃ res, server.receive.Server.offer_address s index k req = ok res ∧
      res.map w32 = (DhcpEngineSpec.offerAddresses c a m index.val).head? := by
  have hc := h.config
  unfold server.receive.Server.offer_address DhcpEngineSpec.offerAddresses
  rw [hc.pools, ← hk, ← hr]
  by_cases hl : index.val < s.config.pools.val.length
  · have hge : ¬ index ≥ alloc.vec.Vec.len s.config.pools := by
      rw [ge_iff_le, UScalar.le_equiv, vlen]; omega
    obtain ⟨p, hp, hpv⟩ := ok_of_spec (alloc.vec.Vec.index_usize_spec s.config.pools index hl)
    have hget : (s.config.pools.val.map pool)[index.val]? = some (pool p) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hl, ← hpv]; rfl
    simp only [hge, ↓reduceIte, alloc.vec.Vec.index_slice_index, hp, bind_ok, hget]
    have ho := overridden_loop_spec (alloc.vec.Vec.deref s.config.address_overrides) k
      s.config.address_overrides.val.length false 0#usize
      (by simp [alloc.vec.Vec.deref]) (by simp [alloc.vec.Vec.deref])
    have hd : (alloc.vec.Vec.deref s.config.address_overrides).val =
        s.config.address_overrides.val := by simp [alloc.vec.Vec.deref]
    have h0 : (0#usize : Usize).val = 0 := rfl
    rw [h0, List.drop_zero, hd, Bool.false_or] at ho
    simp only [server.receive.overridden, ho, bind_ok]
    rw [hc.addressOverrides]
    have hiso : (((s.config.address_overrides.val.map fun e => (key e.1, w32 e.2)).filter
        (fun x => x.1 == key k)).map (·.2)).isEmpty =
        !s.config.address_overrides.val.any (fun e => key e.1 == key k) := by
      exact isEmpty_map_filter_map _ _ _ _
    rw [hiso]
    cases hov : s.config.address_overrides.val.any (fun e => key e.1 == key k)
    · -- no override for the client
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨r1, hr1, hv1⟩ := remembered_address_spec h index p k
      obtain ⟨r2, hr2, hv2⟩ := requested_address_spec h p k req
      obtain ⟨r3, hr3, hv3⟩ := pool_address_loop_spec h p k p.addresses.val.length 0#usize
        (by simp) (by simp)
      rw [h0, List.drop_zero] at hv3
      have hpa : (pool p).addresses = p.addresses.val.map w32 := rfl
      have hU : Usable a (key k) (pool p) = fun x => (pool p).addresses.contains x &&
          DhcpEngineSpec.available a (key k) x := rfl
      rw [hU] at hv1 hv2 hv3
      rw [← hpa] at hv3
      rw [head_ite, head_ite, ← hv1, ← hv2, head_filter, ← hv3]
      simp only [hr1, bind_ok]
      cases r1 with
      | some x => exact ⟨some x, rfl, rfl⟩
      | none =>
        simp only [hr2, bind_ok]
        cases r2 with
        | some x => exact ⟨some x, rfl, rfl⟩
        | none => exact ⟨r3, hr3, by simp⟩
    · simp only [Bool.not_true, Bool.not_false, ↓reduceIte]
      obtain ⟨r, hr, hv⟩ := override_address_loop_spec h p k
        s.config.address_overrides.val.length 0#usize (by simp) (by simp)
      refine ⟨r, hr, ?_⟩
      rw [hv, h0, List.drop_zero, head_filter_map_filter]
      rfl
  · have hge : index ≥ alloc.vec.Vec.len s.config.pools := by
      rw [ge_iff_le, UScalar.le_equiv, vlen]; omega
    have hget : (s.config.pools.val.map pool)[index.val]? = none := by
      rw [List.getElem?_map, List.getElem?_eq_none (by omega)]; rfl
    simp only [hge, ↓reduceIte, hget]
    exact ⟨none, rfl, rfl⟩

/-- An address `offer_address` returns is one `offerAddresses` lists. -/
theorem offer_address_mem {s : server.Server B OUT} {a : DhcpEngineSpec.ServerState}
    (h : Related msg c s a) (index : Usize) (k : server.ClientKey) (req : Option U32)
    (m : DhcpEngineSpec.Message) (hk : key k = DhcpEngineSpec.clientKey m)
    (hr : req.map w32 = m.requestedIp) {res : Option U32}
    (hres : server.receive.Server.offer_address s index k req = ok res) :
    ∀ x, res = some x → w32 x ∈ DhcpEngineSpec.offerAddresses c a m index.val := by
  obtain ⟨res', hres', hv⟩ := offer_address_spec h index k req m hk hr
  rw [hres, ok.injEq] at hres'
  subst hres'
  intro x hx
  rw [hx, Option.map_some] at hv
  exact List.mem_of_head? hv.symm

/-- `offer_address` returns `None` exactly when `offerAddresses` lists no
address. -/
theorem offer_address_none {s : server.Server B OUT} {a : DhcpEngineSpec.ServerState}
    (h : Related msg c s a) (index : Usize) (k : server.ClientKey) (req : Option U32)
    (m : DhcpEngineSpec.Message) (hk : key k = DhcpEngineSpec.clientKey m)
    (hr : req.map w32 = m.requestedIp) {res : Option U32}
    (hres : server.receive.Server.offer_address s index k req = ok res) :
    res = none ↔ DhcpEngineSpec.offerAddresses c a m index.val = [] := by
  obtain ⟨res', hres', hv⟩ := offer_address_spec h index k req m hk hr
  rw [hres, ok.injEq] at hres'
  subst hres'
  rw [← List.head?_eq_none_iff, ← hv]
  cases res <;> simp

end Server

/-! ## The lease time of an offer -/

/-- `remaining` is `remaining` when the whole seconds left fit 32 bits. -/
theorem remaining_spec (now : U64) (expires : Option U64)
    (hf : ∀ t ∈ expires, (t.val - now.val) / 1000 < 2 ^ 32) :
    ∃ d, server.receive.remaining now expires = ok d ∧
      dur d = DhcpEngineSpec.remaining now.val (expires.map (·.val)) := by
  cases expires with
  | none => exact ⟨.Infinity, rfl, rfl⟩
  | some t =>
    have hft := hf t rfl
    obtain ⟨left, hleft, hlv⟩ : ∃ x, (if t > now then t - now else ok 0#u64) = ok x ∧
        x.val = t.val - now.val := by
      by_cases htn : now.val < t.val
      · have hgt : t > now := (UScalar.lt_equiv _ _).mpr htn
        obtain ⟨x, hx, hxv⟩ := ok_of_spec (U64.sub_spec (x := t) (y := now)
          ((UScalar.le_equiv _ _).mpr (by omega)))
        exact ⟨x, by simp [hgt, hx], by rw [hxv.1]⟩
      · have hgt : ¬ t > now := fun h => htn ((UScalar.lt_equiv _ _).mp h)
        exact ⟨0#u64, by simp [hgt], by simp; omega⟩
    obtain ⟨q, hq, hqv⟩ := ok_of_spec (U64.div_spec left (y := 1000#u64) (by simp))
    have hqv' : q.val = (t.val - now.val) / 1000 := by rw [hqv, hlv]; rfl
    have hc : (UScalar.cast .U32 q).val = (t.val - now.val) / 1000 := by
      rw [UScalar.cast_val_eq, hqv']
      exact Nat.mod_eq_of_lt (by simpa using hft)
    refine ⟨.Seconds (UScalar.cast .U32 q), ?_, ?_⟩
    · unfold server.receive.remaining
      simp only [hleft, bind_ok, hq, lift]
    · simp only [dur, DhcpEngineSpec.remaining, Option.map_some, hc]

/-- What is left of a finite lease can be put in a lease time option
exactly when its seconds are below the four-octet infinity sentinel (RFC
2131 section 3.3, RFC 2132 section 9.2). `Inv.remaining` gives fewer than
2^32 seconds, one more than this allows: the boundary value is open
(HANDOFF.md, Astra 1907 DHCP-H1). -/
theorem remaining_wire (now t : Nat) :
    DhcpEngineSpec.wireDuration (DhcpEngineSpec.remaining now (some t)) = true ↔
      (t - now) / 1000 < 4294967295 := by
  simp [DhcpEngineSpec.remaining, DhcpEngineSpec.wireDuration]

example : DhcpEngineSpec.remaining 0 (some (4294967295 * 1000)) = .seconds 4294967295 ∧
    DhcpEngineSpec.wireDuration (DhcpEngineSpec.remaining 0 (some (4294967295 * 1000))) =
      false := by
  decide

section Duration

variable {B : Type} {OUT : Usize} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ServerConfig}

/-- `binding_life`: row `j`'s activity and expiry. -/
theorem binding_life_spec (s : server.Server B OUT) (j : Usize)
    (hj : j.val < s.bindings.val.length) :
    server.receive.Server.binding_life s j =
      ok ((s.bindings.val[j.val]).activity, (s.bindings.val[j.val]).expires) := by
  obtain ⟨y, hy, hyv⟩ := ok_of_spec (alloc.vec.Vec.index_usize_spec s.bindings j hj)
  unfold server.receive.Server.binding_life
  simp only [alloc.vec.Vec.index_slice_index, hy, bind_ok]
  rw [hyv]

/-- `offer_duration` is `offerDuration` of a message whose client key is
`k`'s and whose lease time option is `lease`, in the state a related
server stands for. The invariant keeps every expiry less than 2^32
seconds ahead (`Inv.remaining`), so the seconds left fit 32 bits. -/
theorem offer_duration_spec {s : server.Server B OUT} {a : DhcpEngineSpec.ServerState}
    (h : Related msg c s a) (hi : Inv c a) (index : Usize) (k : server.ClientKey)
    (lease : Option Duration) (m : DhcpEngineSpec.Message)
    (hk : key k = DhcpEngineSpec.clientKey m) (hl : lease.map dur = m.leaseTime) :
    ∃ d, server.receive.Server.offer_duration s index k lease = ok d ∧
      dur d = DhcpEngineSpec.offerDuration c a m index.val := by
  have hc := h.config
  obtain ⟨j?, hj, hv, hr⟩ := binding_for_spec h k
  obtain ⟨xs, -, rfl⟩ := h.queue
  unfold server.receive.Server.offer_duration DhcpEngineSpec.offerDuration
  rw [hc.pools]
  by_cases hlen : index.val < s.config.pools.val.length
  · have hge : ¬ index ≥ alloc.vec.Vec.len s.config.pools := by
      rw [ge_iff_le, UScalar.le_equiv, vlen]; omega
    obtain ⟨p, hp, hpv⟩ := ok_of_spec (alloc.vec.Vec.index_usize_spec s.config.pools index hlen)
    have hget : (s.config.pools.val.map pool)[index.val]? = some (pool p) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hlen, ← hpv]; rfl
    simp only [hge, ↓reduceIte, alloc.vec.Vec.index_slice_index, hp, bind_ok, hget]
    cases lease with
    | some w =>
      rw [← hl]
      exact policy_duration_spec hc k (some w) p m hk hl
    | none =>
      rw [← hl, ← hk]
      simp only [hj, bind_ok]
      obtain ⟨d0, hd0, hdv0⟩ := policy_duration_spec hc k none p m hk hl
      cases j? with
      | none =>
        rw [hv]
        exact ⟨d0, hd0, by rw [hdv0]; rfl⟩
      | some j =>
        have hjl := hr j rfl
        simp only [List.getElem?_eq_getElem hjl, Option.map_some] at hv
        rw [hv]
        simp only [binding_life_spec s j hjl, bind_ok]
        have hmem : binding (s.bindings.val[j.val]) ∈ (view msg s xs).bindings :=
          List.mem_map_of_mem (List.getElem_mem hjl)
        cases hact : (s.bindings.val[j.val]).activity with
        | Active =>
          obtain ⟨d, hd, hdv⟩ := remaining_spec s.now (s.bindings.val[j.val]).expires
            (fun t ht => by
              have hx := hi.remaining _ hmem t.val (by simp [binding, Option.mem_def.mp ht])
              simp only [view] at hx
              omega)
          refine ⟨d, by simpa using hd, ?_⟩
          rw [hdv]
          simp [binding, active, hact, view]
        | Inactive =>
          refine ⟨d0, by simpa using hd0, ?_⟩
          rw [hdv0]
          simp [binding, active, hact]
  · have hge : index ≥ alloc.vec.Vec.len s.config.pools := by
      rw [ge_iff_le, UScalar.le_equiv, vlen]; omega
    have hget : (s.config.pools.val.map pool)[index.val]? = none := by
      rw [List.getElem?_map, List.getElem?_eq_none (by omega)]; rfl
    simp only [hge, ↓reduceIte, hget]
    exact ⟨_, rfl, rfl⟩

end Duration

end DhcpServer

#print axioms DhcpServer.usable_spec
#print axioms DhcpServer.offer_address_spec
#print axioms DhcpServer.offer_address_mem
#print axioms DhcpServer.offer_address_none
#print axioms DhcpServer.remaining_spec
#print axioms DhcpServer.offer_duration_spec
