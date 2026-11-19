import DhcpServerAck

/-! # Whether a DHCPREQUEST gets an ACK, a NAK or nothing

For the translated `engines/dhcp/src/server/receive.rs`, on a related
server, for a request whose client key and request kind the Rust key and
kind stand for:

* `may_acknowledge_spec`: `may_acknowledge` is `mayAcknowledge` (RFC 2131
  sections 3.1, 3.2 and 4.3.2);
* `should_nak_spec`: `should_nak` is `shouldNak` (RFC 2131 sections 3.2
  and 4.3.2).

Neither takes another premise: no invariant, no bound. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)
open DhcpClient (w32 w32_eq_iff contains_spec)

namespace DhcpServer

section Answer

variable {B : Type} {OUT : Usize} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ServerConfig}

theorem vec_deref {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

/-- `contains` on a configured address list. -/
theorem addresses_contains (l : alloc.vec.Vec U32) (x : U32) :
    contains (alloc.vec.Vec.deref l) x = ok ((l.val.map w32).contains (w32 x)) := by
  rw [contains_spec, vec_deref]

/-- The binding row `binding_for` finds, as the spec's `bindingFor`. -/
theorem binding_row {s : server.Server B OUT} {a : DhcpEngineSpec.ServerState}
    (h : Related msg c s a) (k : server.ClientKey) :
    (server.receive.binding_for (alloc.vec.Vec.deref s.bindings) k = ok none ∧
        DhcpEngineSpec.bindingFor a (key k) = none) ∨
      ∃ j, server.receive.binding_for (alloc.vec.Vec.deref s.bindings) k = ok (some j) ∧
        ∃ hj : j.val < s.bindings.val.length,
          DhcpEngineSpec.bindingFor a (key k) = some (binding (s.bindings.val[j.val])) := by
  obtain ⟨res, hres, hv, hr⟩ := binding_for_spec h k
  cases res with
  | none => exact Or.inl ⟨hres, hv⟩
  | some j =>
    have hj := hr j rfl
    refine Or.inr ⟨j, hres, hj, ?_⟩
    simp [hv, List.getElem?_eq_getElem hj]

/-- `binding_place`: row `j`'s pool and address. -/
theorem binding_place_spec (s : server.Server B OUT) (j : Usize)
    (hj : j.val < s.bindings.val.length) :
    server.receive.Server.binding_place s j =
      ok ((s.bindings.val[j.val]).pool, (s.bindings.val[j.val]).address) := by
  obtain ⟨y, hy, hyv⟩ := ok_of_spec (alloc.vec.Vec.index_usize_spec s.bindings j hj)
  unfold server.receive.Server.binding_place
  simp only [alloc.vec.Vec.index_slice_index, hy, bind_ok]
  rw [hyv]

theorem u32_ne_iff (x y : U32) : (x != y) = !(w32 x == w32 y) := by
  rw [bne]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  exact (w32_eq_iff x y).symm

/-- `may_select`: this server, a pool address, available. -/
theorem may_select_spec {s : server.Server B OUT} {a : DhcpEngineSpec.ServerState}
    (h : Related msg c s a) (p : server.Pool) (k : server.ClientKey) (chosen x : U32) :
    server.receive.Server.may_select s p k chosen x =
      ok (c.addresses.contains (w32 chosen) && (pool p).addresses.contains (w32 x) &&
        DhcpEngineSpec.available a (key k) (w32 x)) := by
  unfold server.receive.Server.may_select
  simp only [addresses_contains, ← h.config.addresses, bind_ok, available_spec h, pool]
  cases c.addresses.contains (w32 chosen) <;>
    cases ((p.addresses.val.map w32).contains (w32 x)) <;> rfl

/-- `may_reboot`: on the subnet, available, and the client's binding in
this pool holds the address. -/
theorem may_reboot_spec {s : server.Server B OUT} {a : DhcpEngineSpec.ServerState}
    (h : Related msg c s a) (index : Usize) (p : server.Pool) (k : server.ClientKey) (x : U32) :
    server.receive.Server.may_reboot s index p k x =
      ok (DhcpEngineSpec.onSubnet (pool p) (w32 x) &&
        DhcpEngineSpec.available a (key k) (w32 x) &&
        (DhcpEngineSpec.bindingFor a (key k)).any
          (fun b => b.pool == index.val && b.address == w32 x)) := by
  unfold server.receive.Server.may_reboot
  rw [on_subnet_spec, bind_ok]
  cases DhcpEngineSpec.onSubnet (pool p) (w32 x)
  · simp
  · simp only [↓reduceIte, Bool.true_and]
    rcases binding_row h k with ⟨hres, hb⟩ | ⟨j, hres, hj, hb⟩
    · simp [hres, hb]
    · simp only [hres, bind_ok]
      rw [binding_at_spec s j index hj, hb]
      simp only [bind_ok, Option.any_some, u32_ne_iff, available_spec h]
      cases ((binding s.bindings.val[j.val]).pool == index.val) <;>
        cases DhcpEngineSpec.available a (key k) (w32 x) <;>
        by_cases he : w32 s.bindings.val[j.val].address = w32 x <;> simp [binding, he]

/-- `authority_covers`: renewal authority for the pool, and a pool address. -/
theorem authority_covers_spec {OUT : Usize} {cfg : server.ServerConfig}
    (hc : Corresponds OUT cfg c) (index : Usize) (p : server.Pool) (x : U32) :
    server.receive.authority_covers cfg index p x =
      ok (c.renewalAuthority.contains index.val && (pool p).addresses.contains (w32 x)) := by
  unfold server.receive.authority_covers
  rw [authorized_spec hc, bind_ok]
  cases c.renewalAuthority.contains index.val
  · simp
  · simp [addresses_contains, pool]

/-- `extendable`: authority over a pool address, or the client's live
binding of the address in this pool. -/
theorem extendable_spec {s : server.Server B OUT} {a : DhcpEngineSpec.ServerState}
    (h : Related msg c s a) (index : Usize) (p : server.Pool) (k : server.ClientKey) (x : U32) :
    server.receive.Server.extendable s index p k x =
      ok ((c.renewalAuthority.contains index.val && (pool p).addresses.contains (w32 x)) ||
        (DhcpEngineSpec.bindingFor a (key k)).any
          (fun b => b.active && b.address == w32 x && b.pool == index.val)) := by
  unfold server.receive.Server.extendable
  rw [authority_covers_spec h.config, bind_ok]
  cases (c.renewalAuthority.contains index.val && (pool p).addresses.contains (w32 x))
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    rcases binding_row h k with ⟨hres, hb⟩ | ⟨j, hres, hj, hb⟩
    · simp [hres, hb]
    · simp only [hres, bind_ok]
      rw [binding_at_spec s j index hj]
      simp only [bind_ok, binding_life_spec s j hj, hb, Option.any_some]
      have hw : (s.bindings.val[j.val].address = x) ↔
          (w32 s.bindings.val[j.val].address = w32 x) := (w32_eq_iff _ _).symm
      cases hact : s.bindings.val[j.val].activity <;>
        cases ((binding s.bindings.val[j.val]).pool == index.val) <;>
        by_cases he : w32 s.bindings.val[j.val].address = w32 x <;>
        simp [binding, he, hw, active, hact]
  · simp

/-- `may_extend`: on the subnet, extendable, available. -/
theorem may_extend_spec {s : server.Server B OUT} {a : DhcpEngineSpec.ServerState}
    (h : Related msg c s a) (index : Usize) (p : server.Pool) (k : server.ClientKey) (x : U32) :
    server.receive.Server.may_extend s index p k x =
      ok (DhcpEngineSpec.onSubnet (pool p) (w32 x) &&
        DhcpEngineSpec.available a (key k) (w32 x) &&
        ((c.renewalAuthority.contains index.val && (pool p).addresses.contains (w32 x)) ||
          (DhcpEngineSpec.bindingFor a (key k)).any
            (fun b => b.active && b.address == w32 x && b.pool == index.val))) := by
  unfold server.receive.Server.may_extend
  rw [on_subnet_spec, bind_ok, extendable_spec h, bind_ok, available_spec h]
  cases DhcpEngineSpec.onSubnet (pool p) (w32 x) <;>
    cases ((c.renewalAuthority.contains index.val && (pool p).addresses.contains (w32 x)) ||
      (DhcpEngineSpec.bindingFor a (key k)).any
        (fun b => b.active && b.address == w32 x && b.pool == index.val)) <;>
    cases DhcpEngineSpec.available a (key k) (w32 x) <;> simp

/-- The pool row a related configuration has at `index`, when in range. -/
theorem pool_row {OUT : Usize} {cfg : server.ServerConfig} (hc : Corresponds OUT cfg c)
    (index : Usize) (hi : index.val < cfg.pools.val.length) :
    c.pools[index.val]? = some (pool (cfg.pools.val[index.val])) := by
  rw [hc.pools, List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

theorem pool_none {OUT : Usize} {cfg : server.ServerConfig} (hc : Corresponds OUT cfg c)
    (index : Usize) (hi : ¬ index.val < cfg.pools.val.length) :
    c.pools[index.val]? = none := by
  rw [hc.pools, List.getElem?_map, List.getElem?_eq_none (by omega)]
  rfl

/-- `may_acknowledge` is `mayAcknowledge` of a message whose client key
and request kind the Rust ones stand for. -/
theorem may_acknowledge_spec {s : server.Server B OUT} {a : DhcpEngineSpec.ServerState}
    (h : Related msg c s a) (k : server.ClientKey) (kind : Option server.receive.RequestKind)
    (index : Usize) (m : DhcpEngineSpec.Message) (hk : key k = DhcpEngineSpec.clientKey m)
    (hkind : kind.map kindOf = DhcpEngineSpec.requestKind m) :
    server.receive.Server.may_acknowledge s k kind index =
      ok (DhcpEngineSpec.mayAcknowledge c a m index.val) := by
  have hc := h.config
  unfold server.receive.Server.may_acknowledge DhcpEngineSpec.mayAcknowledge
  rw [← hk, ← hkind]
  have hlen : (alloc.vec.Vec.len s.config.pools).val = s.config.pools.val.length := by simp
  by_cases hi : index.val < s.config.pools.val.length
  · have hge : ¬ index ≥ alloc.vec.Vec.len s.config.pools := by
      rw [ge_iff_le, UScalar.le_equiv, hlen]; omega
    obtain ⟨y, hy, hyv⟩ := ok_of_spec (alloc.vec.Vec.index_usize_spec s.config.pools index hi)
    simp only [hge, ↓reduceIte, alloc.vec.Vec.index_slice_index, hy, bind_ok, pool_row hc index hi,
      ← hyv]
    rcases kind with _ | (⟨chosen, x⟩ | x | x) <;>
      simp only [may_select_spec h, may_reboot_spec h, may_extend_spec h, Option.map_some,
        Option.map_none, kindOf]
  · have hge : index ≥ alloc.vec.Vec.len s.config.pools := by
      rw [ge_iff_le, UScalar.le_equiv, hlen]; omega
    simp only [hge, ↓reduceIte, pool_none hc index hi]

/-- `reboot_nak`: off the subnet, or the client's binding is live or under
renewal authority and the request may not be acknowledged. -/
theorem reboot_nak_spec {s : server.Server B OUT} {a : DhcpEngineSpec.ServerState}
    (h : Related msg c s a) (k : server.ClientKey) (kind : Option server.receive.RequestKind)
    (index : Usize) (m : DhcpEngineSpec.Message) (hk : key k = DhcpEngineSpec.clientKey m)
    (hkind : kind.map kindOf = DhcpEngineSpec.requestKind m) (x : U32)
    (hi : index.val < s.config.pools.val.length) :
    server.receive.Server.reboot_nak s k kind index x =
      ok (!DhcpEngineSpec.onSubnet (pool (s.config.pools.val[index.val])) (w32 x) ||
        (DhcpEngineSpec.bindingFor a (key k)).any (fun b =>
          (b.active || c.renewalAuthority.contains b.pool) &&
            !DhcpEngineSpec.mayAcknowledge c a m index.val)) := by
  obtain ⟨y, hy, hyv⟩ := ok_of_spec (alloc.vec.Vec.index_usize_spec s.config.pools index hi)
  unfold server.receive.Server.reboot_nak
  simp only [alloc.vec.Vec.index_slice_index, hy, bind_ok, on_subnet_spec, ← hyv]
  cases DhcpEngineSpec.onSubnet (pool y) (w32 x)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_or]
    rcases binding_row h k with ⟨hres, hb⟩ | ⟨j, hres, hj, hb⟩
    · simp [hres, hb]
    · simp only [hres, bind_ok]
      rw [binding_life_spec s j hj]
      simp only [bind_ok, hb, Option.any_some, may_acknowledge_spec h k kind index m hk hkind,
        binding_place_spec s j hj, authorized_spec h.config]
      cases hact : s.bindings.val[j.val].activity <;>
        cases DhcpEngineSpec.mayAcknowledge c a m index.val <;>
        by_cases hra : s.bindings.val[j.val].pool.val ∈ c.renewalAuthority <;>
        simp [binding, active, hact, hra]

/-- `extend_nak`: with renewal authority for the pool, off the subnet or
the client's binding holds another address. -/
theorem extend_nak_spec {s : server.Server B OUT} {a : DhcpEngineSpec.ServerState}
    (h : Related msg c s a) (k : server.ClientKey) (index : Usize) (x : U32)
    (hi : index.val < s.config.pools.val.length) :
    server.receive.Server.extend_nak s k index x =
      ok (c.renewalAuthority.contains index.val &&
        (!DhcpEngineSpec.onSubnet (pool (s.config.pools.val[index.val])) (w32 x) ||
          (DhcpEngineSpec.bindingFor a (key k)).any (fun b => b.address != w32 x))) := by
  obtain ⟨y, hy, hyv⟩ := ok_of_spec (alloc.vec.Vec.index_usize_spec s.config.pools index hi)
  unfold server.receive.Server.extend_nak
  rw [authorized_spec h.config, bind_ok]
  cases c.renewalAuthority.contains index.val
  · simp
  · simp only [↓reduceIte, Bool.true_and, alloc.vec.Vec.index_slice_index, hy, bind_ok,
      on_subnet_spec, ← hyv]
    cases DhcpEngineSpec.onSubnet (pool y) (w32 x)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_or]
      rcases binding_row h k with ⟨hres, hb⟩ | ⟨j, hres, hj, hb⟩
      · simp [hres, hb]
      · simp only [hres, bind_ok]
        rw [binding_place_spec s j hj]
        simp only [bind_ok, hb, Option.any_some]
        exact congrArg ok (u32_ne_iff _ _)

/-- `should_nak` is `shouldNak` of a message whose client key and request
kind the Rust ones stand for. -/
theorem should_nak_spec {s : server.Server B OUT} {a : DhcpEngineSpec.ServerState}
    (h : Related msg c s a) (k : server.ClientKey) (kind : Option server.receive.RequestKind)
    (index : Usize) (m : DhcpEngineSpec.Message) (hk : key k = DhcpEngineSpec.clientKey m)
    (hkind : kind.map kindOf = DhcpEngineSpec.requestKind m) :
    server.receive.Server.should_nak s k kind index =
      ok (DhcpEngineSpec.shouldNak c a m index.val) := by
  have hc := h.config
  have hack := may_acknowledge_spec h k kind index m hk hkind
  unfold server.receive.Server.should_nak
  rw [DhcpEngineSpec.shouldNak, ← hk, ← hkind]
  have hlen : (alloc.vec.Vec.len s.config.pools).val = s.config.pools.val.length := by simp
  by_cases hi : index.val < s.config.pools.val.length
  · have hge : ¬ index ≥ alloc.vec.Vec.len s.config.pools := by
      rw [ge_iff_le, UScalar.le_equiv, hlen]; omega
    simp only [hge, ↓reduceIte, pool_row hc index hi]
    rcases kind with _ | (⟨chosen, x⟩ | x | x)
    · rfl
    · simp only [addresses_contains, ← hc.addresses, bind_ok, hack, Option.map_some, kindOf]
      cases c.addresses.contains (w32 chosen) <;> rfl
    · simp only [reboot_nak_spec h k _ index m hk hkind x hi, Option.map_some, kindOf]
    · simp only [extend_nak_spec h k index x hi, Option.map_some, kindOf]
  · have hge : index ≥ alloc.vec.Vec.len s.config.pools := by
      rw [ge_iff_le, UScalar.le_equiv, hlen]; omega
    simp only [hge, ↓reduceIte, pool_none hc index hi]

/-- `ack_expiry` is `ackExpiry` (RFC 2131 sections 3.3 and 4.3.2): a
renewal without authority keeps the client's binding's own expiry, every
other ACK commits `committed` from now. -/
theorem ack_expiry_spec {s : server.Server B OUT} {a : DhcpEngineSpec.ServerState}
    (h : Related msg c s a) (hi : Inv c a) (index : Usize) (k : server.ClientKey)
    (kind : Option server.receive.RequestKind) (committed : Duration)
    (m : DhcpEngineSpec.Message) (hk : key k = DhcpEngineSpec.clientKey m)
    (hkind : kind.map kindOf = DhcpEngineSpec.requestKind m) :
    ∃ e, server.receive.Server.ack_expiry s index k kind committed = ok e ∧
      e.map (·.val) = DhcpEngineSpec.ackExpiry c a m index.val (DhcpClient.dur committed) := by
  have hc := h.config
  have hrow := binding_row h k
  obtain ⟨xs, -, rfl⟩ := h.queue
  have hnow : s.now.val ≤ DhcpClient.limit := hi.now
  obtain ⟨d, hd, hdv, -⟩ := DhcpClient.deadline_spec s.now committed hnow
  replace hdv : d.map (·.val) =
      DhcpEngineSpec.deadline (view msg s xs).now (DhcpClient.dur committed) := hdv
  unfold server.receive.Server.ack_expiry DhcpEngineSpec.ackExpiry
  rw [keeps_expiry_spec hc, bind_ok, ← hk, ← hkind]
  rcases kind with _ | (⟨_, _⟩ | _ | x)
  · exact ⟨d, by simpa [keepsOf] using hd, by simpa using hdv⟩
  · exact ⟨d, by simpa [keepsOf] using hd, by simpa [kindOf] using hdv⟩
  · exact ⟨d, by simpa [keepsOf] using hd, by simpa [kindOf] using hdv⟩
  · simp only [keepsOf, Option.map_some, kindOf]
    by_cases ha : index.val ∈ c.renewalAuthority
    · have hca : c.renewalAuthority.contains index.val = true := List.elem_iff.mpr ha
      simp only [hca, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ha]
      exact ⟨d, hd, hdv⟩
    · have hca : c.renewalAuthority.contains index.val = false := by
        cases e : c.renewalAuthority.contains index.val
        · rfl
        · exact absurd (List.elem_iff.mp e) ha
      simp only [hca, Bool.not_false, ↓reduceIte, ha]
      rcases hrow with ⟨hres, hb⟩ | ⟨j, hres, hj, hb⟩
      · simp only [hres, bind_ok, hb]
        exact ⟨d, hd, hdv⟩
      · simp only [hres, bind_ok, hb]
        rw [binding_life_spec s j hj]
        exact ⟨(s.bindings.val[j.val]).expires, by simp, by simp [binding]⟩

#print axioms ack_expiry_spec
#print axioms may_select_spec
#print axioms may_reboot_spec
#print axioms extendable_spec
#print axioms may_extend_spec
#print axioms may_acknowledge_spec
#print axioms reboot_nak_spec
#print axioms extend_nak_spec
#print axioms should_nak_spec

end Answer

end DhcpServer
