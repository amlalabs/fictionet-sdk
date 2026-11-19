import DhcpServerTimers

/-! # The kind of a DHCPREQUEST and the lease of its ACK

For the translated `engines/dhcp/src/server/receive.rs`:

* `request_kind_spec`: `request_kind` is `requestKind` (RFC 2131 section
  4.3.2) of a message with the same type, 'server identifier', 'requested
  IP address' and 'ciaddr';
* `authorized_spec`: `authorized` is membership in `renewalAuthority`;
* `ack_duration_spec`: when `mayAcknowledge` holds, `ack_duration` returns
  one duration `d` with `AckDuration c a m pool d d` (RFC 2131 sections
  3.3, 4.3.1 and 4.3.2): a renewal the server has no authority for keeps
  what is left of the client's binding, every other ACK takes the lease
  policy of the pool. `extension_uses_existing` is the elimination the
  first case rests on. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)
open DhcpClient (w32 dur w32_eq_iff scan_spec)

namespace DhcpServer

/-- The spec's request kind of a Rust one. -/
def kindOf : server.receive.RequestKind → DhcpEngineSpec.RequestKind
  | .Selecting s a => .selecting (w32 s) (w32 a)
  | .Rebooting a => .rebooting (w32 a)
  | .Extending a => .extending (w32 a)

/-- `request_kind` is `requestKind`. -/
theorem request_kind_spec (kind : fictionet_proto_dhcp.dhcp.MessageType)
    (server_id requested : Option U32) (ciaddr : U32) (m : DhcpEngineSpec.Message)
    (ht : m.msgType = DhcpDecode.typeOf kind) (hs : m.serverId = server_id.map w32)
    (hr : m.requestedIp = requested.map w32) (hc : m.ciaddr = w32 ciaddr) :
    ∃ k, server.receive.request_kind kind server_id requested ciaddr = ok k ∧
      k.map kindOf = DhcpEngineSpec.requestKind m := by
  unfold server.receive.request_kind
  cases kind <;> try exact ⟨none, rfl, by unfold DhcpEngineSpec.requestKind; rw [ht]; rfl⟩
  -- A DHCPREQUEST: the spec's kind by the three fields, with 'ciaddr'
  -- abstracted so no tactic evaluates the 32-bit word.
  have hreq : DhcpEngineSpec.requestKind m =
      match m.serverId, m.requestedIp with
      | some server, some a => if m.ciaddr == 0 then some (.selecting server a) else none
      | none, some a => if m.ciaddr == 0 then some (.rebooting a) else none
      | none, none => if m.ciaddr != 0 then some (.extending m.ciaddr) else none
      | _, _ => none := by
    unfold DhcpEngineSpec.requestKind; rw [ht]; rfl
  rw [hreq, hs, hr, hc]
  have hz' : (w32 ciaddr == 0) = decide (ciaddr = 0#u32) := w32_zero_iff ciaddr
  generalize hC : w32 ciaddr = C at hz' ⊢
  by_cases hz : ciaddr = 0#u32
  · rw [decide_eq_true hz] at hz'
    cases server_id <;> cases requested <;>
      simp only [server.receive.selecting, server.receive.rebooting, server.receive.extending, hz,
        hz', ↓reduceIte, Option.map, kindOf, bne, Bool.not_true,
        Bool.false_eq_true] <;>
      exact ⟨_, rfl, rfl⟩
  · rw [decide_eq_false hz] at hz'
    cases server_id <;> cases requested <;>
      simp only [server.receive.selecting, server.receive.rebooting, server.receive.extending, hz,
        hz', ↓reduceIte, Option.map, kindOf, bne, Bool.not_false,
        Bool.false_eq_true] <;>
      first
      | exact ⟨_, rfl, rfl⟩
      | exact ⟨some (.Extending ciaddr), by simp [hz], by rw [← hC]⟩

/-- The loop of `authorized` from row `i`: it stops at the first match. -/
theorem authorized_loop_spec (cfg : server.ServerConfig) (index : Usize) :
    ∀ (n : Nat) (i : Usize), cfg.renewal_authority.val.length - i.val ≤ n →
      i.val ≤ cfg.renewal_authority.val.length →
      server.receive.authorized_loop cfg index i =
        ok (((cfg.renewal_authority.val.drop i.val).map (·.val)).contains index.val) := by
  have hlen : (alloc.vec.Vec.len cfg.renewal_authority).val = cfg.renewal_authority.val.length := by
    simp
  intro n
  induction n with
  | zero =>
    intro i hk hle
    have hge : ¬ i < alloc.vec.Vec.len cfg.renewal_authority := by
      rw [UScalar.lt_equiv, hlen]; omega
    rw [server.receive.authorized_loop]
    simp only [hge, ↓reduceIte]
    have : cfg.renewal_authority.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [this]
  | succ n ih =>
    intro i hk hle
    by_cases hi : i.val < cfg.renewal_authority.val.length
    · have hlt : i < alloc.vec.Vec.len cfg.renewal_authority := by
        rw [UScalar.lt_equiv, hlen]; exact hi
      obtain ⟨y, hy, hyv⟩ := ok_of_spec (alloc.vec.Vec.index_usize_spec cfg.renewal_authority i hi)
      have hdrop : cfg.renewal_authority.val.drop i.val =
          y :: cfg.renewal_authority.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi, ← hyv]
      rw [server.receive.authorized_loop]
      simp only [hlt, ↓reduceIte, alloc.vec.Vec.index_slice_index, hy, bind_ok]
      rw [hdrop, List.map_cons, List.contains_cons]
      by_cases e : y = index
      · subst e; simp
      · have hne : (index.val == y.val) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          exact fun h => e (UScalar.eq_of_val_eq h.symm)
        obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
          (by scalar_tac))
        have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
        simp only [e, ↓reduceIte, hi2, bind_ok, hne, Bool.false_or]
        rw [ih i2 (by omega) (by omega), hi2']
    · have hge : ¬ i < alloc.vec.Vec.len cfg.renewal_authority := by
        rw [UScalar.lt_equiv, hlen]; omega
      rw [server.receive.authorized_loop]
      simp only [hge, ↓reduceIte]
      have : cfg.renewal_authority.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [this]

/-- `authorized` is membership in `renewalAuthority`. -/
theorem authorized_spec {OUT : Usize} {cfg : server.ServerConfig}
    {c : DhcpEngineSpec.ServerConfig} (hc : Corresponds OUT cfg c) (index : Usize) :
    server.receive.authorized cfg index = ok (c.renewalAuthority.contains index.val) := by
  unfold server.receive.authorized
  rw [authorized_loop_spec cfg index _ 0#usize (Nat.le_refl _) (by simp), hc.renewalAuthority]
  rfl

/-- An extending request to a pool without renewal authority. -/
def keepsOf (c : DhcpEngineSpec.ServerConfig) (index : Nat) :
    Option server.receive.RequestKind → Bool
  | some (.Extending _) => !c.renewalAuthority.contains index
  | _ => false

/-- `keeps_expiry` is `keepsOf`. -/
theorem keeps_expiry_spec {OUT : Usize} {cfg : server.ServerConfig}
    {c : DhcpEngineSpec.ServerConfig} (hc : Corresponds OUT cfg c) (index : Usize)
    (kind : Option server.receive.RequestKind) :
    server.receive.keeps_expiry cfg index kind = ok (keepsOf c index.val kind) := by
  unfold server.receive.keeps_expiry
  rcases kind with _ | (_ | _ | _) <;> simp [authorized_spec hc, keepsOf]

/-- The elimination an extending ACK without authority rests on: the
committed lease is what is left of the client's binding. -/
theorem extension_uses_existing {c : DhcpEngineSpec.ServerConfig}
    {s : DhcpEngineSpec.ServerState} {m : DhcpEngineSpec.Message} {pool : Nat} {a : Dhcp.IPv4}
    {b : DhcpEngineSpec.Binding} {advertised committed : Dhcp.Duration}
    (h : DhcpEngineSpec.AckDuration c s m pool advertised committed)
    (kind : DhcpEngineSpec.requestKind m = some (.extending a))
    (noAuth : pool ∉ c.renewalAuthority)
    (binding : DhcpEngineSpec.bindingFor s (DhcpEngineSpec.clientKey m) = some b) :
    committed = DhcpEngineSpec.remaining s.now b.expires := by
  obtain ⟨b', hb', _, _, hc⟩ := h.2.1 a kind noAuth
  rw [binding] at hb'
  cases hb'
  exact hc

section Ack

variable {B : Type} {OUT : Usize} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ServerConfig}

theorem durLe_self (d : Dhcp.Duration) : Dhcp.durLe d d = true := by
  cases d <;> simp [Dhcp.durLe]

/-- `ack_duration` of a related server, for a request the server may
acknowledge, is one duration `d` with `AckDuration … d d`: a renewal the
server has no authority for keeps what is left of the client's binding
(RFC 2131 sections 3.3 and 4.3.2), every other ACK takes the pool's lease
policy (section 4.3.1). -/
theorem ack_duration_spec {s : server.Server B OUT} {a : DhcpEngineSpec.ServerState}
    (h : Related msg c s a) (hi : Inv c a) (index : Usize) (k : server.ClientKey)
    (lease : Option Duration) (kind : Option server.receive.RequestKind)
    (m : DhcpEngineSpec.Message) (hk : key k = DhcpEngineSpec.clientKey m)
    (hl : lease.map dur = m.leaseTime) (hkind : kind.map kindOf = DhcpEngineSpec.requestKind m)
    (hack : DhcpEngineSpec.mayAcknowledge c a m index.val = true) :
    ∃ d, server.receive.Server.ack_duration s index k lease kind = ok (some d) ∧
      DhcpEngineSpec.AckDuration c a m index.val (dur d) (dur d) := by
  have hc := h.config
  obtain ⟨j?, hj, hv, hr⟩ := binding_for_spec h k
  obtain ⟨xs, -, rfl⟩ := h.queue
  obtain ⟨p, hp⟩ : ∃ p, c.pools[index.val]? = some p := by
    cases hp : c.pools[index.val]? with
    | none => simp [DhcpEngineSpec.mayAcknowledge, hp] at hack
    | some p => exact ⟨p, rfl⟩
  unfold server.receive.Server.ack_duration
  rw [keeps_expiry_spec hc, bind_ok]
  by_cases hkeep : ∃ x, kind = some (.Extending x) ∧ c.renewalAuthority.contains index.val = false
  · obtain ⟨x, rfl, hna⟩ := hkeep
    simp only [keepsOf, hna, Bool.not_false, ↓reduceIte]
    have hrk : DhcpEngineSpec.requestKind m = some (.extending (w32 x)) := by rw [← hkind]; rfl
    have hnm : index.val ∉ c.renewalAuthority := fun hm => by
      exact Bool.false_ne_true (hna.symm.trans (List.elem_iff.mpr hm))
    cases hb : DhcpEngineSpec.bindingFor (view msg s xs) (DhcpEngineSpec.clientKey m) with
    | none =>
      simp [DhcpEngineSpec.mayAcknowledge, hp, hrk, hnm, hb] at hack
    | some b =>
      have hex : b.active = true ∧ b.address = w32 x ∧ b.pool = index.val := by
        simp [DhcpEngineSpec.mayAcknowledge, hp, hrk, hnm, hb] at hack
        obtain ⟨-, -, h1, h2, h3⟩ := hack
        exact ⟨h1, h2, h3⟩
      have hbm : DhcpEngineSpec.bindingFor (view msg s xs) (DhcpEngineSpec.clientKey m) =
          some b := hb
      rw [← hk] at hb
      cases j? with
      | none => rw [hv] at hb; cases hb
      | some j =>
        have hjl := hr j rfl
        simp only [List.getElem?_eq_getElem hjl, Option.map_some] at hv
        rw [hv] at hb
        have hbj : binding (s.bindings.val[j.val]) = b := Option.some.inj hb
        have hmem : binding (s.bindings.val[j.val]) ∈ (view msg s xs).bindings :=
          List.mem_map_of_mem (List.getElem_mem hjl)
        obtain ⟨d, hd, hdv⟩ := remaining_spec s.now (s.bindings.val[j.val]).expires
          (fun t ht => by
            have hx := hi.remaining _ hmem t.val (by simp [binding, Option.mem_def.mp ht])
            simp only [view] at hx
            omega)
        have hdb : dur d = DhcpEngineSpec.remaining (view msg s xs).now b.expires := by
          rw [hdv, ← hbj]; rfl
        unfold server.receive.Server.kept_duration
        refine ⟨d, by simp [hj, binding_life_spec s j hjl, hd], durLe_self _, ?_, ?_⟩
        · intro a' ha' _
          rw [hrk] at ha'
          have e : w32 x = a' := by injection ha' with e; injection e
          exact ⟨b, hbm, hex.1, hex.2.1.trans e, hdb⟩
        · exact Or.inr ⟨b, hbm, hex.1, hdb⟩
  · have hkf : keepsOf c index.val kind = false := by
      rcases kind with _ | (_ | _ | x)
      · rfl
      · rfl
      · rfl
      · cases hcn : c.renewalAuthority.contains index.val
        · exact absurd ⟨x, rfl, hcn⟩ hkeep
        · show (!c.renewalAuthority.contains index.val) = false; rw [hcn]; rfl
    rw [hkf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have vlen : (alloc.vec.Vec.len s.config.pools).val = s.config.pools.val.length := by simp
    have hlen : index.val < s.config.pools.val.length := by
      by_contra hn
      rw [hc.pools, List.getElem?_eq_none (by simp; omega)] at hp
      cases hp
    have hge : ¬ index ≥ alloc.vec.Vec.len s.config.pools := by
      rw [ge_iff_le, UScalar.le_equiv, vlen]; omega
    obtain ⟨q, hq, hqv⟩ := ok_of_spec (alloc.vec.Vec.index_usize_spec s.config.pools index hlen)
    have hpq : p = pool q := by
      rw [hc.pools, List.getElem?_map, List.getElem?_eq_getElem hlen, ← hqv] at hp
      exact (Option.some.inj hp).symm
    obtain ⟨d, hd, hdv⟩ := policy_duration_spec hc k lease q m hk hl
    simp only [hge, ↓reduceIte, alloc.vec.Vec.index_slice_index, hq, bind_ok, hd]
    refine ⟨d, rfl, durLe_self _, ?_, Or.inl ?_⟩
    · intro a' ha' hna'
      exfalso
      have e := hkind.trans ha'
      rcases kind with _ | (_ | _ | x) <;> simp [kindOf] at e
      have hcn : c.renewalAuthority.contains index.val = false := by
        cases hcn : c.renewalAuthority.contains index.val
        · rfl
        · exact absurd (List.elem_iff.mp hcn) hna'
      exact hkeep ⟨x, rfl, hcn⟩
    · rw [hp, hpq, hdv]

end Ack
end DhcpServer

#print axioms DhcpServer.request_kind_spec
#print axioms DhcpServer.authorized_spec
#print axioms DhcpServer.extension_uses_existing
#print axioms DhcpServer.keeps_expiry_spec
#print axioms DhcpServer.ack_duration_spec
