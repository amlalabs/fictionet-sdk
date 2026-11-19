import DhcpServerAvailable

/-! # A client's binding and the lease policy

* `binding_for_spec`: the translated `binding_for` finds the row of
  `bindingFor` (RFC 2131 section 4.2, the first binding of the exact key)
  in the state a related server stands for;
* `policy_duration_spec`: `policy_duration` is `policyDuration` (RFC 2131
  sections 4.2 and 4.3.1): the client's configured duration, else the
  pool default when no lease is asked for, requests are ignored or zero
  is asked for, else the asked lease within the pool maximum. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)
open DhcpClient (w32 dur dur_le_spec)

namespace DhcpServer

/-- The loop of `binding_for` from row `i`: the first row on from `i`
whose key is `k`'s, and a returned row is at or after `i` and in range. -/
theorem binding_for_loop_spec (l : Slice server.Binding) (k : server.ClientKey) :
    ∀ (n : Nat) (i : Usize), l.val.length - i.val ≤ n → i.val ≤ l.val.length →
      ∃ res, server.receive.binding_for_loop l k i = ok res ∧
        ((l.val.drop i.val).map binding).find? (fun b => b.key == key k) =
          (match res with
          | none => none
          | some j => (l.val[j.val]?).map binding) ∧
        ∀ j, res = some j → i.val ≤ j.val ∧ j.val < l.val.length := by
  have hlen : (Slice.len l).val = l.val.length := by simp
  intro n
  induction n with
  | zero =>
    intro i hk hle
    have hge : ¬ i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; omega
    refine ⟨none, ?_, ?_, by simp⟩
    · rw [server.receive.binding_for_loop]; simp only [hge, ↓reduceIte]
    · have : l.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [this]
  | succ n ih =>
    intro i hk hle
    by_cases hi : i.val < l.val.length
    · have hlt : i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; exact hi
      obtain ⟨y, hy, hyv⟩ := ok_of_spec (Slice.index_usize_spec l i hi)
      have hdrop : l.val.drop i.val = y :: l.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi, ← hyv]
      by_cases hs : (key y.key == key k) = true
      · refine ⟨some i, ?_, ?_, ?_⟩
        · rw [server.receive.binding_for_loop]
          simp only [hlt, ↓reduceIte, hy, bind_ok, same_key_spec, hs]
        · rw [hdrop, List.map_cons, List.find?_cons]
          have hb : (binding y).key = key y.key := rfl
          simp only [hb, hs]
          rw [hyv, List.getElem?_eq_getElem hi]
          rfl
        · intro j hj
          cases hj
          exact ⟨Nat.le_refl _, hi⟩
      · obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
          (by scalar_tac))
        have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
        obtain ⟨res, hres, hv, hr⟩ := ih i2 (by omega) (by omega)
        refine ⟨res, ?_, ?_, ?_⟩
        · rw [server.receive.binding_for_loop]
          have hs' : (key y.key == key k) = false := by simpa using hs
          simp only [hlt, ↓reduceIte, hy, bind_ok, same_key_spec, hs', Bool.false_eq_true, hi2]
          exact hres
        · have hs' : (key y.key == key k) = false := by simpa using hs
          have hb : (binding y).key = key y.key := rfl
          rw [← hv, hdrop, List.map_cons, List.find?_cons, hi2', hb, hs']
        · intro j hj
          obtain ⟨h1, h2⟩ := hr j hj
          exact ⟨by omega, h2⟩
    · have hge : ¬ i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; omega
      refine ⟨none, ?_, ?_, by simp⟩
      · rw [server.receive.binding_for_loop]; simp only [hge, ↓reduceIte]
      · have : l.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
        simp [this]

/-- The loop of `configured_duration` from row `i`. -/
theorem configured_loop_spec (l : Slice (server.ClientKey × Duration)) (k : server.ClientKey) :
    ∀ (n : Nat) (i : Usize), l.val.length - i.val ≤ n → i.val ≤ l.val.length →
      ∃ res, server.receive.configured_duration_loop l k i = ok res ∧
        res.map dur = (((l.val.drop i.val).map fun e => (key e.1, dur e.2)).find?
          (fun x => x.1 == key k)).map (·.2) := by
  have hlen : (Slice.len l).val = l.val.length := by simp
  intro n
  induction n with
  | zero =>
    intro i hk hle
    have hge : ¬ i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; omega
    refine ⟨none, ?_, ?_⟩
    · rw [server.receive.configured_duration_loop]; simp only [hge, ↓reduceIte]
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
      by_cases hs : (key y1 == key k) = true
      · refine ⟨some y2, ?_, ?_⟩
        · rw [server.receive.configured_duration_loop]
          have hs2 : key y1 = key k := by simpa using hs
          simp [hlt, hy, same_key_spec, hs2]
        · rw [hdrop]
          simp [hs]
      · obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
          (by scalar_tac))
        have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
        obtain ⟨res, hres, hv⟩ := ih i2 (by omega) (by omega)
        have hs' : (key y1 == key k) = false := by simpa using hs
        refine ⟨res, ?_, ?_⟩
        · rw [server.receive.configured_duration_loop]
          have hs2 : ¬ key y1 = key k := by simpa using hs
          simpa [hlt, hy, same_key_spec, hs2, hi2] using hres
        · rw [hv, hdrop, List.map_cons, List.find?_cons, hi2']
          simp only [hs']
    · have hge : ¬ i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; omega
      refine ⟨none, ?_, ?_⟩
      · rw [server.receive.configured_duration_loop]; simp only [hge, ↓reduceIte]
      · have : l.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
        simp [this]

theorem zero_seconds_spec (d : Duration) :
    server.receive.zero_seconds d = ok (decide (dur d = .seconds 0)) := by
  cases d with
  | Seconds n =>
    simp only [server.receive.zero_seconds, dur, Dhcp.Duration.seconds.injEq, ok.injEq]
    by_cases h : n = 0#u32
    · subst h; simp
    · have : n.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by simpa using e))
      simp [h, this]
  | Infinity => simp [server.receive.zero_seconds, dur]

/-- `policy_duration` is `policyDuration` of a message whose client key is
`k`'s and whose lease time option is `lease`. -/
theorem policy_duration_spec {OUT : Usize} {cfg : server.ServerConfig}
    {c : DhcpEngineSpec.ServerConfig} (hc : Corresponds OUT cfg c) (k : server.ClientKey)
    (lease : Option Duration) (p : server.Pool) (m : DhcpEngineSpec.Message)
    (hk : key k = DhcpEngineSpec.clientKey m) (hl : lease.map dur = m.leaseTime) :
    ∃ d, server.receive.policy_duration cfg k lease p = ok d ∧
      dur d = DhcpEngineSpec.policyDuration c m (pool p) := by
  obtain ⟨cd, hcd, hcv⟩ := configured_loop_spec (alloc.vec.Vec.deref cfg.client_lease_durations)
    k cfg.client_lease_durations.val.length 0#usize (by simp [alloc.vec.Vec.deref])
    (by simp [alloc.vec.Vec.deref])
  have h0 : (0#usize : Usize).val = 0 := rfl
  have hd : (alloc.vec.Vec.deref cfg.client_lease_durations).val =
      cfg.client_lease_durations.val := by simp [alloc.vec.Vec.deref]
  rw [h0, List.drop_zero, hd, ← hc.clientLeaseDurations, hk] at hcv
  unfold server.receive.policy_duration DhcpEngineSpec.policyDuration
  simp only [server.receive.configured_duration, hcd, bind_ok]
  rw [← hcv]
  cases cd with
  | some d => exact ⟨d, rfl, rfl⟩
  | none =>
    simp only [Option.map_none]
    cases lease with
    | none =>
      rw [← hl]
      exact ⟨_, rfl, rfl⟩
    | some w =>
      rw [← hl, hc.honorRequestedLease]
      simp only [Option.map_some]
      cases hr : cfg.lease_requests with
      | Ignored => exact ⟨_, rfl, by simp [honors, pool]⟩
      | Honored =>
        simp only [zero_seconds_spec, bind_ok]
        by_cases hz : dur w = .seconds 0
        · refine ⟨p.default_lease, by simp [hz], by simp [honors, hz, pool]⟩
        · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte, dur_le_spec, bind_ok]
          cases hle : Dhcp.durLe (dur w) (dur p.maximum_lease)
          · exact ⟨_, rfl, by simp [honors, pool, hle]⟩
          · exact ⟨_, rfl, by simp [honors, pool, hle]⟩

section Server

variable {B : Type} {OUT : Usize} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ServerConfig}

/-- `binding_for` on a related server's bindings finds `bindingFor`'s
binding, and a returned row is in range. So `None` comes back exactly
when `bindingFor` is `none`. -/
theorem binding_for_spec {s : server.Server B OUT} {a : DhcpEngineSpec.ServerState}
    (h : Related msg c s a) (k : server.ClientKey) :
    ∃ res, server.receive.binding_for (alloc.vec.Vec.deref s.bindings) k = ok res ∧
      DhcpEngineSpec.bindingFor a (key k) =
        (match res with
        | none => none
        | some j => (s.bindings.val[j.val]?).map binding) ∧
      ∀ j, res = some j → j.val < s.bindings.val.length := by
  obtain ⟨xs, -, rfl⟩ := h.queue
  obtain ⟨res, hres, hv, hr⟩ := binding_for_loop_spec (alloc.vec.Vec.deref s.bindings) k
    s.bindings.val.length 0#usize (by simp [alloc.vec.Vec.deref]) (by simp [alloc.vec.Vec.deref])
  have hd : (alloc.vec.Vec.deref s.bindings).val = s.bindings.val := by
    simp [alloc.vec.Vec.deref]
  refine ⟨res, hres, ?_, fun j hj => by simpa [hd] using (hr j hj).2⟩
  have h0 : (0#usize : Usize).val = 0 := rfl
  rw [h0, List.drop_zero, hd] at hv
  rw [← hv]
  simp only [DhcpEngineSpec.bindingFor, view, List.find?_map]

/-- `binding_for` returns `None` exactly when `bindingFor` is `none`. -/
theorem binding_for_none {s : server.Server B OUT} {a : DhcpEngineSpec.ServerState}
    (h : Related msg c s a) (k : server.ClientKey) {res : Option Usize}
    (hres : server.receive.binding_for (alloc.vec.Vec.deref s.bindings) k = ok res) :
    res = none ↔ DhcpEngineSpec.bindingFor a (key k) = none := by
  obtain ⟨res', hres', hv, hr⟩ := binding_for_spec h k
  rw [hres, ok.injEq] at hres'
  subst hres'
  cases res with
  | none => simp [hv]
  | some j =>
    have hj := hr j rfl
    simp [hv, List.getElem?_eq_getElem hj]

end Server

end DhcpServer

#print axioms DhcpServer.binding_for_spec
#print axioms DhcpServer.binding_for_none
#print axioms DhcpServer.policy_duration_spec
