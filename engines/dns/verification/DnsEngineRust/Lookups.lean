import DnsEngineRust.Connections

/-! # Lookup admission, abort and retained credit

`lookup_step`: a lookup with a handle in use changes nothing; with no room
for its credits it is answered busy at once; an invalid one fails, an
expired one times out, and a valid one begins (`Transition.lookup` and its
four alternatives). `abort_step`: a live connection is lost and closed.
`retained_spec`, `lookup_room_spec` and `credit_room_spec`: the engine's
credit arithmetic is the spec's `retainedCredits`, `LookupRoom` and
`CreditRoom`, with no overflow on any reachable state. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace DnsEngineRust

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

/-! ## Retained credit -/

theorem cast_u64 (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := x.hmax
  have hb : UScalarTy.Usize.numBits ≤ 64 := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  have : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hb
  scalar_tac

theorem cast_u32 (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have : x.val < 2 ^ 32 := by scalar_tac
  simp [UScalarTy.numBits]
  omega

theorem u64_add (x y : U64) (h : x.val + y.val ≤ U64.max) :
    ∃ z : U64, x + y = ok z ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz, hv⟩ := TableProofs.ok_of_spec (U64.add_spec (x := x) (y := y) (by scalar_tac))
  exact ⟨z, hz, hv⟩

theorem retained_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (bound : DnsEngine.retainedCredits s ≤ cfg.maxRetained) :
    ∃ r : U64, Dns.retained st = ok r ∧ r.val = DnsEngine.retainedCredits s := by
  obtain ⟨xs, hx, _⟩ := h.output
  have hr := retained_eq h xs hx
  have hmax : cfg.maxRetained ≤ U64.max := by
    rw [← h.agrees.retained]; scalar_tac
  obtain ⟨ys, hy, -⟩ := h.asked
  have hys := h.asked_length ys hy
  obtain ⟨n, hlen, hn⟩ := QueueProofs.len_spec st.output xs hx
  obtain ⟨m, hlenm, hm⟩ := QueueProofs.len_spec st.asked ys hy
  obtain ⟨q, hq, hqv⟩ := u64_add (UScalar.cast .U64 n) (UScalar.cast .U64 m)
    (by rw [cast_u64, cast_u64]; omega)
  obtain ⟨a, ha, hav⟩ := u64_add q (UScalar.cast .U64 st.connection_count)
    (by rw [hqv, cast_u64, cast_u64, cast_u64]; omega)
  obtain ⟨b, hb, hbv⟩ := u64_add a (UScalar.cast .U64 st.opening_count)
    (by rw [hav, hqv, cast_u64, cast_u64, cast_u64, cast_u64]; omega)
  obtain ⟨c, hc, hcv⟩ := u64_add b st.client_credits
    (by rw [hbv, hav, hqv, cast_u64, cast_u64, cast_u64, cast_u64]; omega)
  refine ⟨c, ?_, ?_⟩
  · simp only [Dns.retained]
    rw [show fictionet_core.queue.Queue.impl.len st.output = ok n from hlen,
      show fictionet_core.queue.Queue.impl.len st.asked = ok m from hlenm]
    simp [lift, hq, ha, hb, hc]
  · rw [hcv, hbv, hav, hqv, cast_u64, cast_u64, cast_u64, cast_u64, hn, hm, hr, hys]

theorem reserve_spec (c : Config P X) :
    ∃ m r : U64, 2#u64 * UScalar.cast .U64 c.work_limit = ok m ∧ m + 1#u64 = ok r ∧
      r.val = 2 * c.work_limit.val + 1 := by
  have hw : c.work_limit.val < 2 ^ 32 := by scalar_tac
  obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec
    (U64.mul_spec (x := 2#u64) (y := UScalar.cast .U64 c.work_limit) (by rw [cast_u32]; scalar_tac))
  obtain ⟨r, hr, hrv⟩ := u64_add m 1#u64 (by rw [hmv, cast_u32]; scalar_tac)
  refine ⟨m, r, hm, hr, ?_⟩
  rw [hrv, hmv, cast_u32]
  rfl

theorem lookup_room_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (bound : DnsEngine.retainedCredits s ≤ cfg.maxRetained) :
    Dns.lookup_room st = ok (decide (DnsEngine.LookupRoom cfg s)) := by
  obtain ⟨r, hr, hrv⟩ := retained_spec h bound
  obtain ⟨mul, res, hmul, hres, hresv⟩ := reserve_spec st.config
  have hw := h.agrees.work
  have hm := h.agrees.retained
  have hl := h.agrees.lookups
  have hcount := h.lookups_length
  unfold Dns.lookup_room
  simp only [lift, bind_ok]
  by_cases full : UScalar.cast .U64 st.lookups.count >= UScalar.cast .U64 st.config.max_lookups
  · have : ¬ DnsEngine.LookupRoom cfg s := by
      unfold DnsEngine.LookupRoom
      have h1 := cast_u64 st.lookups.count
      have h2 : (UScalar.cast .U64 st.config.max_lookups).val = st.config.max_lookups.val :=
        cast_u32 _
      have : (UScalar.cast .U64 st.lookups.count).val ≥
          (UScalar.cast .U64 st.config.max_lookups).val := by scalar_tac
      omega
    simp [full, this]
  simp only [full, ↓reduceIte, hmul, hres, bind_ok]
  have hlt : s.lookups.length < cfg.maxLookups := by
    have h1 := cast_u64 st.lookups.count
    have h2 : (UScalar.cast .U64 st.config.max_lookups).val = st.config.max_lookups.val :=
      cast_u32 _
    have : (UScalar.cast .U64 st.lookups.count).val <
        (UScalar.cast .U64 st.config.max_lookups).val := by scalar_tac
    omega
  by_cases big : res > st.config.max_retained
  · have : ¬ DnsEngine.LookupRoom cfg s := by
      unfold DnsEngine.LookupRoom
      have : res.val > st.config.max_retained.val := by scalar_tac
      omega
    simp [big, this]
  · have hle : res.val ≤ st.config.max_retained.val := by scalar_tac
    obtain ⟨d, hd, hdv⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := st.config.max_retained) (y := res) (by scalar_tac))
    simp only [big, ↓reduceIte, hr, bind_ok, hd]
    congr 1
    unfold DnsEngine.LookupRoom
    apply decide_eq_decide.mpr
    have : r ≤ d ↔ r.val ≤ d.val := by scalar_tac
    rw [this]
    omega

theorem credit_room_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (bound : DnsEngine.retainedCredits s ≤ cfg.maxRetained) :
    Dns.credit_room st = ok (decide (DnsEngine.CreditRoom cfg s)) := by
  obtain ⟨r, hr, hrv⟩ := retained_spec h bound
  have hm := h.agrees.retained
  simp only [Dns.credit_room, hr, bind_ok]
  congr 1
  unfold DnsEngine.CreditRoom
  apply decide_eq_decide.mpr
  have : r < st.config.max_retained ↔ r.val < st.config.max_retained.val := by scalar_tac
  rw [this]
  omega

/-! ## The output queue -/

theorem enqueue_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s) (o : Queued B)
    (live : QueryLive st.lookups o)
    (room : ∀ xs, QueueProofs.Holds st.output xs → xs.length < Q.val) :
    ∃ q', Dns.enqueue st o = ok { st with output := q' } ∧
      Rel cfg { st with output := q' } (DnsEngine.enqueue s (outView cfg st.lookups.rows o)) := by
  obtain ⟨xs, hx, hs, hl⟩ := h.output
  obtain ⟨r, q', hpush, hres⟩ := QueueProofs.push_spec st.output xs hx o
  rcases hres with ⟨_, _, hq⟩ | ⟨full, _, _⟩
  · refine ⟨q', by simp [Dns.enqueue, hpush], { h with output := ⟨xs ++ [o], hq, ?_, ?_⟩ }⟩
    · simp [DnsEngine.enqueue, hs]
    · intro x hx'
      rcases List.mem_append.mp hx' with hm | hm
      · exact hl x hm
      · rw [List.mem_singleton.mp hm]; exact live
  · exact absurd (room xs hx) (by omega)

/-! ## Abort -/

theorem abort_step {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (bound : DnsEngine.retainedCredits s ≤ cfg.maxRetained) (key : U64) :
    ∃ st' s', Dns.step ob st (.AbortConnection key) = ok (none, st') ∧
      DnsEngine.Transition cfg s (.abortConnection key.val) none s' ∧ Rel cfg st' s' := by
  have hany := any_spec table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection key
    (fun row => decide (row.key = key)) (keyIs_test key) st.connections st.connection_count
    h.connectionCount
  have hcond : s.connections.any (fun c => c.key == key.val) =
      (st.connections.val.take st.connection_count.val).any (fun row => decide (row.key = key)) := by
    rw [h.connections, List.any_map]
    congr 1
    funext row
    simp only [Function.comp, connView]
    by_cases e : row.key = key
    · simp [e]
    · have hv : row.key.val ≠ key.val := fun v => e (UScalar.eq_of_val_eq v)
      simp [e, hv]
  cases hb : (st.connections.val.take st.connection_count.val).any (fun row => decide (row.key = key)) with
  | false =>
    refine ⟨st, s, ?_, ?_, h⟩
    · simp [Dns.step, Dns.abort_connection, Dns.has_connection, hany, hb]
    · have := DnsEngine.Transition.abortConnection (cfg := cfg) s key.val
      rw [hcond, hb] at this
      simpa using this
  | true =>
    obtain ⟨st1, run1, h1⟩ := closed_step h key
    have hpos : 0 < st.connection_count.val := by
      cases hc : st.connection_count.val with
      | zero => simp [hc] at hb
      | succ n => omega
    have room : ∀ xs, QueueProofs.Holds st1.output xs → xs.length < Q.val := by
      intro xs hx
      obtain ⟨ys, hy, hys, _⟩ := h.output
      obtain ⟨zs, hz, hzs, _⟩ := h1.output
      have := QueueProofs.holds_unique st1.output xs zs hx hz
      subst this
      have hlen : xs.length ≤ ys.length := by
        have : (DnsEngine.loseConnection s key.val).output.length ≤ s.output.length :=
          List.length_filter_le _ _
        rw [hzs, hys] at this
        simpa using this
      have hr := retained_eq h ys hy
      have := h.capQ
      omega
    obtain ⟨q', runq, hq⟩ := enqueue_spec h1 (.Close key) trivial room
    refine ⟨_, _, ?_, ?_, hq⟩
    · simp [Dns.step, Dns.abort_connection, Dns.has_connection, hany, hb, run1, runq]
    · have := DnsEngine.Transition.abortConnection (cfg := cfg) s key.val
      rw [hcond, hb] at this
      simpa [outView] using this

end DnsEngineRust
