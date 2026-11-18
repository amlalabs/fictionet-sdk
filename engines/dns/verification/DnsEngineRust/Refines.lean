import DnsEngineRust.Admission

/-! # The translated engine refines the DNS engine spec

* `new_starts`: `Dns::new` returns an engine related to the spec's initial
  state `{}` for every configuration within the tables' capacity, and
  refuses exactly the others.
* `step_refines`: from a state related to a reachable spec state, for every
  input the engine takes that the layers below can supply
  (`InputBelow`), `Dns.step` returns normally, and there is a spec
  `Transition` with the same output to a reachable state related to the
  new engine state. This is the spec's own `Interface.Obligations.refines`
  shape, with the engine's values read as the spec's (`inputView`,
  `outView`).
* `credit_room_spec`, `lookup_room_spec` (in `Lookups`): the engine's room
  tests are the spec's `CreditRoom` and `LookupRoom`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false

namespace DnsEngineRust

variable {L S A C Q : Usize} {cfg : DnsEngine.Config}

theorem credits_length (ps : List DnsEngine.Pending) : ps.length ≤ DnsEngine.clientCredits ps := by
  unfold DnsEngine.clientCredits
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.length_cons, Admission.charge_cons, DnsEngine.pendingCredits]
    omega

theorem output_room {st : Dns L S A C Q} {s : DnsEngine.State} (h : Rel cfg st s)
    (room : DnsEngine.retainedCredits s < cfg.maxRetained) :
    ∀ xs, QueueProofs.Holds st.output xs → xs.length < Q.val := by
  intro xs hx
  have hr := retained_eq h xs hx
  have := h.capQ
  omega

theorem begin_step {st : Dns L S A C Q} {s : DnsEngine.State} (h : Rel cfg st s)
    (room : DnsEngine.LookupRoom cfg s) (l : Lookup S) :
    ∃ st', Dns.begin st l = ok st' ∧ Rel cfg st' (DnsEngine.beginLookup cfg s (lookupView l)) := by
  obtain ⟨xs, hx, _⟩ := h.output
  have hr := retained_eq h xs hx
  unfold DnsEngine.LookupRoom at room
  have hlen : s.lookups.length ≤ DnsEngine.clientCredits s.lookups := credits_length _
  have hcount : st.lookup_count.val = s.lookups.length := by
    rw [h.lookups, List.length_map, take_length_le _ _ h.lookupCount]
  have hlt : st.lookup_count.val < L.val := by
    have := h.capL; rw [← h.credits] at hlen; omega
  have hlt' : st.lookup_count < L := by scalar_tac
  obtain ⟨p, hp, hp0, hpr, hpv⟩ := begin_spec (A := A) l st.now st.config.work_limit
    st.config.udp_receive
  obtain ⟨n1, hadd, hv⟩ := add_one_ok st.lookup_count (by scalar_tac)
  obtain ⟨mul, res, hmul, hres, hresv⟩ := reserve_spec st.config
  have hw := h.agrees.work
  have hm := h.agrees.retained
  obtain ⟨cr, hcr, hcrv⟩ := u64_add st.client_credits res (by
    have : cfg.maxRetained ≤ U64.max := by rw [← hm]; scalar_tac
    rw [hresv, hw]; omega)
  refine ⟨{ st with lookup_count := n1, client_credits := cr, lookups := st.lookups.set st.lookup_count p }, ?_, { h with
    lookupCount := (by simp only; omega)
    lookups := ?_
    attemptsBound := ?_
    credits := ?_ }⟩
  · simp only [Dns.begin, hlt', ↓reduceIte, hp, bind_ok, update_ok _ _ _ hlt, hadd, lift, hmul,
      hres, hcr]
  · simp only [DnsEngine.beginLookup, Array.set_val_eq, hv]
    rw [take_set_succ _ _ _ (by rw [array_length]; exact hlt), List.map_append, ← h.lookups]
    simp only [List.map_cons, List.map_nil]
    rw [hpv, h.now, hw]
    simp only [fresh]
    congr 4
    exact Fin.ext h.agrees.udp.symm
  · intro q hq
    simp only [Array.set_val_eq, hv] at hq
    rw [take_set_succ _ _ _ (by rw [array_length]; exact hlt)] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact h.attemptsBound q hq
    · rw [List.mem_singleton.mp hq, hp0]; omega
  · simp only [DnsEngine.beginLookup, DnsEngine.clientCredits, Admission.charge_append,
      Admission.charge_singleton, DnsEngine.pendingCredits]
    rw [hcrv, hresv, h.credits, hw]
    rfl

theorem lookup_step {st : Dns L S A C Q} {s : DnsEngine.State} (h : Rel cfg st s)
    (bound : DnsEngine.retainedCredits s ≤ cfg.maxRetained) (l : Lookup S) :
    ∃ o st' s', Dns.step st (.Lookup l) = ok (o, st') ∧
      DnsEngine.Transition cfg s (.lookup (lookupView l)) (o.map outView) s' ∧ Rel cfg st' s' := by
  have hhandle : (lookupView l).handle = l.handle.val := rfl
  by_cases hdup : ∃ p ∈ s.lookups, p.request.handle = l.handle.val
  · refine ⟨none, st, s, ?_, .duplicateHandle s _ (by rw [hhandle]; exact hdup), h⟩
    simp [Dns.step, Dns.lookup, handle_in_use_spec h, hdup]
  · have hfresh : ∀ p ∈ s.lookups, p.request.handle ≠ (lookupView l).handle := by
      intro p hp he; exact hdup ⟨p, hp, he⟩
    by_cases hroom : DnsEngine.LookupRoom cfg s
    · have hroom' : DnsEngine.retainedCredits s < cfg.maxRetained := by
        unfold DnsEngine.LookupRoom at hroom; omega
      obtain ⟨b, hb, hbv⟩ := lookup_valid_spec l
      have hpre : Dns.step st (.Lookup l) = (do let st' ← Dns.admit st l; ok (none, st')) := by
        simp [Dns.step, Dns.lookup, handle_in_use_spec h, hdup, lookup_room_spec h bound, hroom]
      cases b with
      | false =>
        have hnot : ¬ DnsEngine.Lookup.Valid s (lookupView l) := by
          rw [lookup_valid_iff s _ hfresh]; exact fun hv => by simpa using hbv.mpr hv
        obtain ⟨q', hq, hrel⟩ := enqueue_spec h (.Failed l.handle .BadRequest) (output_room h hroom')
        refine ⟨none, _, _, ?_, .badLookup s _ hnot hfresh hroom, hrel⟩
        rw [hpre]
        simp [Dns.admit, hb, hq]
      | true =>
        have hvalid : DnsEngine.Lookup.Valid s (lookupView l) :=
          (lookup_valid_iff s _ hfresh).mpr (hbv.mp rfl)
        by_cases hdead : l.deadline ≤ st.now
        · obtain ⟨q', hq, hrel⟩ := enqueue_spec h (.Failed l.handle .Timeout) (output_room h hroom')
          have hd : (lookupView l).deadline ≤ s.now := by
            rw [h.now]; show l.deadline.val ≤ st.now.val; scalar_tac
          refine ⟨none, _, _, ?_, .expiredLookup s _ hvalid hd hroom, hrel⟩
          rw [hpre]
          simp [Dns.admit, hb, hdead, hq]
        · obtain ⟨st', hrun, hrel⟩ := begin_step h hroom l
          have hd : s.now < (lookupView l).deadline := by
            rw [h.now]; show st.now.val < l.deadline.val; scalar_tac
          refine ⟨none, st', _, ?_, .lookup s _ hvalid hd hroom, hrel⟩
          rw [hpre]
          simp [Dns.admit, hb, hdead, hrun]
    · refine ⟨some (.Failed l.handle .Busy), st, s, ?_, .busyLookup s _ hfresh hroom, h⟩
      simp [Dns.step, Dns.lookup, handle_in_use_spec h, hdup, lookup_room_spec h bound, hroom]

/-- Every translated step is a spec step, for every input the engine takes. -/
theorem step_refines {st : Dns L S A C Q} {s : DnsEngine.State} (h : Rel cfg st s)
    (hr : DnsEngine.Interface.Reachable cfg s) (i : Input S)
    (hb : DnsEngine.Interface.InputBelow cfg s (inputView i)) :
    ∃ o st' s', Dns.step st i = ok (o, st') ∧
      DnsEngine.Transition cfg s (inputView i) (o.map outView) s' ∧ Rel cfg st' s' ∧
      DnsEngine.Interface.Reachable cfg s' := by
  have bound := (DnsEngine.Interface.reachable_memory hr).retained
  suffices ∃ o st' s', Dns.step st i = ok (o, st') ∧
      DnsEngine.Transition cfg s (inputView i) (o.map outView) s' ∧ Rel cfg st' s' by
    obtain ⟨o, st', s', run, ht, hrel⟩ := this
    exact ⟨o, st', s', run, ht, hrel, .step hr hb ht⟩
  cases i with
  | Lookup l => exact lookup_step h bound l
  | PartialRead key =>
    obtain ⟨run, ht, hrel⟩ := partialRead_step h key
    exact ⟨none, st, s, run, ht, hrel⟩
  | Established c =>
    obtain ⟨hest, room⟩ := hb
    obtain ⟨st', run, hrel⟩ := established_step h c room
    exact ⟨none, st', _, run, .established s _ hest, hrel⟩
  | Closed key =>
    obtain ⟨st', run, hrel⟩ := closed_step h key
    exact ⟨none, st', _, by simp [Dns.step, run], .closed s _, hrel⟩
  | ConnectFailed l r =>
    obtain ⟨st', s', run, ht, hrel⟩ := connectFailed_step h l r
    exact ⟨none, st', s', run, ht, hrel⟩
  | AbortConnection key =>
    obtain ⟨st', s', run, ht, hrel⟩ := abort_step h bound key
    exact ⟨none, st', s', run, ht, hrel⟩
  | ServerIdlePolicy ms =>
    obtain ⟨run, ht, hrel⟩ := serverIdle_step h ms
    exact ⟨none, _, _, run, ht, hrel⟩
  | Entropy id port =>
    obtain ⟨run, ht, hrel⟩ := entropy_step h hb id port
    exact ⟨none, _, _, run, ht, hrel⟩
  | Drain => exact drain_step h

/-! ## Held outputs -/

/-- The engine holds an output to drain exactly when the spec state does. -/
theorem holds_spec {st : Dns L S A C Q} {s : DnsEngine.State} (h : Rel cfg st s) :
    Dns.holds st = ok (decide (s.output ≠ [])) := by
  obtain ⟨xs, hx, hs⟩ := h.output
  simp only [Dns.holds, QueueProofs.is_empty_spec st.output xs hx, bind_ok, hs]
  cases xs <;> simp

/-! ## Construction -/

/-- The configurations `Dns::new` accepts: positive work and credit, a UDP
offer of at least 512, and every table holding `max_retained` entries. -/
def Accepts (L S C Q : Usize) (c : Config) : Prop :=
  0 < c.work_limit.val ∧ 0 < c.max_retained.val ∧ 512 ≤ c.udp_receive.val ∧
    c.max_retained.val ≤ C.val ∧ c.max_retained.val ≤ Q.val ∧ c.max_retained.val ≤ L.val ∧
    S.val ≤ 64

theorem empty_rows (L S A C Q : Usize) :
    ∃ a, core.array.from_fn L (Dns.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizePending L S A C Q) () =
      ok a := by
  have hs := core.array.from_fn.spec L
    (Dns.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizePending L S A C Q) ()
    (fun _ _ => True) (fun _ _ => True) trivial
    (fun i g _ _ => by
      simp [Dns.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizePending,
        Dns.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizePending.call_mut, lookup.empty])
  obtain ⟨a, ha, _⟩ := TableProofs.ok_of_spec hs
  exact ⟨a, ha⟩

/-- `Dns::new` starts in the spec's initial state `{}` for every accepted
configuration, under every spec configuration it agrees with, and refuses
every other configuration. -/
theorem new_starts (c : Config) :
    ∃ r, Dns.new L S A C Q c = ok r ∧
      match r with
      | some st => Accepts L S C Q c ∧ ∀ cfg, Agrees c cfg → Rel cfg st {}
      | none => ¬ Accepts L S C Q c := by
  have hC := cast_u64 C
  have hQ := cast_u64 Q
  have hL := cast_u64 L
  by_cases hacc : Accepts L S C Q c
  · obtain ⟨q, hq, hqh⟩ := QueueProofs.new_spec Output Q
    obtain ⟨a, ha⟩ := empty_rows L S A C Q
    have hacc' := hacc
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hacc'
    have e1 : ¬ c.work_limit.val = 0 := by omega
    have e2 : ¬ c.max_retained.val = 0 := by omega
    have e3 : ¬ c.udp_receive.val < 512 := by omega
    have e4 : ¬ C.val < c.max_retained.val := by omega
    have e5 : ¬ Q.val < c.max_retained.val := by omega
    have e6 : ¬ L.val < c.max_retained.val := by omega
    have e7 : ¬ 64 < S.val := by omega
    refine ⟨some ⟨0#u64, 0#usize, 0#usize, 0#usize, 0#u64, none, none, q, c, a,
      Array.repeat C Connection.ZERO, Array.repeat C Open.ZERO⟩, ?_, hacc, ?_⟩
    · simp [Dns.new, lift, hC, hQ, hL, hq, ha, e1, e2, e3, e4, e5, e6, e7]
    · intro cfg hag
      refine ⟨hag, by rw [← hag.retained]; exact h6, by rw [← hag.retained]; exact h4,
        by rw [← hag.retained]; exact h5, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp,
        ?_, by simp [DnsEngine.clientCredits], by simp, by simp, by simp, by simp, ⟨[], hqh, rfl⟩⟩
      · intro p hp; simp at hp
  · refine ⟨none, ?_, hacc⟩
    unfold Accepts at hacc
    by_cases e1 : c.work_limit.val = 0
    · simp [Dns.new, e1]
    by_cases e2 : c.max_retained.val = 0
    · simp [Dns.new, e2]
    by_cases e3 : c.udp_receive.val < 512
    · simp [Dns.new, e3]
    by_cases e4 : C.val < c.max_retained.val
    · simp [Dns.new, lift, hC, e1, e2, e3, e4]
    by_cases e5 : Q.val < c.max_retained.val
    · simp [Dns.new, lift, hC, hQ, e1, e2, e3, e4, e5]
    by_cases e6 : L.val < c.max_retained.val
    · simp [Dns.new, lift, hC, hQ, hL, e1, e2, e3, e4, e5, e6]
    by_cases e7 : 64 < S.val
    · simp [Dns.new, lift, hC, hQ, hL, e1, e2, e3, e4, e5, e6, e7]
    exact absurd ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩ hacc

end DnsEngineRust
