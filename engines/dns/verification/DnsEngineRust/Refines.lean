import DnsEngineRust.Admission

/-! # The translated engine refines the DNS engine spec: client side, no responses

What is proved so far is partial. `step_refines` covers 9 of the spec's 15
inputs (no `tick`, `message`, `malformed`, `answer`, `replaceZones` or
`reduceUdp`), so no run through it sends a query yet. `Rel` reads the
server side (`zones`, `asked`, `nextHandle`) and a lookup's alias chain
(`aliases`, `aliasesAt`, `seen`) as the spec's empty values, since no Rust
input can change them yet. This is not yet `Interface.Obligations.refines`.

* `new_starts`: `Dns::new` returns an engine related to the spec's initial
  state `{}` for every configuration within the tables' capacity, and
  refuses exactly the others; `new_initial`: under an admitted spec
  configuration that state is the spec's `Initial`.
* `step_refines`: from a state related to a reachable spec state, for every
  input the engine takes that the layers below can supply
  (`InputBelow`), `Dns.step` returns normally, and there is a spec
  `Transition` with the same output to a reachable state related to the
  new engine state. This is the spec's own `Interface.Obligations.refines`
  shape, with the engine's values read as the spec's (`inputView`,
  `emitView`). A drained query carries its question, copied from its
  lookup's slot at the drain (`emit_spec`).
* `credit_room_spec`, `lookup_room_spec` (in `Lookups`): the engine's room
  tests are the spec's `CreditRoom` and `LookupRoom`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false

namespace DnsEngineRust

variable {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

theorem credits_length (ps : List DnsEngine.Pending) : ps.length ≤ DnsEngine.clientCredits ps := by
  unfold DnsEngine.clientCredits
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.length_cons, Admission.charge_cons, DnsEngine.pendingCredits]
    omega

theorem output_room {st : Dns L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (room : DnsEngine.retainedCredits s < cfg.maxRetained) :
    ∀ xs, QueueProofs.Holds st.output xs → xs.length < Q.val := by
  intro xs hx
  have hr := retained_eq h xs hx
  have := h.capQ
  omega

theorem begin_step {st : Dns L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (room : DnsEngine.LookupRoom cfg s) (l : Lookup S) (hnd : (lookupView l).servers.Nodup)
    (hfresh : ∀ p ∈ s.lookups, p.request.handle ≠ (lookupView l).handle) :
    ∃ st', Dns.begin st l = ok st' ∧ Rel cfg st' (DnsEngine.beginLookup cfg s (lookupView l)) := by
  obtain ⟨xs, hx, hs, hlive⟩ := h.output
  have hr := retained_eq h xs hx
  obtain ⟨room1, room⟩ := room
  have hlen : s.lookups.length ≤ DnsEngine.clientCredits s.lookups := credits_length _
  have hcount := h.lookups_length
  have hw := h.agrees.work
  have hm := h.agrees.retained
  have hlt : st.lookups.count.val < L.val := by
    have := h.capL; omega
  obtain ⟨j, hfree, hj, hjL, hjout⟩ := free_spec (Pending.Insts.CoreMarkerCopy S A) st.lookups
    h.lookupsOk hlt
  have hjL' : j < L := by scalar_tac
  obtain ⟨p, hp, hp0, hpr, hps, hpround, hpreq, hpu, hpt, hpnp, hpv⟩ := begin_spec
    (st.lookups.rows.val[j.val]'(by rw [array_length]; exact hjL)) l st.now st.config.work_limit
    st.config.udp_receive
  obtain ⟨sl', htake, hok', hc', hls', hlive', hsame⟩ := take_free_spec
    (Pending.Insts.CoreMarkerCopy S A) st.lookups h.lookupsOk hlt j hj p
  obtain ⟨mul, res, hmul, hres, hresv⟩ := reserve_spec st.config
  obtain ⟨cr, hcr, hcrv⟩ := u64_add st.client_credits res (by
    have : cfg.maxRetained ≤ U64.max := by rw [← hm]; scalar_tac
    rw [hresv, hw]; omega)
  refine ⟨{ st with client_credits := cr, lookups := sl' }, ?_, { h with
    lookupsOk := hok'
    lookups := ?_
    lookupCount := by
      simp only [DnsEngine.beginLookup, List.length_append, List.length_singleton]; omega
    rows := ?_
    handles := ?_
    credits := ?_
    output := ⟨xs, hx, ?_, ?_⟩
    keys := ?_ }⟩
  · simp [Dns.begin, hfree, hjL', Array.index_mut_usize, index_ok _ _ hjL,
      hp, htake, lift, hmul, hres, hcr]
    intro hle; omega
  · simp only [DnsEngine.beginLookup, hlive', List.map_append, ← h.lookups]
    simp only [List.map_cons, List.map_nil]
    rw [hpv, h.now, hw]
    simp only [fresh]
    congr 4
    exact Fin.ext h.agrees.udp.symm
  · intro q hq
    rw [hlive'] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact h.rows q hq
    · rw [List.mem_singleton.mp hq]
      exact { servers := by rw [hpreq]; exact hnd
              attempts := by rw [hp0]; omega
              work := by rw [hps, hpr, hw]; omega
              roundCount := by rw [hpround]; omega
              roundIndex := by rw [hpround]; simp
              roundNodup := by rw [hpround]; simp
              sentIndex := by rw [hps]; simp
              udpSends := by intro i hi; rw [hpu, hps]; simp [sendsTo, Array.repeat, hi]
              tcpSends := by intro i hi; rw [hpt, hps]; simp [sendsTo, Array.repeat, hi]
              preferredIndex := by intro j hj; rw [hpnp] at hj; cases hj }
  · simp only [DnsEngine.beginLookup, List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.mpr ⟨h.handles, List.nodup_singleton _, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    rw [hb]
    exact hfresh q hq
  · simp only [DnsEngine.beginLookup, DnsEngine.clientCredits, Admission.charge_append,
      Admission.charge_singleton, DnsEngine.pendingCredits]
    rw [hcrv, hresv, h.credits, hw]
    rfl
  · show s.output = xs.map (outView sl'.rows)
    rw [hs]
    refine (outView_congr (sl := st.lookups) (fun i hi => by rw [hsame i hi]) xs hlive).symm
  · intro o ho
    have hl := hlive o ho
    cases o with
    | Query r id slot opt =>
      obtain ⟨hi, p, hp, ha⟩ := hl
      exact ⟨by rw [hls']; exact List.mem_append_left _ hi, p, by rw [hsame slot hi]; exact hp, ha⟩
    | _ => trivial
  · simp only [DnsEngine.beginLookup, attemptKeys, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.map_nil, List.append_nil]
    exact h.keys

theorem lookup_step {st : Dns L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (bound : DnsEngine.retainedCredits s ≤ cfg.maxRetained) (l : Lookup S) :
    ∃ o st' s', Dns.step st (.Lookup l) = ok (o, st') ∧
      DnsEngine.Transition cfg s (.lookup (lookupView l)) (o.map emitView) s' ∧
      Rel cfg st' s' := by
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
        obtain ⟨q', hq, hrel⟩ := enqueue_spec h (.Failed l.handle .BadRequest) trivial
          (output_room h hroom')
        refine ⟨none, _, _, ?_, .badLookup s _ hnot hfresh hroom, hrel⟩
        rw [hpre]
        simp [Dns.admit, hb, hq]
      | true =>
        have hvalid : DnsEngine.Lookup.Valid s (lookupView l) :=
          (lookup_valid_iff s _ hfresh).mpr (hbv.mp rfl)
        by_cases hdead : l.deadline ≤ st.now
        · obtain ⟨q', hq, hrel⟩ := enqueue_spec h (.Failed l.handle .Timeout) trivial
            (output_room h hroom')
          have hd : (lookupView l).deadline ≤ s.now := by
            rw [h.now]; show l.deadline.val ≤ st.now.val; scalar_tac
          refine ⟨none, _, _, ?_, .expiredLookup s _ hvalid hd hroom, hrel⟩
          rw [hpre]
          simp [Dns.admit, hb, hdead, hq]
        · obtain ⟨st', hrun, hrel⟩ := begin_step h hroom l hvalid.2.2.1 hfresh
          have hd : s.now < (lookupView l).deadline := by
            rw [h.now]; show st.now.val < l.deadline.val; scalar_tac
          refine ⟨none, st', _, ?_, .lookup s _ hvalid hd hroom, hrel⟩
          rw [hpre]
          simp [Dns.admit, hb, hdead, hrun]
    · refine ⟨some (.Failed l.handle .Busy), st, s, ?_, .busyLookup s _ hfresh hroom, h⟩
      simp [Dns.step, Dns.lookup, handle_in_use_spec h, hdup, lookup_room_spec h bound, hroom]

/-- Every translated step is a spec step, for every input the engine takes.
Each output is read on its own (`emitView`): a query carries its question. -/
theorem step_refines {st : Dns L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (hr : DnsEngine.Interface.Reachable cfg s) (i : Input S)
    (hb : DnsEngine.Interface.InputBelow cfg s (inputView i)) :
    ∃ o st' s', Dns.step st i = ok (o, st') ∧
      DnsEngine.Transition cfg s (inputView i) (o.map emitView) s' ∧
      Rel cfg st' s' ∧ DnsEngine.Interface.Reachable cfg s' := by
  have bound := (DnsEngine.Interface.reachable_memory hr).retained
  suffices ∃ o st' s', Dns.step st i = ok (o, st') ∧
      DnsEngine.Transition cfg s (inputView i) (o.map emitView) s' ∧
      Rel cfg st' s' by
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
  | Drain =>
    obtain ⟨o, st', s', run, ht, hrel, _⟩ := drain_step h
    exact ⟨o, st', s', run, ht, hrel⟩

/-- A drained query is complete: for a drain that returns
`Query { route, id, question, opt }`, the spec drains exactly the standard
query of that route, ID, question and OPT. Nothing about it is read from
the engine afterwards. -/
theorem drain_query {st : Dns L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (hr : DnsEngine.Interface.Reachable cfg s) {r : Route} {id : U16} {q : Question}
    {opt : Option U16} {st' : Dns L S A C Q P X}
    (run : Dns.step st .Drain = ok (some (.Query r id q opt), st')) :
    ∃ s', DnsEngine.Transition cfg s .drain (some (.query (routeView r)
        (DnsEngine.queryMessage ⟨routeView r, fin16 id, questionView q, optView opt, 0⟩))) s' ∧
      Rel cfg st' s' ∧ DnsEngine.Interface.Reachable cfg s' := by
  obtain ⟨o, st'', s', run', ht, hrel, _⟩ := drain_step h
  rw [run] at run'
  simp only [ok.injEq, Prod.mk.injEq] at run'
  obtain ⟨rfl, rfl⟩ := run'
  exact ⟨s', ht, hrel, .step (i := .drain) hr trivial ht⟩

/-! ## Held outputs -/

/-- The engine holds an output to drain exactly when the spec state does. -/
theorem holds_spec {st : Dns L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s) :
    Dns.holds st = ok (decide (s.output ≠ [])) := by
  obtain ⟨xs, hx, hs, _⟩ := h.output
  simp only [Dns.holds, QueueProofs.is_empty_spec st.output xs hx, bind_ok, hs]
  cases xs <;> simp

/-! ## Construction -/

/-- The configurations `Dns::new` accepts, in the order it checks them:
positive work and credit, a UDP offer of at least 512, a positive lookup
limit the lookup table holds, the output queue and the connection table
holding `max_retained` entries, a lookup's rows holding its `work_limit`
sends, the spec's ranges for the retry timers and limit, a TCP wait below
the clock limit, the counts within their tables, the slot numbers and the
excluded ports below 64512, and the source ports of `max_lookups *
work_limit` in-flight transmissions with the excluded ports fitting the
ports from 1024 up, and every source a bound endpoint (a port that is not
0, as `Endpoint.Valid` asks). -/
theorem portless_source_loop_spec (c : Config P X) (hc : c.source_count.val ≤ P.val) :
    ∀ (n : Nat) (k : Usize), c.source_count.val - k.val = n → k.val ≤ c.source_count.val →
      Config.portless_source_loop c k = ok (decide
        (∃ e ∈ (c.sources.val.take c.source_count.val).drop k.val, e.port.val = 0)) := by
  intro n
  induction n with
  | zero =>
    intro k hn hle
    have he : k.val = c.source_count.val := by omega
    have hnot : ¬ k < c.source_count := by scalar_tac
    rw [Config.portless_source_loop]
    have : (c.sources.val.take c.source_count.val).drop k.val = [] := by
      apply List.drop_eq_nil_of_le
      simp [he]
    simp [hnot, this]
  | succ n ih =>
    intro k hn hle
    have hlt : k < c.source_count := by scalar_tac
    have hP : k < P := by scalar_tac
    have hPv : k.val < P.val := by scalar_tac
    obtain ⟨k1, hadd, hv⟩ := add_one_ok k (by scalar_tac)
    have hlen : k.val < (c.sources.val.take c.source_count.val).length := by
      simp [array_length]; omega
    have hdrop : (c.sources.val.take c.source_count.val).drop k.val =
        c.sources.val[k.val]'(by rw [array_length]; exact hPv) ::
          (c.sources.val.take c.source_count.val).drop k1.val := by
      rw [List.drop_eq_getElem_cons hlen, hv]
      simp
    rw [Config.portless_source_loop]
    simp only [hlt, hP, ↓reduceIte, index_ok c.sources k hPv, bind_ok]
    by_cases hz : (c.sources.val[k.val]'(by rw [array_length]; exact hPv)).port = 0#u16
    · simp only [hz, ↓reduceIte, hdrop]
      simp [hz]
    · have hz' : (c.sources.val[k.val]'(by rw [array_length]; exact hPv)).port.val ≠ 0 := by
        intro h0; apply hz; scalar_tac
      simp only [hz, ↓reduceIte, hadd, bind_ok, hdrop]
      rw [ih k1 (by omega) (by omega)]
      simp [hz']

/-- `Config::portless_source`: true exactly when one of the first
`source_count` source rows has port 0. -/
theorem portless_source_spec (c : Config P X) (hc : c.source_count.val ≤ P.val) :
    Config.portless_source c = ok (decide
      (∃ e ∈ c.sources.val.take c.source_count.val, e.port.val = 0)) := by
  have := portless_source_loop_spec c hc _ 0#usize rfl (by simp)
  simpa [Config.portless_source] using this

def Accepts (L S A C Q : Usize) {P X : Usize} (c : Config P X) : Prop :=
  0 < c.work_limit.val ∧ 0 < c.max_retained.val ∧ 512 ≤ c.udp_receive.val ∧
    0 < c.max_lookups.val ∧ c.max_lookups.val ≤ L.val ∧
    c.max_retained.val ≤ C.val ∧ c.max_retained.val ≤ Q.val ∧
    S.val ≤ 64 ∧ c.work_limit.val ≤ A.val ∧
    2000 ≤ c.udp_minimum.val ∧ c.udp_minimum.val ≤ 5000 ∧
    5000 ≤ c.no_history.val ∧ c.no_history.val ≤ 10000 ∧
    0 < c.retry_limit.val ∧ 0 < c.tcp_wait.val ∧ c.tcp_wait.val < clockLimit ∧
    c.source_count.val ≤ P.val ∧ c.excluded_count.val ≤ X.val ∧
    L.val < 64512 ∧ c.excluded_count.val < 64512 ∧
    c.max_lookups.val * c.work_limit.val + c.excluded_count.val < 64512 ∧
    ∀ e ∈ c.sources.val.take c.source_count.val, 0 < e.port.val

theorem empty_row (S A : Usize) : ∃ p, lookup.empty S A = ok p := ⟨_, rfl⟩

theorem cast_u64_u32 (x : U32) : (UScalar.cast .U64 x).val = x.val := cast_u32 x

/-- The in-flight transmissions `Dns::new` counts: `max_lookups *
work_limit` plus the excluded ports, which cannot overflow. -/
theorem in_flight_ok (m w : U32) (e : Usize) (he : e.val < 64512) :
    ∃ k t : U64, UScalar.cast .U64 m * UScalar.cast .U64 w = ok k ∧
      k + UScalar.cast .U64 e = ok t ∧ t.val = m.val * w.val + e.val := by
  have hmv := cast_u64_u32 m
  have hwv := cast_u64_u32 w
  have hev := cast_u64 e
  have hm : m.val < 2 ^ 32 := by scalar_tac
  have hw : w.val < 2 ^ 32 := by scalar_tac
  have hprod : m.val * w.val < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hm hw
  obtain ⟨k, hk, hkv⟩ := TableProofs.ok_of_spec
    (U64.mul_spec (x := UScalar.cast .U64 m) (y := UScalar.cast .U64 w) (by
      rw [hmv, hwv]; scalar_tac))
  obtain ⟨t, ht, htv⟩ := TableProofs.ok_of_spec
    (U64.add_spec (x := k) (y := UScalar.cast .U64 e) (by rw [hkv, hmv, hwv, hev]; scalar_tac))
  refine ⟨k, t, hk, ht, ?_⟩
  rw [htv, hkv, hmv, hwv, hev]

/-- `Dns::new` starts in the spec's initial state `{}` for every accepted
configuration, under every spec configuration it agrees with, and refuses
every other configuration. -/
theorem new_starts (c : Config P X) :
    ∃ r, Dns.new L S A C Q c = ok r ∧
      match r with
      | some st => Accepts L S A C Q c ∧ ∀ cfg, Agrees c cfg → Rel cfg st {}
      | none => ¬ Accepts L S A C Q c := by
  have hC := cast_u64 C
  have hQ := cast_u64 Q
  have hL := cast_u64 L
  have hA := cast_u64 A
  have hE := cast_u64 c.excluded_count
  have hW := cast_u64_u32 c.work_limit
  have hM := cast_u64_u32 c.max_lookups
  have hP : HIGH_PORTS.val = 64512 := by simp [HIGH_PORTS]
  have hK : CLOCK_LIMIT.val = clockLimit := by simp [CLOCK_LIMIT, clockLimit]
  by_cases hacc : Accepts L S A C Q c
  · obtain ⟨q, hq, hqh⟩ := QueueProofs.new_spec Queued Q
    have hacc' := hacc
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22⟩ := hacc'
    have e22 : Config.portless_source c = ok false := by
      rw [portless_source_spec c h17]
      simp only [ok.injEq, decide_eq_false_iff_not, not_exists, not_and]
      intro e he; have := h22 e he; omega
    obtain ⟨p, hp⟩ := empty_row S A
    obtain ⟨sl, hsl, hslok, hslc, hsll⟩ := new_spec (N := L) (Pending.Insts.CoreMarkerCopy S A) p
      (by omega)
    obtain ⟨rt, hrt, hrtok, hrtc, hrtl⟩ := new_spec (N := 1024#usize) Rtt.Insts.CoreMarkerCopy
      Rtt.ZERO (by simp)
    obtain ⟨k, t, hk, ht, htv⟩ := in_flight_ok c.max_lookups c.work_limit c.excluded_count h20
    have e1 : ¬ c.work_limit.val = 0 := by omega
    have e2 : ¬ c.max_retained.val = 0 := by omega
    have e3 : ¬ c.udp_receive.val < 512 := by omega
    have e4 : ¬ c.max_lookups.val = 0 := by omega
    have e5 : ¬ L.val < c.max_lookups.val := by omega
    have e6 : ¬ C.val < c.max_retained.val := by omega
    have e7 : ¬ Q.val < c.max_retained.val := by omega
    have e8 : ¬ 64 < S.val := by omega
    have e9 : ¬ A.val < c.work_limit.val := by omega
    have e10 : ¬ c.udp_minimum.val < 2000 := by omega
    have e11 : ¬ 5000 < c.udp_minimum.val := by omega
    have e12 : ¬ c.no_history.val < 5000 := by omega
    have e13 : ¬ 10000 < c.no_history.val := by omega
    have e14 : ¬ c.retry_limit.val = 0 := by omega
    have e15 : ¬ c.tcp_wait.val = 0 := by omega
    have e16 : ¬ clockLimit ≤ c.tcp_wait.val := by omega
    have e17 : ¬ P.val < c.source_count.val := by omega
    have e18 : ¬ X.val < c.excluded_count.val := by omega
    have e19 : ¬ 64512 ≤ L.val := by omega
    have e20 : ¬ 64512 ≤ c.excluded_count.val := by omega
    have e21 : ¬ 64512 ≤ t.val := by omega
    refine ⟨some ⟨0#u64, 0#usize, 0#usize, 0#u64, none, none, q, c, sl, rt,
      Array.repeat C Connection.ZERO, Array.repeat C Open.ZERO⟩, ?_, hacc, ?_⟩
    · simp [Dns.new, lift, hC, hQ, hL, hA, hE, hW, hM, hP, hK, hk, ht, hq, hp, hsl, hrt,
        e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19,
        e20, e21, e22]
    · intro cfg hag
      have hex : cfg.excludedPorts.length = c.excluded_count.val := by
        rw [hag.excluded, List.length_map, List.length_take, array_length]; omega
      exact ⟨hag, (by rw [← hag.lookups]; exact h5), (by rw [← hag.retained]; exact h6),
        (by rw [← hag.retained]; exact h7), (by rw [← hag.work]; exact h9), h8,
        (by rw [hex, ← hag.lookups, ← hag.work]; exact h21), (by simp), h16, rfl, rfl, rfl, rfl,
        hrtok, (by simp [hrtl]), (by simp [hrtl]), rfl, rfl,
        hslok, (by simp [hsll]), (by simp), (by intro p hp; simp [hsll] at hp), (by simp),
        (by simp [DnsEngine.clientCredits]), (by simp), (by simp), (by simp), (by simp),
        ⟨[], hqh, rfl, by simp⟩, by simp [attemptKeys]⟩
  · refine ⟨none, ?_, hacc⟩
    unfold Accepts at hacc
    by_cases e1 : c.work_limit.val = 0
    · simp [Dns.new, e1]
    by_cases e2 : c.max_retained.val = 0
    · simp [Dns.new, e2]
    by_cases e3 : c.udp_receive.val < 512
    · simp [Dns.new, e3]
    by_cases e4 : c.max_lookups.val = 0
    · have : c.max_lookups = 0#u32 := by scalar_tac
      simp [Dns.new, lift, e1, e2, e3, this]
    by_cases e5 : L.val < c.max_lookups.val
    · simp [Dns.new, lift, hL, hM, e1, e2, e3, e4, e5]
    by_cases e6 : C.val < c.max_retained.val
    · simp [Dns.new, lift, hL, hM, hC, e1, e2, e3, e4, e5, e6]
    by_cases e7 : Q.val < c.max_retained.val
    · simp [Dns.new, lift, hL, hM, hC, hQ, e1, e2, e3, e4, e5, e6, e7]
    by_cases e8 : 64 < S.val
    · simp [Dns.new, lift, hL, hM, hC, hQ, e1, e2, e3, e4, e5, e6, e7, e8]
    by_cases e9 : A.val < c.work_limit.val
    · simp [Dns.new, lift, hL, hM, hC, hQ, hA, hW, e1, e2, e3, e4, e5, e6, e7, e8, e9]
    have pre : ∀ r, (Dns.new L S A C Q c = ok r) ↔ ((
        if (c.udp_minimum < 2000#u32) || (c.udp_minimum > 5000#u32) then ok none else
        if (c.no_history < 5000#u32) || (c.no_history > 10000#u32) then ok none else
        if ((c.retry_limit = 0#u32) || (c.tcp_wait = 0#u64)) || (c.tcp_wait >= CLOCK_LIMIT)
        then ok none else
        if (c.source_count > P) || (c.excluded_count > X) then ok none else
        if (UScalar.cast .U64 L >= HIGH_PORTS) || (UScalar.cast .U64 c.excluded_count >= HIGH_PORTS)
        then ok none else do
          let k ← UScalar.cast .U64 c.max_lookups * UScalar.cast .U64 c.work_limit
          let t ← k + UScalar.cast .U64 c.excluded_count
          if t >= HIGH_PORTS then ok none else do
            let b ← Config.portless_source c
            if b then ok none else do
            let q ← fictionet_core.queue.Queue.new Queued Q
            let p ← lookup.empty S A
            let s ← slots.Slots.new L (Pending.Insts.CoreMarkerCopy S A) p
            let s1 ← slots.Slots.new 1024#usize Rtt.Insts.CoreMarkerCopy Rtt.ZERO
            ok (some (⟨0#u64, 0#usize, 0#usize, 0#u64, none, none, q, c, s, s1,
              Array.repeat C Connection.ZERO, Array.repeat C Open.ZERO⟩ : Dns L S A C Q P X)))
              = ok r) := by
      intro r
      simp [Dns.new, lift, hL, hM, hC, hQ, hA, hW, e1, e2, e3, e4, e5, e6, e7, e8, e9]
    rw [pre]
    by_cases e10 : c.udp_minimum.val < 2000 ∨ 5000 < c.udp_minimum.val
    · simp only [show ((c.udp_minimum < 2000#u32) || (c.udp_minimum > 5000#u32)) = true by
        rcases e10 with e | e <;> simp [e], ↓reduceIte]
    simp only [show ((c.udp_minimum < 2000#u32) || (c.udp_minimum > 5000#u32)) = false by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; constructor <;> scalar_tac,
      Bool.false_eq_true, ↓reduceIte]
    by_cases e11 : c.no_history.val < 5000 ∨ 10000 < c.no_history.val
    · simp only [show ((c.no_history < 5000#u32) || (c.no_history > 10000#u32)) = true by
        rcases e11 with e | e <;> simp [e], ↓reduceIte]
    simp only [show ((c.no_history < 5000#u32) || (c.no_history > 10000#u32)) = false by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; constructor <;> scalar_tac,
      Bool.false_eq_true, ↓reduceIte]
    by_cases e12 : c.retry_limit.val = 0 ∨ c.tcp_wait.val = 0 ∨ clockLimit ≤ c.tcp_wait.val
    · simp only [show (((c.retry_limit = 0#u32) || (c.tcp_wait = 0#u64)) ||
          (c.tcp_wait >= CLOCK_LIMIT)) = true by
        rcases e12 with e | e | e
        · have : c.retry_limit = 0#u32 := by scalar_tac
          simp [this]
        · have : c.tcp_wait = 0#u64 := by scalar_tac
          simp [this]
        · have : c.tcp_wait >= CLOCK_LIMIT := by scalar_tac
          simp [this], ↓reduceIte]
    simp only [show (((c.retry_limit = 0#u32) || (c.tcp_wait = 0#u64)) ||
        (c.tcp_wait >= CLOCK_LIMIT)) = false by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> scalar_tac,
      Bool.false_eq_true, ↓reduceIte]
    by_cases e13 : P.val < c.source_count.val ∨ X.val < c.excluded_count.val
    · simp only [show ((c.source_count > P) || (c.excluded_count > X)) = true by
        rcases e13 with e | e <;> simp [e], ↓reduceIte]
    simp only [show ((c.source_count > P) || (c.excluded_count > X)) = false by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; constructor <;> scalar_tac,
      Bool.false_eq_true, ↓reduceIte]
    by_cases e14 : 64512 ≤ L.val ∨ 64512 ≤ c.excluded_count.val
    · simp only [show ((UScalar.cast .U64 L >= HIGH_PORTS) ||
          (UScalar.cast .U64 c.excluded_count >= HIGH_PORTS)) = true by
        rcases e14 with e | e <;> simp [e] <;> scalar_tac, ↓reduceIte]
    simp only [show ((UScalar.cast .U64 L >= HIGH_PORTS) ||
        (UScalar.cast .U64 c.excluded_count >= HIGH_PORTS)) = false by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; constructor <;> scalar_tac,
      Bool.false_eq_true, ↓reduceIte]
    obtain ⟨k, t, hk, ht, htv⟩ := in_flight_ok c.max_lookups c.work_limit c.excluded_count
      (by omega)
    simp only [hk, ht, bind_ok]
    by_cases e15 : 64512 ≤ t.val
    · simp only [show t >= HIGH_PORTS by scalar_tac, decide_true, ↓reduceIte]
    simp only [show ¬ (t >= HIGH_PORTS) by scalar_tac, ↓reduceIte]
    have hsc : c.source_count.val ≤ P.val := by omega
    have e16 : ∃ e ∈ c.sources.val.take c.source_count.val, e.port.val = 0 := by
      apply Classical.byContradiction
      intro hn
      simp only [not_exists, not_and] at hn
      exact hacc ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, fun e he => by have := hn e he; omega⟩
    simp [portless_source_spec c hsc, e16]

/-- Under an admitted spec configuration, the state `Dns::new` starts in
is the spec's `Initial`. -/
theorem new_initial (c : Config P X) (cfg : DnsEngine.Config) (hag : Agrees c cfg)
    (hadm : DnsEngine.Interface.Admitted cfg) (hacc : Accepts L S A C Q c) :
    ∃ st, Dns.new L S A C Q c = ok (some st) ∧ DnsEngine.Initial cfg {} ∧ Rel cfg st {} := by
  obtain ⟨r, hr, hm⟩ := new_starts (L := L) (S := S) (A := A) (C := C) (Q := Q) c
  cases r with
  | none => exact absurd hacc hm
  | some st => exact ⟨st, hr, ⟨hadm.1, rfl⟩, hm.2 cfg hag⟩

/-- Every spec configuration an accepted engine configuration agrees with
is admitted, given what IP and the listener table supply and the engine
does not hold: each source address is one of the host's unicast
addresses, and the listeners (none of which the client side reads) meet
the listener parts of `Config.Valid` and `ReplySources`. The source parts
of `Config.Valid` come from `Accepts` (no source has port 0) and `Agrees`. -/
theorem accepts_admitted (c : Config P X) (hacc : Accepts L S A C Q c) (cfg : DnsEngine.Config)
    (hag : Agrees c cfg) (hsrc : ∀ e ∈ cfg.sources, e.addr ∈ cfg.unicastAddresses)
    (h53 : cfg.listeners ≠ [] → ∃ e ∈ cfg.listeners, e.port.val = 53)
    (hlv : ∀ e ∈ cfg.listeners, DnsEngine.Endpoint.Valid e)
    (hrep : DnsEngine.Interface.ReplySources cfg) :
    DnsEngine.Interface.Admitted cfg := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hport⟩ := hacc
  refine ⟨⟨h53, fun e he => ⟨?_, hsrc e he⟩, hlv⟩, hrep⟩
  rw [hag.sources] at he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  exact (epView_valid x).mpr (hport x hx)

/-- `new_initial` for every spec configuration an accepted engine
configuration agrees with, under `accepts_admitted`'s conditions on what
the engine does not hold. -/
theorem new_initial_of_accepts (c : Config P X) (hacc : Accepts L S A C Q c)
    (cfg : DnsEngine.Config) (hag : Agrees c cfg)
    (hsrc : ∀ e ∈ cfg.sources, e.addr ∈ cfg.unicastAddresses)
    (h53 : cfg.listeners ≠ [] → ∃ e ∈ cfg.listeners, e.port.val = 53)
    (hlv : ∀ e ∈ cfg.listeners, DnsEngine.Endpoint.Valid e)
    (hrep : DnsEngine.Interface.ReplySources cfg) :
    ∃ st, Dns.new L S A C Q c = ok (some st) ∧ DnsEngine.Initial cfg {} ∧ Rel cfg st {} :=
  new_initial c cfg hag (accepts_admitted c hacc cfg hag hsrc h53 hlv hrep) hacc

/-- Corollary: every accepted configuration agrees with some admitted spec
configuration (no listeners, the sources as the engine holds them, and
their addresses as the unicast addresses IP offers), so the set of
configurations `new_initial` applies to is not empty. -/
theorem accepts_admitted_exists (c : Config P X) (hacc : Accepts L S A C Q c) :
    ∃ cfg, Agrees c cfg ∧ DnsEngine.Interface.Admitted cfg := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22⟩ := hacc
  let srcs := (c.sources.val.take c.source_count.val).map epView
  let cfg : DnsEngine.Config :=
    { udpMinimum := c.udp_minimum.val
      udpMinimumRange := ⟨h10, h11⟩
      retryLimit := c.retry_limit.val
      retryLimitPositive := h14
      workLimit := c.work_limit.val
      workPositive := h1
      maxLookups := c.max_lookups.val
      maxLookupsPositive := h4
      maxRetained := c.max_retained.val
      maxRetainedPositive := h2
      serverIdle := c.server_idle.val
      tcpWait := c.tcp_wait.val
      tcpWaitPositive := h15
      udpReceive := fin16 c.udp_receive
      udpReceiveAtLeast := h3
      noHistory := c.no_history.val
      noHistoryRange := ⟨h12, h13⟩
      listeners := []
      sources := srcs
      unicastAddresses := srcs.map (fun e => e.addr)
      excludedPorts := (c.excluded.val.take c.excluded_count.val).map fin16 }
  refine ⟨cfg, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h17, rfl, h18, rfl⟩,
    ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · intro h; exact absurd rfl h
  · intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact ⟨(epView_valid x).mpr (h22 x hx), List.mem_map.mpr ⟨_, he, rfl⟩⟩
  · intro e he; simp [cfg] at he
  · intro l hl; simp [cfg] at hl

end DnsEngineRust
