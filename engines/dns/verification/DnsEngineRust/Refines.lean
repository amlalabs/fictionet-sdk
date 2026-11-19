import DnsEngineRust.Admission

/-! # Construction, the lookup step and held outputs

* `new_starts`: `Dns::new` returns an engine related to the spec's initial
  state `{}` for every configuration within the tables' capacity, and
  refuses exactly the others; `new_initial`: under an admitted spec
  configuration that state is the spec's `Initial`.
* `lookup_step`, `holds_spec`, and the room tests `credit_room_spec`,
  `lookup_room_spec` (in `Lookups`).

The whole-step theorem `step_refines` is in `Step`, after `tick`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace DnsEngineRust

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

theorem credits_length (ps : List DnsEngine.Pending) : ps.length ≤ DnsEngine.clientCredits ps := by
  unfold DnsEngine.clientCredits
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.length_cons, Admission.charge_cons, DnsEngine.pendingCredits]
    omega

theorem output_room {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (room : DnsEngine.retainedCredits s < cfg.maxRetained) :
    ∀ xs, QueueProofs.Holds st.output xs → xs.length < Q.val := by
  intro xs hx
  have hr := retained_eq h xs hx
  have := h.capQ
  omega

theorem begin_step {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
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
  · show s.output = xs.map (outView cfg sl'.rows)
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

theorem lookup_step {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (bound : DnsEngine.retainedCredits s ≤ cfg.maxRetained) (l : Lookup S) :
    ∃ o st' s', Dns.step ob st (.Lookup l) = ok (o, st') ∧
      DnsEngine.Transition cfg s (.lookup (lookupView l)) (o.map (emitView cfg)) s' ∧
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
      have hpre : Dns.step ob st (.Lookup l) = (do let st' ← Dns.admit st l; ok (none, st')) := by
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

/-! ## Held outputs -/

/-- The engine holds an output to drain exactly when the spec state does. -/
theorem holds_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s) :
    Dns.holds st = ok (decide (s.output ≠ [])) := by
  obtain ⟨xs, hx, hs, _⟩ := h.output
  simp only [Dns.holds, QueueProofs.is_empty_spec st.output xs hx, bind_ok, hs]
  cases xs <;> simp

/-! ## Construction -/

/-! ### The tables (`Config::tables_valid`) -/

theorem onPort_test (p : U16) (row : Endpoint) :
    table.OnPort.Insts.Fictionet_engine_dnsTableTestEndpoint.test p row =
      ok (decide (row.port = p)) := rfl

/-- `table::any` with `OnPort`: some row on the port. -/
theorem any_onPort (rows : Array Endpoint P) (n : Usize) (hn : n.val ≤ P.val) (p : U16) :
    table.any table.OnPort.Insts.Fictionet_engine_dnsTableTestEndpoint rows n p =
      ok (decide (∃ e ∈ rows.val.take n.val, e.port.val = p.val)) := by
  rw [any_spec table.OnPort.Insts.Fictionet_engine_dnsTableTestEndpoint p
    (fun row => decide (row.port = p)) (onPort_test p) rows n hn]
  congr 1
  simp only [List.any_eq, decide_eq_decide, UScalar.eq_equiv, decide_eq_true_eq]

theorem addressOf_test (e : Endpoint) (row : Address) :
    table.AddressOf.Insts.Fictionet_engine_dnsTableTestAddress.test e row =
      ok (decide (addressView row = addrView e)) := by
  show Address.is_of row e = _
  unfold Address.is_of
  rw [same_addr_spec]
  rfl

theorem foreign_test (u : Array Address P) (n : Usize) (hn : n.val ≤ P.val) (row : Endpoint) :
    table.Foreign.Insts.Fictionet_engine_dnsTableTestEndpoint.test
        ({ unicast := u, count := n } : table.Foreign P) row =
      ok (decide (addrView row ∉ (u.val.take n.val).map addressView)) := by
  unfold table.Foreign.Insts.Fictionet_engine_dnsTableTestEndpoint.test
  rw [any_spec table.AddressOf.Insts.Fictionet_engine_dnsTableTestAddress row
    (fun a => decide (addressView a = addrView row)) (addressOf_test row) u n hn]
  simp only [bind_ok, List.any_eq, decide_eq_true_eq, List.mem_map]

/-- `table::any` with `Foreign`: some row whose address is not one of the
unicast addresses. -/
theorem any_foreign (rows : Array Endpoint P) (k : Usize) (hk : k.val ≤ P.val)
    (u : Array Address P) (n : Usize) (hn : n.val ≤ P.val) :
    table.any (table.Foreign.Insts.Fictionet_engine_dnsTableTestEndpoint P) rows k
        ({ unicast := u, count := n } : table.Foreign P) =
      ok (decide (∃ e ∈ rows.val.take k.val,
        addrView e ∉ (u.val.take n.val).map addressView)) := by
  rw [any_spec (table.Foreign.Insts.Fictionet_engine_dnsTableTestEndpoint P) _
    (fun row => decide (addrView row ∉ (u.val.take n.val).map addressView))
    (foreign_test u n hn) rows k hk]
  congr 1
  simp only [List.any_eq, decide_eq_decide, decide_eq_true_eq]

/-- The parts of `Config.Valid` and `ReplySources` that `Dns::new` checks on
the tables: every source has a port (`Endpoint.Valid`) and one of the
host's unicast addresses, no listener has port 0, and when anything
listens, the host has a unicast address and one listener is on port 53. -/
def TablesValid (c : Config P X) : Prop :=
  (∀ e ∈ c.sources.val.take c.source_count.val, 0 < e.port.val) ∧
  (∀ e ∈ c.sources.val.take c.source_count.val,
    addrView e ∈ (c.unicast.val.take c.unicast_count.val).map addressView) ∧
  (∀ e ∈ c.listeners.val.take c.listener_count.val, 0 < e.port.val) ∧
  (0 < c.listener_count.val → 0 < c.unicast_count.val ∧
    ∃ e ∈ c.listeners.val.take c.listener_count.val, e.port.val = 53)

open Classical in
theorem tables_valid_spec (c : Config P X) (hs : c.source_count.val ≤ P.val)
    (hl : c.listener_count.val ≤ P.val) (hu : c.unicast_count.val ≤ P.val) :
    Config.tables_valid c = ok (decide (TablesValid c)) := by
  unfold Config.tables_valid
  rw [any_onPort c.sources c.source_count hs 0#u16]
  by_cases h1 : ∃ e ∈ c.sources.val.take c.source_count.val, e.port.val = (0#u16).val
  · have h1' : ¬ ∀ e ∈ c.sources.val.take c.source_count.val, 0 < e.port.val := by
      obtain ⟨e, he, h0⟩ := h1
      intro hall; have := hall e he; simp at h0; omega
    simp only [h1, decide_true, bind_ok, ↓reduceIte]
    exact congrArg ok (decide_eq_false fun hv => h1' hv.1).symm
  have h1' : ∀ e ∈ c.sources.val.take c.source_count.val, 0 < e.port.val := by
    intro e he
    have : ¬ e.port.val = 0 := fun h0 => h1 ⟨e, he, by simp [h0]⟩
    omega
  simp only [h1, decide_false, bind_ok, Bool.false_eq_true, ↓reduceIte]
  rw [any_foreign c.sources c.source_count hs c.unicast c.unicast_count hu]
  by_cases h2 : ∃ e ∈ c.sources.val.take c.source_count.val,
      addrView e ∉ (c.unicast.val.take c.unicast_count.val).map addressView
  · have h2' : ¬ ∀ e ∈ c.sources.val.take c.source_count.val,
        addrView e ∈ (c.unicast.val.take c.unicast_count.val).map addressView := by
      obtain ⟨e, he, hn⟩ := h2
      intro hall; exact hn (hall e he)
    simp only [h2, decide_true, bind_ok, ↓reduceIte]
    exact congrArg ok (decide_eq_false fun hv => h2' hv.2.1).symm
  have h2' : ∀ e ∈ c.sources.val.take c.source_count.val,
      addrView e ∈ (c.unicast.val.take c.unicast_count.val).map addressView := by
    intro e he
    by_contra hn
    exact h2 ⟨e, he, hn⟩
  simp only [h2, decide_false, bind_ok, Bool.false_eq_true, ↓reduceIte]
  rw [any_onPort c.listeners c.listener_count hl 0#u16]
  by_cases h3 : ∃ e ∈ c.listeners.val.take c.listener_count.val, e.port.val = (0#u16).val
  · have h3' : ¬ ∀ e ∈ c.listeners.val.take c.listener_count.val, 0 < e.port.val := by
      obtain ⟨e, he, h0⟩ := h3
      intro hall; have := hall e he; simp at h0; omega
    simp only [h3, decide_true, bind_ok, ↓reduceIte]
    exact congrArg ok (decide_eq_false fun hv => h3' hv.2.2.1).symm
  have h3' : ∀ e ∈ c.listeners.val.take c.listener_count.val, 0 < e.port.val := by
    intro e he
    have : ¬ e.port.val = 0 := fun h0 => h3 ⟨e, he, by simp [h0]⟩
    omega
  simp only [h3, decide_false, bind_ok, Bool.false_eq_true, ↓reduceIte]
  by_cases h4 : c.listener_count.val = 0
  · have : c.listener_count = 0#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true this)]
    exact congrArg ok (decide_eq_true ⟨h1', h2', h3', fun hp => absurd hp (by omega)⟩).symm
  have h4' : ¬ c.listener_count = 0#usize := by intro e; apply h4; rw [e]; rfl
  simp only [h4', ↓reduceIte]
  by_cases h5 : c.unicast_count.val = 0
  · have : c.unicast_count = 0#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true this)]
    exact congrArg ok (decide_eq_false fun hv => absurd (hv.2.2.2 (by omega)).1 (by omega)).symm
  have h5' : ¬ c.unicast_count = 0#usize := by intro e; apply h5; rw [e]; rfl
  simp only [h5', ↓reduceIte]
  rw [any_onPort c.listeners c.listener_count hl 53#u16]
  congr 1
  simp only [decide_eq_decide]
  constructor
  · intro h
    exact ⟨h1', h2', h3', fun _ => ⟨by omega, h⟩⟩
  · intro ⟨_, _, _, h⟩
    exact (h (by omega)).2

/-- The configurations `Dns::new` accepts, in the order it checks them:
positive work and credit, a UDP offer of at least 512, a positive lookup
limit the lookup table holds, the output queue and the connection table
holding `max_retained` entries, a lookup's rows holding its `work_limit`
sends, the spec's ranges for the retry timers and limit, a TCP wait below
the clock limit, the counts within their tables, the slot numbers and the
excluded ports below 64512, the source ports of `max_lookups *
work_limit` in-flight transmissions with the excluded ports fitting the
ports from 1024 up, a positive hold time below the clock limit and a
positive held-question count, and the tables meeting `Config.Valid` and
`ReplySources` (`TablesValid`). -/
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
    c.listener_count.val ≤ P.val ∧ c.unicast_count.val ≤ P.val ∧
    0 < c.server_hold_ms.val ∧ c.server_hold_ms.val < clockLimit ∧ 0 < c.held_max.val ∧
    TablesValid c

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
    ∃ r, Dns.new B L S A C Q c = ok r ∧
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
  · obtain ⟨q, hq, hqh⟩ := QueueProofs.new_spec (Queued B) Q
    obtain ⟨qa, hqa, hqah⟩ := QueueProofs.new_spec (Asked B) Q
    have hacc' := hacc
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h23, h24, h26, h27, h28, htab⟩ := hacc'
    have h25 : 0 < c.unicast_count.val ∨ c.listener_count.val = 0 := by
      by_cases hz : c.listener_count.val = 0
      · exact Or.inr hz
      · exact Or.inl (htab.2.2.2 (by omega)).1
    have e25 : Config.tables_valid c = ok true := by
      rw [tables_valid_spec c h17 h23 h24]; simp only [ok.injEq, decide_eq_true_eq]; exact htab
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
    have e23 : ¬ P.val < c.listener_count.val := by omega
    have e24 : ¬ P.val < c.unicast_count.val := by omega
    have e26 : ¬ c.server_hold_ms.val = 0 := by omega
    have e27 : ¬ clockLimit ≤ c.server_hold_ms.val := by omega
    have e28 : ¬ c.held_max.val = 0 := by omega
    refine ⟨some ⟨0#u64, 0#usize, 0#usize, 0#u64, none, none, q, qa, 0#u64, c, sl, rt,
      Array.repeat C Connection.ZERO, Array.repeat C Open.ZERO⟩, ?_, hacc, ?_⟩
    · simp [Dns.new, lift, hC, hQ, hL, hA, hE, hW, hM, hP, hK, hk, ht, hq, hqa, hp, hsl, hrt,
        e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19,
        e20, e21, e23, e24, e25, e26, e27, e28]
    · intro cfg hag
      have hex : cfg.excludedPorts.length = c.excluded_count.val := by
        rw [hag.excluded, List.length_map, List.length_take, array_length]; omega
      exact ⟨hag, (by rw [← hag.lookups]; exact h5), (by rw [← hag.retained]; exact h6),
        (by rw [← hag.retained]; exact h7), (by rw [← hag.work]; exact h9), h8,
        (by rw [hex, ← hag.lookups, ← hag.work]; exact h21), (by simp), h16, h27, h25, rfl, rfl,
        ⟨[], hqah, rfl⟩, (by simp), (by simp), (by simp), rfl,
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
    have pre : ∀ r, (Dns.new B L S A C Q c = ok r) ↔ ((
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
            if (c.listener_count > P) || (c.unicast_count > P) then ok none else do
            if ((c.server_hold_ms = 0#u64) || (c.server_hold_ms >= CLOCK_LIMIT)) ||
              (c.held_max = 0#u32) then ok none else do
            let b ← Config.tables_valid c
            if b then do
            let q ← fictionet_core.queue.Queue.new (Queued B) Q
            let qa ← fictionet_core.queue.Queue.new (Asked B) Q
            let p ← lookup.empty S A
            let s ← slots.Slots.new L (Pending.Insts.CoreMarkerCopy S A) p
            let s1 ← slots.Slots.new 1024#usize Rtt.Insts.CoreMarkerCopy Rtt.ZERO
            ok (some (⟨0#u64, 0#usize, 0#usize, 0#u64, none, none, q, qa, 0#u64, c, s, s1,
              Array.repeat C Connection.ZERO, Array.repeat C Open.ZERO⟩ : Dns B L S A C Q P X))
            else ok none)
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
    by_cases e18 : P.val < c.listener_count.val
    · simp only [show c.listener_count > P by scalar_tac, decide_true, Bool.true_or, ↓reduceIte]
    by_cases e19 : P.val < c.unicast_count.val
    · simp only [show c.unicast_count > P by scalar_tac, decide_true, Bool.true_or,
        Bool.or_true, ↓reduceIte]
    simp only [show ((c.listener_count > P) || (c.unicast_count > P)) = false by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; constructor <;> scalar_tac,
      Bool.false_eq_true, ↓reduceIte]
    by_cases e26 : c.server_hold_ms.val = 0 ∨ clockLimit ≤ c.server_hold_ms.val ∨
        c.held_max.val = 0
    · simp only [show (((c.server_hold_ms = 0#u64) || (c.server_hold_ms >= CLOCK_LIMIT)) ||
          (c.held_max = 0#u32)) = true by
        rcases e26 with e | e | e
        · have : c.server_hold_ms = 0#u64 := by scalar_tac
          simp [this]
        · have : c.server_hold_ms >= CLOCK_LIMIT := by scalar_tac
          simp [this]
        · have : c.held_max = 0#u32 := by scalar_tac
          simp [this], ↓reduceIte]
    simp only [show (((c.server_hold_ms = 0#u64) || (c.server_hold_ms >= CLOCK_LIMIT)) ||
        (c.held_max = 0#u32)) = false by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> scalar_tac,
      Bool.false_eq_true, ↓reduceIte]
    have e20 : ¬ TablesValid c := by
      intro hv
      exact hacc ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        hv⟩
    simp [tables_valid_spec c hsc (by omega) (by omega), e20]

/-- Under an admitted spec configuration, the state `Dns::new` starts in
is the spec's `Initial`. -/
theorem new_initial (c : Config P X) (cfg : DnsEngine.Config) (hag : Agrees c cfg)
    (hadm : DnsEngine.Interface.Admitted cfg) (hacc : Accepts L S A C Q c) :
    ∃ st, Dns.new B L S A C Q c = ok (some st) ∧ DnsEngine.Initial cfg {} ∧ Rel cfg st {} := by
  obtain ⟨r, hr, hm⟩ := new_starts (B := B) (L := L) (S := S) (A := A) (C := C) (Q := Q) c
  cases r with
  | none => exact absurd hacc hm
  | some st => exact ⟨st, hr, ⟨hadm.1, rfl⟩, hm.2 cfg hag⟩

/-- `ReplySources` holds for every spec configuration an accepted engine
configuration agrees with: `Dns::new` checks that the host has a unicast
address when anything listens. -/
theorem accepts_replySources (c : Config P X) (hacc : Accepts L S A C Q c) (cfg : DnsEngine.Config)
    (hag : Agrees c cfg) : DnsEngine.Interface.ReplySources cfg := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, htab⟩ := hacc
  intro l hl
  have hpos : 0 < c.listener_count.val := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [hag.listeners, h0] at hl
    simp at hl
  right
  rw [hag.unicast]
  intro hnil
  have hlen := congrArg List.length hnil
  simp only [List.length_map, List.length_take, array_length, List.length_nil] at hlen
  have := (htab.2.2.2 hpos).1
  have := hag.unicastCount
  omega

/-- Every spec configuration an accepted engine configuration agrees with
is admitted: `Dns::new` checks every part of `Config.Valid` and
`ReplySources` on the tables `Agrees` makes the spec's. -/
theorem accepts_admitted (c : Config P X) (hacc : Accepts L S A C Q c) (cfg : DnsEngine.Config)
    (hag : Agrees c cfg) : DnsEngine.Interface.Admitted cfg := by
  have hrep := accepts_replySources c hacc cfg hag
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hport,
    hsrc, hlv,
    h53⟩ := hacc
  refine ⟨⟨?_, ?_, ?_⟩, hrep⟩
  · intro hne
    have hpos : 0 < c.listener_count.val := by
      apply Nat.pos_of_ne_zero
      intro h0
      apply hne
      rw [hag.listeners, h0]; rfl
    obtain ⟨e, he, h53e⟩ := (h53 hpos).2
    rw [hag.listeners]
    exact ⟨epView e, List.mem_map.mpr ⟨e, he, rfl⟩, h53e⟩
  · intro e he
    rw [hag.sources] at he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    refine ⟨(epView_valid x).mpr (hport x hx), ?_⟩
    rw [hag.unicast]
    exact hsrc x hx
  · intro e he
    rw [hag.listeners] at he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact (epView_valid x).mpr (hlv x hx)

/-- `new_initial` for every spec configuration an accepted engine
configuration agrees with. -/
theorem new_initial_of_accepts (c : Config P X) (hacc : Accepts L S A C Q c)
    (cfg : DnsEngine.Config) (hag : Agrees c cfg) :
    ∃ st, Dns.new B L S A C Q c = ok (some st) ∧ DnsEngine.Initial cfg {} ∧ Rel cfg st {} :=
  new_initial c cfg hag (accepts_admitted c hacc cfg hag) hacc

/-- Every accepted configuration agrees with some admitted spec
configuration (its own tables, read as the spec's), so `new_initial`
covers every engine `Dns::new` starts. -/
theorem accepts_admitted_exists (c : Config P X) (hacc : Accepts L S A C Q c) :
    ∃ cfg, Agrees c cfg ∧ DnsEngine.Interface.Admitted cfg := by
  have hacc' := hacc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h23, h24, h26, -, h28, -⟩ := hacc'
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
      listeners := (c.listeners.val.take c.listener_count.val).map epView
      sources := (c.sources.val.take c.source_count.val).map epView
      unicastAddresses := (c.unicast.val.take c.unicast_count.val).map addressView
      excludedPorts := (c.excluded.val.take c.excluded_count.val).map fin16
      serverHold := c.server_hold_ms.val
      serverHoldPositive := h26
      maxPending := c.held_max.val
      maxPendingPositive := h28 }
  have hag : Agrees c cfg :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h17, rfl, h18, rfl, h23, rfl, h24, rfl, rfl, rfl⟩
  exact ⟨cfg, hag, accepts_admitted c hacc cfg hag⟩

end DnsEngineRust
