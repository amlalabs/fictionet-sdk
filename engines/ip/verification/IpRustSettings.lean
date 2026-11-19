import IpRustView
import Table

/-! # Settings: the TTL and the Hop Limit

`set_ttl_refines` and `set_hop_limit_refines`: from any translated state
related to a spec state, the translated step on any value returns normally.
When it takes the value, the spec takes the same message from the related
state (`IpSpec.Admitted`, through `Transition.setTtl` or
`Transition.setTtlRefused`) to a state related to the translated result.
When it does not (the upper queue is full or the refusal does not fit the
storage budget), the engine is exactly as it was. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

theorem storage_emit (m : IpSpec.Machine) (o : IpSpec.Output) :
    (m.emit o).storage = m.storage + (1 + o.storage) := by
  simp only [IpSpec.Machine.emit, IpSpec.Machine.storage, IpSpec.storageList,
    Admission.charge, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

/-- One more output fits when the storage does and the upper queue has a row. -/
theorem fits_emit {cfg : IpSpec.Config} {m : IpSpec.Machine} {o : IpSpec.Output}
    (fits : m.Fits cfg) (storage : (m.emit o).storage ≤ cfg.stateBudget)
    (row : m.received.length + 1 ≤ cfg.receivedRows) : (m.emit o).Fits cfg := by
  unfold IpSpec.Machine.Fits at fits ⊢
  simp only [IpSpec.Machine.emit, List.length_append, List.length_singleton] at fits storage ⊢
  omega
theorem end_ge {Q S F H : Usize} {B : Type} {bytes : B → List U8} {s : engine.Ip B Q S F H}
    {m : IpSpec.Machine} (rel : Rel bytes s m) : types.END ≥ S :=
  (UScalar.le_equiv _ _).mpr (by rw [end_val]; exact rel.sizes.2.1)

/-- No reassembly is named by `END`: it costs nothing. -/
theorem slot_charge_end {B Draft : Type} {Q S F H : Usize} (bytes : B → List U8)
    (inst : buffer.Buffer B Draft) (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (rel : Rel bytes s m) : engine.Ip.slot_charge inst s types.END = ok 0#u64 := by
  unfold engine.Ip.slot_charge types.Links.get
  simp [end_ge rel]

/-- Freeing the reassembly `END` names changes nothing. -/
theorem free_slot_end {B Draft : Type} {Q S F H : Usize} (bytes : B → List U8)
    (inst : buffer.Buffer B Draft) (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (rel : Rel bytes s m) : reassembly.Ip.free_slot inst s types.END = ok s := by
  unfold reassembly.Ip.free_slot
  rw [slot_charge_end bytes inst s m rel, bind_ok]
  unfold types.Links.remove
  simp [end_ge rel]

/-- Queueing one output `o` whose charge `c` is its spec storage: on success
the spec emits it from the related state and the result fits; otherwise
nothing changed and the result does not fit (the upper queue is full or the
budget is spent). -/
theorem emit_spec {B Draft : Type} {Q S F H : Usize} (bytes : B → List U8)
    (inst : buffer.Buffer B Draft) (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (rel : Rel bytes s m) (o : engine.Output B) (c : U64)
    (charge : engine.output_storage inst.coreconvertAsRefSelfSliceU8Inst o = ok c)
    (cv : c.val = (output bytes o).storage) (small : c.val < 2 ^ 32)
    (inside : OutputIn bytes o) (fresh : HandleFresh s o) :
    ∃ r s', engine.Ip.emit inst s o = ok (r, s') ∧ s'.config = s.config ∧ HandlesStep s s' ∧
      if r = true then
        (m.emit (output bytes o)).Fits (conf s.config Q S F H) ∧
          Rel bytes s' (m.emit (output bytes o))
      else s' = s ∧ ¬ (m.emit (output bytes o)).Fits (conf s.config Q S F H) := by
  obtain ⟨xs, held, hm, hin, hfresh⟩ := rel.received
  have room := rel.room
  unfold engine.Ip.emit engine.Ip.emit_freeing
  simp only [charge, bind_ok]
  obtain ⟨total1, hc, hcv⟩ :=
    ok_of_spec (UScalar.add_spec (x := 1#u64) (y := c) (by scalar_tac))
  simp only [hc, bind_ok]
  have hcv' : total1.val = 1 + c.val := by simpa using hcv
  obtain ⟨n, hn, hnv⟩ := QueueProofs.len_spec s.received xs held
  rw [hn, bind_ok]
  by_cases full : n ≥ Q
  · simp only [full, ↓reduceIte]
    refine ⟨false, s, rfl, rfl, HandlesStep.refl s, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨by trivial, fun fit => ?_⟩
    have row := fit.2.1
    have nq : Q.val ≤ n.val := (UScalar.le_equiv _ _).mp full
    simp only [IpSpec.Machine.emit, List.length_append, List.length_singleton, hm,
      List.length_map, conf] at row
    omega
  have open_row : n.val < Q.val := by
    have : ¬ Q.val ≤ n.val := fun h => full ((UScalar.le_equiv _ _).mpr h)
    omega
  simp only [full, ↓reduceIte, slot_charge_end bytes inst s m rel, bind_ok]
  unfold reassembly.Ip.fits_after
  have nonneg : s.storage ≥ 0#u64 := (UScalar.le_equiv _ _).mpr (by simp)
  simp only [nonneg, ↓reduceIte]
  obtain ⟨after, ha, hav⟩ :=
    ok_of_spec (UScalar.sub_spec (x := s.storage) (y := 0#u64) (by simp))
  simp only [ha, bind_ok]
  have hav' : after.val = s.storage.val := by simpa using hav
  have under : ¬ after > s.config.state_budget := by
    intro h
    have := (UScalar.lt_equiv _ _).mp h
    omega
  simp only [under, ↓reduceIte]
  obtain ⟨left, hl, hlv⟩ := ok_of_spec
    (UScalar.sub_spec (x := s.config.state_budget) (y := after) (by omega))
  simp only [hl, bind_ok]
  by_cases fits : total1 ≤ left
  · have fitsv : total1.val ≤ left.val := (UScalar.le_equiv _ _).mp fits
    simp only [fits, decide_true, ↓reduceIte, free_slot_end bytes inst s m rel, bind_ok]
    obtain ⟨r, q', push, cases⟩ := QueueProofs.push_spec s.received xs held o
    rw [push, bind_ok]
    rcases cases with ⟨_, rfl, held'⟩ | ⟨long, -, -⟩
    · obtain ⟨total, ht, htv⟩ := ok_of_spec
        (UScalar.add_spec (x := s.storage) (y := total1) (by scalar_tac))
      simp only [ht, bind_ok]
      refine ⟨true, _, rfl, rfl, HandlesStep.of_same rfl rfl rfl rfl, ?_⟩
      have storage : (m.emit (output bytes o)).storage = total.val := by
        rw [storage_emit, rel.storage, htv, hcv', cv]
      simp only [↓reduceIte]
      have row : m.received.length + 1 ≤ (conf s.config Q S F H).receivedRows := by
        have := held'.2.1
        simp only [List.length_append, List.length_singleton] at this
        simp only [hm, List.length_map, conf]
        omega
      have fit : (m.emit (output bytes o)).Fits (conf s.config Q S F H) :=
        fits_emit rel.fits (by rw [storage, htv]; simp only [conf]; omega) row
      refine ⟨fit, ?_⟩
      exact
        { now := rel.now, ttl := rel.ttl, hopLimit := rel.hopLimit
          errorCredit := rel.errorCredit, errorSendCredit := rel.errorSendCredit
          sizes := rel.sizes
          received := ⟨xs ++ [o], held', by simp [IpSpec.Machine.emit, hm], by
            intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hin x hx
            · rw [List.mem_singleton.mp hx]; exact inside, by
            intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hfresh x hx
            · rw [List.mem_singleton.mp hx]; exact fresh⟩
          transmitted := rel.transmitted, icmp := rel.icmp, delivered := rel.delivered
          slots := rel.slots, recent := rel.recent, sent := rel.sent, paths := rel.paths
          routes := rel.routes, failed := rel.failed, controls := rel.controls
          errors := rel.errors, storage := storage, fits := fit, distinct := rel.distinct
          oneRoute := rel.oneRoute, onePath := rel.onePath, pathFamily := rel.pathFamily, pathTimes := rel.pathTimes, routeFamily := rel.routeFamily, oneFailed := rel.oneFailed,
          clock := rel.clock, recentDeadline := rel.recentDeadline, sentDeadline := rel.sentDeadline, freshSlots := rel.freshSlots, zeroHeaders := rel.zeroHeaders, valid := rel.valid
          ids := rel.ids, issued := rel.issued }
    · exfalso
      omega
  · simp only [fits, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨false, s, rfl, rfl, HandlesStep.refl s, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨by trivial, fun fit => fits ((UScalar.le_equiv _ _).mpr ?_)⟩
    have budget := fit.1
    rw [storage_emit, rel.storage, ← cv] at budget
    simp only [conf] at budget
    omega

/-- Queueing the refusal of a setting (`emit_spec` with no octets). -/
theorem emit_refused {B Draft : Type} {Q S F H : Usize} (bytes : B → List U8)
    (inst : buffer.Buffer B Draft) (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (rel : Rel bytes s m) (v : U32) :
    ∃ r s', engine.Ip.emit inst s (.RefusedSetting v) = ok (r, s') ∧ s'.config = s.config ∧
      HandlesStep s s' ∧
      if r = true then
        (m.emit (.refusedSetting v.val)).Fits (conf s.config Q S F H) ∧
          Rel bytes s' (m.emit (.refusedSetting v.val))
      else s' = s ∧ ¬ (m.emit (.refusedSetting v.val)).Fits (conf s.config Q S F H) :=
  emit_spec bytes inst s m rel (.RefusedSetting v) 0#u64 (by simp [engine.output_storage])
    (by simp [output, IpSpec.Output.storage]) (by simp) trivial trivial

/-- A setting out of range has one spec result, the queued refusal. It is
not a lower input, so when that result does not fit no step is admitted. -/
theorem setTtl_none {cfg : IpSpec.Config} {m : IpSpec.Machine} {v : Nat}
    (bad : ¬ (0 < v ∧ v ≤ 255)) (full : ¬ (m.emit (.refusedSetting v)).Fits cfg) :
    ¬ ∃ m', IpSpec.Admitted cfg m (.setTtl v) m' := by
  rintro ⟨m', h⟩
  cases h with
  | accept t room =>
    cases t with
    | setTtl _ ok => exact bad ok
    | setTtlRefused => exact full room
  | congested lower => exact (lower : False)

theorem setHopLimit_none {cfg : IpSpec.Config} {m : IpSpec.Machine} {v : Nat}
    (bad : 255 < v) (full : ¬ (m.emit (.refusedSetting v)).Fits cfg) :
    ¬ ∃ m', IpSpec.Admitted cfg m (.setHopLimit v) m' := by
  rintro ⟨m', h⟩
  cases h with
  | accept t room =>
    cases t with
    | setHopLimit _ ok => omega
    | setHopLimitRefused => exact full room
  | congested lower => exact (lower : False)

/-- RFC 1122 3.2.1.7: the translated `set_ttl` refines `Message.setTtl`,
two-sided (`UpperStep`). -/
theorem set_ttl_refines {B Draft : Type} {Q S F H : Usize} (bytes : B → List U8)
    (inst : buffer.Buffer B Draft) (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (rel : Rel bytes s m) (v : U32) :
    ∃ r s', engine.Ip.set_ttl inst s v = ok (r, s') ∧
      UpperStep bytes s m (.setTtl v.val) r s' := by
  unfold engine.Ip.set_ttl
  by_cases inRange : 0 < v.val ∧ v.val ≤ 255
  · have pos : v > 0#u32 := (UScalar.lt_equiv _ _).mpr (by simpa using inRange.1)
    have small : v ≤ 255#u32 := (UScalar.le_equiv _ _).mpr (by simpa using inRange.2)
    obtain ⟨c, hc, hcv⟩ := ok_of_spec (UScalar.cast_inBounds_spec .U8 v (by scalar_tac))
    simp only [pos, small, ↓reduceIte, hc, bind_ok]
    refine ⟨true, _, rfl, rfl, HandlesStep.of_same rfl rfl rfl rfl, ?_⟩
    simp only [↓reduceIte]
    refine ⟨{ m with ttl := v.val }, .accept (.setTtl m v.val inRange) ?_, ?_⟩
    · exact rel.fits
    · exact
        { now := rel.now, ttl := by simp [hcv], hopLimit := rel.hopLimit
          errorCredit := rel.errorCredit, errorSendCredit := rel.errorSendCredit
          sizes := rel.sizes
          received := rel.received, transmitted := rel.transmitted, icmp := rel.icmp
          delivered := rel.delivered, slots := rel.slots, recent := rel.recent
          sent := rel.sent, paths := rel.paths, routes := rel.routes, failed := rel.failed
          controls := rel.controls, errors := rel.errors, storage := rel.storage
          fits := rel.fits, distinct := rel.distinct, oneRoute := rel.oneRoute
          onePath := rel.onePath, pathFamily := rel.pathFamily, pathTimes := rel.pathTimes, routeFamily := rel.routeFamily, oneFailed := rel.oneFailed,
          clock := rel.clock, recentDeadline := rel.recentDeadline, sentDeadline := rel.sentDeadline, freshSlots := rel.freshSlots, zeroHeaders := rel.zeroHeaders, valid := rel.valid
          ids := rel.ids, issued := rel.issued }
  · have refused : ¬ (v > 0#u32 ∧ v ≤ 255#u32) := by
      intro h
      exact inRange ⟨(UScalar.lt_equiv _ _).mp h.1, (UScalar.le_equiv _ _).mp h.2⟩
    obtain ⟨r, s', e, cfg, kept, out⟩ := emit_refused bytes inst s m rel v
    have conclude : ∃ r s', engine.Ip.emit inst s (.RefusedSetting v) = ok (r, s') ∧
        UpperStep bytes s m (.setTtl v.val) r s' := by
      refine ⟨r, s', e, cfg, kept, ?_⟩
      cases r with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at out ⊢
        exact ⟨out.1, setTtl_none inRange out.2⟩
      | true =>
        simp only [↓reduceIte] at out ⊢
        exact ⟨_, .accept (.setTtlRefused m v.val inRange) out.1, out.2⟩
    by_cases h1 : v > 0#u32
    · have h2 : ¬ v ≤ 255#u32 := fun h2 => refused ⟨h1, h2⟩
      simp only [h1, h2, ↓reduceIte]
      exact conclude
    · simp only [h1, ↓reduceIte]
      exact conclude

/-- RFC 1122 3.2.1.7 and RFC 8200 3: the translated `set_hop_limit` refines
`Message.setHopLimit`, two-sided (`UpperStep`). -/
theorem set_hop_limit_refines {B Draft : Type} {Q S F H : Usize} (bytes : B → List U8)
    (inst : buffer.Buffer B Draft) (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (rel : Rel bytes s m) (v : U32) :
    ∃ r s', engine.Ip.set_hop_limit inst s v = ok (r, s') ∧
      UpperStep bytes s m (.setHopLimit v.val) r s' := by
  unfold engine.Ip.set_hop_limit
  by_cases inRange : v.val ≤ 255
  · have small : v ≤ 255#u32 := (UScalar.le_equiv _ _).mpr (by simpa using inRange)
    obtain ⟨c, hc, hcv⟩ := ok_of_spec (UScalar.cast_inBounds_spec .U8 v (by scalar_tac))
    simp only [small, ↓reduceIte, hc, bind_ok]
    refine ⟨true, _, rfl, rfl, HandlesStep.of_same rfl rfl rfl rfl, ?_⟩
    simp only [↓reduceIte]
    refine ⟨{ m with hopLimit := v.val }, .accept (.setHopLimit m v.val inRange) ?_, ?_⟩
    · exact rel.fits
    · exact
        { now := rel.now, ttl := rel.ttl, hopLimit := by simp [hcv]
          errorCredit := rel.errorCredit, errorSendCredit := rel.errorSendCredit
          sizes := rel.sizes
          received := rel.received, transmitted := rel.transmitted, icmp := rel.icmp
          delivered := rel.delivered, slots := rel.slots, recent := rel.recent
          sent := rel.sent, paths := rel.paths, routes := rel.routes, failed := rel.failed
          controls := rel.controls, errors := rel.errors, storage := rel.storage
          fits := rel.fits, distinct := rel.distinct, oneRoute := rel.oneRoute
          onePath := rel.onePath, pathFamily := rel.pathFamily, pathTimes := rel.pathTimes, routeFamily := rel.routeFamily, oneFailed := rel.oneFailed,
          clock := rel.clock, recentDeadline := rel.recentDeadline, sentDeadline := rel.sentDeadline, freshSlots := rel.freshSlots, zeroHeaders := rel.zeroHeaders, valid := rel.valid
          ids := rel.ids, issued := rel.issued }
  · have big : ¬ v ≤ 255#u32 := fun h => inRange ((UScalar.le_equiv _ _).mp h)
    simp only [big, ↓reduceIte]
    obtain ⟨r, s', e, cfg, kept, out⟩ := emit_refused bytes inst s m rel v
    refine ⟨r, s', e, cfg, kept, ?_⟩
    cases r with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at out ⊢
      exact ⟨out.1, setHopLimit_none (by omega) out.2⟩
    | true =>
      simp only [↓reduceIte] at out ⊢
      exact ⟨_, .accept (.setHopLimitRefused m v.val (by omega)) out.1, out.2⟩

end IpRust
