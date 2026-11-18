import Http3EngineRefines.New

/-! # `drive`: the spec's `Engine.dispatch`

`schedule` is the spec's scheduler `dispatch` for every opportunity: the
lower and upper drains within the allowance, the control-stream start, and
the first retirable row in the spec's order (`retireCandidate`). `drive`
offers the scheduled event only when `handle` would take it, as
`Engine.dispatch` filters by `Engine.ready`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-- A translated opportunity is a spec opportunity. -/
def OpportunityRel : fictionet_engine_http3.Opportunity → Http3Engine.Opportunity → Prop
  | .Lower room, o => o = .lower room.val
  | .Upper room, o => o = .upper room.val
  | .Service, o => o = .service
  | .Resume stream duplicates excess repair, o => o = .resume stream.val duplicates excess repair
  | .Expire push, o => o = .expire push.val

/-- A scheduled translated event is the spec's scheduled event. -/
def ScheduleRel : Option fictionet_engine_http3.Event → Option Http3Engine.Event → Prop
  | none, none => True
  | some ev, some e => EventRel ev e
  | _, _ => False

/-! ## Allowances -/

theorem least_spec (room : U64) (offer : Usize) :
    ∃ z : U64, fictionet_engine_http3.least room offer = ok z ∧ z.val = min room.val offer.val := by
  unfold fictionet_engine_http3.least
  simp only [lift, bind_ok]
  by_cases hlt : room < UScalar.cast .U64 offer
  · have := (u64_lt _ _).mp hlt; rw [usize_to_u64] at this
    exact ⟨room, by simp [hlt], by omega⟩
  · have := (u64_lt _ _).not.mp hlt; rw [usize_to_u64] at this
    exact ⟨UScalar.cast .U64 offer, by simp [hlt], by rw [usize_to_u64]; omega⟩

theorem lower_allowance_spec (h : Core c s a) :
    ∃ n : Usize, Http3.lower_allowance s = ok n ∧ n.val = Http3Engine.lowerAllowance a := by
  obtain ⟨xs, hxs, hxa⟩ := h.lowerHeld
  unfold Http3.lower_allowance
  simp only [holds_some_spec, bind_ok]
  have hl := h.localControl
  have hc := h.closed
  by_cases hs : a.closed = false ∧ a.localControl = none
  · have e1 : s.closed = false := by rw [← hc]; exact hs.1
    have e2 : s.local_control = none := by
      rw [hs.2] at hl
      cases hx : s.local_control with
      | none => rfl
      | some v => rw [hx] at hl; simp at hl
    have hcond : (decide ¬s.closed = true && decide ¬s.local_control.isSome = true) = true := by
      simp [e1, e2]
    obtain ⟨p, hp, hpv⟩ := startup_prefix_spec s.lower xs hxs
    have ha : Http3Engine.lowerAllowance a = Http3Engine.startupPrefix a.lower := by
      unfold Http3Engine.lowerAllowance; simp [hs.1, hs.2]
    simp only [hcond, ↓reduceIte]
    refine ⟨p, hp, ?_⟩
    rw [hpv, ha, hxa, startupPrefix_map]
  · have hcond : (decide ¬s.closed = true && decide ¬s.local_control.isSome = true) = false := by
      rw [Bool.eq_false_iff]; intro e
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at e
      apply hs
      refine ⟨by rw [hc]; exact e.1, ?_⟩
      rw [hl, e.2]; rfl
    obtain ⟨n, hn, hnv⟩ := DequeProofs.len_spec s.lower xs hxs
    have ha : Http3Engine.lowerAllowance a = a.lower.length := by
      unfold Http3Engine.lowerAllowance; simp [hs]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    exact ⟨n, hn, by rw [hnv, ha, hxa, List.length_map]⟩

/-! ## The first retirable row -/

/-- `Retirable` on an engine row, as `row_retirable` computes it. -/
abbrev RowRetirable (c : Http3Engine.Config) (v : fictionet_engine_http3.Row) : Prop :=
  v.receiving_open = false ∧ v.sending_open = false ∧
    ¬ (kind v.kind = .control ∨ kind v.kind = .encoder ∨ kind v.kind = .decoder) ∧
    (c.role = .server ∨ kind v.kind = .ignored)

theorem first_retirable_loop_spec (rs : Entries) (r : fictionet_engine_http3.rows.Rows fictionet_engine_http3.Row ROWS)
    (hr : Http3Rows.Holds r rs) (count : Usize) (hc : count.val = rs.length) :
    ∀ n (k : Usize), k.val + n = count.val →
      ∃ o, fictionet_engine_http3.first_retirable_loop r (decide (c.role = .server)) k count = ok o ∧
        (o.map (·.val)) = ((rs.drop k.val).findIdx? fun p => decide (RowRetirable c p.2)).map (· + k.val) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    unfold fictionet_engine_http3.first_retirable_loop
    have : ¬ k < count := by intro h'; have := (UScalar.lt_equiv _ _).mp h'; omega
    refine ⟨none, by simp only [this, ↓reduceIte], ?_⟩
    rw [List.drop_eq_nil_of_le (by omega)]; simp
  | succ n ih =>
    intro k hk
    unfold fictionet_engine_http3.first_retirable_loop
    have hlt : k < count := (UScalar.lt_equiv _ _).mpr (by omega)
    have hkl : k.val < rs.length := by omega
    simp only [hlt, ↓reduceIte, Http3Rows.get_spec _ r rs hr k hkl, bind_ok, retirable_spec]
    rw [List.drop_eq_getElem_cons hkl, List.findIdx?_cons]
    by_cases hb : RowRetirable c rs[k.val].2
    · have hd : decide (rs[k.val].2.receiving_open = false ∧ rs[k.val].2.sending_open = false ∧
          ¬ (kind rs[k.val].2.kind = .control ∨ kind rs[k.val].2.kind = .encoder ∨
            kind rs[k.val].2.kind = .decoder) ∧ (c.role = .server ∨ kind rs[k.val].2.kind = .ignored)) = true :=
        decide_eq_true hb
      rw [hd]
      simp only [↓reduceIte]
      refine ⟨some k, rfl, ?_⟩
      simp [hb]
    · have hd : decide (rs[k.val].2.receiving_open = false ∧ rs[k.val].2.sending_open = false ∧
          ¬ (kind rs[k.val].2.kind = .control ∨ kind rs[k.val].2.kind = .encoder ∨
            kind rs[k.val].2.kind = .decoder) ∧ (c.role = .server ∨ kind rs[k.val].2.kind = .ignored)) = false :=
        decide_eq_false hb
      rw [hd]
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have hk1v' : k1.val = k.val + 1 := by rw [hk1v]; rfl
      rw [hk1, bind_ok]
      obtain ⟨o, ho, hov⟩ := ih k1 (by omega)
      refine ⟨o, ho, ?_⟩
      rw [hov, hk1v']
      simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte, Option.map_map]
      congr 1
      funext x; simp; omega

/-- The engine's first retirable row is the spec's `retireCandidate`. -/
theorem first_retirable_spec (h : Core c s a) :
    ∃ rs o, Http3Rows.Holds s.rows rs ∧
      fictionet_engine_http3.first_retirable s.rows (decide (c.role = .server)) = ok o ∧
      Http3Engine.retireCandidate c a = o.map (fun at_ => (rs[at_.val]?.map (·.1.val)).getD 0) ∧
      ∀ at_, o = some at_ → at_.val < rs.length := by
  obtain ⟨rs, hrs, hnd, hids, hst⟩ := h.rowsHeld
  unfold fictionet_engine_http3.first_retirable
  rw [Http3Rows.len_spec, bind_ok]
  obtain ⟨o, ho, hov⟩ := first_retirable_loop_spec (c := c) rs s.rows hrs s.rows.live hrs.1 rs.length 0#usize
    (by simp [hrs.1])
  have z0 : (0#usize : Usize).val = 0 := rfl
  rw [z0] at hov
  simp only [Nat.add_zero, List.drop_zero] at hov
  have mid : ∀ o : Option Nat, Option.map (fun x => x) o = o := fun o => by cases o <;> rfl
  rw [mid] at hov
  refine ⟨rs, o, hrs, ho, ?_, ?_⟩
  · -- each spec row is the engine row, so `Retirable` is `RowRetirable`
    classical
    have hiff : ∀ p ∈ rs, decide (Http3Engine.Retirable c a p.1.val) = decide (RowRetirable c p.2) := by
      intro p hp
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      have hs : a.streams rs[k].1.val = some (row rs[k].2) := by rw [hst]; exact lookup_at rs hnd k hk
      exact decide_eq_decide.mpr (retirable_iff h rs[k].1.val rs[k].2 hs)
    unfold Http3Engine.retireCandidate
    rw [hids, List.find?_map]
    have hf : (rs.find? ((fun id => decide (Http3Engine.Retirable c a id)) ∘ fun p => p.1.val)) =
        rs.find? (fun p => decide (RowRetirable c p.2)) := by
      apply List.find?_congr
      intro p hp; exact hiff p hp
    rw [hf]
    cases o with
    | none =>
      simp only [Option.map_none, Option.map_eq_none_iff] at hov ⊢
      rw [List.find?_eq_none]
      intro p hp
      have := (List.findIdx?_eq_none_iff).mp hov.symm p hp
      simpa using this
    | some k =>
      simp only [Option.map_some] at hov ⊢
      obtain ⟨hk, hkp, hbefore⟩ := (List.findIdx?_eq_some_iff_getElem).mp hov.symm
      have hfind : rs.find? (fun p => decide (RowRetirable c p.2)) = some rs[k.val] := by
        rw [List.find?_eq_some_iff_getElem]
        exact ⟨hkp, k.val, hk, rfl, fun j hj => by
          cases hx : decide (RowRetirable c rs[j].2) with
          | false => rfl
          | true => exact absurd hx (hbefore j hj)⟩
      rw [hfind]
      simp [List.getElem?_eq_getElem hk]
  · intro at_ hat
    rw [hat] at hov
    simp only [Option.map_some] at hov
    obtain ⟨hk, _⟩ := (List.findIdx?_eq_some_iff_getElem).mp hov.symm
    exact hk

/-! ## The scheduler -/

/-- A service turn: start the control stream, else retire the first
retirable row. No QPACK feedback is owed and no push is remembered, so the
spec's other service branches choose nothing. -/
theorem service_spec (h : Rel c s a) :
    ∃ r, Http3.service s = ok r ∧ ScheduleRel r (Http3Engine.dispatch c a .service) := by
  classical
  have hq := h.unfilled.qpack
  have hpush : Http3Engine.retirePushCandidate c a = none := by
    unfold Http3Engine.retirePushCandidate; rw [h.unfilled.pushIds]; rfl
  have hfb : ¬ (a.localDecoder ≠ none ∧ (a.qpack.feedback ≠ [] ∨
      a.qpack.reportedReceived < a.qpack.decoding.insertCount)) := by
    rw [hq]; simp
  have hnc : Http3Engine.nextCritical a ≠ none ↔ a.localControl = none := by
    unfold Http3Engine.nextCritical; rw [hq]
    by_cases hl : a.localControl = none <;> simp [hl]
  have hserver : ∀ x : Engine ROWS LOWER UPPER, x.config = s.config →
      Http3.is_server x = ok (decide (c.role = .server)) := by
    intro x hx
    unfold Http3.is_server
    rw [client_spec]
    simp only [bind_ok, hx, h.config.role]
    cases s.config.role <;> simp [role]
  have hcl := h.closed
  have hrp := h.restart
  have hop := h.opening
  have hlc := h.localControl
  unfold Http3.service
  simp only [Http3Engine.dispatch]
  cases hr : s.restart_pending with
  | some x =>
    have hra : a.restartPending = some x.val := by rw [hrp, hr]; rfl
    have nready : ¬ Http3Engine.InputReady c a .sendOpportunity := by
      simp [Http3Engine.InputReady, hra]
    refine ⟨none, by simp [holds_any_request_spec, holds_some_spec], ?_⟩
    simp [nready, hra, ScheduleRel]
  | none =>
    have hra : a.restartPending = none := by rw [hrp, hr]; rfl
    have ready : Http3Engine.InputReady c a .sendOpportunity := by simp [Http3Engine.InputReady, hra]
    simp only [bind_ok, holds_any_request_spec, holds_some_spec]
    cases hc : s.closed
    · have hca : a.closed = false := by rw [hcl, hc]
      by_cases hstart : s.opening = none ∧ s.local_control = none
      · have hoa : a.opening = none := by rw [hop, hstart.1]; rfl
        have hla : a.localControl = none := by rw [hlc, hstart.2]; rfl
        refine ⟨some .SendOpportunity, by simp [hstart.1, hstart.2], ?_⟩
        simp [hca, ready, hoa, hnc.mpr hla, ScheduleRel, EventRel]
      · have hnot : ¬ (a.opening = none ∧ Http3Engine.nextCritical a ≠ none) := by
          rintro ⟨ho, hn⟩
          apply hstart
          refine ⟨?_, ?_⟩
          · rw [hop] at ho; cases hx : s.opening <;> simp_all
          · have := hnc.mp hn; rw [hlc] at this; cases hx : s.local_control <;> simp_all
        have hb : (s.opening.map request).isSome || s.local_control.isSome = true := by
          cases hx : s.opening <;> cases hy : s.local_control <;> simp_all
        obtain ⟨rs, o, hrs, hfr, hcand, hlt⟩ := first_retirable_spec h.toCore
        have hgate : ¬ (a.closed = false ∧ Http3Engine.InputReady c a .sendOpportunity ∧
            ((a.opening = none ∧ Http3Engine.nextCritical a ≠ none) ∨
              (a.localDecoder ≠ none ∧ (a.qpack.feedback ≠ [] ∨
                a.qpack.reportedReceived < a.qpack.decoding.insertCount)))) := by
          rintro ⟨_, _, h1 | h2⟩
          · exact hnot h1
          · exact hfb h2
        simp only [hgate, ↓reduceIte]
        simp only [hca, hra, and_self, ↓reduceIte, hcand, hpush]
        cases o with
        | none =>
          refine ⟨none, ?_, by simp [ScheduleRel]⟩
          simp [hstart, hserver, hfr]
        | some k =>
          have hk := hlt k rfl
          refine ⟨some (.RetireStream rs[k.val].1), ?_, ?_⟩
          · simp [hstart, hserver, hfr, Http3Rows.id_spec _ s.rows rs hrs k hk]
          · simp [ScheduleRel, EventRel, List.getElem?_eq_getElem hk]
    · have hca : a.closed = true := by rw [hcl, hc]
      refine ⟨none, by simp [holds_any_request_spec, holds_some_spec], ?_⟩
      simp [hca, ScheduleRel]

/-- `schedule` is the spec's `dispatch`, for every opportunity. -/
theorem schedule_spec (h : Rel c s a) {op : fictionet_engine_http3.Opportunity} {o : Http3Engine.Opportunity}
    (ho : OpportunityRel op o) :
    ∃ r, Http3.schedule s op = ok r ∧ ScheduleRel r (Http3Engine.dispatch c a o) := by
  classical
  cases op with
  | Lower room =>
    subst ho
    obtain ⟨n, hn, hnv⟩ := lower_allowance_spec h.toCore
    obtain ⟨z, hz, hzv⟩ := least_spec room n
    unfold Http3.schedule
    simp only [hn, hz, bind_ok, Http3Engine.dispatch]
    by_cases hpos : 0 < z.val
    · have hgt : z > 0#u64 := by rw [gt_iff_lt, u64_lt]; simpa using hpos
      refine ⟨some (.Drain z 0#u64), by simp [hgt], ?_⟩
      have : 0 < min room.val (Http3Engine.lowerAllowance a) := by rw [← hnv, ← hzv]; exact hpos
      simp only [this, ↓reduceIte, ScheduleRel, EventRel]
      rw [hzv, hnv]; rfl
    · have hgt : ¬ z > 0#u64 := by rw [gt_iff_lt, u64_lt]; simpa using hpos
      refine ⟨none, by simp [hgt], ?_⟩
      have : ¬ 0 < min room.val (Http3Engine.lowerAllowance a) := by rw [← hnv, ← hzv]; exact hpos
      simp [this, ScheduleRel]
  | Upper room =>
    subst ho
    obtain ⟨ys, hys, hya⟩ := h.upperHeld
    obtain ⟨n, hn, hnv⟩ := DequeProofs.len_spec s.upper ys hys
    obtain ⟨z, hz, hzv⟩ := least_spec room n
    have hlen : a.upper.length = n.val := by rw [hya, List.length_map, hnv]
    unfold Http3.schedule
    simp only [hn, hz, bind_ok, Http3Engine.dispatch]
    by_cases hpos : 0 < z.val
    · have hgt : z > 0#u64 := by rw [gt_iff_lt, u64_lt]; simpa using hpos
      refine ⟨some (.Drain 0#u64 z), by simp [hgt], ?_⟩
      have : 0 < min room.val a.upper.length := by rw [hlen, ← hzv]; exact hpos
      simp only [this, ↓reduceIte, ScheduleRel, EventRel]
      rw [hzv, hlen]; rfl
    · have hgt : ¬ z > 0#u64 := by rw [gt_iff_lt, u64_lt]; simpa using hpos
      refine ⟨none, by simp [hgt], ?_⟩
      have : ¬ 0 < min room.val a.upper.length := by rw [hlen, ← hzv]; exact hpos
      simp [this, ScheduleRel]
  | Service =>
    subst ho
    unfold Http3.schedule
    exact service_spec h
  | Resume stream duplicates excess repair =>
    subst ho
    unfold Http3.schedule
    refine ⟨none, rfl, ?_⟩
    have nopend : ¬ ∃ r, a.streams stream.val = some r ∧ r.receivingOpen = true ∧
        Http3Engine.BatchPending r ∧ Http3Engine.DependenciesPresent a r ∧ Http3Engine.PushReady a r := by
      rintro ⟨r, hr, _, hb, _⟩
      obtain ⟨rs, _, _, _, hst⟩ := h.rowsHeld
      rw [hst] at hr
      obtain ⟨p, _, rfl⟩ : ∃ p ∈ rs, row p.2 = r := by
        unfold lookup at hr
        cases hf : rs.find? (fun p => p.1.val == stream.val) with
        | none => rw [hf] at hr; cases hr
        | some p => rw [hf] at hr; cases hr; exact ⟨p, List.mem_of_find?_eq_some hf, rfl⟩
      simp [Http3Engine.BatchPending, row] at hb
    simp only [Http3Engine.dispatch]
    simp [nopend, ScheduleRel]
  | Expire push =>
    subst ho
    unfold Http3.schedule
    refine ⟨none, rfl, ?_⟩
    simp only [Http3Engine.dispatch]
    simp [h.unfilled.pushes, ScheduleRel]

/-- What `drive` offered, on both sides. Offered: the spec's scheduler
chose it and `handle` takes it, to a successor within the capacity. Not
offered: the scheduler chose nothing, or the spec has no step for its
choice, or the successor breaks the capacity bound. -/
def Driven {ROWS LOWER UPPER : Usize} (c : Http3Engine.Config) (s : Engine ROWS LOWER UPPER)
    (a : Http3Engine.Connection) (o : Http3Engine.Opportunity) : Option fictionet_engine_http3.Event → Prop
  | some ev => ∃ e, Http3Engine.dispatch c a o = some e ∧ EventRel ev e ∧
      ∃ a', Http3Engine.Step c a e a' ∧ Output.Bounded (capacity s.config) a'
  | none => Http3Engine.dispatch c a o = none ∨ ∃ e, Http3Engine.dispatch c a o = some e ∧
      ((¬ ∃ a', Http3Engine.Step c a e a') ∨ ∃ a', Http3Engine.Step c a e a' ∧
        ¬ Output.Bounded (capacity s.config) a')

theorem ready_spec (h : Rel c s a) {ev : fictionet_engine_http3.Event} {e : Http3Engine.Event}
    (he : EventRel ev e) (gap : ¬ RequestEnding a e) :
    ∃ b, Http3.ready s ev = ok b ∧
      (b = true → ∃ a', Http3Engine.Step c a e a' ∧ Output.Bounded (capacity s.config) a') ∧
      (b = false → (¬ ∃ a', Http3Engine.Step c a e a') ∨
        ∃ a', Http3Engine.Step c a e a' ∧ ¬ Output.Bounded (capacity s.config) a') := by
  obtain ⟨o, ho, hp⟩ := prepare_prepared h he
  unfold Http3.ready
  rw [ho, bind_ok]
  cases o with
  | none =>
    refine ⟨false, rfl, by simp, fun _ => ?_⟩
    rcases hp with n | g
    · exact Or.inl n
    · exact absurd g gap
  | some p =>
    obtain ⟨t, ch⟩ := p
    obtain ⟨a', st, charge, _⟩ := hp
    obtain ⟨b, hb, hbi⟩ := reserve_spec s ch
    refine ⟨b, by simp [hb], fun hb' => ⟨a', st, (within_iff charge).mp (hbi.mp hb')⟩, fun hb' => ?_⟩
    refine Or.inr ⟨a', st, fun bd => ?_⟩
    have := hbi.mpr ((within_iff charge).mpr bd)
    rw [hb'] at this; cases this

/-- `drive` against `Engine.dispatch`, for every opportunity. -/
theorem drive_dispatch (h : Rel c s a) {op : fictionet_engine_http3.Opportunity} {o : Http3Engine.Opportunity}
    (ho : OpportunityRel op o) :
    ∃ r, Http3.drive s op = ok r ∧ Driven c s a o r := by
  obtain ⟨r, hr, hrel⟩ := schedule_spec h ho
  unfold Http3.drive
  rw [hr, bind_ok]
  cases r with
  | none =>
    refine ⟨none, rfl, Or.inl ?_⟩
    cases hd : Http3Engine.dispatch c a o with
    | none => rfl
    | some e => rw [hd] at hrel; cases hrel
  | some ev =>
    cases hd : Http3Engine.dispatch c a o with
    | none => rw [hd] at hrel; cases hrel
    | some e =>
      rw [hd] at hrel
      have gap : ¬ RequestEnding a e := by
        intro g
        cases op with
        | Lower room =>
          subst ho
          simp only [Http3Engine.dispatch] at hd
          split at hd
          · cases hd; exact g
          · cases hd
        | Upper room =>
          subst ho
          simp only [Http3Engine.dispatch] at hd
          split at hd
          · cases hd; exact g
          · cases hd
        | Service =>
          subst ho
          simp only [Http3Engine.dispatch] at hd
          split at hd
          · cases hd; exact g
          · split at hd
            · split at hd
              · cases hd; exact g
              · cases hd; exact g
              · cases hd
            · cases hd
        | Resume stream duplicates excess repair =>
          subst ho
          simp only [Http3Engine.dispatch] at hd
          split at hd
          · cases hd; exact g
          · cases hd
        | Expire push =>
          subst ho
          simp only [Http3Engine.dispatch] at hd
          split at hd
          · cases hd; exact g
          · cases hd
      obtain ⟨b, hb, htrue, hfalse⟩ := ready_spec h hrel gap
      cases b
      · exact ⟨none, by simp [hb], Or.inr ⟨e, hd, hfalse rfl⟩⟩
      · obtain ⟨a', st, bd⟩ := htrue rfl
        exact ⟨some ev, by simp [hb], e, hd, hrel, a', st, bd⟩

end Http3EngineRefines
