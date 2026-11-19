import TcpEngineRefines.Reads

/-! # The wake: `next_deadline_spec` and `wake_spec` (`WakeRefines`)

Round 3A of the TCP completion plan, the last read-only part of
`Machines.Refines`.

- `next_deadline_spec`: the translated `Tcp::next_deadline` (lib.rs) is
  the spec's `nextDeadline` (RFC 9293 section 3.10.8, the deadlines a poll
  services), each deadline as stored (`min d 2^63`, `View/Tcb.lean`). The
  timer table's earliest row is its heap root (core's `next_deadline_spec`
  and `timers_eq_root_cons`), the least of its eight rows; the user timeout
  (RFC 9293 section 3.8.3) joins them only when `failure_ready`, which is
  the spec's `failureReady` read from the front of the retransmission
  queue (`failure_ready_spec`).
- `wake_spec`: the translated `wake` is the machine's `wake` exactly: none
  without room for the engine's own work (`work_room_spec`), now when a
  settle is owed, now for a deadline at or before the clock, the deadline
  when it is below the horizon, and none past it. The clock bound in `Rel`
  (`Body.clock`) makes the stored deadline's comparisons the spec's.

Both least values are compared through `Up o y` (`o` is some value at or
below `y`): two options with the same `Up` are equal (`up_ext`), and a
least element keeps its `Up` under a monotone map (`up_map_min`).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-! ## Least values, by what lies above them -/

/-- `o` holds a value at or below `y`. -/
def Up (o : Option Nat) (y : Nat) : Prop := ∃ m, o = some m ∧ m ≤ y

/-- Two options at or below the same values are equal. -/
theorem up_ext {o o' : Option Nat} (h : ∀ y, Up o y ↔ Up o' y) : o = o' := by
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some m' =>
      obtain ⟨x, hx, -⟩ := (h m').mpr ⟨m', rfl, Nat.le_refl _⟩
      cases hx
  | some m =>
    cases o' with
    | none =>
      obtain ⟨x, hx, -⟩ := (h m).mp ⟨m, rfl, Nat.le_refl _⟩
      cases hx
    | some m' =>
      obtain ⟨x, hx, le⟩ := (h m).mp ⟨m, rfl, Nat.le_refl _⟩
      obtain ⟨x', hx', le'⟩ := (h m').mpr ⟨m', rfl, Nat.le_refl _⟩
      cases hx; cases hx'
      exact congrArg some (Nat.le_antisymm le' le)

/-- The spec's running minimum (`nextDeadline`'s fold) is at or below `y`
exactly when its start or one of the list is. -/
theorem up_foldl (l : List Nat) : ∀ (acc : Option Nat) (y : Nat),
    Up (l.foldl (fun acc d => some (min (acc.getD d) d)) acc) y ↔
      Up acc y ∨ ∃ x ∈ l, x ≤ y := by
  induction l with
  | nil => intro acc y; simp
  | cons d l ih =>
    intro acc y
    rw [List.foldl_cons, ih]
    cases acc with
    | none => simp [Up]
    | some a =>
      simp only [Up, Option.getD_some, Option.some.injEq, exists_eq_left', List.mem_cons]
      constructor
      · rintro (h | ⟨x, hx, le⟩)
        · rcases Nat.le_total a d with ad | da
          · exact Or.inl (by rw [Nat.min_eq_left ad] at h; exact h)
          · exact Or.inr ⟨d, Or.inl rfl, by rw [Nat.min_eq_right da] at h; exact h⟩
        · exact Or.inr ⟨x, Or.inr hx, le⟩
      · rintro (h | ⟨x, hx | hx, le⟩)
        · exact Or.inl (Nat.le_trans (Nat.min_le_left _ _) h)
        · subst hx; exact Or.inl (Nat.le_trans (Nat.min_le_right _ _) le)
        · exact Or.inr ⟨x, hx, le⟩

/-- A least value keeps its `Up` under `min · far`. -/
theorem up_map_min (o : Option Nat) (P : Nat → Prop) (h : ∀ y, Up o y ↔ ∃ x, P x ∧ x ≤ y)
    (y : Nat) : Up (o.map (min · far)) y ↔ ∃ x, P x ∧ min x far ≤ y := by
  cases o with
  | none =>
    simp only [Up, Option.map_none, reduceCtorEq, false_and, exists_false, false_iff]
    rintro ⟨x, px, -⟩
    obtain ⟨m, hm, -⟩ := (h x).mpr ⟨x, px, Nat.le_refl _⟩
    cases hm
  | some m =>
    simp only [Up, Option.map_some, Option.some.injEq, exists_eq_left']
    constructor
    · intro le
      obtain ⟨x, px, xm⟩ := (h m).mp ⟨m, rfl, Nat.le_refl _⟩
      exact ⟨x, px, by omega⟩
    · rintro ⟨x, px, le⟩
      obtain ⟨m', hm', mx⟩ := (h x).mpr ⟨x, px, Nat.le_refl _⟩
      cases hm'
      omega

/-- The spec's `nextDeadline`, as stored, is at or below `y` exactly when
one of the deadlines a poll services is. -/
theorem spec_up (t : TcpSpec.Tcb) (y : Nat) :
    Up ((TcpSpec.nextDeadline t).map (min · far)) y ↔
      ∃ x, x ∈ TcpSpec.deadlines t ∧ min x far ≤ y := by
  apply up_map_min
  intro y
  unfold TcpSpec.nextDeadline
  rw [up_foldl]
  simp [Up]

/-! ## The timer table -/

/-- The translated table's `next_deadline` is at or below `y` exactly when
one of its rows is. -/
theorem table_up {N C : Usize} (tm : timers.TimerTable N C) (inv : TimersProofs.Inv tm) :
    ∃ r, timers.TimerTable.next_deadline tm = ok r ∧
      ∀ y, Up (r.map (fun x : Time => x.val)) y ↔
        ∃ k x, TimersProofs.specDeadline tm k = some x ∧ x ≤ y := by
  obtain ⟨r, hr, hv⟩ := TimersProofs.next_deadline_spec tm inv.1
  obtain ⟨tt, hm⟩ := inv.2
  refine ⟨r, hr, fun y => ?_⟩
  have mem : ∀ k x, TimersProofs.specDeadline tm k = some x → (⟨k, x⟩ : TimersSpec.Timer Nat) ∈ tt.timers :=
    fun k x hk => (TimersSpec.TimerTable.deadline_eq_some_iff hm.1 k x).mp (by rw [hm.2.2.2]; exact hk)
  rw [hv]
  by_cases h0 : tm.len.val = 0
  · simp only [h0, ↓reduceIte, Up, reduceCtorEq, false_and, exists_false, false_iff, not_exists,
      not_and]
    intro k x hk _
    have hin := mem k x hk
    have hl := hm.2.2.1
    rw [h0] at hl
    rw [List.length_eq_zero_iff.mp hl] at hin
    cases hin
  · simp only [h0, ↓reduceIte, Up, Option.some.injEq, exists_eq_left']
    have pos : 0 < tm.len.val := Nat.pos_of_ne_zero h0
    have root := TimersProofs.timers_eq_root_cons inv.1 hm pos
    have rootMem : (⟨TimersProofs.rowAt tm 0, TimersProofs.deadlineOf tm (TimersProofs.rowAt tm 0)⟩ :
        TimersSpec.Timer Nat) ∈ tt.timers := by rw [root]; exact List.mem_cons_self
    have least : TimersSpec.TimerTable.nextDeadline tt =
        some (TimersProofs.deadlineOf tm (TimersProofs.rowAt tm 0)) := by
      unfold TimersSpec.TimerTable.nextDeadline; rw [root]; rfl
    have lows := ((TimersSpec.TimerTable.nextDeadline_eq_some_iff hm.1 _).mp least).2
    constructor
    · intro le
      refine ⟨TimersProofs.rowAt tm 0, _, ?_, le⟩
      have hd := (TimersSpec.TimerTable.mem_iff_deadline hm.1 _).mp rootMem
      rw [hm.2.2.2] at hd
      exact hd
    · rintro ⟨k, x, hk, le⟩
      exact Nat.le_trans (lows _ (mem k x hk)) le

/-- A row of the table is one of rows 0 to 7. -/
theorem exists_row (tc : control.Tcb) (P : Nat → Prop) :
    (∃ k x, row tc k = some x ∧ P x) ↔
      ∃ o ∈ [row tc 0, row tc 1, row tc 2, row tc 3, row tc 4, row tc 5, row tc 6, row tc 7],
        ∃ x, o = some x ∧ P x := by
  constructor
  · rintro ⟨k, x, hk, px⟩
    have lt : k < 8 := by
      unfold row TimersProofs.specDeadline at hk
      split at hk
      · rename_i h; exact h.1
      · cases hk
    refine ⟨row tc k, ?_, x, hk, px⟩
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
    all_goals first | omega | simp
  · rintro ⟨o, ho, x, hx, px⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with h | h | h | h | h | h | h | h <;> subst h <;> exact ⟨_, x, hx, px⟩

/-- The eight rows hold the spec's eight table deadlines, as stored. -/
theorem rows_eq (tc : control.Tcb) (t : TcpSpec.Tcb) (r : TcbRel tc t) :
    [row tc 0, row tc 1, row tc 2, row tc 3, row tc 4, row tc 5, row tc 6, row tc 7] =
      [t.pendingUntil, t.applicationDeadline, t.timeWaitUntil, t.retransmitAt, t.ackDue,
        t.probeAt, t.overrideAt, t.keepAt].map (·.map (min · far)) := by
  have p := r.pending
  have a := r.application
  have w := r.timeWait
  have x := r.retransmit
  have k := r.ackDue
  have b := r.probe
  have o := r.override
  have e := r.keep
  unfold storedRow control.PENDING control.APPLICATION control.TIME_WAIT control.RETRANSMIT
    control.ACK_DUE control.PROBE control.OVERRIDE control.KEEP at *
  simp only [List.map_cons, List.map_nil]
  rw [← p, ← a, ← w, ← x, ← k, ← b, ← o, ← e]
  rfl

/-! ## The front of the retransmission queue -/

/-- `SentRing::front` is the first of the ring's entries. -/
theorem front_spec {SENT : Usize} (q : send.SentRing SENT) (hh : q.head.val < SENT.val) :
    send.SentRing.front q = ok (ringEntries q).head? := by
  unfold send.SentRing.front
  have len := q.entries.property
  by_cases h : q.len.val = 0
  · have : ¬ q.len > 0#usize := by scalar_tac
    simp only [this, ↓reduceIte, ringEntries]
    rw [h, List.take_zero]
    rfl
  · have : q.len > 0#usize := by scalar_tac
    simp only [this, ↓reduceIte]
    have hi : q.head.val < q.entries.length := by simp [len, hh]
    obtain ⟨v, hv, hvv⟩ := TableProofs.ok_of_spec (Array.index_usize_spec q.entries q.head hi)
    simp only [hv, bind_ok, ringEntries]
    simp only [List.head?_take, h, ↓reduceIte]
    rw [List.head?_rotate (by rw [len]; omega), hvv]
    simp

/-- RFC 9293 section 3.8.3: the translated `failure_ready` is the spec's
`failureReady`, read from the front of the retransmission queue. It reads
only `Body`, so it holds in the middle of an event (`poll`). -/
theorem failure_ready_body (W : World B S)
    (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (t : TcpSpec.Tcb)
    (body : Body W s t) :
    rules.Tcp.failure_ready W.asRef W.asMut W.clone W.services s =
      ok (TcpSpec.failureReady t) := by
  obtain ⟨base, text, -, view, -⟩ := body.send
  have r1 := body.tcb.r1
  unfold rules.Tcp.failure_ready TcpSpec.failureReady
  rw [front_spec s.sent view.head, bind_ok]
  have entries := view.entries
  generalize t.outstanding = out at entries ⊢
  cases he : ringEntries s.sent with
  | nil =>
    rw [he] at entries
    cases entries
    rfl
  | cons e es =>
    rw [he] at entries
    cases entries with
    | cons hrel _ =>
      simp only [List.head?_cons, Option.any_some]
      obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec (sub0_spec e.transmissions 1#u64)
      simp only [hi, bind_ok]
      congr 1
      rw [← hrel.transmissions, ← r1]
      simp only [decide_eq_decide]
      constructor <;> intro h <;> scalar_tac

/-- `failure_ready_body` between steps. -/
theorem failure_ready_spec (W : World B S)
    (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
    (rel : Rel W s a) :
    rules.Tcp.failure_ready W.asRef W.asMut W.clone W.services s =
      ok (TcpSpec.failureReady a.engine.tcb) :=
  failure_ready_body W s a.engine.tcb rel.body

/-! ## The earliest deadline -/

theorem up_map (o : Option Nat) (g : Nat → Nat) (y : Nat) :
    Up (o.map g) y ↔ ∃ x, o = some x ∧ g x ≤ y := by
  cases o <;> simp [Up]

theorem ex_map (l : List (Option Nat)) (y : Nat) :
    (∃ o ∈ l.map (·.map (min · far)), ∃ x, o = some x ∧ x ≤ y) ↔
      ∃ o ∈ l, ∃ x, o = some x ∧ min x far ≤ y := by
  constructor
  · rintro ⟨o, ho, x, hx, le⟩
    obtain ⟨o', ho', e⟩ := List.mem_map.mp ho
    subst e
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hx
    exact ⟨o', ho', z, hz, le⟩
  · rintro ⟨o, ho, x, hx, le⟩
    exact ⟨o.map (min · far), List.mem_map_of_mem ho, min x far, by rw [hx]; rfl, le⟩

theorem ex_filterMap (l : List (Option Nat)) (y : Nat) :
    (∃ x, x ∈ l.filterMap id ∧ min x far ≤ y) ↔ ∃ o ∈ l, ∃ x, o = some x ∧ min x far ≤ y := by
  constructor
  · rintro ⟨x, hx, le⟩
    obtain ⟨o, ho, e⟩ := List.mem_filterMap.mp hx
    exact ⟨o, ho, x, e, le⟩
  · rintro ⟨o, ho, x, e, le⟩
    exact ⟨x, List.mem_filterMap.mpr ⟨o, ho, e⟩, le⟩

/-- The eight table rows and the user timeout when it counts are the
spec's nine deadlines, in the spec's order. -/
theorem reorder {α : Type} (Q : α → Prop) (p a u w r k b o e z : α) (fr : Bool) (hz : ¬ Q z) :
    ((∃ x ∈ [p, a, w, r, k, b, o, e], Q x) ∨ (fr = true ∧ Q u)) ↔
      ∃ x ∈ [p, a, if fr = true then u else z, w, r, k, b, o, e], Q x := by
  cases fr <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      Bool.false_eq_true, ↓reduceIte, false_and, true_and] <;>
    tauto

/-- RFC 9293 section 3.10.8: the translated `next_deadline` is the spec's
`nextDeadline`, as stored (`min d 2^63`). -/
theorem next_deadline_spec (W : World B S)
    (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
    (rel : Rel W s a) :
    ∃ r, Tcp.next_deadline W.asRef W.asMut W.clone W.services s = ok r ∧
      r.map (·.val) = (TcpSpec.nextDeadline a.engine.tcb).map (min · far) := by
  have r := rel.body.tcb
  obtain ⟨o, ho, hup⟩ := table_up s.tcb.timers r.table
  have hup' : ∀ y, Up (o.map (fun x : Time => x.val)) y ↔ ∃ k x, row s.tcb k = some x ∧ x ≤ y :=
    hup
  have hf := failure_ready_spec W s a rel
  have user := r.userDeadline
  unfold stored at user
  -- What the Rust answer is at or below: a row, or the user timeout when
  -- it counts.
  have rust : ∀ (v : Option U64), (∀ y, Up (v.map (·.val)) y ↔
      Up (o.map (fun x : Time => x.val)) y ∨
        (TcpSpec.failureReady a.engine.tcb = true ∧ Up (s.tcb.user_deadline.map (·.val)) y)) →
      v.map (·.val) = (TcpSpec.nextDeadline a.engine.tcb).map (min · far) := by
    intro v hv
    apply up_ext
    intro y
    rw [hv, spec_up, hup', exists_row, rows_eq _ _ r, user, up_map, ex_map]
    unfold TcpSpec.deadlines
    rw [ex_filterMap]
    exact reorder (fun o => ∃ x, o = some x ∧ min x far ≤ y) _ _ _ _ _ _ _ _ _ none _
      (by simp)
  unfold Tcp.next_deadline
  rw [ho, bind_ok]
  cases o with
  | none =>
    simp only [bind_ok, hf]
    cases hfr : TcpSpec.failureReady a.engine.tcb
    · exact ⟨none, by simp, rust none (fun y => by simp [Up, hfr])⟩
    · exact ⟨s.tcb.user_deadline, by simp, rust _ (fun y => by simp [Up, hfr])⟩
  | some x =>
    simp only [bind_ok, hf]
    cases hfr : TcpSpec.failureReady a.engine.tcb
    · exact ⟨some x, by simp, rust (some x) (fun y => by simp [Up, hfr])⟩
    · cases hu : s.tcb.user_deadline with
      | none => exact ⟨some x, by simp, rust (some x) (fun y => by simp [Up, hu])⟩
      | some z =>
        by_cases lt : x < z
        · refine ⟨some x, by simp only [bind_ok, lt, ↓reduceIte], rust (some x) (fun y => ?_)⟩
          simp only [Up, hu, Option.map_some, Option.some.injEq, exists_eq_left', hfr, true_and]
          have : x.val < z.val := lt
          omega
        · refine ⟨some z, by simp only [bind_ok, lt, ↓reduceIte], rust (some z) (fun y => ?_)⟩
          simp only [Up, hu, Option.map_some, Option.some.injEq, exists_eq_left', hfr, true_and]
          have : ¬ x.val < z.val := lt
          omega

/-! ## The wake -/

theorem ip_work_val : IP_WORK.val = TcpSpec.engineReserve.workIp := by
  unfold IP_WORK; rfl

theorem user_work_val : USER_WORK.val = TcpSpec.engineReserve.workUser := by
  unfold USER_WORK; rfl

/-- `work_room` is room for the engine's own work (`Engine.WorkRoom`). -/
theorem work_room_spec (W : World B S)
    (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
    (rel : Rel W s a) :
    ∃ b, Tcp.work_room W.asRef W.asMut W.clone W.services s = ok b ∧
      (b = true ↔ a.engine.WorkRoom TcpSpec.engineReserve) := by
  obtain ⟨b, hb, hiff⟩ := TableProofs.ok_of_spec (spent_spec s.tcb a.engine rel.body.tcb)
  obtain ⟨f, hf, hfv⟩ := TableProofs.ok_of_spec (free_spec W s a rel IP_WORK USER_WORK)
  refine ⟨(¬ b) && f, ?_, ?_⟩
  · unfold Tcp.work_room
    simp only [hb, hf, bind_ok]
  · rw [ip_work_val, user_work_val] at hfv
    unfold TcpSpec.Engine.WorkRoom
    rw [← hiff, ← hfv]
    cases b <;> cases f <;> simp

/-- The translated wake is the machine's wake (`WakeRefines`): none
without room for the engine's own work, now when a settle is owed or a
deadline has come, the deadline below the horizon, none past it. -/
theorem wake_spec (W : World B S) (start : TcpSpec.Shell) :
    Machines.WakeRefines
      (Tcp.Insts.Fictionet_coreWake SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER
        W.asRef W.asMut W.clone W.services)
      (machine W start).wake (RelOver W) := by
  intro s a rel
  show Tcp.Insts.Fictionet_coreWake.wake W.asRef W.asMut W.clone W.services s =
    ok (TcpSpec.wake TcpSpec.engineReserve a.1)
  unfold Tcp.Insts.Fictionet_coreWake.wake Tcp.wake_at TcpSpec.wake
  obtain ⟨b, hb, hiff⟩ := work_room_spec W s a.1 rel
  simp only [hb, bind_ok]
  by_cases room : a.1.engine.WorkRoom TcpSpec.engineReserve
  · have bt : b = true := hiff.mpr room
    simp only [bt, ↓reduceIte, room, not_true_eq_false]
    rw [rel.owed]
    cases a.1.owed
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨r, hr, hrv⟩ := next_deadline_spec W s a.1 rel
      simp only [hr, bind_ok]
      have now := rel.body.tcb.now
      have clock : @LT.lt Nat instLTNat a.1.engine.tcb.now TcpSpec.horizon := rel.body.clock
      have big : TcpSpec.horizon < far := by unfold TcpSpec.horizon far; decide
      cases hn : TcpSpec.nextDeadline a.1.engine.tcb with
      | none =>
        rw [hn] at hrv
        cases r with
        | none => rfl
        | some _ => cases hrv
      | some d =>
        rw [hn] at hrv
        cases r with
        | none => cases hrv
        | some x =>
          simp only [Option.map_some, Option.some.injEq] at hrv
          by_cases due : d ≤ a.1.engine.tcb.now
          · have due' : @LE.le Nat instLENat d a.1.engine.tcb.now := due
            have : x ≤ s.tcb.now := by
              show x.val ≤ s.tcb.now.val
              rw [hrv, now]; omega
            simp only [this, ↓reduceIte, due]
          · have due' : ¬ @LE.le Nat instLENat d a.1.engine.tcb.now := due
            have : ¬ x ≤ s.tcb.now := by
              show ¬ x.val ≤ s.tcb.now.val
              rw [hrv, now]; omega
            simp only [this, ↓reduceIte, due]
            obtain ⟨h, eh, hv⟩ := TableProofs.ok_of_spec horizon_spec
            simp only [eh, bind_ok]
            by_cases inside : d < TcpSpec.horizon
            · have inside' : @LT.lt Nat instLTNat d TcpSpec.horizon := inside
              have xd : x.val = d := by rw [hrv]; omega
              have : x < h := by show x.val < h.val; rw [hv]; omega
              simp only [this, ↓reduceIte, inside]
              congr 2
              apply UScalar.eq_of_val_eq
              rw [xd]
              show d = (BitVec.ofNat 64 d).toNat
              rw [BitVec.toNat_ofNat]
              exact (Nat.mod_eq_of_lt (by unfold TcpSpec.horizon at inside'; omega)).symm
            · have inside' : ¬ @LT.lt Nat instLTNat d TcpSpec.horizon := inside
              have : ¬ x < h := by show ¬ x.val < h.val; rw [hv, hrv]; omega
              simp only [this, ↓reduceIte, inside]
    · rfl
  · have bf : b = false := by cases b <;> simp_all
    simp only [bf, Bool.false_eq_true, ↓reduceIte, room, not_false_eq_true]

#print axioms next_deadline_spec
#print axioms work_room_spec
#print axioms wake_spec

end TcpEngineRefines
