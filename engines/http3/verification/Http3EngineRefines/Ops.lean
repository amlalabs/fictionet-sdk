import Http3EngineRefines.Model

/-! # The queue operations every transition shares

One theorem per translated helper that changes the queues: a command
queued at the back or the front, a notification, the whole command queue
dropped, and a connection error. Each takes the room the final state of the
transition has (its queue charge within the capacity, which `reserve`
checked) and gives `Core` for the spec's matching change. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-! ## Scalars -/

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem u64_add (x y : U64) (h : x.val + y.val < 2 ^ 64) :
    ∃ z : U64, x + y = ok z ∧ z.val = x.val + y.val :=
  ok_of_spec (UScalar.add_spec (by scalar_tac))

theorem u64_sub (x y : U64) (h : y.val ≤ x.val) :
    ∃ z : U64, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hv, _⟩ := ok_of_spec (UScalar.sub_spec (x := x) (y := y) h)
  exact ⟨z, hz, hv⟩

theorem u64_rem4 (x : U64) : ∃ z : U64, x % 4#u64 = ok z ∧ z.val = x.val % 4 := by
  obtain ⟨z, hz, hv⟩ := ok_of_spec (UScalar.rem_spec x (y := 4#u64) (by simp))
  exact ⟨z, hz, by rw [hv]; rfl⟩

theorem u64_rem2 (x : U64) : ∃ z : U64, x % 2#u64 = ok z ∧ z.val = x.val % 2 := by
  obtain ⟨z, hz, hv⟩ := ok_of_spec (UScalar.rem_spec x (y := 2#u64) (by simp))
  exact ⟨z, hz, by rw [hv]; rfl⟩

theorem u64_div2 (x : U64) : ∃ z : U64, x / 2#u64 = ok z ∧ z.val = x.val / 2 := by
  obtain ⟨z, hz, hv⟩ := UScalar.div_spec x (y := 2#u64) (by simp)
  exact ⟨z, hz, by rw [hv]; rfl⟩

theorem max_val : (core.num.U64.MAX : U64).val = 2 ^ 64 - 1 := by
  simp [core.num.U64.MAX, U64.rMax]

theorem u64_val_lt (x : U64) : x.val < 2 ^ 64 := by have := x.hmax; scalar_tac

theorem u64_lt (x y : U64) : (x < y) ↔ x.val < y.val := UScalar.lt_equiv x y
theorem u64_le (x y : U64) : (x ≤ y) ↔ x.val ≤ y.val := UScalar.le_equiv x y
theorem u64_eq (x y : U64) : (x = y) ↔ x.val = y.val :=
  ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩


/-! ## Charges -/

@[simp] theorem upper_closed (k : Http3Stream.CloseCause) : Output.upper (.closed k) = 1 := rfl
@[simp] theorem upper_fallback : Output.upper .fallback = 1 := rfl
@[simp] theorem upper_newConnection : Output.upper .newConnection = 1 := rfl
@[simp] theorem upper_allocated r n : Output.upper (.allocated r n) = 1 := rfl
@[simp] theorem upper_allocationFailed r f : Output.upper (.allocationFailed r f) = 1 := rfl

@[simp] theorem upper_charge (u : fictionet_engine_http3.Upper) : Output.upper (upper u) = 1 := by
  cases u <;> rfl

theorem upper_sum (us : List fictionet_engine_http3.Upper) :
    ((us.map upper).map Output.upper).sum = us.length := by
  induction us with
  | nil => rfl
  | cons u rest ih => simp only [List.map_cons, List.sum_cons, upper_charge, ih, List.length_cons]; omega

/-- The storage charge of one command. -/
def cost (c : Http3Engine.Config) (o : fictionet_engine_http3.Lower) : Nat := Output.lower (lower c o)

/-- The 431 response's charge: the command, the HEADERS frame, its section,
and the literal line `:status` `431` (RFC 9114 section 4.3.2). -/
theorem status_cost (c : Http3Engine.Config) (w : U64) :
    cost c (.Status w .FieldsTooLarge) = 14 := by
  simp [cost, lower, statusCode, Output.lower, Output.frame, Output.sectionStorage, Output.representation,
    Http3Engine.literalSection, Http3Engine.statusFields, Http3Engine.ascii]
  decide +kernel

theorem cost_pos (c : Http3Engine.Config) (o : fictionet_engine_http3.Lower) : 1 ≤ cost c o := by
  cases o
  all_goals first
    | (simp [cost, Output.lower, lower, Output.frame]; done)
    | (rename_i i; cases i <;> simp [cost, Output.lower, lower, encoderInstr])

theorem app_cons (x : Http3Engine.Lower) (l : List Http3Engine.Lower) :
    Output.applicationCharge (x :: l) =
      (if Output.Mandatory x then 0 else Output.lower x) + Output.applicationCharge l := by
  simp only [Output.applicationCharge, Admission.charge, List.filter_cons]
  cases Output.Mandatory x <;> simp

theorem man_cons (x : Http3Engine.Lower) (l : List Http3Engine.Lower) :
    Output.mandatoryCharge (x :: l) =
      (if Output.Mandatory x then Output.lower x else 0) + Output.mandatoryCharge l := by
  simp only [Output.mandatoryCharge, Admission.charge, List.filter_cons]
  cases Output.Mandatory x <;> simp

theorem app_snoc (l : List Http3Engine.Lower) (x : Http3Engine.Lower) :
    Output.applicationCharge (l ++ [x]) =
      Output.applicationCharge l + (if Output.Mandatory x then 0 else Output.lower x) := by
  rw [Output.applicationCharge_append, app_cons]
  simp [Output.applicationCharge, Admission.charge]

theorem man_snoc (l : List Http3Engine.Lower) (x : Http3Engine.Lower) :
    Output.mandatoryCharge (l ++ [x]) =
      Output.mandatoryCharge l + (if Output.Mandatory x then Output.lower x else 0) := by
  rw [Output.mandatoryCharge_append, man_cons]
  simp [Output.mandatoryCharge, Admission.charge]

/-- Every command charges at least one, so a queue within its charge fits
the items the types hold. -/
theorem length_le_charge (c : Http3Engine.Config) (xs : List fictionet_engine_http3.Lower) :
    xs.length ≤ Output.applicationCharge (xs.map (lower c)) + Output.mandatoryCharge (xs.map (lower c)) := by
  induction xs with
  | nil => simp [Output.applicationCharge, Output.mandatoryCharge, Admission.charge]
  | cons x rest ih =>
    simp only [List.map_cons, app_cons, man_cons, List.length_cons]
    have := cost_pos c x
    unfold cost at this
    split <;> omega

theorem items_cons (x : Http3Engine.Lower) (l : List Http3Engine.Lower) :
    Output.applicationItems (x :: l) = (if Output.Mandatory x then 0 else 1) + Output.applicationItems l := by
  simp only [Output.applicationItems, List.filter_cons]
  cases Output.Mandatory x <;> simp; omega

theorem items_snoc (l : List Http3Engine.Lower) (x : Http3Engine.Lower) :
    Output.applicationItems (l ++ [x]) = Output.applicationItems l + (if Output.Mandatory x then 0 else 1) := by
  rw [Output.applicationItems_append, items_cons]
  simp [Output.applicationItems]

/-- Every mandatory command charges at least one, so a queue within its
application items and its mandatory charge fits the items the types hold. -/
theorem length_le_items (c : Http3Engine.Config) (xs : List fictionet_engine_http3.Lower) :
    xs.length ≤ Output.applicationItems (xs.map (lower c)) + Output.mandatoryCharge (xs.map (lower c)) := by
  induction xs with
  | nil => simp [Output.applicationItems, Output.mandatoryCharge, Admission.charge]
  | cons x rest ih =>
    simp only [List.map_cons, items_cons, man_cons, List.length_cons]
    have := cost_pos c x
    unfold cost at this
    split <;> omega

theorem lower_charge_spec (hc : ConfigRel cfg c) (hs : cfg.settings_count.val < 2 ^ 62)
    (o : fictionet_engine_http3.Lower) :
    ∃ z : U64, fictionet_engine_http3.lower_charge o cfg.settings_count = ok z ∧ z.val = cost c o := by
  cases o with
  | Settings w =>
    obtain ⟨z, hz, hzv⟩ := u64_add 2#u64 cfg.settings_count (by simp; omega)
    refine ⟨z, hz, ?_⟩
    simp only [cost, lower, Output.lower, Output.frame, hzv, hc.settings]
    simp; omega
  | Goaway w bound => exact ⟨2#u64, rfl, rfl⟩
  | MaxPushId w push => exact ⟨2#u64, rfl, rfl⟩
  | Status w st =>
    cases st
    exact ⟨14#u64, by simp [fictionet_engine_http3.lower_charge, fictionet_engine_http3.STATUS_CHARGE],
      (status_cost c w).symm⟩
  | Encoder w i => cases i <;> exact ⟨1#u64, rfl, rfl⟩
  | _ => exact ⟨1#u64, rfl, rfl⟩

theorem mandatory_spec (c : Http3Engine.Config) (o : fictionet_engine_http3.Lower) :
    fictionet_engine_http3.mandatory o = ok (Output.Mandatory (lower c o)) := by
  cases o with
  | RequestOpen r =>
    simp only [fictionet_engine_http3.mandatory, lower, Output.Mandatory, request, ok.injEq]
    exact decide_eq_decide.mpr (by rw [u64_lt]; rfl)
  | Prefix w k => cases k <;> rfl
  | _ => rfl

/-! ## The deferred duties -/

/-- The deferred duties are the owed feedback. -/
theorem deferred_feedback (h : Core c s a) : Output.deferred a = a.qpack.feedback.length := by
  unfold Output.deferred
  rw [h.unfilled.deferred]
  simp

theorem deferred_eq {a a' : Http3Engine.Connection}
    (hd : a'.deferredControl = a.deferredControl) (hq : a'.qpack = a.qpack) :
    Output.deferred a' = Output.deferred a := by
  unfold Output.deferred
  rw [hd, hq]

theorem deferred_putStream (a : Http3Engine.Connection) (w : Nat) (r : Http3Engine.Stream) :
    Output.deferred (Http3Engine.putStream a w r) = Output.deferred a := rfl

theorem deferred_emit (a : Http3Engine.Connection) (l : List Http3Engine.Lower) (u : List Http3Engine.Upper) :
    Output.deferred (Http3Engine.emit a l u) = Output.deferred a := rfl

/-! ## The relation on the parts a queue change leaves alone -/

theorem lower_room (h : Core c s a) {l : List Http3Engine.Lower}
    (xs : List fictionet_engine_http3.Lower) (hl : l = xs.map (lower c))
    (fit : Output.applicationItems l ≤ (capacity s.config).lowerItems ∧
      Output.mandatoryCharge l ≤ (capacity s.config).mandatory) : xs.length ≤ LOWER.val := by
  have := length_le_items c xs
  rw [← hl] at this
  have := h.fits.lower
  simp only [capacity] at fit
  omega

/-- `Unfilled` of a state that changed none of its fields. -/
macro "unfilled_of " t:term : tactic => `(tactic| first
  | exact $t
  | (obtain ⟨u1, u2, u3, u4⟩ := $t
     exact ⟨u1, u2, u3, u4⟩))

theorem unfilled_emit (h : Unfilled c a) (l : List Http3Engine.Lower) (us : List fictionet_engine_http3.Upper) :
    Unfilled c (Http3Engine.emit a l (us.map upper)) := by
  have floor : Http3Engine.acceptedFloor a (us.map upper) = a.goawayFloor := by
    induction us with
    | nil => rfl
    | cons u rest ih =>
      simp only [Http3Engine.acceptedFloor, List.map_cons, List.filterMap_cons] at ih ⊢
      cases u <;> exact ih
  exact { h with goawayFloor := by simp only [Http3Engine.emit, floor]; exact h.goawayFloor }

/-! ## One command, one notification -/

theorem charge_command_spec (h : Core c s a) (o : fictionet_engine_http3.Lower)
    (fitA : s.charge.application.val + (if Output.Mandatory (lower c o) then 0 else cost c o) < 2 ^ 64)
    (fitM : s.charge.mandatory.val + (if Output.Mandatory (lower c o) then cost c o else 0) < 2 ^ 64)
    (fitI : s.charge.application_items.val + (if Output.Mandatory (lower c o) then 0 else 1) < 2 ^ 64) :
    ∃ ch : fictionet_engine_http3.Charge, Http3.charge_command s o = ok { s with charge := ch } ∧
      ch.application.val = s.charge.application.val + (if Output.Mandatory (lower c o) then 0 else cost c o) ∧
      ch.mandatory.val = s.charge.mandatory.val + (if Output.Mandatory (lower c o) then cost c o else 0) ∧
      ch.upper = s.charge.upper ∧
      ch.application_items.val = s.charge.application_items.val + (if Output.Mandatory (lower c o) then 0 else 1) ∧
      ch.upper_items = s.charge.upper_items := by
  obtain ⟨z, hz, hzv⟩ := lower_charge_spec h.config h.fits.settings o
  unfold Http3.charge_command
  rw [hz, bind_ok, mandatory_spec c o, bind_ok]
  cases hm : Output.Mandatory (lower c o)
  · simp only [hm, Bool.false_eq_true, ↓reduceIte] at fitA fitM fitI ⊢
    obtain ⟨y, hy, hyv⟩ := u64_add s.charge.application z (by omega)
    obtain ⟨k, hk, hkv⟩ := u64_add s.charge.application_items 1#u64 (by simp; omega)
    exact ⟨{ s.charge with application := y, application_items := k }, by rw [hy, bind_ok, hk, bind_ok],
      by simp [hyv, hzv], rfl, rfl, by simp [hkv], rfl⟩
  · simp only [hm, ↓reduceIte] at fitA fitM fitI ⊢
    obtain ⟨y, hy, hyv⟩ := u64_add s.charge.mandatory z (by omega)
    exact ⟨{ s.charge with mandatory := y }, by rw [hy, bind_ok], rfl, by simp [hyv, hzv], rfl, by simp, rfl⟩

/-- A command queued after the others: the spec's `emit` with no
notification. The final queue charge `fit` bounds this one. -/
theorem command_core (h : Core c s a) (o : fictionet_engine_http3.Lower)
    (fit : Output.applicationCharge (a.lower ++ [lower c o]) ≤ (capacity s.config).lower ∧
      Output.mandatoryCharge (a.lower ++ [lower c o]) + Output.deferred a ≤
        (capacity s.config).mandatory ∧
      Output.applicationItems (a.lower ++ [lower c o]) ≤ (capacity s.config).lowerItems)
    (plain : a.restartPending = none → (lower c o).epochBarrier = false) :
    ∃ s', Http3.command s o = ok s' ∧ s'.config = s.config ∧ Core c s' (Http3Engine.emit a [lower c o] []) := by
  obtain ⟨xs, hxs, hxa⟩ := h.lowerHeld
  have fA := app_snoc a.lower (lower c o)
  have fM := man_snoc a.lower (lower c o)
  have fI := items_snoc a.lower (lower c o)
  have cl := h.fits.capacityLower
  have cm := h.fits.capacityMandatory
  have ci := h.fits.lowerItems
  have room := lower_room h (xs ++ [o]) (by simp [hxa]) ⟨fit.2.2, Nat.le_trans (Nat.le_add_right _ _) fit.2.1⟩
  simp only [List.length_append, List.length_singleton] at room
  simp only [capacity] at fit
  obtain ⟨ch, hch, hA, hM, hU, hI, hUI⟩ := charge_command_spec h o
    (by rw [h.application]; unfold cost; omega) (by rw [h.mandatory]; unfold cost; omega)
    (by rw [h.applicationItems]; omega)
  obtain ⟨r, d, hd, hdh⟩ := DequeProofs.push_back_spec s.lower xs hxs o
  rcases hdh with ⟨_, _, hd'⟩ | ⟨hfull, _, _⟩
  swap; · omega
  refine ⟨{ s with charge := ch, lower := d }, ?_, rfl, { h with
    lowerHeld := ⟨xs ++ [o], hd', by simp [Http3Engine.emit, hxa]⟩
    application := by simp only [Http3Engine.emit]; rw [hA, fA, h.application]; rfl
    applicationItems := by simp only [Http3Engine.emit]; rw [hI, fI, h.applicationItems]
    upperItems := by simp only [Http3Engine.emit, List.append_nil, hUI]; exact h.upperItems
    mandatory := by
      rw [show Output.deferred (Http3Engine.emit a [lower c o] []) = Output.deferred a from deferred_eq rfl rfl]
      simp only [Http3Engine.emit]; rw [hM, fM, h.mandatory]; unfold cost; omega
    upperHeld := by
      obtain ⟨ys, hy, ha⟩ := h.upperHeld; exact ⟨ys, hy, by simp [Http3Engine.emit, ha]⟩
    upperCharge := by simp only [Http3Engine.emit, List.append_nil, hU]; exact h.upperCharge
    unfilled := unfilled_emit h.unfilled [lower c o] []
    barriers := by
      intro hr out hout
      simp only [Http3Engine.emit, List.mem_append, List.mem_singleton] at hout
      rcases hout with hout | hout
      · exact h.barriers hr out hout
      · rw [hout]; exact plain hr }⟩
  unfold Http3.command
  rw [hch, bind_ok]
  simp [hd]

/-- A command queued ahead of the others. -/
theorem command_first_core (h : Core c s a) (o : fictionet_engine_http3.Lower)
    (fit : Output.applicationCharge (lower c o :: a.lower) ≤ (capacity s.config).lower ∧
      Output.mandatoryCharge (lower c o :: a.lower) + Output.deferred a ≤ (capacity s.config).mandatory ∧
      Output.applicationItems (lower c o :: a.lower) ≤ (capacity s.config).lowerItems)
    (plain : (lower c o).epochBarrier = false) :
    ∃ s', Http3.command_first s o = ok s' ∧ s'.config = s.config ∧ Core c s' { a with lower := lower c o :: a.lower } := by
  obtain ⟨xs, hxs, hxa⟩ := h.lowerHeld
  have fA := app_cons (lower c o) a.lower
  have fM := man_cons (lower c o) a.lower
  have fI := items_cons (lower c o) a.lower
  have cl := h.fits.capacityLower
  have cm := h.fits.capacityMandatory
  have ci := h.fits.lowerItems
  have room := lower_room h (o :: xs) (by simp [hxa]) ⟨fit.2.2, Nat.le_trans (Nat.le_add_right _ _) fit.2.1⟩
  simp only [List.length_cons] at room
  simp only [capacity] at fit
  obtain ⟨ch, hch, hA, hM, hU, hI, hUI⟩ := charge_command_spec h o
    (by rw [h.application]; unfold cost; omega) (by rw [h.mandatory]; unfold cost; omega)
    (by rw [h.applicationItems]; omega)
  obtain ⟨r, d, hd, hdh⟩ := DequeProofs.push_front_spec s.lower xs hxs o
  rcases hdh with ⟨_, _, hd'⟩ | ⟨hfull, _, _⟩
  swap; · omega
  refine ⟨{ s with charge := ch, lower := d }, ?_, rfl, { h with
    lowerHeld := ⟨o :: xs, hd', by simp [hxa]⟩
    application := by rw [hA, fA, h.application]; unfold cost; omega
    applicationItems := by rw [hI, fI, h.applicationItems]; omega
    upperItems := by rw [hUI]; exact h.upperItems
    mandatory := by
      rw [show Output.deferred { a with lower := lower c o :: a.lower } = Output.deferred a from deferred_eq rfl rfl]
      rw [hM, fM, h.mandatory]; unfold cost; omega
    upperCharge := by rw [hU]; exact h.upperCharge
    unfilled := by unfilled_of h.unfilled
    barriers := by
      intro hr out hout
      simp only [List.mem_cons] at hout
      rcases hout with hout | hout
      · rw [hout]; exact plain
      · exact h.barriers hr out hout }⟩
  unfold Http3.command_first
  rw [hch, bind_ok]
  simp [hd]

/-- A notification queued. -/
theorem notify_core (h : Core c s a) (u : fictionet_engine_http3.Upper)
    (fit : ((a.upper ++ [upper u]).map Output.upper).sum ≤ (capacity s.config).upper ∧
      (a.upper ++ [upper u]).length ≤ (capacity s.config).upperItems) :
    ∃ s', Http3.notify s u = ok s' ∧ s'.config = s.config ∧ Core c s' (Http3Engine.emit a [] [upper u]) := by
  obtain ⟨ys, hys, hya⟩ := h.upperHeld
  have cu := h.fits.capacityUpper
  have ci := h.fits.upperItems
  have hu := h.fits.upper
  obtain ⟨fit, fitI⟩ := fit
  simp only [capacity, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, upper_charge] at fit
  simp only [capacity, List.length_append, List.length_singleton] at fitI
  have hlen : ((a.upper).map Output.upper).sum = ys.length := by rw [hya]; exact upper_sum ys
  have hylen : a.upper.length = ys.length := by rw [hya, List.length_map]
  obtain ⟨n, hn, hnv⟩ := u64_add s.charge.upper 1#u64 (by rw [h.upperCharge]; simp; omega)
  obtain ⟨k, hk, hkv⟩ := u64_add s.charge.upper_items 1#u64 (by rw [h.upperItems]; simp; omega)
  obtain ⟨r, d, hd, hdh⟩ := DequeProofs.push_back_spec s.upper ys hys u
  rcases hdh with ⟨_, _, hd'⟩ | ⟨hfull, _, _⟩
  swap; · omega
  refine ⟨{ s with upper := d, charge := { s.charge with upper := n, upper_items := k } }, ?_, rfl, { h with
    upperItems := by simp only [Http3Engine.emit, List.length_append, List.length_singleton, hkv, h.upperItems]; simp
    applicationItems := by simp only [Http3Engine.emit, List.append_nil]; exact h.applicationItems
    lowerHeld := by
      obtain ⟨xs, hx, ha⟩ := h.lowerHeld; exact ⟨xs, hx, by simp [Http3Engine.emit, ha]⟩
    application := by simp only [Http3Engine.emit, List.append_nil]; exact h.application
    mandatory := by simp only [Http3Engine.emit, List.append_nil]; exact h.mandatory
    upperHeld := ⟨ys ++ [u], hd', by simp [Http3Engine.emit, hya]⟩
    upperCharge := by
      simp only [Http3Engine.emit, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, upper_charge, hnv, h.upperCharge]; simp
    unfilled := unfilled_emit h.unfilled [] [u]
    barriers := by
      intro hr out hout
      simp only [Http3Engine.emit, List.append_nil] at hout
      exact h.barriers hr out hout }⟩
  unfold Http3.notify
  simp [hn, hk, hd]

/-- A `usize` widened to `u64` keeps its value. -/
theorem cast_u64_val (n : Usize) : (UScalar.cast .U64 n).val = n.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := n.hmax
  have : UScalarTy.Usize.numBits ≤ 64 := by
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with e | e <;> simp [e]
  calc n.val < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
    _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) this
    _ = 2 ^ UScalarTy.U64.numBits := rfl

/-- The engine's count of owed feedback is the spec's deferred duties. -/
theorem feedback_len_spec (h : Core c s a) :
    ∃ n, fictionet_core.deque.Deque.impl.len s.feedback = ok n ∧ (UScalar.cast .U64 n).val = Output.deferred a := by
  obtain ⟨ids, hids, hfa⟩ := h.feedbackHeld
  obtain ⟨n, hn, hnv⟩ := DequeProofs.len_spec s.feedback ids hids
  exact ⟨n, hn, by rw [cast_u64_val, hnv, deferred_feedback h, hfa, List.length_map]⟩

/-- Every queued command dropped. -/
theorem clear_lower_core (h : Core c s a) :
    ∃ s', Http3.clear_lower s = ok s' ∧ s'.config = s.config ∧ Core c s' { a with lower := [] } := by
  obtain ⟨d, hd, hdh⟩ := DequeProofs.clear_spec s.lower
  obtain ⟨ids, hids, hfa⟩ := h.feedbackHeld
  obtain ⟨n, hn, hnv⟩ := DequeProofs.len_spec s.feedback ids hids
  have hcast := cast_u64_val n
  refine ⟨{ s with lower := d, charge := { s.charge with application := 0#u64, application_items := 0#u64, mandatory := UScalar.cast .U64 n } },
    ?_, rfl, { h with
    lowerHeld := ⟨[], hdh, rfl⟩
    application := rfl
    applicationItems := rfl
    unfilled := by unfilled_of h.unfilled
    mandatory := by
      rw [show Output.deferred { a with lower := [] } = Output.deferred a from deferred_eq rfl rfl,
        deferred_feedback h, hfa, List.length_map, ← hnv]
      simp [hcast, Output.mandatoryCharge, Admission.charge]
    barriers := by intro _ out hout; cases hout }⟩
  unfold Http3.clear_lower
  simp [hd, hn, lift]

theorem is_request_spec (k : fictionet_engine_http3.Kind) :
    fictionet_engine_http3.is_request k = ok (decide (kind k = .request)) := by
  cases k <;> rfl


/-! ## Lookup in the list of rows -/

theorem lookup_cons (p : U64 × fictionet_engine_http3.Row) (rs : Entries) (id : Nat) :
    lookup (p :: rs) id = if p.1.val = id then some (row p.2) else lookup rs id := by
  unfold lookup
  by_cases hp : p.1.val = id <;> simp [List.find?_cons, hp]

theorem lookup_none_of (rs : Entries) (id : Nat) (hn : id ∉ rs.map (·.1.val)) : lookup rs id = none := by
  induction rs with
  | nil => rfl
  | cons p rest ih =>
    rw [lookup_cons]
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    simp only [Ne.symm hn.1, ↓reduceIte]
    exact ih hn.2

/-- One row's value replaced. -/
theorem lookup_set (rs : Entries) (k : Nat) (hk : k < rs.length) (v : fictionet_engine_http3.Row)
    (hnd : (rs.map (·.1.val)).Nodup) (id : Nat) :
    lookup (rs.set k (rs[k].1, v)) id = if id = rs[k].1.val then some (row v) else lookup rs id := by
  induction rs generalizing k with
  | nil => simp at hk
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases k with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero, lookup_cons]
      by_cases hid : id = p.1.val
      · simp [hid]
      · simp [hid, Ne.symm hid]
    | succ k =>
      simp only [List.set_cons_succ, List.getElem_cons_succ, lookup_cons]
      have hk' : k < rest.length := by simpa using hk
      rw [ih k hk' hnd.2]
      by_cases hp : p.1.val = id
      · have hne : id ≠ rest[k].1.val := by
          intro e
          apply hnd.1
          rw [List.mem_map]
          exact ⟨rest[k], List.getElem_mem hk', by rw [← e, ← hp]⟩
        simp [hp, hne]
      · simp [hp]

theorem lookup_at (rs : Entries) (hnd : (rs.map (·.1.val)).Nodup) (k : Nat) (hk : k < rs.length) :
    lookup rs rs[k].1.val = some (row rs[k].2) := by
  have := lookup_set rs k hk rs[k].2 hnd rs[k].1.val
  have hself : rs.set k (rs[k].1, rs[k].2) = rs := by simp
  rw [hself] at this
  rw [this]; simp

/-! ## The pushes -/

theorem lookupPush_some {ps : PushEntries} {id : Nat} {p : Http3Engine.Push}
    (hp : lookupPush ps id = some p) : ∃ v, p = pushRow v := by
  unfold lookupPush at hp
  cases hf : ps.find? (fun q => q.1.val == id) with
  | none => rw [hf] at hp; cases hp
  | some q => rw [hf] at hp; cases hp; exact ⟨q.2, rfl⟩

/-- A push remembered has no promise, no stream and was not delivered. -/
theorem pushes_row (h : Core c s a) {id : Nat} {p : Http3Engine.Push} (hp : a.pushes id = some p) :
    ∃ v, p = pushRow v := by
  obtain ⟨ps, _, _, _, hl⟩ := h.pushesHeld
  rw [hl] at hp
  exact lookupPush_some hp

/-- Every push remembered is cancelled already. -/
theorem pushes_quiet (h : Core c s a) : ∀ id p, a.pushes id = some p → p.cancelled = true :=
  fun id p hp => (h.pushRecords id p hp).2.1

/-- `rejectPush` changes nothing when every push is cancelled already. -/
theorem rejectPush_quiet (x : Http3Engine.Connection)
    (q : ∀ id p, x.pushes id = some p → p.cancelled = true) (push : Nat) :
    Http3Engine.rejectPush c x push = x := by
  unfold Http3Engine.rejectPush
  cases hp : x.pushes push with
  | none => rfl
  | some p => simp [q push p hp]

theorem fold_rejectPush_quiet (x : Http3Engine.Connection)
    (q : ∀ id p, x.pushes id = some p → p.cancelled = true) (L : List Nat) :
    L.foldl (Http3Engine.rejectPush c) x = x := by
  induction L with
  | nil => rfl
  | cons push rest ih => simp only [List.foldl_cons, rejectPush_quiet x q push]; exact ih

/-- The GOAWAY folds over the pushes (`sendGoaway`, `controlFrame`). -/
theorem fold_rejectPush_from (x : Http3Engine.Connection)
    (q : ∀ id p, x.pushes id = some p → p.cancelled = true) (n : Nat) (L : List Nat) :
    L.foldl (fun next push => if n ≤ push then Http3Engine.rejectPush c next push else next) x = x := by
  induction L with
  | nil => rfl
  | cons push rest ih => simp only [List.foldl_cons, rejectPush_quiet x q push, ite_self]; exact ih

end Http3EngineRefines
