import Http3EngineRefines.Critical

/-! # The provider and the application take queued items

Both sides of `prepare_drain` (`CoreStep.drain`, the drain clause of
`Step`): within both queues, and before the control stream of a live
connection exists only the leading commands `StartupOutput` admits (RFC
9114 section 6.2.1; RFC 9000 sections 19.4 and 19.5). The charge after the
drain is the charge of what is left. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-! ## The startup prefix -/

/-- `StartupOutput` on the engine's commands. -/
def startupB : fictionet_engine_http3.Lower → Bool
  | .RequestOpen _ | .DiscardEarly _ _ | .Shutdown _ | .Close _ | .Reset _ _ | .Stop _ _ => true
  | _ => false

theorem startupB_iff (c : Http3Engine.Config) (o : fictionet_engine_http3.Lower) :
    startupB o = true ↔ Http3Engine.StartupOutput (lower c o) := by
  cases o <;> simp [startupB, Http3Engine.StartupOutput, lower]

theorem startup_output_spec (o : fictionet_engine_http3.Lower) :
    fictionet_engine_http3.startup_output o = ok (startupB o) := by
  cases o <;> rfl

theorem startupPrefix_map (c : Http3Engine.Config) (xs : List fictionet_engine_http3.Lower) :
    Http3Engine.startupPrefix (xs.map (lower c)) = (xs.takeWhile startupB).length := by
  induction xs with
  | nil => simp [Http3Engine.startupPrefix]
  | cons x xs ih =>
    by_cases hx : startupB x = true
    · have hs := (startupB_iff c x).mp hx
      simp only [List.map_cons, Http3Engine.startupPrefix, List.takeWhile_cons, hx, ↓reduceIte,
        List.length_cons]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
      omega
    · have hs : ¬ Http3Engine.StartupOutput (lower c x) := fun e => hx ((startupB_iff c x).mpr e)
      simp only [List.map_cons, Http3Engine.startupPrefix, List.takeWhile_cons, hx, Bool.false_eq_true,
        ↓reduceIte, List.length_nil]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]

theorem startup_prefix_loop_spec {N : Usize} (d : fictionet_core.deque.Deque fictionet_engine_http3.Lower N)
    (xs : List fictionet_engine_http3.Lower) (h : DequeProofs.Holds d xs) (count : Usize)
    (hc : count.val = xs.length) :
    ∀ n (k : Usize), k.val + n = count.val →
      ∃ r : Usize, fictionet_engine_http3.startup_prefix_loop d k count = ok r ∧
        r.val = k.val + ((xs.drop k.val).takeWhile startupB).length := by
  intro n
  induction n with
  | zero =>
    intro k hk
    unfold fictionet_engine_http3.startup_prefix_loop
    have : ¬ k < count := by intro h'; have := (UScalar.lt_equiv _ _).mp h'; omega
    refine ⟨count, by simp only [this, ↓reduceIte], ?_⟩
    rw [List.drop_eq_nil_of_le (by omega)]
    simp; omega
  | succ n ih =>
    intro k hk
    unfold fictionet_engine_http3.startup_prefix_loop
    have hlt : k < count := (UScalar.lt_equiv _ _).mpr (by omega)
    have hkl : k.val < xs.length := by omega
    simp only [hlt, ↓reduceIte, queued_spec d xs h k, bind_ok, List.getElem?_eq_getElem hkl,
      startup_output_spec]
    rw [List.drop_eq_getElem_cons hkl, List.takeWhile_cons]
    by_cases hb : startupB xs[k.val] = true
    · simp only [hb, ↓reduceIte, List.length_cons]
      obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      simp only [hk1, bind_ok]
      have hk1v' : k1.val = k.val + 1 := by rw [hk1v]; rfl
      obtain ⟨r, hr, hrv⟩ := ih k1 (by omega)
      refine ⟨r, hr, ?_⟩
      rw [hrv, hk1v']; omega
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, List.length_nil]
      exact ⟨k, rfl, by omega⟩

theorem startup_prefix_spec {N : Usize} (d : fictionet_core.deque.Deque fictionet_engine_http3.Lower N)
    (xs : List fictionet_engine_http3.Lower) (h : DequeProofs.Holds d xs) :
    ∃ r : Usize, fictionet_engine_http3.startup_prefix d = ok r ∧ r.val = (xs.takeWhile startupB).length := by
  unfold fictionet_engine_http3.startup_prefix
  obtain ⟨n, hn, hnv⟩ := DequeProofs.len_spec d xs h
  simp only [hn, bind_ok]
  obtain ⟨r, hr, hrv⟩ := startup_prefix_loop_spec d xs h n hnv n 0#usize (by simp)
  exact ⟨r, hr, by simpa using hrv⟩

/-- The leading commands admit a drain of `l` exactly when `l` is within
the startup prefix. -/
theorem prefix_iff (c : Http3Engine.Config) (xs : List fictionet_engine_http3.Lower) (l : Nat)
    (hl : l ≤ xs.length) :
    l ≤ (xs.takeWhile startupB).length ↔ ∀ out ∈ (xs.map (lower c)).take l, Http3Engine.StartupOutput out := by
  constructor
  · intro hl
    apply Http3Engine.startupPrefix_permitted
    rw [startupPrefix_map]; exact hl
  · intro hall
    induction xs generalizing l with
    | nil => simp at hl; omega
    | cons x xs ih =>
      cases l with
      | zero => simp
      | succ l =>
        simp only [List.map_cons, List.take_succ_cons, List.mem_cons, forall_eq_or_imp] at hall
        have hx : startupB x = true := (startupB_iff c x).mpr hall.1
        simp only [List.takeWhile_cons, hx, ↓reduceIte, List.length_cons]
        have := ih l (by simp at hl; omega) hall.2
        omega

/-! ## Charges after a drain -/

theorem drained_loop_spec (h : Core c s a) (xs : List fictionet_engine_http3.Lower)
    (hxs : DequeProofs.Holds s.lower xs) (l : Usize) (hl : l.val ≤ xs.length) (extra : Nat) :
    ∀ n (k : Usize) (app items owed : U64), k.val + n = l.val →
      app.val = Output.applicationCharge ((xs.drop k.val).map (lower c)) →
      items.val = Output.applicationItems ((xs.drop k.val).map (lower c)) →
      owed.val = Output.mandatoryCharge ((xs.drop k.val).map (lower c)) + extra →
      ∃ app' items' owed' : U64, Http3.drained_loop s.config s.lower l app items owed k = ok (app', items', owed') ∧
        app'.val = Output.applicationCharge ((xs.drop l.val).map (lower c)) ∧
        items'.val = Output.applicationItems ((xs.drop l.val).map (lower c)) ∧
        owed'.val = Output.mandatoryCharge ((xs.drop l.val).map (lower c)) + extra := by
  intro n
  induction n with
  | zero =>
    intro k app items owed hk happ hitems howed
    unfold Http3.drained_loop
    have : ¬ k < l := by intro h'; have := (UScalar.lt_equiv _ _).mp h'; omega
    have hkl : k.val = l.val := by omega
    exact ⟨app, items, owed, by simp only [this, ↓reduceIte], by rw [← hkl]; exact happ,
      by rw [← hkl]; exact hitems, by rw [← hkl]; exact howed⟩
  | succ n ih =>
    intro k app items owed hk happ hitems howed
    unfold Http3.drained_loop
    have hlt : k < l := (UScalar.lt_equiv _ _).mpr (by omega)
    have hkl : k.val < xs.length := by omega
    have hdrop := List.drop_eq_getElem_cons hkl
    rw [hdrop, List.map_cons, app_cons] at happ
    rw [hdrop, List.map_cons, items_cons] at hitems
    rw [hdrop, List.map_cons, man_cons] at howed
    obtain ⟨cw, hcost, hcostv⟩ := lower_charge_spec h.config h.fits.settings xs[k.val]
    simp only [hlt, ↓reduceIte, queued_spec s.lower xs hxs k, bind_ok, List.getElem?_eq_getElem hkl,
      hcost, mandatory_spec c]
    obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have hk1v' : k1.val = k.val + 1 := by rw [hk1v]; rfl
    unfold cost at hcostv
    by_cases hm : Output.Mandatory (lower c xs[k.val]) = true
    · simp only [hm, ↓reduceIte] at happ hitems howed
      obtain ⟨o2, ho2, ho2v⟩ := u64_sub owed cw (by omega)
      simp only [hm, ↓reduceIte, ho2, bind_ok, hk1]
      obtain ⟨x, y, z, e, hx, hy, hz⟩ := ih k1 app items o2 (by omega) (by rw [hk1v']; omega)
        (by rw [hk1v']; omega) (by rw [hk1v', ho2v]; omega)
      exact ⟨x, y, z, by rw [← e]; simp, hx, hy, hz⟩
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at happ hitems howed
      obtain ⟨a2, ha2, ha2v⟩ := u64_sub app cw (by omega)
      obtain ⟨i2, hi2, hi2v⟩ := u64_sub items 1#u64 (by simp; omega)
      simp only [hm, Bool.false_eq_true, ↓reduceIte, ha2, hi2, bind_ok, hk1]
      obtain ⟨x, y, z, e, hx, hy, hz⟩ := ih k1 a2 i2 owed (by omega) (by rw [hk1v', ha2v]; omega)
        (by rw [hk1v', hi2v]; have h1 : (1#u64 : U64).val = 1 := rfl; omega) (by rw [hk1v']; omega)
      exact ⟨x, y, z, by rw [← e]; simp, hx, hy, hz⟩

theorem usize_to_u64 (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := x.hmax
  have : UScalarTy.Usize.numBits ≤ 64 := by
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with e | e <;> simp [e]
  calc x.val < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
    _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) this
    _ = 2 ^ UScalarTy.U64.numBits := rfl

theorem u64_to_usize (x : U64) (n : Usize) (hx : x.val ≤ n.val) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := n.hmax
  calc x.val ≤ n.val := hx
    _ < 2 ^ UScalarTy.Usize.numBits := by scalar_tac

/-- The charge after a drain is the charge of what is left. -/
theorem drained_spec (h : Rel c s a) (xs : List fictionet_engine_http3.Lower)
    (hxs : DequeProofs.Holds s.lower xs) (hxa : a.lower = xs.map (lower c))
    (ys : List fictionet_engine_http3.Upper) (hya : a.upper = ys.map upper)
    (l u : Usize) (hl : l.val ≤ xs.length) (hu : u.val ≤ ys.length) :
    ∃ ch, Http3.drained s l u = ok ch ∧
      ChargeOf ch { a with lower := a.lower.drop l.val, upper := a.upper.drop u.val } := by
  obtain ⟨app, items, owed, hloop, happ, hitems, howed⟩ := drained_loop_spec h.toCore xs hxs l hl
    (Output.deferred a) l.val 0#usize s.charge.application s.charge.application_items s.charge.mandatory
    (by simp) (by simp [h.application, hxa]) (by simp [h.applicationItems, hxa]) (by simp [h.mandatory, hxa])
  have hup : s.charge.upper.val = ys.length := by rw [h.upperCharge, hya, upper_sum]
  have hupi : s.charge.upper_items.val = ys.length := by rw [h.upperItems, hya, List.length_map]
  obtain ⟨z, hz, hzv⟩ := u64_sub s.charge.upper (UScalar.cast .U64 u) (by rw [usize_to_u64]; omega)
  obtain ⟨y, hy, hyv⟩ := u64_sub s.charge.upper_items (UScalar.cast .U64 u) (by rw [usize_to_u64]; omega)
  refine ⟨{ application := app, application_items := items, mandatory := owed, upper := z, upper_items := y },
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Http3.drained
    simp only [hloop, bind_ok, lift, hz, hy]
    rfl
  · simp only [hxa, ← List.map_drop]; exact happ
  · show owed.val = _ + Output.deferred a
    simp only [hxa, ← List.map_drop]; exact howed
  · simp only [hya, ← List.map_drop, upper_sum, List.length_drop]
    rw [hzv, usize_to_u64, hup]
  · exact quiet_of h.toCore (a' := { a with lower := a.lower.drop l.val, upper := a.upper.drop u.val }) rfl rfl
  · simp only [hxa, ← List.map_drop]; exact hitems
  · simp only [hya, List.length_drop, List.length_map]
    rw [hyv, usize_to_u64, hupi]

theorem drain_loop0_spec {N : Usize} (l : Usize) :
    ∀ n (k : Usize) (d : fictionet_core.deque.Deque fictionet_engine_http3.Lower N) xs,
      k.val + n = l.val → n ≤ xs.length → DequeProofs.Holds d xs →
      ∃ d', Http3.drain_loop0 d l k = ok d' ∧ DequeProofs.Holds d' (xs.drop n) := by
  intro n
  induction n with
  | zero =>
    intro k d xs hk _ hd
    unfold Http3.drain_loop0
    have : ¬ k < l := by intro h'; have := (UScalar.lt_equiv _ _).mp h'; omega
    exact ⟨d, by simp only [this, ↓reduceIte], by simpa using hd⟩
  | succ n ih =>
    intro k d xs hk hn hd
    unfold Http3.drain_loop0
    have hlt : k < l := (UScalar.lt_equiv _ _).mpr (by omega)
    obtain ⟨d1, hp, hd1⟩ := DequeProofs.pop_front_spec d xs hd
    obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have hk1v' : k1.val = k.val + 1 := by rw [hk1v]; rfl
    simp only [hlt, ↓reduceIte, hp, bind_ok, hk1]
    obtain ⟨d', h', hd'⟩ := ih k1 d1 xs.tail (by omega) (by simp; omega) hd1
    exact ⟨d', h', by rwa [List.drop_tail] at hd'⟩

theorem drain_loop1_spec {N : Usize} (l : Usize) :
    ∀ n (k : Usize) (d : fictionet_core.deque.Deque fictionet_engine_http3.Upper N) xs,
      k.val + n = l.val → n ≤ xs.length → DequeProofs.Holds d xs →
      ∃ d', Http3.drain_loop1 d l k = ok d' ∧ DequeProofs.Holds d' (xs.drop n) := by
  intro n
  induction n with
  | zero =>
    intro k d xs hk _ hd
    unfold Http3.drain_loop1
    have : ¬ k < l := by intro h'; have := (UScalar.lt_equiv _ _).mp h'; omega
    exact ⟨d, by simp only [this, ↓reduceIte], by simpa using hd⟩
  | succ n ih =>
    intro k d xs hk hn hd
    unfold Http3.drain_loop1
    have hlt : k < l := (UScalar.lt_equiv _ _).mpr (by omega)
    obtain ⟨d1, hp, hd1⟩ := DequeProofs.pop_front_spec d xs hd
    obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have hk1v' : k1.val = k.val + 1 := by rw [hk1v]; rfl
    simp only [hlt, ↓reduceIte, hp, bind_ok, hk1]
    obtain ⟨d', h', hd'⟩ := ih k1 d1 xs.tail (by omega) (by simp; omega) hd1
    exact ⟨d', h', by rwa [List.drop_tail] at hd'⟩

/-- The commit of a drain. -/
theorem drain_commit (h : Rel c s a) (xs : List fictionet_engine_http3.Lower)
    (hxs : DequeProofs.Holds s.lower xs) (hxa : a.lower = xs.map (lower c))
    (ys : List fictionet_engine_http3.Upper) (hys : DequeProofs.Holds s.upper ys) (hya : a.upper = ys.map upper)
    (l u : Usize) (hl : l.val ≤ xs.length) (hu : u.val ≤ ys.length) (ch : fictionet_engine_http3.Charge)
    (hch : Http3.drained s l u = ok ch)
    (charge : ChargeOf ch { a with lower := a.lower.drop l.val, upper := a.upper.drop u.val }) :
    ∃ s', Http3.commit s (.Drain l u) = ok s' ∧ s'.config = s.config ∧
      Core c s' { a with lower := a.lower.drop l.val, upper := a.upper.drop u.val } := by
  obtain ⟨d, hd, hdh⟩ := drain_loop0_spec l l.val 0#usize s.lower xs (by simp) hl hxs
  obtain ⟨e, he, heh⟩ := drain_loop1_spec u u.val 0#usize s.upper ys (by simp) hu hys
  obtain ⟨cA, cM, cU, _, cAI, cUI⟩ := charge
  refine ⟨{ s with lower := d, upper := e, charge := ch }, ?_, rfl, { h.toCore with
    lowerHeld := ⟨xs.drop l.val, hdh, by simp [hxa, List.map_drop]⟩
    application := cA
    applicationItems := cAI
    upperItems := cUI
    mandatory := cM
    upperHeld := ⟨ys.drop u.val, heh, by simp [hya, List.map_drop]⟩
    upperCharge := cU
    unfilled := by unfilled_of h.unfilled
    barriers := fun hr out hout => h.barriers hr out (List.mem_of_mem_drop hout) }⟩
  simp only [Http3.commit, Http3.drain, hch, hd, he, bind_ok]

/-- Without the drain's conditions the spec has no step for it. -/
theorem drain_no_step (l u : Nat)
    (bad : ¬ (l ≤ a.lower.length ∧ u ≤ a.upper.length ∧
      (a.closed = false → a.localControl = none → ∀ out ∈ a.lower.take l, Http3Engine.StartupOutput out))) :
    ¬ ∃ a', Http3Engine.Step c a (.drain l u) a' := by
  rintro ⟨a', step⟩
  rcases step with ⟨hcl, _, mid, _, result, _, _⟩ | ⟨l', u', he, hl, hu, hs, _⟩
  · have core : ∃ x, Http3Engine.CoreStep c a (.drain l u) x := by
      cases result with
      | core _ v => exact ⟨_, v⟩
      | escalate _ _ _ v => exact ⟨_, v⟩
      | errorResponse _ _ _ _ _ _ _ v => exact ⟨_, v⟩
      | finalInsteadOfContinue _ _ _ _ _ _ _ v => exact ⟨_, v⟩
      | otherOversizedStatus _ _ _ _ _ _ _ v => exact ⟨_, v⟩
      | cancelAfterReset _ _ _ input => cases input
    obtain ⟨x, v⟩ := core
    cases v with
    | drain _ _ lb ub st => exact bad ⟨lb, ub, fun _ hn => st hn⟩
  · cases he
    exact bad ⟨hl, hu, hs⟩

/-- Both sides of `prepare_drain`. -/
theorem drain_prepared (h : Rel c s a) (l u : U64) :
    ∃ o, Http3.prepare_drain s l u = ok o ∧ Prepared c s a (.drain l.val u.val) o := by
  obtain ⟨xs, hxs, hxa⟩ := h.lowerHeld
  obtain ⟨ys, hys, hya⟩ := h.upperHeld
  obtain ⟨nl, hnl, hnlv⟩ := DequeProofs.len_spec s.lower xs hxs
  obtain ⟨nu, hnu, hnuv⟩ := DequeProofs.len_spec s.upper ys hys
  have hla : a.lower.length = xs.length := by rw [hxa, List.length_map]
  have hua : a.upper.length = ys.length := by rw [hya, List.length_map]
  unfold Http3.prepare_drain
  simp only [hnl, hnu, bind_ok, lift, holds_some_spec]
  by_cases hb : l.val ≤ xs.length ∧ u.val ≤ ys.length
  · have hc : ((l ≤ UScalar.cast .U64 nl) && (u ≤ UScalar.cast .U64 nu)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, u64_le, usize_to_u64, hnlv, hnuv]; exact hb
    simp only [hc, ↓reduceIte]
    set l1 : Usize := UScalar.cast .Usize l with hl1
    set u1 : Usize := UScalar.cast .Usize u with hu1
    have hl1v : l1.val = l.val := u64_to_usize l nl (by omega)
    have hu1v : u1.val = u.val := u64_to_usize u nu (by omega)
    obtain ⟨ch, hch, charge⟩ := drained_spec h xs hxs hxa ys hya l1 u1 (by omega) (by omega)
    rw [hl1v, hu1v] at charge
    have taken : ∀ (started : a.closed = false → a.localControl = none →
        ∀ out ∈ a.lower.take l.val, Http3Engine.StartupOutput out),
        Prepared c s a (.drain l.val u.val) (some (.Drain l1 u1, ch)) := by
      intro started
      refine ⟨_, Or.inr ⟨l.val, u.val, rfl, by omega, by omega, started, rfl⟩, charge, fun w => ?_⟩
      obtain ⟨s', hs', hc', hr⟩ := drain_commit h xs hxs hxa ys hys hya l1 u1 (by omega) (by omega) ch hch
        (by rw [hl1v, hu1v]; exact charge)
      rw [hl1v, hu1v] at hr
      exact ⟨s', hs', hc', ⟨hr, by rw [hc']; exact (within_iff charge).mp w⟩⟩
    by_cases hstart : (decide ¬s.closed = true && decide ¬s.local_control.isSome = true) = true
    · simp only [hstart, ↓reduceIte]
      have hlive : a.closed = false := by
        rw [h.closed]; simp only [Bool.and_eq_true, decide_eq_true_eq] at hstart; simpa using hstart.1
      have hnone : a.localControl = none := by
        rw [h.localControl]; simp only [Bool.and_eq_true, decide_eq_true_eq] at hstart
        cases hx : s.local_control <;> simp_all
      obtain ⟨p, hp, hpv⟩ := startup_prefix_spec s.lower xs hxs
      simp only [hp, bind_ok]
      by_cases hlt : p < l1
      · simp only [hlt, ↓reduceIte]
        refine ⟨none, rfl, (drain_no_step l.val u.val fun ⟨_, _, st⟩ => ?_)⟩
        have := (prefix_iff c xs l.val hb.1).mpr (by rw [← hxa]; exact st hlive hnone)
        have := (UScalar.lt_equiv _ _).mp hlt
        omega
      · simp only [hlt, ↓reduceIte, hch, bind_ok]
        refine ⟨_, rfl, taken fun _ _ => ?_⟩
        have hle : l.val ≤ (xs.takeWhile startupB).length := by
          have := (UScalar.lt_equiv p l1).not.mp hlt; omega
        rw [hxa]; exact (prefix_iff c xs l.val hb.1).mp hle
    · simp only [hstart, Bool.false_eq_true, ↓reduceIte, hch, bind_ok]
      refine ⟨_, rfl, taken fun hlive hnone => ?_⟩
      exfalso; apply hstart
      have e1 : s.closed = false := by rw [← h.closed]; exact hlive
      have e2 : s.local_control = none := by
        have hl := h.localControl; rw [hnone] at hl
        cases hx : s.local_control with
        | none => rfl
        | some v => rw [hx] at hl; simp at hl
      simp [e1, e2]
  · have hc : ((l ≤ UScalar.cast .U64 nl) && (u ≤ UScalar.cast .U64 nu)) = false := by
      rw [Bool.eq_false_iff]; intro hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, u64_le, usize_to_u64, hnlv, hnuv] at hc
      exact hb hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact ⟨none, rfl, (drain_no_step l.val u.val fun ⟨b1, b2, _⟩ => hb ⟨by omega, by omega⟩)⟩

end Http3EngineRefines
