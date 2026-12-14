import TcpProtoSpec.Endpoint.LossDetection

namespace TcpProtoSpec

variable {Message : Type}

/-! ## RFC 9293 §3.8.3: R1 and R2 -/

/- RFC 9293 §3.8.3, verbatim:

  (a)  There are two thresholds R1 and R2 measuring the amount of
       retransmission that has occurred for the same segment.  R1 and
       R2 might be measured in time units or as a count of
       retransmissions (with the current RTO and corresponding backoffs
       as a conversion factor, if needed).
-/

/-- Transmissions of position `y` since it last became outstanding, and the
time of the first of them. -/
def transmissions (a : Agreed) (tr : List (Entry Message)) (y : UInt32) : Nat × Option Nat :=
  (prefixes tr).foldl (fun acc pe =>
    let q := proj pe.1
    match pe.2 with
    | .sent x _ =>
      if streamSend a q x.seg && occupies x.seg y then (acc.1 + 1, acc.2.or (some x.t)) else acc
    | _ => if outstanding (sndState a (proj (pe.1 ++ [pe.2]))) y then acc else (0, none)) (0, none)

/-- Time when the sender's unacknowledged window last stalled with position `y`
outstanding (RFC 9293 §3.8.3, §3.8.6.1 MUST-37, §3.9.1.1 / §3.10.8): set on
the first stream transmission when `y` becomes outstanding, reset to the ACK's
arrival time whenever a processed ACK advances `SND.UNA` or answers a
zero-window probe while `y` remains outstanding, and cleared when `y` stops
being outstanding. -/
def stalledSince (a : Agreed) (tr : List (Entry Message)) (y : UInt32) : Option Nat :=
  (prefixes tr).foldl (fun acc pe =>
    let q := proj pe.1
    let qAfter := proj (pe.1 ++ [pe.2])
    let stBefore := sndState a q
    let stAfter := sndState a qAfter
    match pe.2 with
    | .sent x _ =>
      if streamSend a q x.seg && occupies x.seg y then acc.or (some x.t) else acc
    | .received r _ =>
      let zeroNow :=
        zeroWindowRegime a q ||
        zeroWindowRegime a qAfter
      if !outstanding stAfter y then none
      else if stBefore.una != stAfter.una || (r.seg.header.flags.ack && r.d.action == .process && zeroNow) then
        some r.t
      else acc
    | _ => if outstanding stAfter y then acc else none) none

theorem stalledSince_append_singleton {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M) (y : UInt32) :
    stalledSince a (tr ++ [e]) y =
      match e with
      | .sent x _ =>
        if streamSend a (proj tr) x.seg && occupies x.seg y
        then (stalledSince a tr y).or (some x.t) else stalledSince a tr y
      | .received r _ =>
        let zeroNow :=
          zeroWindowRegime a (proj tr) ||
          zeroWindowRegime a (proj (tr ++ [e]))
        if !outstanding (sndState a (proj (tr ++ [e]))) y then none
        else if (sndState a (proj tr)).una != (sndState a (proj (tr ++ [e]))).una ||
            (r.seg.header.flags.ack && r.d.action == .process && zeroNow) then some r.t
        else stalledSince a tr y
      | _ => if outstanding (sndState a (proj (tr ++ [e]))) y then stalledSince a tr y else none := by
  unfold stalledSince
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem acksNew_false_of_duplicate {a : Agreed} {p : List Event} {x : Rx}
    (duplicate : isDuplicateAck a p x = true) : acksNew a p x = false := by
  simp only [isDuplicateAck, Bool.and_eq_true, beq_iff_eq] at duplicate
  have ack := duplicate.1.2
  let u := (sndState a p).una
  have same : lt32 u u = false := by
    unfold lt32 SerialArithmetic.classify
    by_cases valid : SerialArithmetic.Valid SerialArithmetic.tcpBits u.toNat <;> simp [valid]
  have aux : ∀ (l r : List Event), withPrefixAux r l = prefixesAux r l := by
    intro l
    induction l with
    | nil => intro r; rfl
    | cons e tail ih => intro r; simp [withPrefixAux, prefixesAux, ih]
  have hp : withPrefix (p ++ [.received x]) = withPrefix p ++ [(p, .received x)] := by
    simpa only [withPrefix, aux, prefixes] using prefixes_append_singleton p (.received x)
  have step : sndState a (p ++ [.received x]) = sndStep a (sndState a p) (p, .received x) := by
    unfold sndState
    rw [hp, List.foldl_append]
    rfl
  unfold acksNew
  rw [step]
  change lt32 u (sndStep a (sndState a p) (p, .received x)).una = false
  simp only [sndStep]
  split
  · simp [ack, ← show u = (sndState a p).una from rfl, same]
  · split <;> exact same

theorem dupAcks_snoc_received (a : Agreed) (tr : List (Entry Message)) (x : Rx) (m : RecvMore) :
    dupAcks a (tr ++ [.received x m]) =
      if acksNew a (proj tr) x then 0
      else if isDuplicateAck a (proj tr) x then dupAcks a tr + 1 else dupAcks a tr := by
  unfold dupAcks
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem dupAcks_take_lastTrigger (a : Agreed) {tr : List (Entry Message)}
    {j : Nat} {e : Entry Message} (trigger : lastTrigger tr = some (j, e)) :
    dupAcks a tr = dupAcks a (tr.take (j + 1)) := by
  induction tr using List.reverseRecOn with
  | nil => simp [lastTrigger] at trigger
  | append_singleton pre last ih =>
    cases react : last.isReaction with
    | true =>
      have ht : lastTrigger pre = some (j, e) := by
        rwa [lastTrigger_snoc_reaction _ _ react] at trigger
      have hlt := (List.getElem?_eq_some_iff.mp (lastTrigger_getElem? ht)).1
      rw [List.take_append_of_le_length (by omega), ← ih ht]
      unfold dupAcks
      rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases last <;> simp_all [Entry.isReaction]
    | false =>
      have ht : lastTrigger (pre ++ [last]) = some (pre.length, last) := by
        simpa using lastTrigger_of_getLast (List.getLast?_concat (l := pre) (a := last)) react
      rw [ht] at trigger
      have heq := (Prod.mk.inj (Option.some.inj trigger)).1
      subst j
      rw [List.take_of_length_le (by simp)]

private theorem dupAcks_three_of_entry (a : Agreed) {tr : List (Entry Message)}
    {j : Nat} {x : Rx} {m : RecvMore} (trigger : lastTrigger tr = some (j, .received x m))
    (eligible : entersFastRecovery a (tr.take j) x = true) : dupAcks a tr = 3 := by
  have hget := lastTrigger_getElem? trigger
  simp only [entersFastRecovery, Bool.and_eq_true, decide_eq_true_eq] at eligible
  have dupe := eligible.1.1.1
  rw [dupAcks_take_lastTrigger a trigger, List.take_add_one, hget]
  change dupAcks a ((tr.take j) ++ [.received x m]) = 3
  rw [dupAcks_snoc_received]
  simp [acksNew_false_of_duplicate dupe, dupe, eligible.1.1.2]

/-- The congestion record that starts recovery answers the third duplicate ACK. -/
theorem dupAcks_three_of_fastRetransmitRecord (a : Agreed) {tr : List (Entry Message)}
    (cause : fastRetransmitRecord a tr = true) : dupAcks a tr = 3 := by
  unfold fastRetransmitRecord at cause
  split at cause
  · exact dupAcks_three_of_entry a ‹_› cause
  · rename_i j t y trigger
    have hget := lastTrigger_getElem? trigger
    rw [dupAcks_take_lastTrigger a trigger, List.take_add_one, hget]
    change dupAcks a ((tr.take j) ++ [.lossDetected t y]) = 3
    have hkeep : dupAcks a ((tr.take j) ++ [.lossDetected t y]) = dupAcks a (tr.take j) := by
      unfold dupAcks
      rw [prefixes_append_singleton, List.foldl_append]
      rfl
    rw [hkeep]
    unfold fastRetransmitLoss at cause
    split at cause
    · exact dupAcks_three_of_entry a ‹_› (by simpa only [Bool.and_eq_true] using (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp cause).1).1)
    · cases cause
  · cases cause

private theorem transmissions_time_mem (a : Agreed) (tr : List (Entry Message)) (y : UInt32)
    (t : Nat) (h : (transmissions a tr y).2 = some t) :
    ∃ i < tr.length, (tr[i]?).map Entry.time = some t := by
  induction tr using List.reverseRecOn with
  | nil => simp [transmissions, prefixes, prefixesAux] at h
  | append_singleton init e ih =>
    unfold transmissions at h
    rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    change (match e with
      | .sent x _ =>
        if streamSend a (proj init) x.seg && occupies x.seg y
        then ((transmissions a init y).1 + 1, (transmissions a init y).2.or (some x.t))
        else transmissions a init y
      | _ => if outstanding (sndState a (proj (init ++ [e]))) y then transmissions a init y else (0, none)).2 = some t at h
    cases e with
    | sent x m =>
      dsimp only at h
      split at h
      · cases hcur : (transmissions a init y).2 with
        | none =>
          rw [hcur] at h
          simp only [Option.or_some] at h
          cases h
          refine ⟨init.length, by simp, ?_⟩
          simp [Entry.time]
        | some t0 =>
          rw [hcur] at h
          simp only [Option.some_or] at h
          cases h
          obtain ⟨i, hi, him⟩ := ih hcur
          refine ⟨i, by simp; omega, ?_⟩
          rw [List.getElem?_append_left hi]
          exact him
      · obtain ⟨i, hi, him⟩ := ih h
        refine ⟨i, by simp; omega, ?_⟩
        rw [List.getElem?_append_left hi]
        exact him
    | _ =>
      dsimp only at h
      split at h
      · obtain ⟨i, hi, him⟩ := ih h
        refine ⟨i, by simp; omega, ?_⟩
        rw [List.getElem?_append_left hi]
        exact him
      · cases h

/-- Whenever `SND.UNA` does not advance and no zero-window probe ACK arrives
while `y` remains outstanding, `stalledSince` coincides with
`(transmissions a tr y).2`. -/
theorem stalledSince_eq_transmissions_of_no_una_advance (a : Agreed)
    (tr : List (Entry Message)) (y : UInt32)
    (hno : ∀ i r m, tr[i]? = some (.received r m) →
      outstanding (sndState a (proj (tr.take (i + 1)))) y = true →
      (sndState a (proj (tr.take i))).una = (sndState a (proj (tr.take (i + 1)))).una ∧
      (r.seg.header.flags.ack = true → r.d.action = .process →
        zeroWindowRegime a (proj (tr.take i)) = false ∧
        zeroWindowRegime a (proj (tr.take (i + 1))) = false)) :
    stalledSince a tr y = (transmissions a tr y).2 := by
  induction tr using List.reverseRecOn with
  | nil => rfl
  | append_singleton init e ih =>
    have hno_init : ∀ i r m, init[i]? = some (.received r m) →
        outstanding (sndState a (proj (init.take (i + 1)))) y = true →
        (sndState a (proj (init.take i))).una = (sndState a (proj (init.take (i + 1)))).una ∧
        (r.seg.header.flags.ack = true → r.d.action = .process →
          zeroWindowRegime a (proj (init.take i)) = false ∧
          zeroWindowRegime a (proj (init.take (i + 1))) = false) := by
      intro i r m hi hout
      have hlt : i < init.length := (List.getElem?_eq_some_iff.1 hi).1
      have hti : (init ++ [e]).take i = init.take i := by
        rw [List.take_append_of_le_length (by omega)]
      have hti1 : (init ++ [e]).take (i + 1) = init.take (i + 1) := by
        rw [List.take_append_of_le_length (by omega)]
      have hget : (init ++ [e])[i]? = some (.received r m) := by
        rw [List.getElem?_append_left hlt]; exact hi
      have h := hno i r m hget (by rw [hti1]; exact hout)
      rwa [hti, hti1] at h
    have hprev := ih hno_init
    have hstep_s : stalledSince a (init ++ [e]) y =
        match e with
        | .sent x _ =>
          if streamSend a (proj init) x.seg && occupies x.seg y
          then (stalledSince a init y).or (some x.t) else stalledSince a init y
        | .received r _ =>
          let zeroNow :=
            zeroWindowRegime a (proj init) ||
            zeroWindowRegime a (proj (init ++ [e]))
          if !outstanding (sndState a (proj (init ++ [e]))) y then none
          else if (sndState a (proj init)).una != (sndState a (proj (init ++ [e]))).una ||
              (r.seg.header.flags.ack && r.d.action == .process && zeroNow) then some r.t
          else stalledSince a init y
        | _ => if outstanding (sndState a (proj (init ++ [e]))) y then stalledSince a init y else none := by
      unfold stalledSince
      rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases e <;> rfl
    have hstep_t : (transmissions a (init ++ [e]) y).2 =
        (match e with
        | .sent x _ =>
          if streamSend a (proj init) x.seg && occupies x.seg y
          then ((transmissions a init y).1 + 1, (transmissions a init y).2.or (some x.t))
          else transmissions a init y
        | _ => if outstanding (sndState a (proj (init ++ [e]))) y then transmissions a init y else (0, none)).2 := by
      unfold transmissions
      rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hstep_s, hstep_t]
    cases e with
    | sent x m =>
      dsimp only
      split <;> simp [hprev]
    | received r m =>
      dsimp only
      cases hout : outstanding (sndState a (proj (init ++ [.received r m]))) y
      · simp
      · have hget : (init ++ [Entry.received r m])[init.length]? = some (Entry.received r m) := by simp
        have ht1 : (init ++ [Entry.received r m]).take init.length = init := by
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        have ht2 : (init ++ [Entry.received r m]).take (init.length + 1) = init ++ [Entry.received r m] := by
          have : (init ++ [Entry.received r m]).length = init.length + 1 := by simp
          rw [← this, List.take_length]
        obtain ⟨heq, hz⟩ := hno init.length r m hget (by rw [ht2]; exact hout)
        rw [ht1, ht2] at heq hz
        have hcond : (r.seg.header.flags.ack && (r.d.action == .process) &&
            (zeroWindowRegime a (proj init) ||
             zeroWindowRegime a (proj (init ++ [.received r m])))) = false := by
          cases hack : r.seg.header.flags.ack <;> cases hact : r.d.action <;> try rfl
          obtain ⟨hz1, hz2⟩ := hz hack hact
          simp [hz1, hz2]
        simp [heq, hcond, hprev]
    | _ =>
      dsimp only
      split <;> simp [hprev]

/-- Under monotonic entry times (`EntryTimesOk tr`), whenever every received
segment that leaves `y` outstanding follows a transmission of `y`,
`stalledSince` is never earlier than the first transmission time
`(transmissions a tr y).2`. -/
theorem transmissions_le_stalledSince (a : Agreed) (tr : List (Entry Message)) (y : UInt32)
    (htimes : EntryTimesOk tr)
    (hsent : ∀ i r m, tr[i]? = some (.received r m) →
      outstanding (sndState a (proj (tr.take (i + 1)))) y = true →
      (transmissions a (tr.take i) y).2.isSome = true) :
    ((stalledSince a tr y).isSome = true → (transmissions a tr y).2.isSome = true) ∧
    ∀ t1 t2, (transmissions a tr y).2 = some t1 → stalledSince a tr y = some t2 → t1 ≤ t2 := by
  induction tr using List.reverseRecOn with
  | nil => simp [transmissions, stalledSince, prefixes, prefixesAux]
  | append_singleton init e ih =>
    have htimes_init : EntryTimesOk init := by
      intro i j hij x1 x2 hx1 hx2
      have hi : i < init.length := (List.getElem?_eq_some_iff.1 hx1).1
      have hj : j < init.length := (List.getElem?_eq_some_iff.1 hx2).1
      exact htimes i j hij x1 x2 (by rw [List.getElem?_append_left hi]; exact hx1)
        (by rw [List.getElem?_append_left hj]; exact hx2)
    have hsent_init : ∀ i r m, init[i]? = some (.received r m) →
        outstanding (sndState a (proj (init.take (i + 1)))) y = true →
        (transmissions a (init.take i) y).2.isSome = true := by
      intro i r m hi hout
      have hlt : i < init.length := (List.getElem?_eq_some_iff.1 hi).1
      have hti : (init ++ [e]).take i = init.take i := by
        rw [List.take_append_of_le_length (by omega)]
      have hti1 : (init ++ [e]).take (i + 1) = init.take (i + 1) := by
        rw [List.take_append_of_le_length (by omega)]
      have hget : (init ++ [e])[i]? = some (.received r m) := by
        rw [List.getElem?_append_left hlt]; exact hi
      have h := hsent i r m hget (by rw [hti1]; exact hout)
      rwa [hti] at h
    obtain ⟨hdom, hle⟩ := ih htimes_init hsent_init
    have hstep_s : stalledSince a (init ++ [e]) y =
        match e with
        | .sent x _ =>
          if streamSend a (proj init) x.seg && occupies x.seg y
          then (stalledSince a init y).or (some x.t) else stalledSince a init y
        | .received r _ =>
          let zeroNow :=
            zeroWindowRegime a (proj init) ||
            zeroWindowRegime a (proj (init ++ [e]))
          if !outstanding (sndState a (proj (init ++ [e]))) y then none
          else if (sndState a (proj init)).una != (sndState a (proj (init ++ [e]))).una ||
              (r.seg.header.flags.ack && r.d.action == .process && zeroNow) then some r.t
          else stalledSince a init y
        | _ => if outstanding (sndState a (proj (init ++ [e]))) y then stalledSince a init y else none := by
      unfold stalledSince
      rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases e <;> rfl
    have hstep_t : (transmissions a (init ++ [e]) y).2 =
        (match e with
        | .sent x _ =>
          if streamSend a (proj init) x.seg && occupies x.seg y
          then ((transmissions a init y).1 + 1, (transmissions a init y).2.or (some x.t))
          else transmissions a init y
        | _ => if outstanding (sndState a (proj (init ++ [e]))) y then transmissions a init y else (0, none)).2 := by
      unfold transmissions
      rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hstep_s, hstep_t]
    cases e with
    | sent x m =>
      dsimp only
      split
      · constructor
        · intro _; cases (transmissions a init y).2 <;> simp
        · intro t1 t2 ht1 ht2
          cases hct : (transmissions a init y).2 with
          | none =>
            have hcs : stalledSince a init y = none := by
              cases hcs' : stalledSince a init y with
              | none => rfl
              | some _ =>
                have := hdom (by simp [hcs'])
                simp [hct] at this
            rw [hct] at ht1; rw [hcs] at ht2
            simp only [Option.or_some] at ht1 ht2
            cases ht1; cases ht2; exact Nat.le_refl _
          | some t0 =>
            rw [hct] at ht1; simp only [Option.some_or] at ht1; cases ht1
            cases hcs : stalledSince a init y with
            | none =>
              rw [hcs] at ht2; simp only [Option.or_some] at ht2; cases ht2
              obtain ⟨i, hi, him⟩ := transmissions_time_mem a init y t1 hct
              obtain ⟨ei, hei, hte⟩ : ∃ ei, init[i]? = some ei ∧ ei.time = t1 := by
                cases hgi : init[i]? with
                | none => rw [hgi] at him; cases him
                | some ei => rw [hgi] at him; simp at him; exact ⟨ei, rfl, him⟩
              have hle_e := htimes i init.length hi ei (Entry.sent x m)
                (by rw [List.getElem?_append_left hi]; exact hei) (by simp)
              rw [← hte]
              exact hle_e
            | some ts =>
              rw [hcs] at ht2; simp only [Option.some_or] at ht2; cases ht2
              exact hle t1 t2 hct hcs
      · exact ⟨hdom, hle⟩
    | received r m =>
      dsimp only
      cases hout : outstanding (sndState a (proj (init ++ [.received r m]))) y
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hcond : ((sndState a (proj init)).una != (sndState a (proj (init ++ [.received r m]))).una ||
            r.seg.header.flags.ack && (r.d.action == .process) &&
              (zeroWindowRegime a (proj init) ||
               zeroWindowRegime a (proj (init ++ [.received r m])))) = true
        · simp only [hcond, ↓reduceIte]
          constructor
          · intro _
            have hget : (init ++ [Entry.received r m])[init.length]? = some (Entry.received r m) := by simp
            have ht1 : (init ++ [Entry.received r m]).take init.length = init := by
              rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
            have ht2 : (init ++ [Entry.received r m]).take (init.length + 1) = init ++ [Entry.received r m] := by
              have : (init ++ [Entry.received r m]).length = init.length + 1 := by simp
              rw [← this, List.take_length]
            have h := hsent init.length r m hget (by rw [ht2]; exact hout)
            rwa [ht1] at h
          · intro t1 t2 ht1 ht2
            cases ht2
            obtain ⟨i, hi, him⟩ := transmissions_time_mem a init y t1 ht1
            obtain ⟨ei, hei, hte⟩ : ∃ ei, init[i]? = some ei ∧ ei.time = t1 := by
              cases hgi : init[i]? with
              | none => rw [hgi] at him; cases him
              | some ei => rw [hgi] at him; simp at him; exact ⟨ei, rfl, him⟩
            have hle_e := htimes i init.length hi ei (Entry.received r m)
              (by rw [List.getElem?_append_left hi]; exact hei) (by simp)
            rw [← hte]
            exact hle_e
        · simp only [hcond]
          exact ⟨hdom, hle⟩
    | _ =>
      dsimp only
      split
      · exact ⟨hdom, hle⟩
      · simp

end TcpProtoSpec
