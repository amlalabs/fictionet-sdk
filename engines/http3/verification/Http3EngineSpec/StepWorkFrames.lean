import Http3EngineSpec.StepWork

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

noncomputable section

/-!
Counted frame and field-section transitions (RFC 9114 sections 4.1, 4.6,
5.2, 7.2; RFC 9204 sections 2.1.2, 2.2.1, 4.5). Proposition-valued checks
are charged the cost of an explicit decision procedure proven to decide
them: the blocked-stream limit by one scan of the live rows
(`blocked_scan_decides`), duplicate setting identifiers by one pass with a
seen list (`nodupScan_value`), which costs every comparison it makes
(`scanComparisons_le`, `nodupScan_exact`): quadratic in the parameters of
the one SETTINGS frame, and only when the receiver uses the optional
duplicate check of RFC 9114 section 7.2.4.1.
-/

namespace Http3Engine.Work

open Http3Engine.Refinement (pendingRequired)

/-- Close an arithmetic work goal after unfolding the counted primitives. -/
macro "work_close" : tactic =>
  `(tactic| first
    | omega
    | (simp only [emitW, putStreamW, putPushW, connectionErrorW_work, List.length_append,
        List.length_cons, List.length_nil] at *; omega)
    | (simp only [emitW, putStreamW, putPushW, connectionErrorW_work, List.length_append,
        List.length_cons, List.length_nil] at *; split_ifs <;> simp_all <;> omega)
    | (simp_all [emitW, putStreamW, putPushW, connectionErrorW_work]; omega)
    | simp_all [emitW, putStreamW, putPushW, connectionErrorW_work])

/-! ## Decision procedures -/

/-- One pass with a seen set held as a list: each identifier is looked up
in the identifiers before it (`memW`, one comparison per element visited),
then added. The `k`-th lookup of distinct identifiers walks `k` elements, so
the pass is quadratic in the number of identifiers (`nodupScan_exact`). -/
def nodupScan : List Nat → List Nat → Bool × Nat
  | [], _ => (true, 1)
  | x :: xs, seen =>
    let m := memW x seen
    if m.1 then (false, m.2 + 1)
    else let rest := nodupScan xs (x :: seen); (rest.1, m.2 + rest.2 + 1)

theorem nodupScan_value (ids seen : List Nat) :
    (nodupScan ids seen).1 = decide (ids.Nodup ∧ ∀ x ∈ ids, x ∉ seen) := by
  induction ids generalizing seen with
  | nil => simp [nodupScan]
  | cons x xs ih =>
    simp only [nodupScan, memW_value]
    split
    · rename_i hit
      simp only [decide_eq_true_eq] at hit
      simp [hit]
    · rename_i fresh
      simp only [decide_eq_true_eq] at fresh
      simp only [ih, List.nodup_cons, List.mem_cons, forall_eq_or_imp, not_or]
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨distinct, unseen⟩
        exact ⟨⟨fun member => (unseen x member).1 rfl, distinct⟩, fresh, fun y member => (unseen y member).2⟩
      · rintro ⟨⟨absent, distinct⟩, _, unseen⟩
        exact ⟨distinct, fun y member => ⟨fun same => absent (same ▸ member), unseen y member⟩⟩

theorem nodupScan_work (ids seen : List Nat) :
    (nodupScan ids seen).2 ≤ ids.length * (ids.length + seen.length + 1) + 1 := by
  induction ids generalizing seen with
  | nil => simp [nodupScan]
  | cons x xs ih =>
    have lookup := memW_work x seen
    have tail := ih (x :: seen)
    simp only [List.length_cons] at tail
    simp only [nodupScan, List.length_cons]
    have grow : (xs.length + 1) * (xs.length + 1 + seen.length + 1) + 1 =
        xs.length * (xs.length + (seen.length + 1) + 1) + xs.length + seen.length + 3 := by
      ring
    split
    · omega
    · simp only; omega

/-- The cost of the pass on distinct identifiers none of which is already
seen, exactly: the `k`-th identifier (from 0) walks the `seen.length + k`
earlier ones and the end, and the pass adds one per identifier and one at
the end. Twice the cost is `n * (n + 2 * seen.length + 3) + 2`. -/
theorem nodupScan_exact (ids seen : List Nat) (distinct : ids.Nodup) (unseen : ∀ x ∈ ids, x ∉ seen) :
    2 * (nodupScan ids seen).2 = ids.length * (ids.length + 2 * seen.length + 3) + 2 := by
  induction ids generalizing seen with
  | nil => simp [nodupScan]
  | cons x xs ih =>
    rw [List.nodup_cons] at distinct
    have absent : x ∉ seen := unseen x (by simp)
    have tail := ih (x :: seen) distinct.2 (by
      intro y member same
      simp only [List.mem_cons] at same
      rcases same with rfl | old
      · exact distinct.1 member
      · exact unseen y (by simp [member]) old)
    simp only [List.length_cons] at tail
    simp only [nodupScan, memW_value, decide_eq_true_eq, absent, ↓reduceIte, memW_absent x seen absent,
      List.length_cons]
    have expand : (xs.length + 1) * (xs.length + 1 + 2 * seen.length + 3) =
        xs.length * (xs.length + 2 * (seen.length + 1) + 3) + 2 * seen.length + 4 := by
      ring
    omega

/-- The comparisons a duplicate check performs with `List.elem` on the
same seen list: the counted pass charges every one of them. -/
def scanComparisons : List Nat → List Nat → Nat
  | [], _ => 0
  | x :: xs, seen => elemComparisons x seen + if x ∈ seen then 0 else scanComparisons xs (x :: seen)

theorem scanComparisons_le (ids seen : List Nat) : scanComparisons ids seen ≤ (nodupScan ids seen).2 := by
  induction ids generalizing seen with
  | nil => simp [scanComparisons]
  | cons x xs ih =>
    have lookup := elemComparisons_le_memW x seen
    have tail := ih (x :: seen)
    simp only [scanComparisons, nodupScan, memW_value, decide_eq_true_eq]
    split_ifs <;> simp only <;> omega

theorem nodupScan_decides (ids : List Nat) :
    (nodupScan ids []).1 = decide ids.Nodup := by
  rw [nodupScan_value]
  simp

def pendingLength (s : Connection) (id : Nat) : Nat := ((s.streams id).map fun r => r.pending.length).getD 0

def blockedRow (s : Connection) (id : Nat) : Bool :=
  match s.streams id with
  | none => false
  | some r => r.pending.any fun p => decide (s.qpack.decoding.insertCount < pendingRequired p)

/-- Count the live rows holding an unavailable section: one visit per row and
per pending entry. -/
def blockedScan (s : Connection) : Nat × Nat :=
  ((s.streamIds.filter (blockedRow s)).length, (s.streamIds.map fun id => pendingLength s id + 2).sum + 1)

def Catalog (s : Connection) : Prop :=
  s.streamIds.Nodup ∧ ∀ id, id ∈ s.streamIds ↔ ∃ row, s.streams id = some row

theorem EncodingState.catalog {s : Connection} (valid : EncodingState s) : Catalog s :=
  ⟨valid.streamDistinct, valid.streamCatalog⟩

theorem Catalog.putStream {s : Connection} (valid : Catalog s) {id : Nat} {old : Stream}
    (found : s.streams id = some old) (v : Stream) : Catalog (Http3Engine.putStream s id v) := by
  have member : id ∈ s.streamIds := (valid.2 id).2 ⟨old, found⟩
  refine ⟨?_, ?_⟩
  · simp only [Http3Engine.putStream, member, ite_true]
    exact valid.1
  · intro x
    simp only [Http3Engine.putStream, member, ite_true]
    by_cases same : x = id
    · subst same
      simp [member]
    · simp only [same, ite_false]
      exact valid.2 x

theorem blockedRow_iff (s : Connection) (id : Nat) : blockedRow s id = true ↔ Blocked s id := by
  rw [Http3Engine.Refinement.blocked_dependency]
  unfold blockedRow
  cases found : s.streams id with
  | none => simp
  | some r => simp [List.any_eq_true]

theorem blocked_scan_decides {s : Connection} (valid : Catalog s) (maximum : Nat) :
    BlockedLimitExceeded maximum (Blocked s) ↔ maximum < (blockedScan s).1 := by
  constructor
  · rintro ⟨ids, distinct, large, blocked⟩
    have subset : ∀ id ∈ ids, id ∈ s.streamIds.filter (blockedRow s) := by
      intro id member
      have isBlocked := blocked id member
      obtain ⟨row, found, _⟩ := (Http3Engine.Refinement.blocked_dependency s id).1 isBlocked
      exact List.mem_filter.mpr ⟨(valid.2 id).2 ⟨row, found⟩, (blockedRow_iff s id).2 isBlocked⟩
    have := distinct.length_le_of_subset subset
    simp only [blockedScan]
    omega
  · intro large
    refine ⟨s.streamIds.filter (blockedRow s), valid.1.filter _, large, ?_⟩
    intro id member
    exact (blockedRow_iff s id).1 (List.mem_filter.mp member).2

theorem sum_update_le (ids : List Nat) (distinct : ids.Nodup) (f g : Nat → Nat) (id : Nat)
    (same : ∀ x, x ≠ id → g x = f x) :
    (ids.map g).sum ≤ (ids.map f).sum + g id := by
  induction ids with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at distinct
    simp only [List.map_cons, List.sum_cons]
    have tail := ih distinct.2
    by_cases equal : x = id
    · subst equal
      have rest : (xs.map g).sum = (xs.map f).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro y member
        exact same y (fun h => distinct.1 (h ▸ member))
      omega
    · rw [same x equal]
      omega

/-- Replacing one row's pending list changes the scan by that row alone. -/
theorem blockedScan_putStream {s : Connection} (valid : Catalog s) {id : Nat} {old : Stream}
    (found : s.streams id = some old) (v : Stream) :
    (blockedScan (Http3Engine.putStream s id v)).2 ≤ (blockedScan s).2 + v.pending.length + 2 := by
  have member : id ∈ s.streamIds := (valid.2 id).2 ⟨old, found⟩
  have ids : (Http3Engine.putStream s id v).streamIds = s.streamIds := by
    simp [Http3Engine.putStream, member]
  have := sum_update_le s.streamIds valid.1 (fun x => pendingLength s x + 2)
    (fun x => pendingLength (Http3Engine.putStream s id v) x + 2) id (by
      intro x other
      simp [pendingLength, Http3Engine.putStream, other])
  have own : pendingLength (Http3Engine.putStream s id v) id = v.pending.length := by
    simp [pendingLength, Http3Engine.putStream]
  simp only [blockedScan, ids]
  omega

theorem pendingOrder_length {items : List Pending} (order : Http3Engine.Refinement.PendingOrder items) :
    items.length ≤ 2 := by
  cases order <;> simp

theorem sum_le_each (ids : List Nat) (f : Nat → Nat) (bound : Nat) (each : ∀ id ∈ ids, f id ≤ bound) :
    (ids.map f).sum ≤ bound * ids.length := by
  induction ids with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have head := each x (by simp)
    have tail := ih (fun y member => each y (by simp [member]))
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- On a state where every row holds at most two pending entries (the
`PendingState` invariant), the scan is linear in the rows. -/
theorem blockedScan_rows {s : Connection} (shape : Http3Engine.Refinement.PendingState s) :
    (blockedScan s).2 ≤ 4 * s.streamIds.length + 1 := by
  have each : ∀ id ∈ s.streamIds, pendingLength s id + 2 ≤ 4 := by
    intro id _
    unfold pendingLength
    cases found : s.streams id with
    | none => simp
    | some row =>
      have := pendingOrder_length (shape id row found).1
      simp only [Option.map_some, Option.getD_some]
      omega
  have := sum_le_each s.streamIds (fun id => pendingLength s id + 2) 4 each
  simp only [blockedScan]
  omega

/-! ## Message transitions -/

def messageDataW (c : Config) (s : Connection) (id : Nat) (r : Stream) (bytes : Bytes) :
    Connection × Nat := by
  classical
  exact if r.tunnel then let e := emitW s [] [.data id bytes]; (e.1, e.2 + 1)
  else if r.receiving.phase ≠ .body then let e := connectionErrorW s .frameUnexpected; (e.1, e.2 + 2)
  else
    let next := { r.receiving with content := r.receiving.content + bytes.length }
    if LengthApplies r next ∧ ∃ n, next.length = some n ∧ n < next.content then
      let x := cancelStreamW c s id .message; (x.1, x.2 + 4)
    else
      let put := putStreamW s id { r with receiving := next }
      let e := emitW put.1 [] [.data id bytes]
      (e.1, put.2 + e.2 + 4)

theorem messageDataW_value (c : Config) (s : Connection) (id : Nat) (r : Stream) (bytes : Bytes) :
    (messageDataW c s id r bytes).1 = messageData c s id r bytes := by
  unfold messageDataW messageData
  dsimp only
  split_ifs <;> first | rfl | exact cancelStreamW_value c s id .message false

theorem messageDataW_work (c : Config) (s : Connection) (id : Nat) (r : Stream) (bytes : Bytes) :
    (messageDataW c s id r bytes).2 ≤ 24 := by
  have := cancelStreamW_work c s id .message false
  unfold messageDataW
  dsimp only
  split_ifs <;> work_close

def messageHeadersW (c : Config) (s : Connection) (id : Nat) (r : Stream)
    (raw : List FieldLine) (repair : Bool) : Connection × Nat := by
  classical
  let fs := if repair then repairFields (normalize raw) else normalize raw
  exact if ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧ maximum < fieldSize raw then
    let x := oversizedHeadersW c s id r; (x.1, x.2 + raw.length + 4)
  else if r.tunnel then let x := connectionErrorW s .frameUnexpected; (x.1, x.2 + raw.length + 4)
  else match r.receiving.phase with
  | .initial =>
    if ReceivingResponse c r then
      match (values fs ":status").head?.bind decimal with
      | none => let x := cancelStreamW c s id .message; (x.1, x.2 + raw.length + 8)
      | some status =>
        if ¬ ReceivingResponseFields (values r.requestFields ":method").head? fs status then
          let x := cancelStreamW c s id .message; (x.1, x.2 + raw.length + 12)
        else if status < 200 then
          let x := emitW s [] [.informational id status (applicationFields fs)]; (x.1, x.2 + raw.length + 14)
        else
          let m : Message := { phase := .body, fields := fs, length := contentLength fs, status := some status }
          let tunnel := decide (SuccessfulConnect r status)
          let delivery := match r.kind with
            | .push push => [.pushedResponse id push status (applicationFields fs)
                (decide (c.http.cacheableResponse r.requestFields fs))]
            | _ => [.response id status (applicationFields fs)]
          let put := putStreamW s id { r with receiving := m, tunnel := tunnel }
          let x := emitW put.1 [] (delivery ++ if tunnel then [.tunnel id] else [])
          (x.1, put.2 + x.2 + raw.length + 20)
    else if ReceivingRequestFields fs c.http.mandatoryAuthority then
      let m : Message := { phase := .body, fields := fs, length := contentLength fs }
      let put := putStreamW s id { r with receiving := m, requestFields := fs, processed := true }
      let x := emitW put.1
        (if ExpectsContinue fs ∧ r.sending.phase = .initial then
          [.frame id (.headers (literalSection (statusFields 100)))] else [])
        [.request id (applicationFields fs)]
      (x.1, put.2 + x.2 + raw.length + 16)
    else let x := cancelStreamW c s id .message; (x.1, x.2 + raw.length + 8)
  | .body =>
    if Fields fs (decide (ReceivingResponse c r)) true ∧ LengthComplete r r.receiving then
      let put := putStreamW s id { r with receiving := { r.receiving with phase := .trailers } }
      let x := emitW put.1 [] [.trailers id (applicationFields fs)]
      (x.1, put.2 + x.2 + raw.length + 12)
    else let x := cancelStreamW c s id .message; (x.1, x.2 + raw.length + 12)
  | _ => let x := connectionErrorW s .frameUnexpected; (x.1, x.2 + raw.length + 6)

theorem messageHeadersW_value (c : Config) (s : Connection) (id : Nat) (r : Stream)
    (raw : List FieldLine) (repair : Bool) :
    (messageHeadersW c s id r raw repair).1 = messageHeaders c s id r raw repair := by
  classical
  unfold messageHeadersW messageHeaders
  dsimp only
  generalize (if repair then repairFields (normalize raw) else normalize raw) = fs
  by_cases big : ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧ maximum < fieldSize raw
  · simp only [big, ite_true]
    exact oversizedHeadersW_value c s id r
  · simp only [big, ite_false]
    cases tunnel : r.tunnel
    · simp only [Bool.false_eq_true, ite_false]
      cases phase : r.receiving.phase
      case initial =>
        simp only
        by_cases response : ReceivingResponse c r
        · simp only [response, ite_true]
          cases parsed : (values fs ":status").head?.bind decimal with
          | none => exact cancelStreamW_value c s id .message false
          | some status =>
            simp only
            split_ifs <;> first | rfl | exact cancelStreamW_value c s id .message false
        · simp only [response, ite_false]
          split_ifs <;> first | rfl | exact cancelStreamW_value c s id .message false
      case body =>
        simp only
        split_ifs <;> first | rfl | exact cancelStreamW_value c s id .message false
      all_goals rfl
    · rfl

theorem messageHeadersW_work (c : Config) (s : Connection) (id : Nat) (r : Stream)
    (raw : List FieldLine) (repair : Bool) :
    (messageHeadersW c s id r raw repair).2 ≤ raw.length + 32 := by
  classical
  have cancelled := cancelStreamW_work c s id .message false
  have oversized := oversizedHeadersW_work c s id r
  unfold messageHeadersW
  dsimp only
  generalize (if repair then repairFields (normalize raw) else normalize raw) = fs
  split_ifs <;> (repeat' split) <;> work_close

def promiseFieldsW (c : Config) (s : Connection) (parent push : Nat)
    (raw : List FieldLine) (repair : Bool) : Connection × Nat := by
  classical
  let fs := if repair then repairFields (normalize raw) else normalize raw
  let previous := (s.pushes push).getD { firstSeen := s.now }
  let screen := s.pushPermissions.length + fieldSize raw + raw.length + 8
  exact if c.role = .client ∧ DiscardedPush s push then (s, s.pushPermissions.length + 3)
  else if ∃ old, previous.fields = some old ∧
    old.map (fun f => (f.«name», f.value)) ≠ raw.map (fun f => (f.«name», f.value)) then
    let x := connectionErrorW s .general; (x.1, x.2 + s.pushPermissions.length + fieldSize raw + 5)
  else if ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧ maximum < fieldSize raw then
    let x := cancelStreamW c s parent .message; (x.1, x.2 + screen)
  else if ¬ ReceivingRequestFields fs c.http.mandatoryAuthority then
    let x := cancelStreamW c s parent .message; (x.1, x.2 + screen + 1)
  else
    let usable := decide (PushRequest c fs ∧
      (∀ maximum, (settingsValues c.localSettings).fields = some maximum → fieldSize raw ≤ maximum) ∧
      ∀ bound, s.sentGoaway = some bound → push < bound)
    let p := { previous with fields := some raw, repaired := repair, usable := usable, cancelled := previous.cancelled || !usable }
    let a := putPushW s push p
    let s' := { a.1 with pushCount := s.pushCount + if previous.fields = none ∧ previous.stream = none then 1 else 0 }
    let attached : Connection × Nat := match p.stream with
      | none => (s', 1)
      | some sid => match s'.streams sid with
        | none => (s', 2)
        | some r => let q := putStreamW s' sid { r with requestFields := fs }; (q.1, q.2 + 2)
    if usable && !previous.cancelled then
      let e := emitW attached.1 [] [.promised parent push (applicationFields fs)]
      (e.1, screen + a.2 + attached.2 + e.2 + 8)
    else
      match p.stream with
      | none => let e := emitControlW attached.1 (.cancelPush push); (e.1, screen + a.2 + attached.2 + e.2 + 8)
      | some sid =>
        let x := cancelStreamW c attached.1 sid .requestCancelled
        (x.1, screen + a.2 + attached.2 + x.2 + 8)

theorem promiseFieldsW_value (c : Config) (s : Connection) (parent push : Nat)
    (raw : List FieldLine) (repair : Bool) :
    (promiseFieldsW c s parent push raw repair).1 = promiseFields c s parent push raw repair := by
  classical
  unfold promiseFieldsW promiseFields
  dsimp only
  generalize (if repair then repairFields (normalize raw) else normalize raw) = fs
  generalize (s.pushes push).getD { firstSeen := s.now } = previous
  by_cases h1 : c.role = .client ∧ DiscardedPush s push
  · simp only [h1, and_self, not_false_eq_true, not_true_eq_false, ↓reduceIte]
  simp only [h1, and_self, not_false_eq_true, not_true_eq_false, ↓reduceIte]
  by_cases h2 : ∃ old, previous.fields = some old ∧
      old.map (fun f => (f.«name», f.value)) ≠ raw.map (fun f => (f.«name», f.value))
  · simp only [h2, and_self, not_false_eq_true, not_true_eq_false, ↓reduceIte]
    rfl
  simp only [h2, and_self, not_false_eq_true, not_true_eq_false, ↓reduceIte]
  by_cases h3 : ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧ maximum < fieldSize raw
  · simp only [h3, and_self, not_false_eq_true, not_true_eq_false, ↓reduceIte]
    exact cancelStreamW_value c s parent .message false
  simp only [h3, and_self, not_false_eq_true, not_true_eq_false, ↓reduceIte]
  by_cases h4 : ¬ ReceivingRequestFields fs c.http.mandatoryAuthority
  · simp only [h4, and_self, not_false_eq_true, not_true_eq_false, ↓reduceIte]
    exact cancelStreamW_value c s parent .message false
  simp only [h4, not_false_eq_true, not_true_eq_false, ↓reduceIte, putPushW, emitW, putStreamW]
  generalize decide (PushRequest c fs ∧
    (∀ maximum, (settingsValues c.localSettings).fields = some maximum → fieldSize raw ≤ maximum) ∧
    ∀ bound, s.sentGoaway = some bound → push < bound) = usable
  cases stream : previous.stream with
  | none =>
    by_cases h5 : (usable && !previous.cancelled) = true
    · simp only [h5, and_self, not_false_eq_true, not_true_eq_false, ↓reduceIte]
    · simp only [h5, and_self, not_false_eq_true, not_true_eq_false, ↓reduceIte]
      exact emitControlW_value _ _
  | some sid =>
    simp only [Http3Engine.putPush]
    cases row : s.streams sid with
    | none =>
      by_cases h5 : (usable && !previous.cancelled) = true
      · simp only [h5, and_self, not_false_eq_true, not_true_eq_false, ↓reduceIte]
      · simp only [h5, and_self, not_false_eq_true, not_true_eq_false, ↓reduceIte]
        exact cancelStreamW_value _ _ _ _ _
    | some r =>
      by_cases h5 : (usable && !previous.cancelled) = true
      · simp only [h5, and_self, not_false_eq_true, not_true_eq_false, ↓reduceIte]
      · simp only [h5, and_self, not_false_eq_true, not_true_eq_false, ↓reduceIte]
        exact cancelStreamW_value _ _ _ _ _

theorem promiseFieldsW_work (c : Config) (s : Connection) (parent push : Nat)
    (raw : List FieldLine) (repair : Bool) :
    (promiseFieldsW c s parent push raw repair).2 ≤
      s.pushPermissions.length + fieldSize raw + raw.length + 45 := by
  classical
  have cancelled := cancelStreamW_work c s parent .message false
  unfold promiseFieldsW
  dsimp only
  generalize (if repair then repairFields (normalize raw) else normalize raw) = fs
  generalize (s.pushes push).getD { firstSeen := s.now } = previous
  split_ifs
  all_goals (try simp only [connectionErrorW_work, putPushW])
  all_goals (repeat' split)
  all_goals (try simp only [emitW, putStreamW, List.length_cons, List.length_nil])
  all_goals first
    | omega
    | (generalize hx : emitControlW _ (.cancelPush push) = x
       have := hx ▸ emitControlW_work _ _
       omega)
    | (generalize hy : cancelStreamW c _ _ .requestCancelled false = y
       have := hy ▸ cancelStreamW_work _ _ _ _ _
       omega)

theorem decoded_fields_size (resolve : Rep → Option (FieldLine × Option Nat)) (remaining : Nat)
    (reps : List Rep) (fields : List FieldLine) (refs : List Nat)
    (decoded : Http3Engine.decodeWithin resolve remaining reps = .complete fields refs) :
    fieldSize fields ≤ remaining ∧ 32 * fields.length ≤ remaining ∧ 32 * refs.length ≤ remaining := by
  induction reps generalizing remaining fields refs with
  | nil =>
    simp only [Http3Engine.decodeWithin, SectionDecoded.complete.injEq] at decoded
    obtain ⟨rfl, rfl⟩ := decoded
    simp [fieldSize]
  | cons rep rest ih =>
    simp only [Http3Engine.decodeWithin] at decoded
    cases found : resolve rep with
    | none => simp [found] at decoded
    | some pair =>
      obtain ⟨field, reference⟩ := pair
      simp only [found] at decoded
      split at decoded
      · cases decoded
      · rename_i fits
        cases tail : Http3Engine.decodeWithin resolve
            (remaining - (field.«name».length + field.value.length + 32)) rest with
        | complete fields' refs' =>
          rw [tail] at decoded
          simp only [SectionDecoded.complete.injEq] at decoded
          obtain ⟨rfl, rfl⟩ := decoded
          have := ih _ fields' refs' tail
          have consSize : fieldSize (field :: fields') =
              field.«name».length + field.value.length + 32 + fieldSize fields' := by
            simp [fieldSize]
          rw [consSize]
          simp only [List.length_cons]
          cases reference <;> simp <;> omega
        | invalid => rw [tail] at decoded; cases decoded
        | oversized => rw [tail] at decoded; cases decoded

def decodeFrameSectionW (c : Config) (s : Connection) (id : Nat) (r : Stream)
    (frame : Frame) (sec : Section) (rejectExcess repair : Bool) : Connection × Nat := by
  classical
  let d : SectionDecoded × Nat := match (settingsValues c.localSettings).fields with
    | some limit => decodeWithMaximum c.staticTable s.qpack.decoding sec limit
    | none => (Http3Engine.decodeWithMaximum c.staticTable s.qpack.decoding sec none,
        sec.lines.length * resolveWork c.staticTable s.qpack.decoding + 1)
  exact match d.1 with
  | .invalid => let x := connectionErrorW s .decompression; (x.1, d.2 + x.2)
  | .oversized => let x := oversizedHeadersW c s id r; (x.1, d.2 + x.2)
  | .complete fields refs =>
    let rc := requiredCount refs
    if rejectExcess ∧ rc.1 < sec.required then let x := connectionErrorW s .decompression; (x.1, d.2 + rc.2 + x.2)
    else
      let s' := if sec.required = 0 then s else
        { s with qpack := { s.qpack with feedback := s.qpack.feedback ++ [(.sectionAck id, sec.required)] } }
      match frame with
      | .headers _ => let x := messageHeadersW c s' id r fields repair; (x.1, d.2 + rc.2 + x.2 + 2)
      | .pushPromise push _ => let x := promiseFieldsW c s' id push fields repair; (x.1, d.2 + rc.2 + x.2 + 2)
      | _ => let x := connectionErrorW s .internal; (x.1, d.2 + rc.2 + x.2 + 2)

theorem decodeFrameSectionW_value (c : Config) (s : Connection) (id : Nat) (r : Stream)
    (frame : Frame) (sec : Section) (excess repair : Bool) :
    (decodeFrameSectionW c s id r frame sec excess repair).1 =
      decodeFrameSection c s id r frame sec excess repair := by
  classical
  unfold decodeFrameSectionW decodeFrameSection
  dsimp only
  have decoded : (match (settingsValues c.localSettings).fields with
      | some limit => decodeWithMaximum c.staticTable s.qpack.decoding sec limit
      | none => (Http3Engine.decodeWithMaximum c.staticTable s.qpack.decoding sec none,
          sec.lines.length * resolveWork c.staticTable s.qpack.decoding + 1)).1 =
      Http3Engine.decodeWithMaximum c.staticTable s.qpack.decoding sec (settingsValues c.localSettings).fields := by
    cases (settingsValues c.localSettings).fields with
    | none => rfl
    | some limit => exact decodeWithMaximum_value _ _ _ _
  rw [decoded]
  cases Http3Engine.decodeWithMaximum c.staticTable s.qpack.decoding sec (settingsValues c.localSettings).fields with
  | invalid => rfl
  | oversized => exact oversizedHeadersW_value c s id r
  | complete fields refs =>
    simp only [requiredCount]
    by_cases excessive : excess = true ∧ Http3Engine.requiredCount refs < sec.required
    · simp only [excessive, and_self, ↓reduceIte]
      rfl
    · simp only [excessive, ↓reduceIte]
      cases frame <;> first | rfl | exact messageHeadersW_value _ _ _ _ _ _ | exact promiseFieldsW_value _ _ _ _ _ _

/-- With the advertised field-section maximum `F`, the decode, the RIC check
and the decoded field list are all bounded by `F`. -/
theorem decodeFrameSectionW_work (c : Config) (s : Connection) (id : Nat) (r : Stream)
    (frame : Frame) (sec : Section) (excess repair : Bool) (limit : Nat)
    (advertised : (settingsValues c.localSettings).fields = some limit) :
    (decodeFrameSectionW c s id r frame sec excess repair).2 ≤
      (decodeWithMaximum c.staticTable s.qpack.decoding sec limit).2 + 2 * limit +
        s.pushPermissions.length + 50 := by
  classical
  unfold decodeFrameSectionW
  dsimp only
  simp only [advertised]
  have value := decodeWithMaximum_value c.staticTable s.qpack.decoding sec limit
  generalize decodeWithMaximum c.staticTable s.qpack.decoding sec limit = d at value ⊢
  obtain ⟨result, work⟩ := d
  simp only at value ⊢
  cases result with
  | invalid => simp only [connectionErrorW_work]; omega
  | oversized => have := oversizedHeadersW_work c s id r; simp only; omega
  | complete fields refs =>
    have sizes := decoded_fields_size (Http3Engine.resolveLine c.staticTable s.qpack.decoding sec)
      limit sec.lines fields refs (by
        have := value.symm
        simp only [Http3Engine.decodeWithMaximum] at this
        exact this)
    simp only [requiredCount]
    by_cases excessive : excess = true ∧ Http3Engine.requiredCount refs < sec.required
    · simp only [excessive, and_self, ↓reduceIte, connectionErrorW_work]
      omega
    · simp only [excessive, ↓reduceIte]
      cases frame
      case headers =>
        dsimp only
        generalize hm : messageHeadersW c _ id r fields repair = m
        have := hm ▸ messageHeadersW_work _ _ _ _ _ _
        omega
      case pushPromise push _ =>
        dsimp only
        split
        all_goals
          generalize hm : promiseFieldsW c _ id push fields repair = m
          have := hm ▸ promiseFieldsW_work _ _ _ _ _ _
          try dsimp only at this
          omega
      all_goals (dsimp only; simp only [connectionErrorW_work]; omega)


/-! ## GOAWAY folds and control frames -/

/-- The structural entries a decoded frame carries: SETTINGS parameters or
field-section representations. -/
def frameEntries : Frame → Nat
  | .settings ss => ss.length
  | .headers sec | .pushPromise _ sec => sec.lines.length
  | _ => 0

/-- The SETTINGS parameters a decoded frame carries; zero for every other
frame. The optional duplicate-identifier check (RFC 9114 section 7.2.4.1,
"A receiver MAY treat the presence of duplicate setting identifiers as a
connection error") is quadratic in it (`nodupScan_exact`). -/
def settingsEntries : Frame → Nat
  | .settings ss => ss.length
  | _ => 0

def goawayStreamW (c : Config) (s : Connection) (bound id : Nat) : Connection × Nat :=
  match s.streams id with
  | none => (s, 1)
  | some r =>
    match r.kind with
    | .request =>
      if c.role = .client ∧ bound ≤ id then let x := cancelStreamW c s id .requestCancelled true; (x.1, x.2 + 2)
      else (s, 2)
    | .push push =>
      if c.role = .server ∧ bound ≤ push then let x := cancelStreamW c s id .requestCancelled; (x.1, x.2 + 2)
      else (s, 2)
    | _ => (s, 2)

theorem goawayStreamW_value (c : Config) (s : Connection) (bound id : Nat) :
    (goawayStreamW c s bound id).1 = goawayStream c s bound id := by
  unfold goawayStreamW goawayStream
  cases s.streams id with
  | none => rfl
  | some r =>
    dsimp only
    generalize r.kind = kind
    cases kind <;> dsimp only
    all_goals first
      | rfl
      | (split_ifs <;> first | rfl | exact cancelStreamW_value _ _ _ _ _)

theorem goawayStreamW_work (c : Config) (s : Connection) (bound id : Nat) :
    (goawayStreamW c s bound id).2 ≤ 22 := by
  unfold goawayStreamW
  split
  · simp
  · split
    · split_ifs
      · have := cancelStreamW_work c s id .requestCancelled true; simp only; omega
      · simp
    · split_ifs
      · have := cancelStreamW_work c s id .requestCancelled false; simp only; omega
      · simp
    · simp

def rejectPushW (c : Config) (s : Connection) (push : Nat) : Connection × Nat :=
  match s.pushes push with
  | none => (s, 1)
  | some p =>
    if p.cancelled then (s, 2) else
    let a := putPushW s push { p with cancelled := true }
    let b : Connection × Nat := if c.role = .server ∨ p.stream = none then emitControlW a.1 (.cancelPush push)
      else (a.1, 0)
    match p.stream with
    | none => (b.1, a.2 + b.2 + 3)
    | some id => let x := cancelStreamW c b.1 id .requestCancelled; (x.1, a.2 + b.2 + x.2 + 3)

theorem rejectPushW_value (c : Config) (s : Connection) (push : Nat) :
    (rejectPushW c s push).1 = rejectPush c s push := by
  unfold rejectPushW rejectPush
  cases s.pushes push with
  | none => rfl
  | some p =>
    simp only [putPushW]
    by_cases cancelled : p.cancelled = true
    · simp [cancelled]
    · simp only [cancelled, Bool.false_eq_true, ↓reduceIte]
      have sent : (if c.role = .server ∨ p.stream = none then
            emitControlW (putPush s push { p with cancelled := true }) (.cancelPush push)
          else (putPush s push { p with cancelled := true }, 0)).1 =
          if c.role = .server ∨ p.stream = none then
            emitControl (putPush s push { p with cancelled := true }) (.cancelPush push)
          else putPush s push { p with cancelled := true } := by
        split_ifs
        · exact emitControlW_value _ _
        · rfl
      cases stream : p.stream with
      | none => simpa [stream] using sent
      | some id =>
        simp only [stream] at sent ⊢
        rw [cancelStreamW_value, sent]

theorem rejectPushW_work (c : Config) (s : Connection) (push : Nat) : (rejectPushW c s push).2 ≤ 28 := by
  unfold rejectPushW
  split
  · simp
  · split
    · simp
    · simp only [putPushW]
      split_ifs
      · generalize hx : emitControlW _ (.cancelPush push) = x
        have := hx ▸ emitControlW_work _ _
        split
        · simp only; omega
        · generalize hy : cancelStreamW c _ _ .requestCancelled false = y
          have := hy ▸ cancelStreamW_work _ _ _ _ _
          simp only; omega
      · split
        · simp only; omega
        · generalize hy : cancelStreamW c _ _ .requestCancelled false = y
          have := hy ▸ cancelStreamW_work _ _ _ _ _
          simp only; omega

/-- A fold over a list, threading one counted step. -/
def foldW {α : Type} (f : Connection → α → Connection × Nat) : List α → Connection → Connection × Nat
  | [], s => (s, 1)
  | a :: rest, s => let x := f s a; let y := foldW f rest x.1; (y.1, x.2 + y.2 + 1)

theorem foldW_value {α : Type} (f : Connection → α → Connection × Nat) (g : Connection → α → Connection)
    (same : ∀ s a, (f s a).1 = g s a) (items : List α) (s : Connection) :
    (foldW f items s).1 = items.foldl g s := by
  induction items generalizing s with
  | nil => rfl
  | cons a rest ih => simp only [foldW, List.foldl_cons, ih, same]

theorem foldW_work {α : Type} (f : Connection → α → Connection × Nat) (bound : Nat)
    (each : ∀ s a, (f s a).2 ≤ bound) (items : List α) (s : Connection) :
    (foldW f items s).2 ≤ items.length * (bound + 1) + 1 := by
  induction items generalizing s with
  | nil => simp [foldW]
  | cons a rest ih =>
    have head := each s a
    have tail := ih (f s a).1
    simp only [foldW, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- The step a peer GOAWAY applies to each retained push on a server. -/
def goawayPushW (c : Config) (bound : Nat) (t : Connection) (push : Nat) : Connection × Nat :=
  if bound ≤ push then let x := rejectPushW c t push; (x.1, x.2 + 1) else (t, 1)

theorem goawayPushW_value (c : Config) (bound : Nat) (t : Connection) (push : Nat) :
    (goawayPushW c bound t push).1 = if bound ≤ push then rejectPush c t push else t := by
  unfold goawayPushW
  split_ifs
  · exact rejectPushW_value c t push
  · rfl

theorem goawayPushW_work (c : Config) (bound : Nat) (t : Connection) (push : Nat) :
    (goawayPushW c bound t push).2 ≤ 29 := by
  unfold goawayPushW
  split_ifs
  · have := rejectPushW_work c t push; simp only; omega
  · simp

/-- RFC 9114 section 7.2.6: a received GOAWAY visits each live row and, on a
server, each retained push once. Section 5.2 lets the peer repeat GOAWAY
with the same identifier, and each repetition repeats this walk. The peer
cannot grow what it walks: live rows stay within `rowLimit c`, and a
server's push rows exist only for its own local promises (a client's
PUSH_PROMISE or push stream is a connection error at a server, and a
server's CANCEL_PUSH handling creates no row). So every GOAWAY
frame, at least three octets on the wire, costs at most this bound; there is
no unbounded work per octet to refuse. -/
def peerGoawayW (c : Config) (s : Connection) (n : Nat) : Connection × Nat :=
  let a := foldW (fun t sid => goawayStreamW c t n sid) s.streamIds { s with peerGoaway := some n }
  let b : Connection × Nat := if c.role = .server then foldW (goawayPushW c n) s.pushIds a.1 else (a.1, 0)
  let e := emitW b.1 [] [.goaway n]
  (e.1, a.2 + b.2 + e.2 + 1)

theorem peerGoawayW_work (c : Config) (s : Connection) (n : Nat) :
    (peerGoawayW c s n).2 ≤ 23 * s.streamIds.length + 30 * s.pushIds.length + 5 := by
  unfold peerGoawayW
  have rows := foldW_work (fun t sid => goawayStreamW c t n sid) 22 (fun t sid => goawayStreamW_work c t n sid)
    s.streamIds { s with peerGoaway := some n }
  generalize foldW (fun t sid => goawayStreamW c t n sid) s.streamIds { s with peerGoaway := some n } = a at rows ⊢
  have pushes := foldW_work (goawayPushW c n) 29 (goawayPushW_work c n) s.pushIds a.1
  simp only [emitW, List.length_cons, List.length_nil]
  split <;> omega

def controlFrameW (c : Config) (s : Connection) (id : Nat) (r : Stream)
    (f : Frame) (rejectDuplicateSettings : Bool) : Connection × Nat := by
  classical
  exact if r.settingsSeen = false ∧ (match f with | .settings _ => false | _ => true) then
    let x := connectionErrorW s .missingSettings; (x.1, x.2 + 1)
  else match f with
  | .settings ss =>
    if r.settingsSeen then let x := connectionErrorW s .frameUnexpected; (x.1, x.2 + 2)
    else
      let screen := ss.length + 1 +
        (if rejectDuplicateSettings then (nodupScan (ss.map Http3Spec.Setting.id) []).2 else 0)
      if ¬ SettingsWellFormed ss ∨
        (rejectDuplicateSettings = true ∧ ¬ (ss.map Http3Spec.Setting.id).Nodup) then
        let x := connectionErrorW s .settings; (x.1, x.2 + screen + 2)
      else
        let fresh := settingsValues ss
        let read := 3 * ss.length + 3
        if s.peerSettings.table ≠ 0 ∧ fresh.table ≠ s.peerSettings.table then
          let x := connectionErrorW s .decoderStream; (x.1, x.2 + screen + read + 3)
        else if c.role = .client ∧ s.negotiated.earlyAccepted = true ∧
          ¬ EarlyCompatible (s.negotiated.remembered.getD {}) fresh then
          let x := connectionErrorW s .settings; (x.1, x.2 + screen + read + 4)
        else
          let put := putStreamW s id { r with settingsSeen := true }
          ({ put.1 with settingsReceived := true, peerSettings := fresh }, put.2 + screen + read + 5)
  | .goaway n =>
    if ¬ VarInt n ∨ (c.role = .client ∧ n % 4 ≠ 0) ∨
      (∃ old, s.peerGoaway = some old ∧ old < n) then let x := connectionErrorW s .id; (x.1, x.2 + 3)
    else let x := peerGoawayW c s n; (x.1, x.2 + 3)
  | .maxPushId push =>
    if c.role = .client then let x := connectionErrorW s .frameUnexpected; (x.1, x.2 + 2)
    else if ¬ VarInt push ∨ ∃ old, s.peerMaximumPush = some old ∧ push < old then
      let x := connectionErrorW s .id; (x.1, x.2 + 3)
    else ({ s with peerMaximumPush := some push }, 4)
  | .cancelPush push =>
    let maximum := if c.role = .server then s.peerMaximumPush else s.sentMaximumPush
    if ¬ VarInt push ∨ ¬ (∃ n, maximum = some n ∧ push ≤ n) then let x := connectionErrorW s .id; (x.1, x.2 + 3)
    else if c.role = .server ∧ s.pushCount ≤ push then let x := connectionErrorW s .id; (x.1, x.2 + 4)
    else if (c.role = .server ∧ s.pushes push = none) ∨
      (c.role = .client ∧ DiscardedPush s push) then (s, s.pushPermissions.length + 6)
    else
      let p := (s.pushes push).getD { firstSeen := s.now }
      let a := putPushW s push { p with cancelled := true }
      match p.stream with
      | none => (a.1, a.2 + s.pushPermissions.length + 7)
      | some sid => let x := cancelStreamW c a.1 sid .requestCancelled; (x.1, a.2 + x.2 + s.pushPermissions.length + 7)
  | .unknown kind bytes =>
    if UnknownFrame kind then let x := receiveUnknownW c s bytes.length; (x.1, x.2 + 2)
    else let x := connectionErrorW s .frameUnexpected; (x.1, x.2 + 2)
  | _ => let x := connectionErrorW s .frameUnexpected; (x.1, x.2 + 1)

theorem peerGoawayW_value (c : Config) (s : Connection) (n : Nat) :
    (peerGoawayW c s n).1 =
      emit (if c.role = .server then s.pushIds.foldl
        (fun next push => if n ≤ push then rejectPush c next push else next)
        (s.streamIds.foldl (fun next sid => goawayStream c next n sid) { s with peerGoaway := some n })
        else s.streamIds.foldl (fun next sid => goawayStream c next n sid) { s with peerGoaway := some n })
        [] [.goaway n] := by
  unfold peerGoawayW
  have rows := foldW_value (fun t sid => goawayStreamW c t n sid) (fun next sid => goawayStream c next n sid)
    (fun t sid => goawayStreamW_value c t n sid) s.streamIds { s with peerGoaway := some n }
  simp only [emitW]
  split
  · rw [foldW_value (goawayPushW c n) _ (goawayPushW_value c n), rows]
  · rw [rows]

theorem controlFrameW_value (c : Config) (s : Connection) (id : Nat) (r : Stream)
    (f : Frame) (duplicates : Bool) :
    (controlFrameW c s id r f duplicates).1 = controlFrame c s id r f duplicates := by
  classical
  unfold controlFrameW controlFrame
  cases f
  case goaway n =>
    simp only
    split_ifs
    all_goals first
      | rfl
      | (show (peerGoawayW c s n).1 = _
         rw [peerGoawayW_value]
         split_ifs <;> rfl)
  case cancelPush push =>
    simp only [putPushW]
    split_ifs <;> first
      | rfl
      | (generalize ((s.pushes push).getD { firstSeen := s.now }).stream = stream
         cases stream <;> first | rfl | exact cancelStreamW_value _ _ _ _ _)
  case unknown kind bytes =>
    simp only
    split_ifs <;> first | rfl | exact receiveUnknownW_value _ _ _
  all_goals (simp only; split_ifs <;> rfl)

theorem controlFrameW_work (c : Config) (s : Connection) (id : Nat) (r : Stream)
    (f : Frame) (duplicates : Bool) :
    (controlFrameW c s id r f duplicates).2 ≤ 23 * s.streamIds.length + 30 * s.pushIds.length +
      s.pushPermissions.length + 6 * frameEntries f + settingsEntries f * settingsEntries f + 40 := by
  classical
  unfold controlFrameW
  cases f with
  | settings ss =>
    simp only [frameEntries, settingsEntries]
    have scan := nodupScan_work (ss.map Http3Spec.Setting.id) []
    have square : ss.length * (ss.length + 0 + 1) = ss.length * ss.length + ss.length := by ring
    simp only [List.length_map, List.length_nil] at scan
    rw [square] at scan
    split_ifs <;> simp only [putStreamW, connectionErrorW_work] <;> (try split) <;> omega
  | goaway n =>
    have := peerGoawayW_work c s n
    simp only [frameEntries, settingsEntries]
    split_ifs <;> simp only [connectionErrorW_work] <;> omega
  | cancelPush push =>
    simp only [frameEntries, settingsEntries, putPushW]
    split_ifs
    all_goals (try simp only [connectionErrorW_work])
    all_goals (try split)
    all_goals first
      | omega
      | (generalize hx : cancelStreamW c _ _ .requestCancelled false = x
         have := hx ▸ cancelStreamW_work _ _ _ _ _
         omega)
  | unknown kind bytes =>
    have := receiveUnknownW_work c s bytes.length
    simp only [frameEntries, settingsEntries]
    split_ifs <;> simp only [connectionErrorW_work] <;> omega
  | maxPushId push =>
    simp only [frameEntries, settingsEntries]
    split_ifs <;> simp only [connectionErrorW_work] <;> omega
  | data bytes =>
    simp only [frameEntries, settingsEntries]
    split_ifs <;> simp only [connectionErrorW_work] <;> omega
  | headers sec =>
    simp only [frameEntries, settingsEntries]
    split_ifs <;> simp only [connectionErrorW_work] <;> omega
  | pushPromise push sec =>
    simp only [frameEntries, settingsEntries]
    split_ifs <;> simp only [connectionErrorW_work] <;> omega

end Http3Engine.Work

end

#print axioms Http3Engine.Work.nodupScan_decides
#print axioms Http3Engine.Work.nodupScan_work
#print axioms Http3Engine.Work.nodupScan_exact
#print axioms Http3Engine.Work.scanComparisons_le
#print axioms Http3Engine.Work.controlFrameW_work
#print axioms Http3Engine.Work.blocked_scan_decides
#print axioms Http3Engine.Work.blockedScan_putStream
#print axioms Http3Engine.Work.blockedScan_rows
