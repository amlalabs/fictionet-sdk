import Http3EngineSpec.StepWorkFrames

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

noncomputable section

/-!
Counted peer-input transitions: frame dispatch and receipt (including the
blocked-section admission check), the incremental field-section events, FIN,
resumption of a blocked stream, stream opening and type prefixes, encoder
and decoder instructions, and stream resets and stops.
-/

namespace Http3Engine.Work

open Http3Engine.Refinement (pendingRequired PendingState)

/-- The decode a frame triggers, if it carries a field section. -/
def sectionDecodeWork (c : Config) (s : Connection) (f : Frame) (limit : Nat) : Nat :=
  match f with
  | .headers sec | .pushPromise _ sec => (decodeWithMaximum c.staticTable s.qpack.decoding sec limit).2
  | _ => 0

def processFrameW (c : Config) (s : Connection) (id : Nat) (r : Stream)
    (f : Frame) (rejectDuplicates rejectExcess repair : Bool) : Connection × Nat := by
  classical
  exact match r.kind with
  | .control => let x := controlFrameW c s id r f rejectDuplicates; (x.1, x.2 + 1)
  | .request | .push _ =>
    match f with
    | .unknown kind bytes =>
      if UnknownFrame kind then let x := receiveUnknownW c s bytes.length; (x.1, x.2 + 2)
      else let x := connectionErrorW s .frameUnexpected; (x.1, x.2 + 2)
    | .data bytes => let x := messageDataW c s id r bytes; (x.1, x.2 + 1)
    | .headers sec => let x := decodeFrameSectionW c s id r f sec rejectExcess repair; (x.1, x.2 + 1)
    | .pushPromise push sec =>
      if c.role ≠ .client ∨ r.kind ≠ .request ∨ r.tunnel then
        let x := connectionErrorW s .frameUnexpected; (x.1, x.2 + 2)
      else if ¬ VarInt push ∨ ¬ (∃ n, s.sentMaximumPush = some n ∧ push ≤ n) then
        let x := connectionErrorW s .id; (x.1, x.2 + 3)
      else let x := decodeFrameSectionW c s id r f sec rejectExcess repair; (x.1, x.2 + 3)
    | _ => let x := connectionErrorW s .frameUnexpected; (x.1, x.2 + 1)
  | _ => let x := connectionErrorW s .frameUnexpected; (x.1, x.2 + 1)

theorem processFrameW_value (c : Config) (s : Connection) (id : Nat) (r : Stream)
    (f : Frame) (duplicates excess repair : Bool) :
    (processFrameW c s id r f duplicates excess repair).1 = processFrame c s id r f duplicates excess repair := by
  classical
  unfold processFrameW processFrame
  generalize hk : r.kind = kind
  cases kind <;> dsimp only
  case control => exact controlFrameW_value c s id r f duplicates
  all_goals first
    | rfl
    | (cases f <;> dsimp only <;> first | rfl | exact messageDataW_value _ _ _ _ _ | exact decodeFrameSectionW_value _ _ _ _ _ _ _ _ | (split_ifs <;> first | rfl | exact receiveUnknownW_value _ _ _ | exact decodeFrameSectionW_value _ _ _ _ _ _ _ _))

theorem processFrameW_work (c : Config) (s : Connection) (id : Nat) (r : Stream)
    (f : Frame) (duplicates excess repair : Bool) (limit : Nat)
    (advertised : (settingsValues c.localSettings).fields = some limit) :
    (processFrameW c s id r f duplicates excess repair).2 ≤
      23 * s.streamIds.length + 30 * s.pushIds.length + s.pushPermissions.length +
        (if r.kind = .control then 6 * frameEntries f + settingsEntries f * settingsEntries f else 0) +
        sectionDecodeWork c s f limit +
        2 * limit + 60 := by
  classical
  unfold processFrameW
  have control := controlFrameW_work c s id r f duplicates
  generalize r.kind = kind
  cases kind <;> simp only [reduceCtorEq, ↓reduceIte, Nat.add_zero]
  case control => omega
  all_goals first
    | (simp only [connectionErrorW_work]; omega)
    | skip
  all_goals (cases f <;> dsimp only <;> simp only [sectionDecodeWork, frameEntries])
  all_goals (try split_ifs)
  all_goals (try simp only [connectionErrorW_work])
  all_goals first
    | omega
    | (generalize hx : messageDataW c s id r _ = x
       have := hx ▸ messageDataW_work c s id r _
       omega)
    | (generalize hx : decodeFrameSectionW c s id r _ _ excess repair = x
       have := hx ▸ decodeFrameSectionW_work c s id r _ _ excess repair limit advertised
       omega)
    | (generalize hx : receiveUnknownW c s _ = x
       have := hx ▸ receiveUnknownW_work c s _
       omega)

/-! ## Frame receipt with blocked-section admission -/

def receiveFrameW (c : Config) (s : Connection) (id : Nat) (f : Frame)
    (rejectDuplicates rejectExcess repair : Bool) : Connection × Nat := by
  classical
  exact match s.streams id with
  | none => let x := connectionErrorW s .streamCreation; (x.1, x.2 + 1)
  | some r =>
    let screen := frameEntries f + 8
    if ¬ r.receivingOpen then (s, 2)
    else if r.kind = .ignored then (s, 3)
    else if ∃ error, placementError c s r f = some error then
      let x := connectionErrorW s ((placementError c s r f).getD .frameUnexpected); (x.1, x.2 + 4)
    else if ∃ sec, f.sec = some sec ∧
      ¬ PrefixValid (settingsValues c.localSettings).table s.qpack.decoding.insertCount sec then
      let x := connectionErrorW s .decompression; (x.1, x.2 + 5)
    else if ∃ sec maximum, f.sec = some sec ∧
      (settingsValues c.localSettings).fields = some maximum ∧ maximum < sec.minimumSize then
      let x := oversizedHeadersW c s id r; (x.1, x.2 + screen)
    else if f.unknownType = false ∧ (r.pending ≠ [] ∨ ¬ PushReady s r ∨
      ∃ sec, f.sec = some sec ∧ s.qpack.decoding.insertCount < sec.required) ∧
      (r.kind = .request ∨ ∃ push, r.kind = .push push) then
      let next := putStream s id { r with pending := r.pending ++ [.frame f] }
      let scan := blockedScan next
      let admission := screen + (putStreamW s id { r with pending := r.pending ++ [.frame f] }).2 + scan.2 + r.pending.length + 2
      if BlockedLimitExceeded (settingsValues c.localSettings).blocked (Blocked next) then
        let x := connectionErrorW s .decompression; (x.1, x.2 + admission)
      else (next, admission)
    else let x := processFrameW c s id r f rejectDuplicates rejectExcess repair; (x.1, x.2 + screen)

theorem receiveFrameW_value (c : Config) (s : Connection) (id : Nat) (f : Frame)
    (duplicates excess repair : Bool) :
    (receiveFrameW c s id f duplicates excess repair).1 = receiveFrame c s id f duplicates excess repair := by
  classical
  unfold receiveFrameW receiveFrame
  cases s.streams id with
  | none => rfl
  | some r =>
    simp only [putStreamW]
    split_ifs <;> first | rfl | exact oversizedHeadersW_value c s id r |
      exact processFrameW_value c s id r f duplicates excess repair

/-- Admission work on a reachable state: the frame's own entries, one scan of
the live rows for the blocked-stream limit, and the dispatched transition. -/
theorem receiveFrameW_work (c : Config) (s : Connection) (id : Nat) (f : Frame)
    (duplicates excess repair : Bool) (limit : Nat)
    (advertised : (settingsValues c.localSettings).fields = some limit)
    (catalog : Catalog s) (shape : PendingState s) :
    (receiveFrameW c s id f duplicates excess repair).2 ≤
      27 * s.streamIds.length + 30 * s.pushIds.length + s.pushPermissions.length +
        7 * frameEntries f + settingsEntries f * settingsEntries f + sectionDecodeWork c s f limit +
        2 * limit + 90 := by
  classical
  unfold receiveFrameW
  split
  · simp only [connectionErrorW_work]; omega
  · rename_i r found
    have rows := blockedScan_rows shape
    have pending := pendingOrder_length (shape id r found).1
    have scan := blockedScan_putStream catalog found { r with pending := r.pending ++ [.frame f] }
    simp only [List.length_append, List.length_cons, List.length_nil] at scan
    have processed := processFrameW_work c s id r f duplicates excess repair limit advertised
    have oversized := oversizedHeadersW_work c s id r
    have entries : (if r.kind = .control then 6 * frameEntries f + settingsEntries f * settingsEntries f else 0) ≤
        6 * frameEntries f + settingsEntries f * settingsEntries f := by
      split <;> omega
    simp only [putStreamW]
    split_ifs <;> simp only [connectionErrorW_work] <;> omega

/-! ## Incremental field-section events -/

def receiveSectionRequiredW (c : Config) (s : Connection) (id : Nat) (push : Option Nat)
    (encoded : Nat) : Connection × Nat := by
  classical
  let frame := match push with
    | none => Frame.headers ⟨0, 0, 0, false, 0, []⟩
    | some p => Frame.pushPromise p ⟨0, 0, 0, false, 0, []⟩
  exact match s.streams id with
  | none => let x := connectionErrorW s .streamCreation; (x.1, x.2 + 1)
  | some row =>
    if !row.receivingOpen || row.kind == .ignored then (s, 3)
    else match placementError c s row frame with
    | some error => let x := connectionErrorW s error; (x.1, x.2 + 4)
    | none =>
      match reconstructRequired (settingsValues c.localSettings).table s.qpack.decoding.insertCount encoded with
      | none => let x := connectionErrorW s .decompression; (x.1, x.2 + 5)
      | some required =>
        let count : RequiredSection := ⟨encoded, required, s.qpack.decoding.insertCount, push⟩
        let next := putStream s id { row with pending := [.required count] }
        let scan := blockedScan next
        if BlockedLimitExceeded (settingsValues c.localSettings).blocked (Blocked next) then
          let x := connectionErrorW s .decompression; (x.1, x.2 + (putStreamW s id { row with pending := [.required count] }).2 + scan.2 + 6)
        else (next, (putStreamW s id { row with pending := [.required count] }).2 + scan.2 + 6)

theorem receiveSectionRequiredW_value (c : Config) (s : Connection) (id : Nat) (push : Option Nat)
    (encoded : Nat) :
    (receiveSectionRequiredW c s id push encoded).1 = receiveSectionRequired c s id push encoded := by
  classical
  unfold receiveSectionRequiredW receiveSectionRequired
  dsimp only
  cases s.streams id with
  | none => rfl
  | some row =>
    dsimp only
    split_ifs
    · rfl
    · generalize placementError c s row _ = placed
      cases placed with
      | some error => rfl
      | none =>
        dsimp only
        generalize reconstructRequired _ _ encoded = required
        cases required with
        | none => rfl
        | some required =>
          dsimp only
          split_ifs <;> rfl

theorem receiveSectionRequiredW_work (c : Config) (s : Connection) (id : Nat) (push : Option Nat)
    (encoded : Nat) (catalog : Catalog s) (shape : PendingState s) :
    (receiveSectionRequiredW c s id push encoded).2 ≤ 4 * s.streamIds.length + 20 := by
  classical
  unfold receiveSectionRequiredW
  dsimp only
  split
  · simp only [connectionErrorW_work]; omega
  · rename_i row found
    have rows := blockedScan_rows shape
    split_ifs
    · omega
    · split
      · simp only [connectionErrorW_work]; omega
      · split
        · simp only [connectionErrorW_work]; omega
        · rename_i required _
          have scan := blockedScan_putStream catalog found
            { row with pending := [.required ⟨encoded, required, s.qpack.decoding.insertCount, push⟩] }
          simp only [List.length_cons, List.length_nil] at scan
          simp only [putStreamW]
          split_ifs <;> simp only [connectionErrorW_work] <;> omega

def receiveSectionPrefixW (c : Config) (s : Connection) (id : Nat) (push : Option Nat)
    (pfx : Qpack.Interface.Prefix) : Connection × Nat := by
  classical
  exact match s.streams id with
  | none => (s, 1)
  | some row => match row.pending with
    | [.required count] =>
      if ¬ PrefixReady s id push pfx then (s, 8)
      else if reconstructRequired (settingsValues c.localSettings).table count.arrival count.encoded ≠ some count.required then
        let x := connectionErrorW s .decompression; (x.1, x.2 + 9)
      else match prefixBase count.required pfx.sign pfx.delta with
        | none => let x := connectionErrorW s .decompression; (x.1, x.2 + 10)
        | some base =>
          let put := putStreamW s id { row with pending := [.started ⟨pfx, count.required, base, count.arrival, push⟩] }
          (put.1, put.2 + 10)
    | _ => (s, 3)

theorem receiveSectionPrefixW_value (c : Config) (s : Connection) (id : Nat) (push : Option Nat)
    (pfx : Qpack.Interface.Prefix) :
    (receiveSectionPrefixW c s id push pfx).1 = receiveSectionPrefix c s id push pfx := by
  classical
  unfold receiveSectionPrefixW receiveSectionPrefix
  cases s.streams id with
  | none => rfl
  | some row =>
    dsimp only
    generalize row.pending = pending
    rcases pending with _ | ⟨p, _ | ⟨q, rest⟩⟩
    · rfl
    · cases p with
      | required count =>
        dsimp only
        split_ifs <;> first
          | rfl
          | (rcases hb : prefixBase count.required pfx.sign pfx.delta with _ | base <;> simp only [hb] <;> rfl)
      | _ => rfl
    · cases p <;> rfl

theorem receiveSectionPrefixW_work (c : Config) (s : Connection) (id : Nat) (push : Option Nat)
    (pfx : Qpack.Interface.Prefix) : (receiveSectionPrefixW c s id push pfx).2 ≤ 14 := by
  classical
  unfold receiveSectionPrefixW
  split
  · simp
  · split
    · split_ifs <;> (try split) <;> (try simp only [connectionErrorW_work, putStreamW]) <;> omega
    · simp

/-- Completion checks the section against its frozen prefix (one pass over
its representations), tests the size floor (another), then dispatches. -/
def receiveSectionCompleteW (c : Config) (s : Connection) (id : Nat) (sec : Section)
    (duplicates excess repair : Bool) : Connection × Nat := by
  classical
  exact match s.streams id with
  | none => (s, 1)
  | some row => match row.pending with
    | [.started head] =>
      let screen := 2 * sec.lines.length + 8
      if ¬ SectionCompleteReady s id sec then (s, screen)
      else
        let cleared := { row with pending := [] }
        let put := putStreamW s id cleared
        if ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧ maximum < sec.minimumSize then
          let x := oversizedHeadersW c put.1 id cleared; (x.1, x.2 + put.2 + screen)
        else
          let x := processFrameW c put.1 id cleared (head.frame sec) duplicates excess repair
          (x.1, x.2 + put.2 + screen)
    | _ => (s, 3)

theorem receiveSectionCompleteW_value (c : Config) (s : Connection) (id : Nat) (sec : Section)
    (duplicates excess repair : Bool) :
    (receiveSectionCompleteW c s id sec duplicates excess repair).1 =
      receiveSectionComplete c s id sec duplicates excess repair := by
  classical
  unfold receiveSectionCompleteW receiveSectionComplete
  cases s.streams id with
  | none => rfl
  | some row =>
    dsimp only
    generalize row.pending = pending
    rcases pending with _ | ⟨p, _ | ⟨q, rest⟩⟩
    · rfl
    · cases p with
      | started head =>
        dsimp only
        simp only [putStreamW]
        split_ifs <;> first | rfl | exact oversizedHeadersW_value _ _ _ _ |
          exact processFrameW_value _ _ _ _ _ _ _ _
      | _ => rfl
    · cases p <;> rfl

theorem StartedSection.frame_entries (head : StartedSection) (sec : Section) :
    frameEntries (head.frame sec) = sec.lines.length := by
  unfold StartedSection.frame
  split <;> rfl

theorem receiveSectionCompleteW_work (c : Config) (s : Connection) (id : Nat) (sec : Section)
    (duplicates excess repair : Bool) (limit : Nat)
    (advertised : (settingsValues c.localSettings).fields = some limit)
    (catalog : Catalog s) (shape : PendingState s) :
    (receiveSectionCompleteW c s id sec duplicates excess repair).2 ≤
      23 * s.streamIds.length + 30 * s.pushIds.length + s.pushPermissions.length +
        2 * sec.lines.length + (decodeWithMaximum c.staticTable s.qpack.decoding sec limit).2 +
        2 * limit + 92 := by
  classical
  unfold receiveSectionCompleteW
  split
  · omega
  · rename_i row found
    split
    · rename_i head held
      dsimp only
      have member : id ∈ s.streamIds := (catalog.2 id).2 ⟨row, found⟩
      have message := ((shape id row found).2 (by simp [held])).2
      have oversized := oversizedHeadersW_work c (putStream s id { row with pending := [] }) id
        { row with pending := [] }
      have processed := processFrameW_work c (putStream s id { row with pending := [] }) id
        { row with pending := [] } (head.frame sec) duplicates excess repair limit advertised
      have same : sectionDecodeWork c (putStream s id { row with pending := [] }) (head.frame sec) limit =
          (decodeWithMaximum c.staticTable s.qpack.decoding sec limit).2 := by
        unfold StartedSection.frame
        split <;> rfl
      have entries : (if ({ row with pending := [] } : Stream).kind = .control then
          6 * frameEntries (head.frame sec) + settingsEntries (head.frame sec) * settingsEntries (head.frame sec)
          else 0) = 0 := by
        rcases message with request | ⟨p, pushed⟩
        · simp [request]
        · simp [pushed]
      have ids : (putStream s id { row with pending := [] }).streamIds = s.streamIds := by
        simp [putStream, member]
      have pushIds : (putStream s id { row with pending := [] }).pushIds = s.pushIds := rfl
      have permissions : (putStream s id { row with pending := [] }).pushPermissions = s.pushPermissions := rfl
      rw [same, entries, ids, pushIds, permissions] at processed
      simp only [putStreamW]
      split_ifs <;> omega
    · omega

/-! ## FIN, resumption, stream opening, QPACK streams, reset and stop -/

macro "value_close" : tactic =>
  `(tactic| first
    | rfl
    | exact cancelStreamW_value _ _ _ _ _
    | exact oversizedHeadersW_value _ _ _ _
    | exact processFrameW_value _ _ _ _ _ _ _ _
    | exact rejectPushW_value _ _ _
    | exact abandonW_value _ _ _
    | exact receiveUnknownW_value _ _ _
    | exact emitControlW_value _ _)

def receiveSectionTooLargeW (c : Config) (s : Connection) (id : Nat) : Connection × Nat :=
  match s.streams id with
  | none => (s, 1)
  | some row => let x := oversizedHeadersW c s id row; (x.1, x.2 + 1)

theorem receiveSectionTooLargeW_value (c : Config) (s : Connection) (id : Nat) :
    (receiveSectionTooLargeW c s id).1 = receiveSectionTooLarge c s id := by
  unfold receiveSectionTooLargeW receiveSectionTooLarge
  cases s.streams id with
  | none => rfl
  | some row => exact oversizedHeadersW_value c s id row

theorem receiveSectionTooLargeW_work (c : Config) (s : Connection) (id : Nat) :
    (receiveSectionTooLargeW c s id).2 ≤ 22 := by
  unfold receiveSectionTooLargeW
  split
  · simp
  · rename_i row _
    have := oversizedHeadersW_work c s id row
    simp only
    omega

def processFinishW (c : Config) (s : Connection) (id : Nat) (r : Stream) : Connection × Nat := by
  classical
  exact match r.kind with
  | .control | .encoder | .decoder => let x := connectionErrorW s .closedCritical; (x.1, x.2 + 1)
  | .prefix | .pushPrefix | .ignored => let x := putStreamW s id { r with receivingOpen := false }; (x.1, x.2 + 1)
  | .request | .push _ =>
    if r.receivingOpen = false then (s, 2)
    else if r.receiving.phase = .initial then
      let x := cancelStreamW c (putStream s id { r with receivingOpen := false }) id
        (if ReceivingResponse c r then .message else .requestIncomplete)
      (x.1, x.2 + 6)
    else if r.receiving.phase = .body ∧ ¬ LengthComplete r r.receiving then
      let x := cancelStreamW c (putStream s id { r with receivingOpen := false }) id .message
      (x.1, x.2 + 7)
    else
      let next := putStream s id { r with receivingOpen := false, receiving := { r.receiving with phase := .finished, complete := true } }
      let marked : Connection × Nat := match r.kind with
        | .push push => match next.pushes push with
          | none => (next, 1)
          | some p => let q := putPushW next push { p with delivered := true }; (q.1, q.2 + 1)
        | _ => (next, 0)
      let e := emitW marked.1 [] (if r.tunnel then [.tunnelClosed id false] else [.complete id])
      (e.1, marked.2 + e.2 + 8)

theorem processFinishW_value (c : Config) (s : Connection) (id : Nat) (r : Stream) :
    (processFinishW c s id r).1 = processFinish c s id r := by
  classical
  unfold processFinishW processFinish
  generalize r.kind = kind
  cases kind <;> dsimp only <;> (try rfl)
  all_goals
    split_ifs <;> first
      | value_close
      | (simp only [emitW, putPushW]
         generalize (putStream s id _).pushes _ = found
         cases found <;> rfl)

theorem processFinishW_work (c : Config) (s : Connection) (id : Nat) (r : Stream) :
    (processFinishW c s id r).2 ≤ 27 := by
  classical
  unfold processFinishW
  generalize r.kind = kind
  cases kind <;> dsimp only <;> (try simp [connectionErrorW_work, putStreamW])
  all_goals
    split_ifs
    all_goals first
      | omega
      | (generalize hx : cancelStreamW c _ id _ false = x
         have := hx ▸ cancelStreamW_work _ _ _ _ _
         omega)
      | (simp only [emitW, putPushW]
         (repeat' split) <;> simp)

def receiveFinishW (c : Config) (s : Connection) (id : Nat) : Connection × Nat :=
  match s.streams id with
  | none => (s, 1)
  | some r =>
    if r.receivingOpen = false then (s, 2)
    else if r.pending.any (fun p => match p with | .started _ | .required _ => true | _ => false) then
      let put := putStreamW s id { r with receivingOpen := false, pending := [] }
      let x := connectionErrorW put.1 .frame
      (x.1, put.2 + x.2 + r.pending.length + 3)
    else if r.pending.isEmpty then let x := processFinishW c s id r; (x.1, x.2 + r.pending.length + 4)
    else if .finish ∈ r.pending then (s, 2 * r.pending.length + 5)
    else
      let put := putStreamW s id { r with pending := r.pending ++ [.finish] }
      (put.1, put.2 + 3 * r.pending.length + 6)

theorem receiveFinishW_value (c : Config) (s : Connection) (id : Nat) :
    (receiveFinishW c s id).1 = receiveFinish c s id := by
  unfold receiveFinishW receiveFinish
  cases s.streams id with
  | none => rfl
  | some r =>
    dsimp only
    split_ifs <;> first | rfl | exact processFinishW_value c s id r | contradiction

theorem receiveFinishW_work (c : Config) (s : Connection) (id : Nat) (shape : PendingState s) :
    (receiveFinishW c s id).2 ≤ 40 := by
  unfold receiveFinishW
  split
  · simp
  · rename_i r found
    have pending := pendingOrder_length (shape id r found).1
    have finished := processFinishW_work c s id r
    dsimp only
    split_ifs <;> simp only [putStreamW, connectionErrorW_work] <;> omega

def resumeW (c : Config) (s : Connection) (id : Nat) (rejectDuplicates rejectExcess repair : Bool) :
    Connection × Nat := by
  classical
  exact match s.streams id with
  | none => (s, 1)
  | some r =>
    let screen := r.pending.length + 4
    if ¬ DependenciesPresent s r ∨ ¬ PushReady s r then (s, screen) else
    match r.pending with
    | [] => (s, screen + 1)
    | p :: rest =>
      let r' := { r with pending := rest }
      match p with
      | .frame f =>
        let x := processFrameW c (putStream s id r') id r' f rejectDuplicates rejectExcess repair
        (x.1, x.2 + screen + 3)
      | .finish =>
        let x := processFinishW c (putStream s id r') id r'
        (x.1, x.2 + screen + 3)
      | .started _ => (s, screen + 2)
      | .required _ => (s, screen + 2)

theorem resumeW_value (c : Config) (s : Connection) (id : Nat) (duplicates excess repair : Bool) :
    (resumeW c s id duplicates excess repair).1 = resume c s id duplicates excess repair := by
  classical
  unfold resumeW resume
  cases s.streams id with
  | none => rfl
  | some r =>
    dsimp only
    split_ifs
    · rfl
    · generalize r.pending = pending
      cases pending with
      | nil => rfl
      | cons p rest =>
        cases p <;> dsimp only <;> first | rfl | exact processFrameW_value _ _ _ _ _ _ _ _ |
          exact processFinishW_value _ _ _ _

/-- The decode the oldest retained field section of a stream would cost. -/
def pendingDecode (c : Config) (s : Connection) (id limit : Nat) : Nat :=
  match ((s.streams id).map Stream.pending).getD [] with
  | .frame f :: _ => sectionDecodeWork c s f limit
  | _ => 0

/-- Resumption is one input: the oldest retained item of one stream. A single
encoder instruction triggers no resumption itself (`receiveEncoder_rows`). -/
theorem resumeW_work (c : Config) (s : Connection) (id : Nat) (duplicates excess repair : Bool)
    (limit : Nat) (advertised : (settingsValues c.localSettings).fields = some limit)
    (catalog : Catalog s) (shape : PendingState s) :
    (resumeW c s id duplicates excess repair).2 ≤
      23 * s.streamIds.length + 30 * s.pushIds.length + s.pushPermissions.length +
        pendingDecode c s id limit + 2 * limit + 69 := by
  classical
  unfold resumeW pendingDecode
  split
  · omega
  · rename_i r found
    have pending := pendingOrder_length (shape id r found).1
    have member : id ∈ s.streamIds := (catalog.2 id).2 ⟨r, found⟩
    simp only [found, Option.map_some, Option.getD_some]
    split_ifs
    · omega
    · generalize hp : r.pending = items at pending
      cases items with
      | nil => simp only; omega
      | cons p rest =>
        have message := ((shape id r found).2 (by simp [hp])).2
        have ids : (putStream s id { r with pending := rest }).streamIds = s.streamIds := by
          simp [putStream, member]
        cases p with
        | frame f =>
          have processed := processFrameW_work c (putStream s id { r with pending := rest }) id
            { r with pending := rest } f duplicates excess repair limit advertised
          have entries : (if ({ r with pending := rest } : Stream).kind = .control then
              6 * frameEntries f + settingsEntries f * settingsEntries f else 0) = 0 := by
            rcases message with request | ⟨p, pushed⟩
            · simp [request]
            · simp [pushed]
          have same : sectionDecodeWork c (putStream s id { r with pending := rest }) f limit =
              sectionDecodeWork c s f limit := rfl
          have pushIds : (putStream s id { r with pending := rest }).pushIds = s.pushIds := rfl
          have permissions : (putStream s id { r with pending := rest }).pushPermissions =
              s.pushPermissions := rfl
          rw [entries, same, ids, pushIds, permissions] at processed
          simp only
          omega
        | finish =>
          have := processFinishW_work c (putStream s id { r with pending := rest }) id { r with pending := rest }
          simp only
          omega
        | started _ => simp only; omega
        | required _ => simp only; omega

def peerOpenW (c : Config) (s : Connection) (id : Nat) : Connection × Nat := by
  classical
  exact if s.streams id ≠ none ∨ ¬ VarInt id ∨
    id % 2 = (if c.role = .client then 0 else 1) then let x := connectionErrorW s .streamCreation; (x.1, x.2 + 3)
  else if id % 4 = 1 then let x := connectionErrorW s .streamCreation; (x.1, x.2 + 4)
  else
    if id % 4 = 0 then
      if ∃ n, s.sentGoaway = some n ∧ n ≤ id then
        let x := cancelStreamW c (putStream s id { kind := .request, isLocal := false }) id .requestRejected true
        (x.1, x.2 + 9)
      else let x := putStreamW s id { kind := .request, isLocal := false }; (x.1, x.2 + 7)
    else let x := putStreamW s id { kind := .prefix, isLocal := false, sendingOpen := false }; (x.1, x.2 + 6)

theorem peerOpenW_value (c : Config) (s : Connection) (id : Nat) :
    (peerOpenW c s id).1 = peerOpen c s id := by
  classical
  unfold peerOpenW peerOpen
  split_ifs <;> value_close

theorem peerOpenW_work (c : Config) (s : Connection) (id : Nat) : (peerOpenW c s id).2 ≤ 29 := by
  classical
  unfold peerOpenW
  have := cancelStreamW_work c (putStream s id { kind := .request, isLocal := false }) id .requestRejected true
  split_ifs <;> simp only [connectionErrorW_work, putStreamW] <;> omega

def peerPrefixW (c : Config) (s : Connection) (id kind : Nat) (stopUnknown : Bool) : Connection × Nat :=
  match s.streams id with
  | none => let x := connectionErrorW s .streamCreation; (x.1, x.2 + 1)
  | some r =>
    if r.kind ≠ .prefix then let x := connectionErrorW s .streamCreation; (x.1, x.2 + 2)
    else match kind with
    | 0 =>
      if s.peerControl ≠ none then let x := connectionErrorW s .streamCreation; (x.1, x.2 + 3)
      else ({ putStream s id { r with kind := .control } with peerControl := some id }, 6)
    | 1 =>
      if c.role = .server then let x := connectionErrorW s .streamCreation; (x.1, x.2 + 3)
      else (putStream s id { r with kind := .pushPrefix }, 5)
    | 2 =>
      if s.peerEncoder ≠ none then let x := connectionErrorW s .streamCreation; (x.1, x.2 + 3)
      else ({ putStream s id { r with kind := .encoder } with peerEncoder := some id }, 6)
    | 3 =>
      if s.peerDecoder ≠ none then let x := connectionErrorW s .streamCreation; (x.1, x.2 + 3)
      else ({ putStream s id { r with kind := .decoder } with peerDecoder := some id }, 6)
    | _ =>
      let e := emitW (putStream s id { r with kind := .ignored }) (if stopUnknown then [.stop id .streamCreation] else []) []
      (e.1, e.2 + 5)

theorem peerPrefixW_value (c : Config) (s : Connection) (id kind : Nat) (stopUnknown : Bool) :
    (peerPrefixW c s id kind stopUnknown).1 = peerPrefix c s id kind stopUnknown := by
  unfold peerPrefixW peerPrefix
  cases s.streams id with
  | none => rfl
  | some r =>
    rcases kind with _ | _ | _ | _ | kind <;> dsimp only <;> split_ifs <;> rfl

theorem peerPrefixW_work (c : Config) (s : Connection) (id kind : Nat) (stopUnknown : Bool) :
    (peerPrefixW c s id kind stopUnknown).2 ≤ 8 := by
  unfold peerPrefixW
  split
  · simp [connectionErrorW_work]
  · rcases kind with _ | _ | _ | _ | kind <;> dsimp only <;> split_ifs <;>
      simp [connectionErrorW_work, emitW]

def peerPushIdW (c : Config) (s : Connection) (id push : Nat) : Connection × Nat := by
  classical
  exact match s.streams id with
  | none => let x := connectionErrorW s .streamCreation; (x.1, x.2 + 1)
  | some r =>
    if r.kind ≠ .pushPrefix ∨ c.role ≠ .client then let x := connectionErrorW s .streamCreation; (x.1, x.2 + 2)
    else if ¬ VarInt push ∨ ¬ (∃ n, s.sentMaximumPush = some n ∧ push ≤ n) ∨
      DiscardedPush s push then let x := connectionErrorW s .id; (x.1, x.2 + s.pushPermissions.length + 4)
    else
      let p := (s.pushes push).getD { firstSeen := s.now }
      if p.stream ≠ none then let x := connectionErrorW s .id; (x.1, x.2 + s.pushPermissions.length + 6)
      else
        let next := putPush s push { p with stream := some id }
        let request := (p.fields.getD []).map fun f => f
        let request := if p.repaired then repairFields (normalize request) else normalize request
        let next := putStream next id { r with kind := .push push, requestFields := request }
        let next := { next with pushCount := s.pushCount + if p.fields = none then 1 else 0 }
        let screen := s.pushPermissions.length + 16
        if p.cancelled = true ∨ ∃ bound, s.sentGoaway = some bound ∧ bound ≤ push then
          let x := cancelStreamW c next id .requestCancelled; (x.1, x.2 + screen)
        else (next, screen)

theorem peerPushIdW_value (c : Config) (s : Connection) (id push : Nat) :
    (peerPushIdW c s id push).1 = peerPushId c s id push := by
  classical
  unfold peerPushIdW peerPushId
  cases s.streams id with
  | none => rfl
  | some r =>
    dsimp only
    split_ifs <;> value_close

theorem peerPushIdW_work (c : Config) (s : Connection) (id push : Nat) :
    (peerPushIdW c s id push).2 ≤ s.pushPermissions.length + 36 := by
  classical
  unfold peerPushIdW
  split
  · simp [connectionErrorW_work]
  · dsimp only
    split_ifs
    all_goals (try simp only [connectionErrorW_work])
    all_goals first
      | omega
      | (generalize hx : cancelStreamW c _ id .requestCancelled false = x
         have := hx ▸ cancelStreamW_work _ _ _ _ _
         omega)

/-- RFC 9204 sections 3.2.2 and 4.3: an encoder instruction changes only the
decoding table. It resumes no blocked stream by itself: each blocked stream
resumes in its own `resume` input. -/
def receiveEncoderW (c : Config) (s : Connection) (id : Nat) (i : EncoderInstr) : Connection × Nat :=
  if s.peerEncoder ≠ some id then let x := connectionErrorW s .frameUnexpected; (x.1, x.2 + 1)
  else
    let applied := applyEncoder c.staticTable (settingsValues c.localSettings).table s.qpack.decoding i
    match applied.1 with
    | none => let x := connectionErrorW s .encoderStream; (x.1, x.2 + applied.2 + 1)
    | some t => ({ s with qpack := { s.qpack with decoding := t } }, applied.2 + 2)

theorem receiveEncoderW_value (c : Config) (s : Connection) (id : Nat) (i : EncoderInstr) :
    (receiveEncoderW c s id i).1 = receiveEncoder c s id i := by
  unfold receiveEncoderW receiveEncoder
  split_ifs
  · rfl
  · dsimp only
    rw [applyEncoder_value]
    cases Http3Engine.applyEncoder c.staticTable (settingsValues c.localSettings).table s.qpack.decoding i <;> rfl

theorem receiveEncoderW_work (c : Config) (s : Connection) (id : Nat) (i : EncoderInstr) :
    (receiveEncoderW c s id i).2 ≤
      (applyEncoder c.staticTable (settingsValues c.localSettings).table s.qpack.decoding i).2 + 5 := by
  unfold receiveEncoderW
  split_ifs
  · simp [connectionErrorW_work]
  · dsimp only
    split <;> simp only [connectionErrorW_work] <;> omega

theorem receiveEncoder_rows (c : Config) (s : Connection) (id : Nat) (i : EncoderInstr) :
    (receiveEncoder c s id i).streams = s.streams ∧ (receiveEncoder c s id i).streamIds = s.streamIds := by
  unfold receiveEncoder
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

def receiveDecoderW (s : Connection) (id : Nat) (i : DecoderInstr) : Connection × Nat :=
  if s.peerDecoder ≠ some id then let x := connectionErrorW s .frameUnexpected; (x.1, x.2 + 1)
  else
    let applied := applyDecoder s.qpack i
    match applied.1 with
    | none => let x := connectionErrorW s .decoderStream; (x.1, x.2 + applied.2 + 1)
    | some q => ({ s with qpack := q }, applied.2 + 2)

theorem receiveDecoderW_value (s : Connection) (id : Nat) (i : DecoderInstr) :
    (receiveDecoderW s id i).1 = receiveDecoder s id i := by
  unfold receiveDecoderW receiveDecoder
  split_ifs
  · rfl
  · dsimp only
    rw [applyDecoder_value]
    cases Http3Engine.applyDecoder s.qpack i <;> rfl

theorem receiveDecoderW_work (s : Connection) (id : Nat) (i : DecoderInstr) :
    (receiveDecoderW s id i).2 ≤ 3 * outstandingStorage s.qpack.outstanding + 8 := by
  have := applyDecoder_work s.qpack i
  unfold receiveDecoderW
  split_ifs
  · simp [connectionErrorW_work]
  · dsimp only
    split <;> simp only [connectionErrorW_work] <;> omega

def receiveResetW (c : Config) (s : Connection) (id : Nat) (error : Error) : Connection × Nat :=
  match s.streams id with
  | none => (s, 1)
  | some r =>
    match r.kind with
    | .control | .encoder | .decoder => let x := connectionErrorW s .closedCritical; (x.1, x.2 + 2)
    | .prefix | .pushPrefix | .ignored => let x := putStreamW s id { r with receivingOpen := false }; (x.1, x.2 + 2)
    | .request | .push _ =>
      if r.receivingOpen = false then (s, 3) else
      let code := peerCode c r error
      let r' := { r with receivingOpen := false, pending := [], receiving := if r.receiving.complete then r.receiving else { r.receiving with phase := .abandoned } }
      let a := abandonW c (putStream s id r') id
      let base := a.2 + 8
      if r.tunnel then let x := cancelStreamW c a.1 id .connect; (x.1, x.2 + base)
      else if c.role = .server then let x := emitW a.1 [] [.requestAborted id]; (x.1, x.2 + base)
      else if r.receiving.complete then (a.1, base)
      else
        let x := cancelStreamW c a.1 id code (code == .requestRejected)
        if code = .versionFallback then let e := emitW x.1 [] [.fallback]; (e.1, x.2 + e.2 + base)
        else (x.1, x.2 + base)

theorem receiveResetW_value (c : Config) (s : Connection) (id : Nat) (error : Error) :
    (receiveResetW c s id error).1 = receiveReset c s id error := by
  unfold receiveResetW receiveReset
  cases s.streams id with
  | none => rfl
  | some r =>
    dsimp only
    generalize r.kind = kind
    cases kind <;> dsimp only <;> (try rfl)
    all_goals
      split_ifs <;> simp only [emitW, abandonW_value, cancelStreamW_value]

theorem receiveResetW_work (c : Config) (s : Connection) (id : Nat) (error : Error) :
    (receiveResetW c s id error).2 ≤ 36 := by
  unfold receiveResetW
  split
  · simp
  · rename_i r _
    generalize r.kind = kind
    cases kind <;> dsimp only <;> (try simp [connectionErrorW_work, putStreamW])
    all_goals
      generalize ha : abandonW c _ id = a
      have := ha ▸ abandonW_work _ _ _
      split_ifs
      all_goals first
        | omega
        | (simp only [emitW, List.length_cons, List.length_nil]; omega)
        | (generalize hx : cancelStreamW c a.1 id _ _ = x
           have := hx ▸ cancelStreamW_work _ _ _ _ _
           first
             | omega
             | (simp only [emitW, List.length_cons, List.length_nil]; omega))

def receiveStopW (c : Config) (s : Connection) (id : Nat) (error : Error) : Connection × Nat := by
  classical
  exact match s.streams id with
  | none => (s, 1)
  | some r =>
    match r.kind with
    | .control | .encoder | .decoder => let x := connectionErrorW s .closedCritical; (x.1, x.2 + 2)
    | .prefix | .pushPrefix | .ignored => (s, 2)
    | .request | .push _ =>
      let code := peerCode c r error
      let next := putStream s id { r with sendingOpen := false, peerAskedRejected := r.peerAskedRejected || code == .requestRejected }
      let e := emitW next (if r.sendingOpen then [.reset id code] else []) []
      let base := e.2 + 8
      if r.tunnel then let x := cancelStreamW c e.1 id .connect; (x.1, x.2 + base)
      else if c.role = .client ∧ (code = .requestRejected ∨ code = .requestCancelled) then
        let x := cancelStreamW c e.1 id .requestCancelled (code == .requestRejected); (x.1, x.2 + base)
      else match r.kind with
        | .push push => if c.role = .server ∧ r.sendingOpen = true then
            let x := rejectPushW c e.1 push; (x.1, x.2 + base) else (e.1, base)
        | _ => (e.1, base)

theorem receiveStopW_value (c : Config) (s : Connection) (id : Nat) (error : Error) :
    (receiveStopW c s id error).1 = receiveStop c s id error := by
  classical
  unfold receiveStopW receiveStop
  cases s.streams id with
  | none => rfl
  | some r =>
    dsimp only
    generalize r.kind = kind
    cases kind <;> dsimp only <;> (try rfl)
    all_goals (split_ifs <;> value_close)

theorem receiveStopW_work (c : Config) (s : Connection) (id : Nat) (error : Error) :
    (receiveStopW c s id error).2 ≤ 40 := by
  classical
  unfold receiveStopW
  split
  · simp
  · rename_i r _
    generalize r.kind = kind
    cases kind <;> dsimp only <;> (try simp [connectionErrorW_work])
    all_goals
      have lower : (if r.sendingOpen = true then [Lower.reset id (peerCode c r error)] else []).length ≤ 1 := by
        cases r.sendingOpen <;> simp
      split_ifs
      all_goals simp only [emitW, List.length_cons, List.length_nil]
      all_goals first
        | omega
        | (refine Nat.le_trans (Nat.add_le_add_right (cancelStreamW_work _ _ _ _ _) _) ?_; omega)
        | (refine Nat.le_trans (Nat.add_le_add_right (rejectPushW_work _ _ _) _) ?_; omega)

end Http3Engine.Work

end

#print axioms Http3Engine.Work.processFrameW_value
#print axioms Http3Engine.Work.processFrameW_work
