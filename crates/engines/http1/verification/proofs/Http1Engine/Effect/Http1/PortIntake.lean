import Http1Engine.PortIntakeSpec
import Http1Engine.Effect.Http1.PortRoom
import Library

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok)
open Http1EnginePortRoom (fields_room_length checked_sum checked_after_saturating)
open Http1EnginePorts

namespace Http1EnginePortIntake

section

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
  (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
  {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}
  {now : fictionet_core.Time}

/-- A lower refusal returns the same event and leaves the engine in place. -/
theorem take_below_refused {ev returned : fictionet_interface_byte_stream.Event B}
    (run : Http1.take_below aR aM cB hH kK cC s now ev = ok (.Err returned, next)) :
    returned = ev ∧ next = s := by
  unfold Http1.take_below at run
  obtain ⟨room, _, run⟩ := Library.bind_ok_inv run
  cases room
  · obtain ⟨same, rfl⟩ := Library.ok_pair_inj run
    exact ⟨(core.result.Result.Err.inj same).symm, rfl⟩
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).1

/-- An upper refusal keeps the state and identifies the command it returns. -/
theorem take_above_refused {cmd : Command B H} {returned : CommandRefused B H}
    (run : Http1.take_above aR aM cB hH kK cC s now cmd = ok (.Err returned, next)) :
    next = s ∧ (returned = .Busy cmd ∨ ∃ needed, returned = .Room cmd needed) := by
  unfold Http1.take_above at run
  obtain ⟨room, _, run⟩ := Library.bind_ok_inv run
  cases room
  · obtain ⟨same, rfl⟩ := Library.ok_pair_inj run
    exact ⟨rfl, Or.inl (core.result.Result.Err.inj same).symm⟩
  · obtain ⟨short, _, run⟩ := Library.bind_ok_inv run
    cases short with
    | none =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).1
    | some needed =>
      obtain ⟨same, rfl⟩ := Library.ok_pair_inj run
      exact ⟨rfl, Or.inr ⟨needed, (core.result.Result.Err.inj same).symm⟩⟩


structure CheckedRoom (count : Result (Option Usize)) (startBytes needed : Usize)
    (buffer : B) where
  fields : Usize
  bytes : Slice U8
  counted : count = ok (some fields)
  sum : Usize.checked_add startBytes fields = some needed
  readable : aR.as_ref buffer = ok bytes
  short : bytes.length < needed.val

private theorem checked_room {count : Result (Option Usize)} {startBytes needed : Usize}
    {buffer : B}
    (read : (do
      let fields ← count
      match fields with
      | none => ok none
      | some fields =>
        match Usize.checked_add startBytes fields with
        | none => ok none
        | some needed =>
          let bytes ← aR.as_ref buffer
          if Slice.len bytes < needed then ok (Usize.checked_add startBytes fields) else ok none) = ok (some needed)) :
    Nonempty (CheckedRoom aR count startBytes needed buffer) := by
  obtain ⟨fields, countRead, read⟩ := Http1EngineLengthBody.bind_eq_ok.mp read
  cases fields with
  | none => simp at read
  | some fields =>
    cases added : Usize.checked_add startBytes fields with
    | none => simp [added] at read
    | some exactSize =>
      simp only [added] at read
      obtain ⟨bytes, bytesRead, read⟩ := Http1EngineLengthBody.bind_eq_ok.mp read
      split at read
      · rename_i short
        have same : exactSize = needed := Option.some.inj (Library.ok_inj read)
        subst exactSize
        have h := (UScalar.lt_equiv (Slice.len bytes) needed).mp short
        rw [Slice.len_val] at h
        exact ⟨{
          fields, bytes
          counted := countRead
          sum := added
          readable := bytesRead
          short := h
        }⟩
      · simp at read

private theorem checked_response {count : Result (Option Usize)} {start needed : Usize} {buffer : B}
    (read : (do
      let fields ← count
      let size ← match fields with
        | none => ok none
        | some used => ok (Usize.checked_add start used)
      match size with
      | none => ok none
      | some required =>
        let bytes ← aR.as_ref buffer
        if Slice.len bytes < required then ok size else ok none) = ok (some needed)) :
    Nonempty (CheckedRoom aR count start needed buffer) := by
  obtain ⟨fields, measured, read⟩ := bind_eq_ok.mp read
  apply checked_room aR
  cases fields <;> simpa only [measured, bind_ok] using read

private theorem counted_section {head : H} {lines used : Usize}
    (read : rules.fields_room hH head lines = ok (some used)) :
    FieldSectionBytes hH head used.val ∧ 0 < used.val := by
  obtain ⟨counted⟩ := fields_room_length hH head read
  have size := counted.total
  refine ⟨⟨counted.octets, counted.count, counted.lengths, ?_⟩, by omega⟩
  refine ⟨counted.octetsRead, counted.countRead, counted.lengthCount, ?_⟩
  refine ⟨?_, size⟩
  intro i inRange
  obtain ⟨line⟩ := counted.fields i inRange
  refine ⟨line.field, line.nameView.length, line.valueView.length, ?_⟩
  refine ⟨line.found, ⟨line.nameView, line.nameRead, rfl⟩, ⟨line.valueView, line.valueRead, rfl⟩, line.size⟩

/-- The readable buffer of a command and the exact room its count reports. -/
structure ShortRoomCount (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (cmd : Command B H) (needed : Usize) where
  counted : CommandRoomBytes hH s cmd needed.val
  old : B
  replace : B → Command B H
  octets : Slice U8
  buffer : commandBuffer cmd = some (old, replace)
  readable : aR.as_ref old = ok octets
  short : octets.length < needed.val

theorem short_room_counts {cmd : Command B H} {needed : Usize}
    (read : rules.Http1.short_room aR aM cB hH kK cC s cmd = ok (some needed)) :
    ∃ count : ShortRoomCount aR hH s cmd needed,
      ∀ buffer bytes, aR.as_ref buffer = ok bytes → needed.val ≤ bytes.length →
        rules.Http1.short_room aR aM cB hH kK cC s (count.replace buffer) = ok none := by
  have enough (bytes : Slice U8) (fits : needed.val ≤ bytes.length) : ¬ Slice.len bytes < needed := by
    intro short
    exact (Nat.not_lt_of_ge fits) (by simpa only [Slice.len_val] using (UScalar.lt_equiv _ _).mp short)
  have live : s.connection.live = true := by
    unfold rules.Http1.short_room at read
    split at read
    · assumption
    · simp at read
  unfold rules.Http1.short_room at read
  simp only [live, ↓reduceIte] at read
  cases cmd with
  | Request head context method target version room kind wait =>
    obtain ⟨octets, octetsRead, read⟩ := bind_eq_ok.mp read
    obtain ⟨methodView, methodRead, read⟩ := bind_eq_ok.mp read
    obtain ⟨targetView, targetRead, read⟩ := bind_eq_ok.mp read
    simp only [lift, bind_ok] at read
    obtain ⟨checked⟩ := checked_room aR read
    obtain ⟨fields, positive⟩ := counted_section hH checked.counted
    have total := checked_after_saturating positive checked.sum
    refine ⟨{
      counted := ?_
      old := room
      replace := _
      octets := checked.bytes
      buffer := rfl
      readable := checked.readable
      short := checked.short
    }, ?_⟩
    · refine ⟨octets, methodView.length, targetView.length, ?_⟩
      refine ⟨checked.fields.val, octetsRead, ⟨methodView, methodRead, rfl⟩, ?_⟩
      refine ⟨⟨targetView, targetRead, rfl⟩, fields, ?_⟩
      have fixed : (12#usize).val = 12 := rfl
      simp only [Slice.len_val] at total
      change needed.val = (12#usize).val + methodView.length + targetView.length + checked.fields.val at total
      omega
    · intro buffer bytes readable fits
      simp only [rules.Http1.short_room, live, ↓reduceIte, octetsRead, methodRead, targetRead,
        lift, bind_ok, checked.counted, checked.sum, readable, enough bytes fits]
  | Response head context version status reason room kind drain =>
    simp only [rules.Http1.response_length, Aeneas.Std.bind_assoc] at read
    obtain ⟨octets, octetsRead, read⟩ := bind_eq_ok.mp read
    obtain ⟨reasonView, reasonRead, read⟩ := bind_eq_ok.mp read
    obtain ⟨facts, factsRead, read⟩ := bind_eq_ok.mp read
    obtain ⟨oldest, oldestRead, read⟩ := bind_eq_ok.mp read
    obtain ⟨extra, extraRead, read⟩ := bind_eq_ok.mp read
    simp only [lift, bind_ok] at read
    obtain ⟨checked⟩ := checked_response aR read
    obtain ⟨fields, positive⟩ := counted_section hH checked.counted
    have total := checked_after_saturating positive checked.sum
    refine ⟨{
      counted := ?_
      old := room
      replace := _
      octets := checked.bytes
      buffer := rfl
      readable := checked.readable
      short := checked.short
    }, ?_⟩
    case refine_1 =>
      refine ⟨octets, reasonView.length, checked.fields.val, ?_⟩
      refine ⟨extra.val, octetsRead, ⟨reasonView, reasonRead, rfl⟩, ?_⟩
      refine ⟨fields, ?_, ?_⟩
      · cases oldest with
        | none =>
          have zero : extra = 0#usize := (Library.ok_inj extraRead).symm
          simp [AddsClose, oldestRead, zero]
        | some exchange =>
          classical
          let eligible := 200#u16 ≤ status ∧
            (exchange.asked ≠ .Connect ∨ ¬ status ≤ 299#u16) ∧ facts.connection.close = false
          have normalized :
              (if eligible then do
                let closes ← rules.closes_response exchange facts kind version drain
                if closes then ok 19#usize else ok 0#usize
              else ok 0#usize) = ok extra := by
            cases exchange
            rename_i asked closed received work upgrade error traits expect
            cases asked <;>
              by_cases lo : 200#u16 ≤ status <;> by_cases hi : status ≤ 299#u16 <;>
              by_cases close : facts.connection.close = true <;>
              simp [eligible, lo, hi, close, lift] at extraRead ⊢ <;> exact extraRead
          have adds : AddsClose hH s head status version kind drain ↔
              eligible ∧ rules.closes_response exchange facts kind version drain = ok true := by
            simp [AddsClose, oldestRead, factsRead, eligible, UScalar.le_equiv]
          by_cases good : eligible
          · rw [ite_eq_left good] at normalized
            obtain ⟨closes, computed, normalized⟩ := bind_eq_ok.mp normalized
            cases closes
            · right
              refine ⟨fun h => ?_, ?_⟩
              · have same := Library.ok_inj (computed.symm.trans (adds.mp h).2)
                cases same
              · exact congrArg UScalar.val (Library.ok_inj normalized).symm
            · left
              exact ⟨adds.mpr ⟨good, computed⟩, congrArg UScalar.val (Library.ok_inj normalized).symm⟩
          · rw [ite_eq_right good] at normalized
            exact .inr ⟨fun h => good (adds.mp h).1, congrArg UScalar.val (Library.ok_inj normalized).symm⟩
      · have fixed: (15#usize).val = 15 := rfl
        simp only [Slice.len_val] at total
        change needed.val = (15#usize).val + reasonView.length + extra.val + checked.fields.val at total
        omega
    · intro buffer bytes readable fits
      simp only [lift, bind_ok] at extraRead
      simp only [rules.Http1.short_room, rules.Http1.response_length, live, ↓reduceIte, octetsRead, reasonRead, factsRead,
        oldestRead, bind_ok, extraRead, lift, checked.counted, checked.sum, readable, enough bytes fits]
  | FinishWith trailers room =>
    simp only [lift, bind_ok] at read
    obtain ⟨checked⟩ := checked_room aR read
    obtain ⟨fields, _⟩ := counted_section hH checked.counted
    have total := checked_sum checked.sum
    change needed.val = (3#usize).val + checked.fields.val at total
    refine ⟨{
      counted := ⟨checked.fields.val, fields, total⟩
      old := room
      replace := _
      octets := checked.bytes
      buffer := rfl
      readable := checked.readable
      short := checked.short
    }, ?_⟩
    intro buffer bytes readable fits
    simp only [rules.Http1.short_room, live, ↓reduceIte, lift, bind_ok, checked.counted, checked.sum, readable,
      enough bytes fits]
  | Content _ | Finish | Process _ | Processed _ | Close => simp at read

/-- With enough space, the retry reaches the timed command handler. -/
theorem intake_room_retry_branch {cmd returned : Command B H} {needed : Usize}
    (refused : Http1.take_above aR aM cB hH kK cC s now cmd =
      ok (.Err (.Room returned needed), next)) :
    ∃ count : ShortRoomCount aR hH s cmd needed,
      returned = cmd ∧ next = s ∧
        ∀ buffer bytes, aR.as_ref buffer = ok bytes → needed.val ≤ bytes.length →
          Http1.take_above aR aM cB hH kK cC s now (count.replace buffer) = (do
            let timed ← rules.Http1.time aR aM cB hH kK cC s now
            let final ← rules.Http1.command aR aM cB hH kK cC timed (count.replace buffer)
            ok (.Ok (), final)) := by
  unfold Http1.take_above at refused
  obtain ⟨hasRoom, roomRead, refused⟩ := bind_eq_ok.mp refused
  cases hasRoom with
  | false => simp at refused
  | true =>
    simp only [↓reduceIte] at refused
    obtain ⟨count, preflight, refused⟩ := bind_eq_ok.mp refused
    cases count with
    | none =>
      obtain ⟨_, _, refused⟩ := bind_eq_ok.mp refused
      obtain ⟨_, _, refused⟩ := bind_eq_ok.mp refused
      have same := Library.ok_inj refused
      cases same
    | some count =>
      have same := Library.ok_inj refused
      have answer := (Prod.mk.inj same).1
      have state := (Prod.mk.inj same).2
      obtain ⟨item, size⟩ := CommandRefused.Room.inj (core.result.Result.Err.inj answer)
      subst returned next count
      obtain ⟨count, fits⟩ := short_room_counts aR aM cB hH kK cC preflight
      refine ⟨count, rfl, rfl, ?_⟩
      intro buf bytes view len
      simp only [Http1.take_above, roomRead, bind_ok, ↓reduceIte, fits buf bytes view len]

/-- The room refusal exposes the preflight count and the effect of replacing its buffer. -/
theorem intake_room_effect {cmd returned : Command B H} {needed : Usize}
    (refused : Http1.take_above aR aM cB hH kK cC s now cmd =
      ok (.Err (.Room returned needed), next)) :
    ∃ count : ShortRoomCount aR hH s cmd needed,
      returned = cmd ∧ next = s ∧
        ∀ buffer bytes, aR.as_ref buffer = ok bytes → needed.val ≤ bytes.length →
          ∀ rejected again after, Http1.take_above aR aM cB hH kK cC s now (count.replace buffer) ≠
            ok (.Err (.Room rejected again), after) := by
  obtain ⟨count, item, state, retry⟩ := intake_room_retry_branch aR aM cB hH kK cC refused
  refine ⟨count, item, state, fun buf bytes view len rejected again after impossible => ?_⟩
  rw [retry buf bytes view len] at impossible
  obtain ⟨_, _, impossible⟩ := bind_eq_ok.mp impossible
  obtain ⟨_, _, impossible⟩ := bind_eq_ok.mp impossible
  cases Library.ok_inj impossible


end

end Http1EnginePortIntake
