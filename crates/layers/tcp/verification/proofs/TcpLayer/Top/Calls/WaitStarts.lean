import TcpProtoSpec.SendStream
import RfcFormTcpReading
import TcpProtoSpec.ZeroWindow

/-! # The time without an answer counts from no earlier than a segment that went

"When the number of transmissions of the same segment reaches a threshold R2 greater than R1, close the connection" (RFC
9293 3.8.3). The time that R2 compares starts at a segment sent, at one that the layer below put off (`StartsWait`), or at
an ACK, which comes after such a segment. So R2 is a millisecond over three minutes after one, for a SYN and for text
alike, unless the user set another (`wait_of_r2`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.SendStream TcpProtoSpec.ZeroWindow

set_option autoImplicit false

namespace TcpTop

variable {Message : Type} {a : Agreed} {tr : List (Entry Message)} {y : UInt32} {f : Nat}

/-- A segment sent, not a reset, or one that the layer below put off: the time without an answer counts from it. -/
def StartsWait : Entry Message → Prop
  | .sent x _ => x.seg.header.flags.rst = false
  | .lowerDeferred .. => True
  | _ => False

/-- A segment of the log went, or was put off, no later than `f`. -/
def WentBy (tr : List (Entry Message)) (f : Nat) : Prop := ∃ e ∈ tr, StartsWait e ∧ e.time ≤ f

theorem WentBy.append {more : List (Entry Message)} (went : WentBy tr f) : WentBy (tr ++ more) f :=
  went.imp fun _ there => ⟨List.mem_append_left _ there.1, there.2⟩

private theorem times_init {e : Entry Message} (times : EntryTimesOk (tr ++ [e])) : EntryTimesOk tr :=
  fun i j less x y first second => times i j less x y
    (List.getElem?_append_left (List.getElem?_eq_some_iff.mp first).1 ▸ first)
    (List.getElem?_append_left (List.getElem?_eq_some_iff.mp second).1 ▸ second)

/-- What went before the last entry of the log went by its time. -/
private theorem went_before {e : Entry Message} (times : EntryTimesOk (tr ++ [e])) (went : ∃ x ∈ tr, StartsWait x) :
    WentBy (tr ++ [e]) e.time := by
  obtain ⟨x, there, starts⟩ := went
  obtain ⟨i, inside, rfl⟩ := List.mem_iff_getElem.mp there
  exact ⟨_, List.mem_append_left _ there, starts, times i tr.length inside _ _
    ((List.getElem?_append_left inside).trans (List.getElem?_eq_getElem inside)) List.getElem?_concat_length⟩

private theorem went_last {e : Entry Message} (starts : StartsWait e) : WentBy (tr ++ [e]) e.time :=
  ⟨e, by simp, starts, le_rfl⟩

/-- An ISS was chosen by a segment that went. -/
private theorem went_of_iss (shape : ShapeOk tr) (selected : (sndState a (proj tr)).iss.isSome = true) : ∃ e ∈ tr, StartsWait e := by
  induction tr using List.reverseRecOn with
  | nil => cases selected
  | append_singleton tr e ih =>
    by_cases starts : StartsWait e
    · exact ⟨e, by simp, starts⟩
    suffices (sndState a (proj tr)).iss.isSome = true from
      (ih (fun x there => shape x (List.mem_append_left _ there)) this).imp fun _ there => ⟨List.mem_append_left _ there.1, there.2⟩
    rw [proj_append] at selected
    cases is : e.event? with
    | none => simpa [proj, is] using selected
    | some w =>
      rw [show proj [e] = [w] by simp [proj, is], sndState_append] at selected
      have here := shape e (by simp)
      cases e with
      | user t call => cases call <;> cases is; exact selected
      | wire => cases is; grind [sndStep, cases Event]
      | sent | received => cases is; grind [sndStep, StartsWait]
      | _ => cases is

theorem stalled_went (shape : ShapeOk tr) (times : EntryTimesOk tr) (stalled : stalledSince a tr y = some f) : WentBy tr f := by
  induction tr using List.reverseRecOn generalizing f with
  | nil => cases stalled
  | append_singleton tr e ih =>
    have old {f} (was : stalledSince a tr y = some f) : WentBy (tr ++ [e]) f := (ih (fun x there => shape x (List.mem_append_left _ there)) (times_init times) was).append
    rw [stalledSince_append_singleton] at stalled
    cases e with
    | received r m =>
      have out : outstanding (sndState a (proj (tr ++ [.received r m]))) y = true := by
        by_contra out; simp [out] at stalled
      obtain ⟨x, there, starts⟩ := went_of_iss shape (Bool.and_eq_true_iff.mp out).1
      have came := went_before times ⟨x, (List.mem_append.mp there).resolve_right fun is => by
        rw [List.mem_singleton.mp is] at starts; exact starts, starts⟩
      grind [Entry.time]
    | sent x m =>
      have sent (stream : streamSend a (proj tr) x.seg = true) : WentBy (tr ++ [.sent x m]) x.t :=
        went_last (by simpa [StartsWait] using (Bool.and_eq_true_iff.mp stream).1)
      cases was : stalledSince a tr y <;> grind
    | _ => grind

theorem deferred_went (times : EntryTimesOk tr) {d : DeferredSend} (origin : deferredRtoOrigin a tr = some d) :
    WentBy tr d.time ∧ ∀ f, d.probe = some f → WentBy tr f := by
  induction tr using List.reverseRecOn generalizing d with
  | nil => cases origin
  | append_singleton tr e ih =>
    have old {d} (was : deferredRtoOrigin a tr = some d) :
        WentBy (tr ++ [e]) d.time ∧ ∀ f, d.probe = some f → WentBy (tr ++ [e]) f :=
      (ih (times_init times) was).imp .append fun probe f is => (probe f is).append
    have came (none_ : deferredRtoOrigin a tr ≠ none) : WentBy (tr ++ [e]) e.time :=
      let ⟨_, was⟩ := Option.ne_none_iff_exists'.mp none_
      went_before times ((ih (times_init times) was).1.imp fun _ there => ⟨there.1, there.2.1⟩)
    unfold deferredRtoOrigin at origin old came
    rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil] at origin
    generalize List.foldl _ none (prefixes tr) = was at origin old came
    cases e with
    | lowerDeferred t seq syn =>
      have put : WentBy (tr ++ [.lowerDeferred t seq syn]) t := went_last trivial
      rcases was with - | ⟨_, _, _, _ | _⟩ <;> grind
    | _ => cases was <;> grind [Entry.time]

theorem probe_went (probes : (probeTransmissions a tr y).2 = some f) : WentBy tr f := by
  induction tr using List.reverseRecOn generalizing f with
  | nil => cases probes
  | append_singleton tr e ih =>
    have old {f} (was : (probeTransmissions a tr y).2 = some f) : WentBy (tr ++ [e]) f := (ih was).append
    unfold probeTransmissions at probes old
    rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil] at probes
    generalize List.foldl _ (0, none) (prefixes tr) = was at probes old
    obtain ⟨n, was⟩ := was
    cases e with
    | sent x m =>
      have sent (stream : streamSend a (proj tr) x.seg = true) : WentBy (tr ++ [.sent x m]) x.t :=
        went_last (by simpa [StartsWait] using (Bool.and_eq_true_iff.mp stream).1)
      cases was <;> grind
    | _ => grind

theorem ordinaryStall_went (shape : ShapeOk tr) (times : EntryTimesOk tr) (stalled : ordinaryRtoStallSince a tr y = some f) :
    WentBy tr f := by
  rcases Option.or_eq_some_iff.mp stalled with put | ⟨-, went⟩
  · obtain ⟨d, found, rfl⟩ := Option.map_eq_some_iff.mp put
    exact (deferred_went times (Option.filter_eq_some_iff.mp found).1).1
  · exact stalled_went shape times went

theorem rtoStall_went (shape : ShapeOk tr) (times : EntryTimesOk tr) (stalled : rtoStallSince a tr y = some f) : WentBy tr f := by
  unfold rtoStallSince at stalled
  split at stalled
  · rcases Option.or_eq_some_iff.mp stalled with put | ⟨-, went⟩
    · obtain ⟨d, found, probe⟩ := Option.bind_eq_some_iff.mp put
      exact (deferred_went times (Option.filter_eq_some_iff.mp found).1).2 f probe
    · exact probe_went went
  · exact ordinaryStall_went shape times stalled

/-- The first unanswered probe of a closed window went, or was put off. -/
theorem windowProbe_went (first : (windowProbes a tr).2.2 = some f) : WentBy tr f := by
  induction tr using List.reverseRecOn generalizing f with
  | nil => cases first
  | append_singleton tr e ih =>
    have old {f} (was : (windowProbes a tr).2.2 = some f) : WentBy (tr ++ [e]) f := (ih was).append
    unfold windowProbes at first old
    rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil] at first
    generalize List.foldl _ (0, 0, none) (prefixes tr) = was at first old
    obtain ⟨n, k, was⟩ := was
    cases e with
    | sent x m =>
      have sent (probe : isWindowProbe a tr x.seg = true) : WentBy (tr ++ [.sent x m]) x.t :=
        went_last (Bool.eq_false_iff.mpr fun reset => by simp [isWindowProbe_false_of_reset reset] at probe)
      cases was <;> grind
    | lowerDeferred t seq syn =>
      have put : WentBy (tr ++ [.lowerDeferred t seq syn]) t := went_last trivial
      cases was <;> grind
    | _ => grind

/-- R2 stays the one of the profile when no call sets another. -/
theorem r2_kept (calls : ∀ e ∈ tr, ∀ t r2, e ≠ .user t (.setR2 r2)) :
    r2Now tcpEndpointConfig tr = tcpEndpointConfig.r2 := by
  have none_ : lastCall tr (fun | .setR2 r => some r | _ => none) = none := by
    unfold lastCall
    grind
  exact congrArg (Option.getD · tcpEndpointConfig.r2) none_

/-- **R2 is a millisecond over three minutes after a segment that went**, unless the user set another. -/
theorem wait_of_r2 (shape : ShapeOk tr) (times : EntryTimesOk tr)
    (kept : r2Now tcpEndpointConfig tr = tcpEndpointConfig.r2) {t : Nat} {r2 : Threshold}
    (limit : (thresholds tcpEndpointConfig a tr y).2 = some r2) (hit : reached a tr y t r2 = true) :
    ∃ e ∈ tr, StartsWait e ∧ e.time + 180001 ≤ t := by
  obtain rfl : r2 = .timeoutsAndElapsed 4 180001 := by
    unfold thresholds at limit
    rw [kept] at limit
    dsimp only at limit
    split at limit <;> exact (Option.some.inj limit).symm
  simp only [reached, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at hit
  obtain ⟨-, f, stalled, late⟩ := hit
  obtain ⟨e, inside, starts, before⟩ := rtoStall_went shape times stalled
  exact ⟨e, inside, starts, by omega⟩

/-- `wait_of_r2` for the probes of a closed window. -/
theorem wait_of_probes_r2 (kept : r2Now tcpEndpointConfig tr = tcpEndpointConfig.r2) {t : Nat} {r2 : Threshold}
    (limit : (windowThresholds tcpEndpointConfig tr).2 = some r2) (hit : windowProbesReached a tr t r2 = true) :
    ∃ e ∈ tr, StartsWait e ∧ e.time + 180001 ≤ t := by
  obtain rfl : r2 = .timeoutsAndElapsed 4 180001 := by
    rw [windowThresholds, kept] at limit
    exact (Option.some.inj limit).symm
  simp only [windowProbesReached, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at hit
  obtain ⟨-, f, first, late⟩ := hit
  obtain ⟨e, inside, starts, before⟩ := windowProbe_went first
  exact ⟨e, inside, starts, by omega⟩

#print axioms wait_of_r2

end TcpTop
