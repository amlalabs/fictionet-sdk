import QuicConnProgress

/-!
# QUIC connection: bytes in flight are the rows' bytes

RFC 9002 sections 2, 7 and Appendix B.2 (bytes_in_flight): "The sum of the
size in bytes of all sent packets that contain at least one ack-eliciting or
PADDING frame and have not been acknowledged or declared lost." In every
reachable state `Machine.inFlight` is exactly that sum over the sent table
(`FlightBytes`), for the current congestion epoch (RFC 9000 section 9.4).
-/

namespace QuicConnSpec

open QuicSpec

/-- The bytes a row counts in flight in congestion epoch `epoch`. -/
def rowFlight (epoch : Nat) (row : Option Sent) : Nat :=
  (row.map (fun r => if r.epoch = epoch then OutstandingBytes r else 0)).getD 0

/-- The bytes the rows below `bound` count in flight. -/
def tableFlight (table : Nat → Option Sent) (epoch bound : Nat) : Nat :=
  ((List.range bound).map (fun n => rowFlight epoch (table n))).sum

theorem space_flight_table (s : Machine) (sp : Space) :
    SpaceFlight s sp = tableFlight (s.sent sp) s.pathEpoch (s.next sp) := rfl

theorem table_flight_succ (table : Nat → Option Sent) (e b : Nat) :
    tableFlight table e (b + 1) = tableFlight table e b + rowFlight e (table b) := by
  simp [tableFlight, List.range_succ]

theorem table_flight_congr {table table' : Nat → Option Sent} {e b : Nat}
    (h : ∀ n, n < b → table n = table' n) : tableFlight table e b = tableFlight table' e b := by
  induction b with
  | zero => rfl
  | succ b ih =>
      rw [table_flight_succ, table_flight_succ, ih (fun n lt => h n (by omega)), h b (by omega)]

theorem table_flight_extend {table : Nat → Option Sent} {e b b' : Nat} (le : b ≤ b')
    (h : ∀ n, b ≤ n → table n = none) : tableFlight table e b' = tableFlight table e b := by
  induction le with
  | refl => rfl
  | step le ih => rw [table_flight_succ, ih, h _ le]; simp [rowFlight]

theorem row_le_table {table : Nat → Option Sent} {e b n : Nat} (lt : n < b) :
    rowFlight e (table n) ≤ tableFlight table e b := by
  induction b with
  | zero => omega
  | succ b ih =>
      rw [table_flight_succ]
      by_cases eq : n = b
      · subst eq; omega
      · have := ih (by omega); omega

theorem table_flight_set {table : Nat → Option Sent} {e b n : Nat} (v : Option Sent) (lt : n < b) :
    tableFlight (setAt table n v) e b + rowFlight e (table n) =
      tableFlight table e b + rowFlight e v := by
  induction b with
  | zero => omega
  | succ b ih =>
      rw [table_flight_succ, table_flight_succ]
      by_cases eq : n = b
      · subst eq
        have same : tableFlight (setAt table n v) e n = tableFlight table e n :=
          table_flight_congr (fun k lt => by simp [setAt, Nat.ne_of_lt lt])
        rw [same, setAt_same]; omega
      · have step := ih (by omega)
        have other : setAt table n v b = table b := by simp [setAt, Ne.symm eq]
        rw [other]; omega

theorem table_flight_none (e b : Nat) : tableFlight (fun _ => none) e b = 0 := by
  induction b with
  | zero => rfl
  | succ b ih => rw [table_flight_succ, ih]; rfl

theorem table_flight_stale {table : Nat → Option Sent} {e : Nat} (b : Nat)
    (h : ∀ n r, table n = some r → r.epoch ≠ e) : tableFlight table e b = 0 := by
  induction b with
  | zero => rfl
  | succ b ih =>
      rw [table_flight_succ, ih]
      cases row : table b with
      | none => rfl
      | some r => simp [rowFlight, h b r row]

/-- RFC 9002 section 2 and Appendix B.2; RFC 9000 section 9.4: rows exist only
below the next packet number, no row is of a later congestion epoch, and the
bytes in flight are the rows' bytes. -/
structure FlightFacts (s : Machine) : Prop where
  below : ∀ sp n, s.next sp ≤ n → s.sent sp n = none
  epoch : ∀ sp n r, s.sent sp n = some r → r.epoch ≤ s.pathEpoch
  flight : s.inFlight = FlightBytes s

/-- What `FlightFacts` reads. -/
def FlightView (s : Machine) := (s.next, s.sent, s.pathEpoch, s.inFlight)

theorem FlightFacts.of_view {s t : Machine} (f : FlightFacts s) (v : FlightView t = FlightView s) :
    FlightFacts t := by
  simp only [FlightView, Prod.mk.injEq] at v
  obtain ⟨n, st, e, fl⟩ := v
  refine ⟨?_, ?_, ?_⟩
  · rw [n, st]; exact f.below
  · rw [st, e]; exact f.epoch
  · have current : CurrentBytes t = CurrentBytes s := by
      funext r; simp only [CurrentBytes, e]
    rw [fl, f.flight]; simp only [FlightBytes, SpaceFlight, n, st, current]

private theorem flight_bytes_delta {s t : Machine} (sp : Space) {a b : Nat}
    (next : t.next = s.next) (epoch : t.pathEpoch = s.pathEpoch)
    (sent : ∀ sp', sp' ≠ sp → t.sent sp' = s.sent sp')
    (own : SpaceFlight t sp + a = SpaceFlight s sp + b) : FlightBytes t + a = FlightBytes s + b := by
  have other : ∀ sp', sp' ≠ sp → SpaceFlight t sp' = SpaceFlight s sp' := by
    intro sp' ne
    rw [space_flight_table, space_flight_table, next, epoch, sent sp' ne]
  unfold FlightBytes
  cases sp
  · have h1 := other .handshake (by simp); have h2 := other .application (by simp); omega
  · have h1 := other .initial (by simp); have h2 := other .application (by simp); omega
  · have h1 := other .initial (by simp); have h2 := other .handshake (by simp); omega

/-- RFC 9002 section 6.4: a discarded space's rows leave the flight. -/
theorem FlightFacts.cleared {s t : Machine} (sp : Space) (f : FlightFacts s)
    (next : t.next = s.next) (epoch : t.pathEpoch = s.pathEpoch)
    (sent : t.sent = setAt s.sent sp (fun _ => none))
    (flight : t.inFlight = s.inFlight - SpaceFlight s sp) : FlightFacts t := by
  refine ⟨?_, ?_, ?_⟩
  · intro sp' n le
    rw [sent]
    by_cases eq : sp' = sp
    · subst eq; rw [setAt_same]
    · rw [setAt_other _ _ _ _ eq]; exact f.below sp' n (by rw [next] at le; exact le)
  · intro sp' n r h
    rw [sent] at h
    by_cases eq : sp' = sp
    · subst eq; rw [setAt_same] at h; cases h
    · rw [setAt_other _ _ _ _ eq] at h; rw [epoch]; exact f.epoch sp' n r h
  · have own : SpaceFlight t sp + SpaceFlight s sp = SpaceFlight s sp + 0 := by
      have zero : SpaceFlight t sp = 0 := by
        rw [space_flight_table, sent, setAt_same]; exact table_flight_none _ _
      omega
    have total := flight_bytes_delta sp next epoch
      (fun sp' ne => by rw [sent, setAt_other _ _ _ _ ne]) own
    have part : SpaceFlight s sp ≤ FlightBytes s := by unfold FlightBytes; cases sp <;> omega
    rw [flight, f.flight]; omega

/-- RFC 9000 section 9.4: after a congestion reset nothing is in flight. -/
theorem FlightFacts.reset {s t : Machine} (f : FlightFacts s) (next : t.next = s.next)
    (sent : t.sent = s.sent) (epoch : t.pathEpoch = s.pathEpoch + 1) (flight : t.inFlight = 0) :
    FlightFacts t := by
  refine ⟨?_, ?_, ?_⟩
  · rw [next, sent]; exact f.below
  · intro sp n r h; rw [sent] at h; have := f.epoch sp n r h; omega
  · have zero : ∀ sp, SpaceFlight t sp = 0 := fun sp => by
      rw [space_flight_table, sent, epoch]
      exact table_flight_stale _ (fun n r h => by have := f.epoch sp n r h; omega)
    rw [flight]; unfold FlightBytes; rw [zero, zero, zero]

/-- RFC 9002 sections 2 and 7: a verdict takes the packet's bytes out once. -/
theorem FlightFacts.settled {s t : Machine} {sp : Space} {n : Nat} {r r' : Sent} (f : FlightFacts s)
    (row : s.sent sp n = some r)
    (next : t.next = s.next) (epoch : t.pathEpoch = s.pathEpoch)
    (sent : t.sent = setAt s.sent sp (setAt (s.sent sp) n (some r')))
    (flight : t.inFlight = s.inFlight - CurrentBytes s r)
    (same : r'.epoch = r.epoch) (zero : OutstandingBytes r' = 0) : FlightFacts t := by
  have lt : n < s.next sp := by
    apply Classical.byContradiction
    intro ge
    have none_ := f.below sp n (by omega)
    rw [row] at none_; cases none_
  refine ⟨?_, ?_, ?_⟩
  · intro sp' m le
    rw [next] at le
    rw [sent]
    by_cases eq : sp' = sp
    · subst eq
      have ne : m ≠ n := by omega
      rw [setAt_same, setAt_other _ _ _ _ ne]; exact f.below _ m le
    · rw [setAt_other _ _ _ _ eq]; exact f.below sp' m le
  · intro sp' m x h
    rw [sent] at h
    rw [epoch]
    by_cases eq : sp' = sp
    · subst eq
      by_cases at_ : m = n
      · subst at_
        rw [setAt_same, setAt_same] at h
        cases h
        rw [same]; exact f.epoch _ _ r row
      · rw [setAt_same, setAt_other _ _ _ _ at_] at h; exact f.epoch _ m x h
    · rw [setAt_other _ _ _ _ eq] at h; exact f.epoch sp' m x h
  · have current : rowFlight s.pathEpoch (s.sent sp n) = CurrentBytes s r := by rw [row]; rfl
    have gone : rowFlight s.pathEpoch (some r') = 0 := by simp [rowFlight, zero]
    have set := table_flight_set (table := s.sent sp) (e := s.pathEpoch) (some r') lt
    have le := row_le_table (table := s.sent sp) (e := s.pathEpoch) lt
    have own : SpaceFlight t sp + CurrentBytes s r = SpaceFlight s sp + 0 := by
      rw [space_flight_table, space_flight_table, sent, setAt_same, next, epoch]; omega
    have total := flight_bytes_delta sp next epoch
      (fun sp' ne => by rw [sent, setAt_other _ _ _ _ ne]) own
    have part : SpaceFlight s sp ≤ FlightBytes s := by unfold FlightBytes; cases sp <;> omega
    rw [flight, f.flight]
    have : CurrentBytes s r ≤ SpaceFlight s sp := by rw [space_flight_table, ← current]; exact le
    omega

/-- RFC 9000 section 12.3: a skipped or failed packet number adds no row. -/
theorem FlightFacts.skipped {s t : Machine} {sp : Space} {b : Nat} (f : FlightFacts s)
    (le : s.next sp ≤ b) (next : t.next = setAt s.next sp b) (epoch : t.pathEpoch = s.pathEpoch)
    (sent : t.sent = s.sent) (flight : t.inFlight = s.inFlight) : FlightFacts t := by
  have bound : ∀ sp' m, t.next sp' ≤ m → s.next sp' ≤ m := by
    intro sp' m h
    rw [next] at h
    by_cases eq : sp' = sp
    · subst eq; rw [setAt_same] at h; omega
    · rw [setAt_other _ _ _ _ eq] at h; exact h
  refine ⟨?_, ?_, ?_⟩
  · intro sp' m h; rw [sent]; exact f.below sp' m (bound sp' m h)
  · rw [sent, epoch]; exact f.epoch
  · have space : ∀ sp', SpaceFlight t sp' = SpaceFlight s sp' := by
      intro sp'
      rw [space_flight_table, space_flight_table, sent, epoch, next]
      by_cases eq : sp' = sp
      · subst eq
        rw [setAt_same]
        exact table_flight_extend le (fun m h => f.below _ m h)
      · rw [setAt_other _ _ _ _ eq]
    rw [flight, f.flight]; unfold FlightBytes; rw [space, space, space]

/-- RFC 9002 section 2 and Appendix B.2: a tracked packet adds its bytes. -/
theorem FlightFacts.sent_row {s t : Machine} {sp : Space} {number added : Nat} {r : Sent}
    (f : FlightFacts s) (le : s.next sp ≤ number) (current : r.epoch = s.pathEpoch)
    (bytes : OutstandingBytes r = added)
    (next : t.next = setAt s.next sp (number + 1)) (epoch : t.pathEpoch = s.pathEpoch)
    (sent : t.sent = setAt s.sent sp (setAt (s.sent sp) number (some r)))
    (flight : t.inFlight = s.inFlight + added) : FlightFacts t := by
  refine ⟨?_, ?_, ?_⟩
  · intro sp' m h
    rw [next] at h
    rw [sent]
    by_cases eq : sp' = sp
    · subst eq
      rw [setAt_same] at h
      have ne : m ≠ number := by omega
      rw [setAt_same, setAt_other _ _ _ _ ne]; exact f.below _ m (by omega)
    · rw [setAt_other _ _ _ _ eq] at h ⊢; exact f.below sp' m h
  · intro sp' m x h
    rw [sent] at h
    rw [epoch]
    by_cases eq : sp' = sp
    · subst eq
      by_cases at_ : m = number
      · subst at_
        rw [setAt_same, setAt_same] at h
        cases h
        omega
      · rw [setAt_same, setAt_other _ _ _ _ at_] at h; exact f.epoch _ m x h
    · rw [setAt_other _ _ _ _ eq] at h; exact f.epoch sp' m x h
  · have row : rowFlight s.pathEpoch (some r) = added := by simp [rowFlight, current, bytes]
    have own : SpaceFlight t sp + 0 = SpaceFlight s sp + added := by
      rw [space_flight_table, space_flight_table, sent, setAt_same, next, setAt_same, epoch,
        table_flight_succ, setAt_same, row]
      have lower : tableFlight (setAt (s.sent sp) number (some r)) s.pathEpoch number =
          tableFlight (s.sent sp) s.pathEpoch number :=
        table_flight_congr (fun k lt => by simp [setAt, Nat.ne_of_lt lt])
      have upper := table_flight_extend (table := s.sent sp) (e := s.pathEpoch) le
        (fun m h => f.below sp m h)
      omega
    have others : ∀ sp', sp' ≠ sp → SpaceFlight t sp' = SpaceFlight s sp' := by
      intro sp' ne
      rw [space_flight_table, space_flight_table, sent, next, epoch, setAt_other _ _ _ _ ne,
        setAt_other _ _ _ _ ne]
    rw [flight, f.flight]
    unfold FlightBytes
    cases sp
    · have h1 := others .handshake (by simp); have h2 := others .application (by simp); omega
    · have h1 := others .initial (by simp); have h2 := others .application (by simp); omega
    · have h1 := others .initial (by simp); have h2 := others .handshake (by simp); omega

theorem acknowledge_flight_view (s : Machine) (space : Space) (frames : List Frame) :
    FlightView (acknowledge s space frames) = FlightView s := by
  unfold acknowledge
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      rw [List.foldl_cons, ih]
      cases frame <;> rfl

theorem lose_flight_view (s : Machine) (record : Sent) : FlightView (lose s record) = FlightView s := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      rw [List.foldl_cons, ih]
      cases frame <;> rfl

theorem send_frames_flight_view (address : Address) (s : Machine) (frames : List Frame) :
    FlightView (frames.foldl (sendFrameState address) s) = FlightView s := by
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      rw [List.foldl_cons, ih]
      cases frame <;> rfl

theorem apply_generation_flight_view (s : Machine) (p : Packet) :
    FlightView (applyGeneration s p) = FlightView s := by
  unfold applyGeneration
  split
  · rfl
  · split <;> rfl

theorem discard_flight {s : Machine} (f : FlightFacts s) (sp : Space) : FlightFacts (discard s sp) :=
  f.cleared sp rfl rfl rfl rfl

theorem frame_flight {s t : Machine} {p : Packet} {frame : Frame} {out : List Effect}
    (h : FrameStep s p frame out t) (f : FlightFacts s) : FlightFacts t := by
  cases h
  case ackConfirms => apply discard_flight; exact f.of_view rfl
  case handshakeDone => apply discard_flight; exact f.of_view rfl
  case pathValidated address data reset _ _ =>
    cases reset
    · exact f.of_view (by simp [validatePath, FlightView])
    · exact f.reset rfl rfl (by simp [validatePath]) (by simp [validatePath])
  all_goals first | exact f | exact f.of_view rfl

theorem frames_flight {s t : Machine} {p : Packet} {frames : List Frame} {out : List Effect}
    (h : Frames s p frames (.ok out t)) (f : FlightFacts s) : FlightFacts t := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; exact f
  | stop => cases result; exact f
  | cons _ frame _ ih =>
      cases result
      exact ih (frame_flight frame f) rfl
  | later => cases result
  | fail => cases result

theorem observe_flight {y : Machine} (f : FlightFacts y) (p : Packet) (m : Bool) :
    FlightFacts (observePath y p m) := by
  have epochEq : (observePath y p m).pathEpoch =
      if (m && y.validated p.source && decide (p.source.host ≠ y.lastValidated.host)) = true
      then y.pathEpoch + 1 else y.pathEpoch := rfl
  have flightEq : (observePath y p m).inFlight =
      if (m && y.validated p.source && decide (p.source.host ≠ y.lastValidated.host)) = true
      then 0 else y.inFlight := rfl
  by_cases reset : (m && y.validated p.source && decide (p.source.host ≠ y.lastValidated.host)) = true
  · exact f.reset rfl rfl (by rw [epochEq]; split <;> first | rfl | contradiction)
      (by rw [flightEq]; split <;> first | rfl | contradiction)
  · refine f.of_view ?_
    simp only [FlightView, Prod.mk.injEq]
    exact ⟨rfl, rfl, by rw [epochEq]; split <;> first | rfl | contradiction,
      by rw [flightEq]; split <;> first | rfl | contradiction⟩

theorem record_send_flight {s : Machine} {space : Space} {number bytes : Nat} {header : Header}
    {frames : List Frame} (f : FlightFacts s) (le : s.next space ≤ number) :
    FlightFacts (recordSend s space number bytes header frames) := by
  have base := send_frames_flight_view header.address s frames
  simp only [FlightView, Prod.mk.injEq] at base
  obtain ⟨-, -, baseEpoch, -⟩ := base
  simp only [recordSend]
  have target : FlightFacts
      { frames.foldl (sendFrameState header.address) s with
        next := setAt s.next space (number + 1),
        sent := if Tracked s frames then setAt s.sent space (setAt (s.sent space) number
          (some ⟨bytes, s.now, s.generation, s.pathEpoch, frames, false, false, header.address⟩))
          else s.sent,
        inFlight := if Tracked s frames then s.inFlight + bytes else s.inFlight } := by
    cases tracked : Tracked s frames with
    | true =>
        have counts : CountsInFlight frames = true := by
          simp only [Tracked, Bool.and_eq_true] at tracked; exact tracked.2
        exact f.sent_row (added := bytes)
          (r := ⟨bytes, s.now, s.generation, s.pathEpoch, frames, false, false, header.address⟩)
          le rfl (by simp [OutstandingBytes, counts]) rfl baseEpoch (by simp) (by simp)
    | false =>
        exact f.skipped (b := number + 1) (by omega) rfl baseEpoch (by simp) (by simp)
  split
  · apply discard_flight; exact target.of_view rfl
  · exact target.of_view rfl

theorem credit_new_flight {t : Machine} (f : FlightFacts t) (s : Machine) (p : Packet) :
    FlightFacts (creditNew s p t) := f.of_view rfl

/-- Every transition keeps `FlightFacts`. -/
theorem step_flight {s t : Machine} {ev : Event} {out : List Effect}
    (h : Step s ev out t) (f : FlightFacts s) : FlightFacts t := by
  cases h
  case receive frames _ _ =>
    have target := frames_flight frames (f.of_view (apply_generation_flight_view _ _))
    apply credit_new_flight
    apply observe_flight
    split
    · apply discard_flight; exact target.of_view rfl
    · exact target.of_view rfl
  case send =>
    rename_i _ _ _ _ _ _ ok _
    exact record_send_flight f (reserve_strict ok.reserve).2.1
  case sealFailure =>
    exact f.skipped (Nat.le_of_lt (reserve_strict ‹Reserve _ _ _›).2.2.1) rfl rfl rfl rfl
  case acked =>
    refine FlightFacts.of_view ?_ (acknowledge_flight_view _ _ _)
    have row := ‹s.sent _ _ = some _›
    exact f.settled row rfl rfl rfl rfl rfl (by simp [OutstandingBytes])
  case lost =>
    refine FlightFacts.of_view ?_ (lose_flight_view _ _)
    have row := ‹s.sent _ _ = some _›
    exact f.settled row rfl rfl rfl rfl rfl (by simp [OutstandingBytes])
  case retry => exact f.cleared .initial rfl rfl rfl rfl
  case completeServer => apply discard_flight; exact f.of_view rfl
  all_goals first | exact f | exact f.of_view rfl

theorem initial_flight (role : Role) (aead : Aead) (config : Local)
    (localId original peer token : List UInt8) (address : Address) (validatedToken : Bool) :
    FlightFacts (initial role aead config localId original peer token address validatedToken) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ h => by simp [initial] at h, rfl⟩

/-- RFC 9002 section 2 and Appendix B.2: in every reachable state the bytes in
flight are the bytes of the outstanding in-flight rows of the current
congestion epoch, rows exist only below the next packet number, and no row is
of a later epoch. -/
theorem reachable_flight {s : Machine} (r : Reachable s) : FlightFacts s := by
  induction r with
  | start => exact initial_flight _ _ _ _ _ _ _ _ _
  | step _ h ih => exact step_flight h ih

/-- The bytes in flight are the rows' bytes. -/
theorem in_flight_rows {s : Machine} (r : Reachable s) : s.inFlight = FlightBytes s :=
  (reachable_flight r).flight

#print axioms reachable_flight

end QuicConnSpec
