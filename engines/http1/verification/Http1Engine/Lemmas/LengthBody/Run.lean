import Http1Engine.Lemmas.LengthBody.Steps
import Http1Engine.Lemmas.LengthBody.Trace

/-! # Every run of the engine reads every length-delimited body as RFC 9112 6.3 item 6 says

`run_trace_ok`: for every run of the engine's steps from `Http1::new`, and
every message whose head declared a body of `n` octets, the trace the run
gives that message meets `Http1Spec.LengthBodyTraceOk n`. The trace is read
off the run exactly as `length_body_rfc` (Http1EngineLengthBodyRfc.lean)
writes it; this file proves it from the step theorems of
`Http1EngineLengthBody.Steps`. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineLengthBody

open Http1Spec

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}

/-- The events a step queued for the application, as the statement reads
them off the queue: the slots after the old newest item. -/
def madeOf (q q' : fictionet_core.queue.Queue (Event B) USER) : List (Event B) :=
  (List.range (q'.len.val - q.len.val)).filterMap fun j =>
    match q'.slots.val[
        if q.head.val + (q.len.val + j) < USER.val
        then q.head.val + (q.len.val + j)
        else q.head.val + (q.len.val + j) - USER.val]? with
    | some (some e) => some e
    | _ => none

theorem filterMap_range_getElem? {α : Type _} (l : List α) :
    (List.range l.length).filterMap (fun j => l[j]?) = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append]
    conv => rhs; rw [← ih]
    congr 1
    · apply List.filterMap_congr
      intro j hj
      simp only [List.mem_range] at hj
      rw [List.getElem?_append_left hj]
    · simp

theorem madeOf_pushed {q q' : fictionet_core.queue.Queue (Event B) USER} {es : List (Event B)}
    (h : Pushed q q' es) : madeOf q q' = es := by
  unfold madeOf
  rw [show q'.len.val - q.len.val = es.length by rw [h.len]; omega]
  conv => rhs; rw [← filterMap_range_getElem? es]
  apply List.filterMap_congr
  intro j hj
  simp only [List.mem_range] at hj
  have hs := h.slots j hj
  unfold qpos at hs
  rw [hs, List.getElem?_eq_getElem hj]

variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-! ## The statement's reading, named -/

/-- One step of a run (`length_body_rfc`, its run hypothesis). -/
def RunStep (st : Nat → Http1 B H K C HEAD LINES PENDING USER WIRE) (kind : Nat → Nat)
    (now : Nat → fictionet_core.Time) (ev : Nat → fictionet_interface_byte_stream.Event B)
    (cmd : Nat → Command B H) (did : Nat → Bool)
    (up : Nat → Option (Event B)) (down : Nat → Option (fictionet_interface_byte_stream.Command B))
    (i : Nat) : Prop :=
  match kind i with
  | 0 => rules.Http1.time aR aM cB hH kK cC (st i) (now i) = ok (st (i + 1))
  | 1 => rules.Http1.room_below aR aM cB hH kK cC (st i) = ok true ∧
         rules.Http1.take_below aR aM cB hH kK cC (st i) (ev i) = ok (st (i + 1))
  | 2 => rules.Http1.advance aR aM cB hH kK cC (st i) = ok (did i, st (i + 1))
  | 3 => rules.Http1.takes_command aR aM cB hH kK cC (st i) = ok true ∧
         rules.Http1.command aR aM cB hH kK cC (st i) (cmd i) = ok (st (i + 1))
  | 4 => Http1.Insts.Fictionet_codecMachineSourceUpEvent.next aR aM cB hH kK cC (st i)
           = ok (up i, st (i + 1))
  | _ => Http1.Insts.Fictionet_codecMachineSourceDownCommand.next aR aM cB hH kK cC (st i)
           = ok (down i, st (i + 1))

/-- An event of the application queue read as the rule's events about `m`. -/
def readEv (m : U64) (e : Event B) : List LengthBodyEvent :=
  match e with
  | Event.Content number bytes =>
    if number = m then
      match (fictionet_core.byte_stream.octets.Octets.len aR bytes).match with
      | .ok k => [LengthBodyEvent.octets k.val]
      | _ => []
    else []
  | Event.EndMessage number _ =>
    if number = m then [LengthBodyEvent.complete] else []
  | Event.Error number Error.Incomplete =>
    if number = m then [LengthBodyEvent.incomplete] else []
  | _ => []

/-- The events a step queued, as the statement reads them. -/
def made (st : Nat → Http1 B H K C HEAD LINES PENDING USER WIRE) (kind : Nat → Nat) (i : Nat) :
    List (Event B) :=
  if kind i = 4 then [] else
  (List.range ((st (i + 1)).user.len.val - (st i).user.len.val)).filterMap fun j =>
    match (st (i + 1)).user.slots.val[
        if (st i).user.head.val + ((st i).user.len.val + j) < USER.val
        then (st i).user.head.val + ((st i).user.len.val + j)
        else (st i).user.head.val + ((st i).user.len.val + j) - USER.val]? with
    | some (some e) => some e
    | _ => none

/-- Message `m` is being read in `s`, as the statement tests it. -/
def readingB (m : U64) (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Bool :=
  match s.read with
  | Read.Body rd => decide (rd.number = m)
  | _ => false

/-- The sender's close or the timeout, as the statement reads them at an `advance`. -/
def party (st : Nat → Http1 B H K C HEAD LINES PENDING USER WIRE) (kind : Nat → Nat)
    (m : U64) (i : Nat) : List LengthBodyEvent :=
  if kind i = 2 then
    match (st i).read with
    | Read.Body rd =>
      if rd.number = m then
        if (st i).reading.settled = false ∧ (st (i + 1)).reading.settled = true then
          [LengthBodyEvent.senderClosed]
        else
          match (st i).connection.live, (st i).below,
              (rules.Http1.own_work aR aM cB hH kK cC (st i)).match with
          | true, Below.Open, .ok (some rules.Own.Timeout) => [LengthBodyEvent.timedOut]
          | true, Below.Ended _, .ok (some rules.Own.Timeout) => [LengthBodyEvent.timedOut]
          | _, _, _ => []
      else []
    | _ => []
  else []

/-- A close of the connection given down, as the statement reads it. -/
def closes (kind : Nat → Nat) (down : Nat → Option (fictionet_interface_byte_stream.Command B))
    (i : Nat) : List LengthBodyEvent :=
  if kind i = 5 then
    match down i with
    | some fictionet_interface_byte_stream.Command.FinishWrite => [LengthBodyEvent.close]
    | some fictionet_interface_byte_stream.Command.Close => [LengthBodyEvent.close]
    | _ => []
  else []

/-- One step of the statement's fold. -/
def foldStep (st : Nat → Http1 B H K C HEAD LINES PENDING USER WIRE) (kind : Nat → Nat)
    (down : Nat → Option (fictionet_interface_byte_stream.Command B))
    (i0 : Nat) (m len : U64) (acc : List LengthBodyEvent × Nat) (i : Nat) :
    List LengthBodyEvent × Nat :=
  match acc.2 with
  | 0 =>
    if i = i0 then
      (LengthBodyEvent.declared len.val ::
          (((made st kind i).dropWhile fun e =>
              match e with
              | Event.RequestHead number => !decide (number = m)
              | Event.ResponseHead number _ _ => !decide (number = m)
              | _ => true).drop 1).flatMap (readEv aR m),
        if readingB m (st (i + 1)) then 1 else 2)
    else acc
  | 1 =>
    (acc.1 ++ party aR aM cB hH kK cC st kind m i ++ (made st kind i).flatMap (readEv aR m) ++
        closes kind down i,
      if readingB m (st (i + 1)) then 1 else 2)
  | 2 =>
    match closes kind down i with
    | [] => acc
    | _ => (acc.1 ++ [LengthBodyEvent.close], 3)
  | _ => acc

/-! ## The reading of queued events -/

theorem octets_len_ok (o : fictionet_core.byte_stream.octets.Octets B) :
    ∃ k, fictionet_core.byte_stream.octets.Octets.len aR o = ok k ∧ k.val = olen o := by
  cases o with
  | Range p =>
    exact ⟨_, rfl, octets_len aR (.Range p) _ rfl⟩
  | Short sh =>
    exact ⟨_, rfl, octets_len aR (.Short sh) _ rfl⟩

theorem readEv_other {m : U64} {e : Event B} (h : Other m e) : readEv aR m e = [] := by
  obtain ⟨hh, hc, he, hi⟩ := h
  unfold readEv
  cases e with
  | Content k o =>
    by_cases hk : k = m
    · subst hk; exact absurd ⟨o, rfl⟩ hc
    · simp [hk]
  | EndMessage k t =>
    by_cases hk : k = m
    · subst hk; exact absurd ⟨t, rfl⟩ he
    · simp [hk]
  | Error k r =>
    cases r
    case Incomplete =>
      by_cases hk : k = m
      · subst hk; exact absurd rfl hi
      · simp [hk]
    all_goals rfl
  | _ => rfl

theorem readEv_content (m : U64) (o : fictionet_core.byte_stream.octets.Octets B) :
    readEv aR m (Event.Content m o) = [LengthBodyEvent.octets (olen o)] := by
  obtain ⟨k, hk, hv⟩ := octets_len_ok aR o
  simp [readEv, hk, Result.match.ok, hv]

theorem readEv_end (m : U64) (t : Usize) :
    readEv aR m (Event.EndMessage m t) = [LengthBodyEvent.complete] := by
  simp [readEv]

theorem readEv_incomplete (m : U64) :
    readEv aR m (Event.Error m Error.Incomplete) = [LengthBodyEvent.incomplete] := by
  simp [readEv]

/-- Events with no head, end or `Incomplete` of `m` read as content only. -/
theorem reads_content {m : U64} {es : List (Event B)}
    (h : ∀ ev ∈ es, ¬ HeadOf m ev ∧ ¬ EndOf m ev ∧ ¬ IncompleteOf m ev) :
    (∀ ev ∈ es.flatMap (readEv aR m), (∃ k, ev = .octets k) ∨ ev = .close) ∧
      LengthBodyEvent.received (es.flatMap (readEv aR m)) = contentLen m es := by
  induction es with
  | nil => simp [contentLen]
  | cons a t ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun ev hev => h ev (List.mem_cons_of_mem _ hev))
    obtain ⟨hh, he, hi⟩ := h a (by simp)
    by_cases hc : ContentOf m a
    · obtain ⟨o, rfl⟩ := hc
      have hcl : contentLen m (Event.Content m o :: t) = olen o + contentLen m t := by
        simp [contentLen]
      rw [List.flatMap_cons, readEv_content, hcl]
      refine ⟨?_, ?_⟩
      · intro ev hev
        rcases List.mem_append.mp hev with h1 | h1
        · simp at h1; exact Or.inl ⟨_, h1⟩
        · exact ih1 ev h1
      · rw [received_append, ih2]; simp [received_cons]
    · have ho : Other m a := ⟨hh, hc, he, hi⟩
      have hcl : contentLen m (a :: t) = contentLen m t := by
        cases a with
        | Content k o =>
          by_cases hk : k = m
          · subst hk; exact absurd ⟨o, rfl⟩ hc
          · simp [contentLen, hk]
        | _ => simp [contentLen]
      rw [List.flatMap_cons, readEv_other aR ho, List.nil_append, hcl]
      exact ⟨ih1, ih2⟩

theorem reads_others {m : U64} {es : List (Event B)} (h : ∀ ev ∈ es, Other m ev) :
    es.flatMap (readEv aR m) = [] := by
  induction es with
  | nil => rfl
  | cons a t ih =>
    rw [List.flatMap_cons, readEv_other aR (h a (by simp)),
      ih (fun ev hev => h ev (List.mem_cons_of_mem _ hev))]
    rfl

theorem reads_others_incompletes {m : U64} {es : List (Event B)}
    (h : ∀ ev ∈ es, AfterEvent m ev) :
    ∀ ev ∈ es.flatMap (readEv aR m), ev = .incomplete ∨ ev = .complete := by
  induction es with
  | nil => simp
  | cons a t ih =>
    intro ev hev
    rw [List.flatMap_cons] at hev
    rcases List.mem_append.mp hev with h1 | h1
    · cases h a (by simp) with
      | other ho => rw [readEv_other aR ho] at h1; simp at h1
      | incomplete hi => rw [hi, readEv_incomplete] at h1; simp at h1; exact Or.inl h1
      | endMsg he => obtain ⟨t', he⟩ := he; rw [he, readEv_end] at h1; simp at h1; exact Or.inr h1
    · exact ih (fun ev hev => h ev (List.mem_cons_of_mem _ hev)) ev h1

/-- Possible party marks emitted on an advance step. -/
inductive PartyMark (flip tmo : Prop) (x : List LengthBodyEvent) : Prop where
  | senderClosed (hx : x = [.senderClosed]) (hflip : flip)
  | timedOut (hx : x = [.timedOut]) (htmo : tmo)
  | none (hx : x = []) (hnf : ¬ flip) (hnt : ¬ tmo)

/-- How a step that stopped reading `m` reads, with its mark. -/
theorem stops_reads {m : U64} {n e : Nat} {flip tmo : Prop} {es : List (Event B)}
    {x : List LengthBodyEvent} (hs : Stops m n e flip tmo es)
    (hx : PartyMark flip tmo x) :
    Stop n e (x ++ es.flatMap (readEv aR m)) := by
  cases hs with
  | other nf nt ho =>
    rw [reads_others aR ho, List.append_nil]
    cases hx with
    | none hx _ _ => rw [hx]; exact .quiet
    | senderClosed _ hf => exact absurd hf nf
    | timedOut _ ht => exact absurd ht nt
  | incomplete a b hsp ho =>
    rw [hsp]
    have r : (a ++ Event.Error m Error.Incomplete :: b).flatMap (readEv aR m) = [.incomplete] := by
      rw [List.flatMap_append, List.flatMap_cons, readEv_incomplete,
        reads_others aR (fun ev hev => ho ev (by simp [hev])),
        reads_others aR (fun ev hev => ho ev (by simp [hev]))]
      rfl
    rw [r]
    cases hx with
    | none hx _ _ => rw [hx]; exact .abandon
    | senderClosed hx _ => rw [hx]; exact .cut _ (Or.inl rfl)
    | timedOut hx _ => rw [hx]; exact .cut _ (Or.inr rfl)
  | ended a t b hse =>
    rw [hse.split]
    have r : (a ++ Event.EndMessage m t :: b).flatMap (readEv aR m) =
        .complete :: b.flatMap (readEv aR m) := by
      rw [List.flatMap_append, List.flatMap_cons, readEv_end, reads_others aR hse.before_other]
      rfl
    rw [r]
    have hpost := reads_others_incompletes aR hse.after_ok
    cases hx with
    | none hx _ _ => rw [hx]; exact .done [] _ hse.complete (Or.inl rfl) hpost
    | senderClosed hx _ => rw [hx]; exact .done [.senderClosed] _ hse.complete (Or.inr rfl) hpost
    | timedOut _ ht => exact absurd ht hse.no_tmo

/-! ## One step of the fold -/

theorem match_ok_iff {α : Type _} {x : Result α} {a : α} : x.match = .ok a ↔ x = ok a := by
  constructor
  · intro h
    induction x using Result.cases with
    | ret b => rw [Result.match.ok] at h; cases h; rfl
    | vis e k => rw [Result.match.vis] at h; cases h
    | div => rw [Result.match.div] at h; cases h
  · intro h; rw [h, Result.match.ok]

variable {st : Nat → Http1 B H K C HEAD LINES PENDING USER WIRE} {kind : Nat → Nat}
  {now : Nat → fictionet_core.Time} {ev : Nat → fictionet_interface_byte_stream.Event B}
  {cmd : Nat → Command B H} {did : Nat → Bool}
  {up : Nat → Option (Event B)} {down : Nat → Option (fictionet_interface_byte_stream.Command B)}

theorem received_of_close {t : List LengthBodyEvent} (h : t = [] ∨ t = [.close]) :
    LengthBodyEvent.received t = 0 := by
  rcases h with rfl | rfl <;> rfl

theorem made_eq {i : Nat} {es : List (Event B)} (hk : kind i ≠ 4)
    (h : Pushed (st i).user (st (i + 1)).user es) : made st kind i = es := by
  unfold made
  simp only [hk, ↓reduceIte]
  exact madeOf_pushed h

theorem readingB_iff {m : U64} {s : Http1 B H K C HEAD LINES PENDING USER WIRE} :
    readingB m s = true ↔ ReadingM m s := by
  unfold readingB ReadingM
  constructor
  · intro h
    split at h
    · rename_i rd hrd; exact ⟨rd, hrd, by simpa using h⟩
    · cases h
  · rintro ⟨rd, hrd, rfl⟩
    rw [hrd]; simp

theorem Reads.reading {m : U64} {n e : Nat} {s : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h : Reads m n e s) : readingB m s = true := by
  obtain ⟨rd, hrb⟩ := h.body
  exact readingB_iff.mpr ⟨rd, hrb.read, hrb.number⟩

/-- What the statement reads at an `advance` from a state reading `m`. -/
theorem party_value {m : U64} {n e : Nat} {i : Nat} (hk : kind i = 2)
    (hr : Reads m n e (st i)) :
    PartyMark (Flip (st i) (st (i + 1))) (Tmo aR aM cB hH kK cC (st i))
      (party aR aM cB hH kK cC st kind m i) := by
  obtain ⟨rd, hrb⟩ := hr.body
  have hrd := hrb.read
  have hm := hrb.number
  unfold party
  simp only [hk, ↓reduceIte]; rw [hrd]
  simp only [hm, ↓reduceIte]
  by_cases hf : (st i).reading.settled = false ∧ (st (i + 1)).reading.settled = true
  · simp only [hf, and_self, ↓reduceIte]
    exact .senderClosed rfl hf
  · simp only [hf, ↓reduceIte]
    have key : ∀ (l : Bool) (b : Below) (w : MatchResult (Option rules.Own)),
        ((match l, b, w with
          | true, Below.Open, .ok (some rules.Own.Timeout) => [LengthBodyEvent.timedOut]
          | true, Below.Ended _, .ok (some rules.Own.Timeout) => [LengthBodyEvent.timedOut]
          | _, _, _ => []) = [] ∧ ¬ (l = true ∧ b ≠ Below.Failed ∧ w = .ok (some rules.Own.Timeout))) ∨
        ((match l, b, w with
          | true, Below.Open, .ok (some rules.Own.Timeout) => [LengthBodyEvent.timedOut]
          | true, Below.Ended _, .ok (some rules.Own.Timeout) => [LengthBodyEvent.timedOut]
          | _, _, _ => []) = [LengthBodyEvent.timedOut] ∧
          l = true ∧ b ≠ Below.Failed ∧ w = .ok (some rules.Own.Timeout)) := by
      intro l b w
      cases l <;> cases b <;> cases w <;> simp
      all_goals (rename_i o; rcases o with _ | ⟨_ | _ | _ | _ | _⟩ <;> simp)
    rcases key (st i).connection.live (st i).below
        (rules.Http1.own_work aR aM cB hH kK cC (st i)).match with ⟨h0, hn⟩ | ⟨h1, hl, hb, hw⟩
    · rw [h0]
      exact .none rfl hf (fun ⟨hl, hb, hw⟩ => hn ⟨hl, hb, match_ok_iff.mpr hw⟩)
    · rw [h1]
      exact .timedOut rfl ⟨hl, hb, match_ok_iff.mp hw⟩

theorem party_ne {m : U64} {i : Nat} (hk : kind i ≠ 2) :
    party aR aM cB hH kK cC st kind m i = [] := by
  unfold party; simp only [hk, ↓reduceIte]

theorem closes_ne {i : Nat} (hk : kind i ≠ 5) : closes kind down i = [] := by
  unfold closes; simp only [hk, ↓reduceIte]

theorem closes_cases (i : Nat) :
    closes kind down i = [] ∨ closes kind down i = [.close] := by
  unfold closes
  split
  · split
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

/-- A step from a state reading `m`, through the statement's fold. -/
theorem phase1_step {m : U64} {n e : Nat} {es : List LengthBodyEvent} {i : Nat}
    (g : Good (st i)) (hs : RunStep aR aM cB hH kK cC st kind now ev cmd did up down i)
    (hr : Reads m n e (st i)) (hes : Reading n e es) :
    let es' := es ++ party aR aM cB hH kK cC st kind m i ++
      (made st kind i).flatMap (readEv aR m) ++ closes kind down i
    let ph := if readingB m (st (i + 1)) then 1 else 2
    Good (st (i + 1)) ∧
    ((ph = 1 ∧ ∃ e', Reads m n e' (st (i + 1)) ∧ Reading n e' es') ∨ (ph = 2 ∧ Settled n es')) := by
  intro es' ph
  -- a step that queues nothing and keeps the reading
  have keeps : ∀ (hk : kind i ≠ 2) (hk4 : kind i ≠ 4),
      Keeps (st i) (st (i + 1)) → Good (st (i + 1)) ∧
      ((ph = 1 ∧ ∃ e', Reads m n e' (st (i + 1)) ∧ Reading n e' es') ∨ (ph = 2 ∧ Settled n es')) := by
    intro hk hk4 ⟨g', hp, hrr⟩
    have hr' := hrr m n e hr
    refine ⟨g', Or.inl ⟨by simp [ph, hr'.reading], e, hr', ?_⟩⟩
    have hm : made st kind i = [] := made_eq hk4 hp
    simp only [es', hm, List.flatMap_nil, List.append_nil, party_ne aR aM cB hH kK cC hk]
    have := hes.extend (t := closes kind down i) (by
      intro ev hev
      rcases closes_cases (kind := kind) (down := down) i with h | h <;> rw [h] at hev <;> simp_all)
    rw [received_of_close (closes_cases (kind := kind) (down := down) i)] at this
    simpa using this
  unfold RunStep at hs
  split at hs
  · rename_i hk
    exact keeps (by omega) (by omega) (time_step aR aM cB hH kK cC _ _ g _ hs)
  · rename_i hk
    exact keeps (by omega) (by omega) (take_below_step aR aM cB hH kK cC _ _ g hs.1 _ hs.2)
  · rename_i hk
    obtain ⟨es0, hadv⟩ := advance_step aR aM cB hH kK cC _ g _ hs
    have hm : made st kind i = es0 := made_eq (by omega) hadv.user
    have hc : closes kind down i = [] := closes_ne (by omega)
    refine ⟨hadv.good, ?_⟩
    simp only [es', hm, hc, List.append_nil]
    rcases hadv.reads m n e hr with ⟨hr', hno, nf, nt⟩ | ⟨hnr, hst⟩
    · have hpv : party aR aM cB hH kK cC st kind m i = [] := by
        cases party_value aR aM cB hH kK cC hk hr with
        | senderClosed _ h => exact absurd h nf
        | timedOut _ h => exact absurd h nt
        | none h _ _ => exact h
      refine Or.inl ⟨by simp [ph, hr'.reading], _, hr', ?_⟩
      rw [hpv, List.append_nil]
      obtain ⟨h1, h2⟩ := reads_content aR hno
      have := hes.extend h1
      rw [h2] at this
      exact this
    · refine Or.inr ⟨by simp [ph, show readingB m (st (i + 1)) = false from by
          cases h : readingB m (st (i + 1)) with
          | false => rfl
          | true => exact absurd (readingB_iff.mp h) hnr], ?_⟩
      rw [List.append_assoc]
      exact hes.settle (stops_reads aR hst (party_value aR aM cB hH kK cC hk hr))
  · rename_i hk
    obtain ⟨es0, hcmd⟩ := command_step aR aM cB hH kK cC _ _ g hs.1 _ hs.2
    have hm : made st kind i = es0 := made_eq (by omega) hcmd.user
    have hc : closes kind down i = [] := closes_ne (by omega)
    have hpv : party aR aM cB hH kK cC st kind m i = [] := party_ne aR aM cB hH kK cC (by omega)
    refine ⟨hcmd.good, ?_⟩
    simp only [es', hm, hc, hpv, List.append_nil]
    rcases hcmd.reads m n e hr with ⟨hr', hno, -, -⟩ | ⟨hnr, hst⟩
    · refine Or.inl ⟨by simp [ph, hr'.reading], _, hr', ?_⟩
      obtain ⟨h1, h2⟩ := reads_content aR hno
      have := hes.extend h1
      rw [h2] at this
      exact this
    · refine Or.inr ⟨by simp [ph, show readingB m (st (i + 1)) = false from by
          cases h : readingB m (st (i + 1)) with
          | false => rfl
          | true => exact absurd (readingB_iff.mp h) hnr], ?_⟩
      apply hes.settle
      have := stops_reads aR (x := []) hst (.none rfl id id)
      simpa using this
  · rename_i hk
    obtain ⟨g', hrr⟩ := pull_step aR aM cB hH kK cC _ g _ hs
    have hr' := hrr m n e hr
    refine ⟨g', Or.inl ⟨by simp [ph, hr'.reading], e, hr', ?_⟩⟩
    have hm : made st kind i = [] := by unfold made; simp [hk]
    have hp0 : party aR aM cB hH kK cC st kind m i = [] :=
      party_ne aR aM cB hH kK cC (by omega)
    have hc0 : closes kind down i = [] := closes_ne (by omega)
    simp only [es', hm, List.flatMap_nil, List.append_nil, hp0, hc0]
    exact hes
  · rename_i hk
    exact keeps (by omega) (by omega) (give_down_step aR aM cB hH kK cC _ g _ hs)

/-- The head test of the statement's opening. -/
def notHead (m : U64) (e : Event B) : Bool :=
  match e with
  | Event.RequestHead number => !decide (number = m)
  | Event.ResponseHead number _ _ => !decide (number = m)
  | _ => true

theorem notHead_iff {m : U64} {e : Event B} : notHead m e = true ↔ ¬ HeadOf m e := by
  cases e <;> simp [notHead, HeadOf]

theorem dropWhile_head {m : U64} {a b : List (Event B)} {h : Event B}
    (ha : ∀ ev ∈ a, ¬ HeadOf m ev) (hh : HeadOf m h) :
    ((a ++ h :: b).dropWhile (notHead m)).drop 1 = b := by
  induction a with
  | nil =>
    have : notHead m h = false := by
      cases hn : notHead m h with
      | false => rfl
      | true => exact absurd hh (notHead_iff.mp hn)
    simp [this]
  | cons x a ih =>
    have hx : notHead m x = true := notHead_iff.mpr (ha x (by simp))
    simp only [List.cons_append, List.dropWhile_cons, hx, ↓reduceIte]
    exact ih (fun ev hev => ha ev (by simp [hev]))

/-- The step that declared message `m`, through the statement's fold. -/
theorem open_step {m len : U64} {i : Nat}
    (g : Good (st i)) (hs : RunStep aR aM cB hH kK cC st kind now ev cmd did up down i)
    (hk4 : kind i ≠ 4)
    (hocc : (Event.RequestHead m ∈ made st kind i ∧
        ∃ h, Http1.request aR aM cB hH kK cC (st (i + 1)) = ok h ∧
          h.kind = fictionet_proto_http1.http1.head.BodyKind.Length len) ∨
      (∃ status effective, Event.ResponseHead m status effective ∈ made st kind i ∧
        ∃ h, Http1.response aR aM cB hH kK cC (st (i + 1)) = ok h ∧
          h.kind = fictionet_proto_http1.http1.head.BodyKind.Length len)) :
    let es' := LengthBodyEvent.declared len.val ::
      (((made st kind i).dropWhile (notHead m)).drop 1).flatMap (readEv aR m)
    let ph := if readingB m (st (i + 1)) then 1 else 2
    (ph = 1 ∧ ∃ e', Reads m len.val e' (st (i + 1)) ∧ Reading len.val e' es') ∨
      (ph = 2 ∧ Settled len.val es') := by
  intro es' ph
  have hhead : ∃ h ∈ made st kind i, HeadOf m h := by
    rcases hocc with ⟨hm, -⟩ | ⟨st', ef, hm, -⟩
    · exact ⟨_, hm, by simp [HeadOf]⟩
    · exact ⟨_, hm, by simp [HeadOf]⟩
  -- a step that queued nothing declares no message
  have none_made : made st kind i = [] → False := by
    intro h; obtain ⟨_, hm, -⟩ := hhead; rw [h] at hm; simp at hm
  unfold RunStep at hs
  split at hs
  · exact (none_made (made_eq hk4 (time_step aR aM cB hH kK cC _ _ g _ hs).2.1)).elim
  · exact (none_made (made_eq hk4 (take_below_step aR aM cB hH kK cC _ _ g hs.1 _ hs.2).2.1)).elim
  · obtain ⟨es0, hadv⟩ := advance_step aR aM cB hH kK cC _ g _ hs
    have hm : made st kind i = es0 := made_eq hk4 hadv.user
    rw [hm] at hocc
    obtain ⟨a, h, b, hop⟩ := hadv.opens m len hocc
    have hdrop : ((made st kind i).dropWhile (notHead m)).drop 1 = b := by
      rw [hm, hop.split]; exact dropWhile_head hop.before_no_head hop.is_head
    simp only [es', hdrop]
    rcases hop.after with ⟨-, hr', hb⟩ | ⟨hnr, hst⟩
    · refine Or.inl ⟨by simp [ph, hr'.reading], 0, hr', ?_⟩
      rw [reads_others aR hb]
      exact reading_start _
    · refine Or.inr ⟨by simp [ph, show readingB m (st (i + 1)) = false from by
          cases h : readingB m (st (i + 1)) with
          | false => rfl
          | true => exact absurd (readingB_iff.mp h) hnr], ?_⟩
      apply opening_settle
      have := stops_reads aR (x := []) hst (.none rfl id id)
      simpa using this
  · obtain ⟨es0, hcmd⟩ := command_step aR aM cB hH kK cC _ _ g hs.1 _ hs.2
    obtain ⟨h, hm, hh⟩ := hhead
    rw [made_eq hk4 hcmd.user] at hm
    exact absurd hh (hcmd.no_head h hm m)
  · exact absurd ‹kind i = 4› hk4
  · exact (none_made (made_eq hk4 (give_down_step aR aM cB hH kK cC _ g _ hs).2.1)).elim

/-! ## The whole run -/

/-- The phases of a message's trace through the fold. -/
inductive Phase (m : U64) (n : Nat) (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (acc : List LengthBodyEvent × Nat) : Prop where
  | reading (hph : acc.2 = 1) (e : Nat) (hr : Reads m n e s) (hrd : Reading n e acc.1)
  | settled (hph : acc.2 = 2) (hset : Settled n acc.1)
  | closed (hph : acc.2 = 3) (hok : LengthBodyTraceOk n acc.1)

theorem foldl_range_succ {α : Type _} (f : α → Nat → α) (init : α) (k : Nat) :
    (List.range (k + 1)).foldl f init = f ((List.range k).foldl f init) k := by
  rw [List.range_succ, List.foldl_append]; rfl

theorem foldStep_open_eq (m : U64) :
    (fun e : Event B =>
      match e with
      | Event.RequestHead number => !decide (number = m)
      | Event.ResponseHead number _ _ => !decide (number = m)
      | _ => true) = notHead m := by
  funext e; cases e <;> rfl

theorem run_trace_ok (config : Config) (server : Bool) (knowledge : K) (clock : C)
    (s0 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hnew : Http1.new HEAD LINES PENDING USER WIRE aR aM cB hH kK cC config server knowledge clock
      = ok (some s0))
    (N : Nat) (h0 : st 0 = s0)
    (hrun : ∀ i < N, RunStep aR aM cB hH kK cC st kind now ev cmd did up down i)
    (i0 : Nat) (m len : U64) (hi0 : i0 < N) (hk4 : kind i0 ≠ 4)
    (hocc : (Event.RequestHead m ∈ made st kind i0 ∧
        ∃ h, Http1.request aR aM cB hH kK cC (st (i0 + 1)) = ok h ∧
          h.kind = fictionet_proto_http1.http1.head.BodyKind.Length len) ∨
      (∃ status effective, Event.ResponseHead m status effective ∈ made st kind i0 ∧
        ∃ h, Http1.response aR aM cB hH kK cC (st (i0 + 1)) = ok h ∧
          h.kind = fictionet_proto_http1.http1.head.BodyKind.Length len)) :
    LengthBodyTraceOk len.val
      ((List.range N).foldl (foldStep aR aM cB hH kK cC st kind down i0 m len) ([], 0)).1 := by
  -- every state of the run is good
  have good : ∀ k, k ≤ N → Good (st k) := by
    intro k
    induction k with
    | zero => intro _; rw [h0]; exact good_new aR aM cB hH kK cC config server knowledge clock s0 hnew
    | succ k ih =>
      intro hk
      have g := ih (by omega)
      have hs := hrun k (by omega)
      unfold RunStep at hs
      split at hs
      · exact (time_step aR aM cB hH kK cC _ _ g _ hs).1
      · exact (take_below_step aR aM cB hH kK cC _ _ g hs.1 _ hs.2).1
      · exact (advance_step aR aM cB hH kK cC _ g _ hs).choose_spec.good
      · exact (command_step aR aM cB hH kK cC _ _ g hs.1 _ hs.2).choose_spec.good
      · exact (pull_step aR aM cB hH kK cC _ g _ hs).1
      · exact (give_down_step aR aM cB hH kK cC _ g _ hs).1
  set F := foldStep aR aM cB hH kK cC st kind down i0 m len with hF
  -- the fold, phase by phase
  have key : ∀ k, k ≤ N →
      (k ≤ i0 → ((List.range k).foldl F ([], 0)).2 = 0) ∧
      (i0 < k → Phase m len.val (st k) ((List.range k).foldl F ([], 0))) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨fun _ => rfl, fun h => absurd h (by omega)⟩
    | succ k ih =>
      intro hk
      obtain ⟨ih0, ih1⟩ := ih (by omega)
      rw [foldl_range_succ]
      set acc := (List.range k).foldl F ([], 0) with hacc
      have g := good k (by omega)
      have hs := hrun k (by omega)
      refine ⟨fun hk0 => ?_, fun hk0 => ?_⟩
      · have h2 := ih0 (by omega)
        have hne : k ≠ i0 := by omega
        simp only [hF, foldStep, h2, hne, ↓reduceIte]
      · rcases Nat.lt_or_ge k i0 with hlt | hge
        · omega
        rcases Nat.eq_or_lt_of_le hge with heq | hgt
        · -- the opening step
          subst heq
          have h2 := ih0 (Nat.le_refl _)
          have hop := open_step aR aM cB hH kK cC g hs hk4 hocc
          simp only [hF, foldStep, h2, ↓reduceIte, foldStep_open_eq]
          rcases hop with ⟨hph, e, hr, hrd⟩ | ⟨hph, hset⟩
          · exact .reading hph e hr hrd
          · exact .settled hph hset
        · cases ih1 hgt with
          | reading h1 e hr hrd =>
            have hst := phase1_step aR aM cB hH kK cC g hs hr hrd
            simp only [hF, foldStep, h1]
            rcases hst.2 with ⟨hph, e', hr', hrd'⟩ | ⟨hph, hset⟩
            · exact .reading hph e' hr' hrd'
            · exact .settled hph hset
          | settled h2 hset =>
            simp only [hF, foldStep, h2]
            rcases closes_cases (kind := kind) (down := down) k with hc | hc
            · rw [hc]; exact .settled h2 hset
            · rw [hc]; exact .closed rfl hset.close
          | closed h3 hok =>
            simp only [hF, foldStep, h3]
            exact .closed h3 hok
  cases (key N (Nat.le_refl _)).2 hi0 with
  | reading _ _ _ hrd => exact hrd.traceOk
  | settled _ hset => exact hset.1
  | closed _ hok => exact hok

end Http1EngineLengthBody
