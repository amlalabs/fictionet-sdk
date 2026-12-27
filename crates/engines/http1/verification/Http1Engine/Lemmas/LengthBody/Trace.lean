import Http1Connection

/-! # The length-body rule over the traces the engine's runs give

`Http1Spec.LengthBodyTraceOk` (RFC 9112 6.3 item 6) over the three shapes a
message's trace has while the engine reads it:

* `Reading n e es`: the head declared `n`, and since then only content
  (`e` octets in all) and closes of the connection;
* `Settled n es`: the engine stopped reading the message; the trace meets
  the rule, and still does after one more close;
* the trace ended at that close.

The lemmas here are about lists of `LengthBodyEvent` only: they read no
translation. -/

namespace Http1EngineLengthBody

open Http1Spec

/-- The trace of a message the engine is still reading. -/
def Reading (n e : Nat) (es : List LengthBodyEvent) : Prop :=
  es.head? = some (.declared n) ∧
  (∀ ev ∈ es.tail, (∃ k, ev = .octets k) ∨ ev = .close) ∧
  LengthBodyEvent.received es = e

/-- The trace of a message the engine no longer reads: it meets the rule,
and still does after one more close. -/
def Settled (n : Nat) (es : List LengthBodyEvent) : Prop :=
  LengthBodyTraceOk n es ∧ LengthBodyTraceOk n (es ++ [.close])

theorem received_append (a b : List LengthBodyEvent) :
    LengthBodyEvent.received (a ++ b) = LengthBodyEvent.received a + LengthBodyEvent.received b := by
  simp [LengthBodyEvent.received, List.map_append, List.sum_append]

@[simp] theorem received_nil : LengthBodyEvent.received [] = 0 := rfl

theorem received_cons (e : LengthBodyEvent) (es : List LengthBodyEvent) :
    LengthBodyEvent.received (e :: es) =
      (match e with | .octets n => n | _ => 0) + LengthBodyEvent.received es := by
  cases e <;> simp [LengthBodyEvent.received]

/-- The rule, checked event by event: every `complete` comes after `n`
octets, and after a `senderClosed` or `timedOut` that came before `n`
octets and before any `complete`, the rest is at most `incomplete, close`. -/
theorem traceOk_of {n : Nat} {L : List LengthBodyEvent}
    (hd : L.head? = some (.declared n))
    (hc : ∀ pre post, L = pre ++ .complete :: post → LengthBodyEvent.received pre = n)
    (hx : ∀ q x post, L = q ++ x :: post → (x = .senderClosed ∨ x = .timedOut) →
      LengthBodyEvent.complete ∉ q → LengthBodyEvent.received q < n →
      post <+: [.incomplete, .close]) :
    LengthBodyTraceOk n L := by
  refine ⟨hd, fun pre e post hes => ⟨fun he => ?_, fun q x r hq hxk hnc hlt => ?_⟩⟩
  · subst he; exact hc pre post hes
  · have hp := hx q x (r ++ e :: post) (by rw [hes, hq]; simp) hxk hnc hlt
    obtain ⟨tail, ht⟩ := hp
    constructor
    · intro hr; subst hr
      simp at ht
      exact ht.1
    · intro hr
      obtain ⟨a, r', rfl⟩ := List.exists_cons_of_ne_nil hr
      simp at ht
      obtain ⟨rfl, h2⟩ := ht
      cases r' with
      | nil => simp at h2; exact ⟨rfl, h2.1⟩
      | cons b r'' => simp at h2

/-- A trace with no `senderClosed`, `timedOut` or `complete` meets the rule. -/
theorem traceOk_of_plain {n : Nat} {es : List LengthBodyEvent}
    (hd : es.head? = some (.declared n))
    (plain : ∀ ev ∈ es, ev ≠ .senderClosed ∧ ev ≠ .timedOut ∧ ev ≠ .complete) :
    LengthBodyTraceOk n es := by
  refine ⟨hd, fun pre e post hes => ⟨fun hc => ?_, fun q x r hq hx _ _ => ?_⟩⟩
  · exact absurd hc (plain e (by rw [hes]; simp)).2.2
  · have hxm : x ∈ es := by rw [hes, hq]; simp
    rcases hx with rfl | rfl
    · exact absurd rfl (plain _ hxm).1
    · exact absurd rfl (plain _ hxm).2.1

theorem Reading.traceOk {n e : Nat} {es : List LengthBodyEvent} (h : Reading n e es) :
    LengthBodyTraceOk n es := by
  obtain ⟨hd, rest, -⟩ := h
  apply traceOk_of_plain hd
  intro ev hev
  cases es with
  | nil => simp at hev
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hd
    subst hd
    rcases List.mem_cons.mp hev with rfl | ht
    · simp
    · rcases rest ev ht with ⟨k, rfl⟩ | rfl <;> simp

theorem reading_start (n : Nat) : Reading n 0 [.declared n] := ⟨rfl, by simp, rfl⟩

/-- Content and closes keep a message being read. -/
theorem Reading.extend {n e : Nat} {es t : List LengthBodyEvent} (h : Reading n e es)
    (ht : ∀ ev ∈ t, (∃ k, ev = .octets k) ∨ ev = .close) :
    Reading n (e + LengthBodyEvent.received t) (es ++ t) := by
  obtain ⟨hd, rest, hr⟩ := h
  cases es with
  | nil => simp at hd
  | cons a es' =>
    refine ⟨by simpa using hd, ?_, by rw [received_append, hr]⟩
    intro ev hev
    simp only [List.cons_append, List.tail_cons, List.mem_append] at hev
    rcases hev with h1 | h1
    · exact rest ev (by simpa using h1)
    · exact ht ev h1

theorem Reading.no_marks {n e : Nat} {es : List LengthBodyEvent} (h : Reading n e es) :
    ∀ ev ∈ es, ev ≠ .senderClosed ∧ ev ≠ .timedOut ∧ ev ≠ .complete := by
  obtain ⟨hd, rest, -⟩ := h
  intro ev hev
  cases es with
  | nil => simp at hev
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hd
    subst hd
    rcases List.mem_cons.mp hev with rfl | ht
    · simp
    · rcases rest ev ht with ⟨k, rfl⟩ | rfl <;> simp

/-- A `senderClosed` or `timedOut`. -/
def Mark (x : LengthBodyEvent) : Prop := x = .senderClosed ∨ x = .timedOut

/-- No mark in `L` still waits for its `incomplete` and `close`: each came
after a `complete` or after `n` octets. -/
def Answered (n : Nat) (L : List LengthBodyEvent) : Prop :=
  ∀ q x r, L = q ++ x :: r → Mark x → LengthBodyEvent.complete ∉ q →
    LengthBodyEvent.received q < n → False

theorem snoc_split {α : Type _} {L q r : List α} {e x : α} (h : L ++ [e] = q ++ x :: r) :
    (r = [] ∧ q = L ∧ x = e) ∨ (∃ r', r = r' ++ [e] ∧ L = q ++ x :: r') := by
  rcases List.eq_nil_or_concat r with rfl | ⟨r', z, rfl⟩
  · have h1 : L ++ [e] = q ++ [x] := by simpa using h
    obtain ⟨hL, he⟩ := List.append_inj' h1 rfl
    simp only [List.cons.injEq, and_true] at he
    exact Or.inl ⟨rfl, hL.symm, he.symm⟩
  · have h2 : L ++ [e] = (q ++ x :: r') ++ [z] := by rw [h]; simp
    obtain ⟨hL, he⟩ := List.append_inj' h2 rfl
    simp at he
    subst he
    exact Or.inr ⟨r', by simp, hL⟩

/-- Appending one event, checked against the rule. -/
theorem traceOk_snoc {n : Nat} {L : List LengthBodyEvent} {e : LengthBodyEvent}
    (h : LengthBodyTraceOk n L) (hne : L ≠ [])
    (hc : e = .complete → LengthBodyEvent.received L = n)
    (hx : ∀ q x r, L = q ++ x :: r → Mark x → LengthBodyEvent.complete ∉ q →
      LengthBodyEvent.received q < n →
      (r = [] → e = .incomplete) ∧ (r ≠ [] → r = [.incomplete] ∧ e = .close)) :
    LengthBodyTraceOk n (L ++ [e]) := by
  obtain ⟨hd, hall⟩ := h
  refine ⟨?_, fun pre e' post hes => ?_⟩
  · cases L with
    | nil => exact absurd rfl hne
    | cons a t => simpa using hd
  · rcases snoc_split hes with ⟨rfl, rfl, rfl⟩ | ⟨post', -, hL⟩
    · exact ⟨hc, fun q x r hq hxk hnc hlt => hx q x r hq hxk hnc hlt⟩
    · exact hall pre e' post' hL

theorem Answered.nil (n : Nat) : Answered n [] := by
  intro q x r h; simp at h

/-- Appending an event that is no mark keeps every mark answered. -/
theorem Answered.snoc {n : Nat} {L : List LengthBodyEvent} {e : LengthBodyEvent}
    (h : Answered n L) (he : ¬ Mark e) : Answered n (L ++ [e]) := by
  intro q x r hq hm hnc hlt
  rcases snoc_split hq with ⟨-, -, rfl⟩ | ⟨r', -, hL⟩
  · exact he hm
  · exact h q x r' hL hm hnc hlt

/-- A mark after `n` octets, or after a `complete`, is answered. -/
theorem Answered.snoc_mark {n : Nat} {L : List LengthBodyEvent} {e : LengthBodyEvent}
    (h : Answered n L) (hok : LengthBodyEvent.complete ∈ L ∨ n ≤ LengthBodyEvent.received L) :
    Answered n (L ++ [e]) := by
  intro q x r hq hm hnc hlt
  rcases snoc_split hq with ⟨-, rfl, -⟩ | ⟨r', -, hL⟩
  · rcases hok with hc | hc
    · exact hnc hc
    · omega
  · exact h q x r' hL hm hnc hlt

/-- With every mark answered, appending anything but an early `complete` keeps the rule. -/
theorem traceOk_snoc_answered {n : Nat} {L : List LengthBodyEvent} {e : LengthBodyEvent}
    (h : LengthBodyTraceOk n L) (hne : L ≠ []) (ha : Answered n L)
    (hc : e = .complete → LengthBodyEvent.received L = n) :
    LengthBodyTraceOk n (L ++ [e]) :=
  traceOk_snoc h hne hc (fun q x r hq hm hnc hlt => (ha q x r hq hm hnc hlt).elim)

theorem Reading.answered {n e : Nat} {es : List LengthBodyEvent} (h : Reading n e es) :
    Answered n es := by
  intro q x r hq hm _ _
  have := h.no_marks x (by rw [hq]; simp)
  rcases hm with rfl | rfl <;> simp at this

theorem Reading.ne_nil {n e : Nat} {es : List LengthBodyEvent} (h : Reading n e es) : es ≠ [] := by
  intro he; subst he; simp [Reading] at h

theorem complete_not_mem_of_reading {n e : Nat} {es : List LengthBodyEvent} (h : Reading n e es) :
    LengthBodyEvent.complete ∉ es := fun hm => (h.no_marks _ hm).2.2 rfl

/-- Where the engine stops reading a message: what it may report then. -/
inductive Stop (n e : Nat) : List LengthBodyEvent → Prop where
  /-- It stops without a word. -/
  | quiet : Stop n e []
  /-- It reports the message incomplete, with no mark to answer. -/
  | abandon : Stop n e [.incomplete]
  /-- The sender closed or the recipient timed out: incomplete. -/
  | cut (x : LengthBodyEvent) (hx : Mark x) : Stop n e [x, .incomplete]
  /-- All `n` octets came: complete, after a `senderClosed` or not, then
  only reports with no octets (`incomplete` or `complete`). -/
  | done (pre post : List LengthBodyEvent) (he : e = n)
      (hpre : pre = [] ∨ pre = [.senderClosed])
      (hpost : ∀ ev ∈ post, ev = .incomplete ∨ ev = .complete) :
      Stop n e (pre ++ .complete :: post)

theorem not_mark_incomplete : ¬ Mark .incomplete := by simp [Mark]
theorem not_mark_close : ¬ Mark .close := by simp [Mark]
theorem not_mark_complete : ¬ Mark .complete := by simp [Mark]

/-- Appending `incomplete`s and `complete`s after all `n` octets, with every
mark answered. -/
theorem append_ends {n : Nat} {L post : List LengthBodyEvent}
    (h : LengthBodyTraceOk n L) (hne : L ≠ []) (ha : Answered n L)
    (hr : LengthBodyEvent.received L = n)
    (hpost : ∀ ev ∈ post, ev = .incomplete ∨ ev = .complete) :
    LengthBodyTraceOk n (L ++ post) ∧ Answered n (L ++ post) := by
  induction post generalizing L with
  | nil => simpa using ⟨h, ha⟩
  | cons z post' ih =>
    have hz := hpost z (by simp)
    have h1 := traceOk_snoc_answered (e := z) h hne ha (fun _ => hr)
    have hnm : ¬ Mark z := by rcases hz with rfl | rfl <;> simp [Mark]
    have hr1 : LengthBodyEvent.received (L ++ [z]) = n := by
      rw [received_append, hr]; rcases hz with rfl | rfl <;> simp [received_cons]
    have := ih h1 (by simp) (ha.snoc hnm) hr1 (fun ev hev => hpost ev (by simp [hev]))
    simpa using this

/-- A message read and then stopped as `Stop` says meets the rule, and
still does after one more close. -/
theorem Reading.settle {n e : Nat} {es t : List LengthBodyEvent} (h : Reading n e es)
    (hs : Stop n e t) : Settled n (es ++ t) := by
  have ok := h.traceOk
  have ha := h.answered
  have hne := h.ne_nil
  have ⟨_, _, hr⟩ := h
  cases hs with
  | quiet =>
    simp only [List.append_nil]
    exact ⟨ok, traceOk_snoc_answered ok hne ha (by simp)⟩
  | abandon =>
    have o1 := traceOk_snoc_answered (e := .incomplete) ok hne ha (by simp)
    exact ⟨o1, traceOk_snoc_answered o1 (by simp) (ha.snoc not_mark_incomplete) (by simp)⟩
  | cut x hx =>
    have o1 := traceOk_snoc_answered (e := x) ok hne ha
      (by intro hc; subst hc; simp [Mark] at hx)
    have hnc := complete_not_mem_of_reading h
    have o2 : LengthBodyTraceOk n (es ++ [x] ++ [.incomplete]) := by
      apply traceOk_snoc o1 (by simp) (by simp)
      intro q y r hq hm hnc' hlt
      rcases snoc_split hq with ⟨rfl, -, -⟩ | ⟨r', -, hL⟩
      · exact ⟨fun _ => rfl, fun h => absurd rfl h⟩
      · exact (ha q y r' hL hm hnc' hlt).elim
    refine ⟨by simpa using o2, ?_⟩
    have o3 : LengthBodyTraceOk n (es ++ [x] ++ [.incomplete] ++ [.close]) := by
      apply traceOk_snoc o2 (by simp) (by simp)
      intro q y r hq hm hnc' hlt
      rcases snoc_split hq with ⟨-, -, rfl⟩ | ⟨r', rfl, hL⟩
      · exact absurd hm not_mark_incomplete
      · rcases snoc_split hL with ⟨rfl, -, -⟩ | ⟨r'', rfl, hL'⟩
        · exact ⟨fun h => by simp at h, fun _ => ⟨rfl, rfl⟩⟩
        · exact (ha q y r'' hL' hm hnc' hlt).elim
    simpa using o3
  | done pre post he hpre hpost =>
    have hrn : LengthBodyEvent.received es = n := by rw [hr, he]
    -- the optional `senderClosed`
    have step1 : LengthBodyTraceOk n (es ++ pre) ∧ Answered n (es ++ pre) ∧
        LengthBodyEvent.received (es ++ pre) = n := by
      rcases hpre with rfl | rfl
      · simpa using ⟨ok, ha, hrn⟩
      · exact ⟨traceOk_snoc_answered ok hne ha (by simp), ha.snoc_mark (Or.inr (by omega)),
          by rw [received_append, hrn]; simp [received_cons]⟩
    obtain ⟨o1, ha1, hr1⟩ := step1
    have hne1 : es ++ pre ≠ [] := by simp [hne]
    have o2 := traceOk_snoc_answered (e := .complete) o1 hne1 ha1 (fun _ => hr1)
    have ha2 : Answered n (es ++ pre ++ [.complete]) := ha1.snoc not_mark_complete
    have hr2 : LengthBodyEvent.received (es ++ pre ++ [.complete]) = n := by
      rw [received_append, hr1]; simp [received_cons]
    obtain ⟨o3, ha3⟩ := append_ends o2 (by simp) ha2 hr2 hpost
    have hshape : es ++ (pre ++ LengthBodyEvent.complete :: post) =
        es ++ pre ++ [.complete] ++ post := by simp
    rw [hshape]
    exact ⟨o3, traceOk_snoc_answered o3 (by simp) ha3 (by simp)⟩

/-- A settled message's trace with one more close meets the rule. -/
theorem Settled.close {n : Nat} {es : List LengthBodyEvent} (h : Settled n es) :
    LengthBodyTraceOk n (es ++ [.close]) := h.2

/-- The opening of a message: the declaration, then what the step that
declared it reported about it. -/
theorem opening_settle {n : Nat} {t : List LengthBodyEvent} (hs : Stop n 0 t) :
    Settled n (.declared n :: t) := by
  simpa using (reading_start n).settle hs

end Http1EngineLengthBody
