import LayerRfc

/-! # `MeetsRfc` on a relation with a kept fact

`MeetsRfc.restrict`: a layer that meets its RFC spec on `Rel`, and every
call of which keeps a fact `Q` of its state, meets it on
`fun s l h => Rel s l h ∧ Q s`. The calls are those `MeetsRfc` makes: the
layer's `arrive`, `refused`, `pull`, `wrap`, `want`, `prepare`, `emit`,
`unsent`, `deferred`, `unblocked` and `release`, and the API's calls.
`MeetsRfc.restrict_log`: the same for a fact that reads the log and what
crossed too, and stays when they grow (`KeepsLog`).
`tcp_no_hangs` keeps the row and owed arena counts this way. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace Machines
namespace Calls

section Restrict

variable {S Bl Ab Rq Rd Rf Ur N K E B U W D Q A : Type}
  {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A} {r : Rfc E B U W D}
  {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
  {bound : Nat} {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
  {Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop} {fills : Option (Rq → Nat)}

/-- Every call of `m` and of `api` from a state `R` holds of keeps `P`
(`release` from any state: it follows a held arrival, whose state `R` need
not hold of). -/
structure Keeps (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (api : Api S Q A) (R P : S → Prop) :
    Prop where
  arrive : ∀ {s s' now b a}, R s → P s → m.arrive s now b = ok (a, s') → P s'
  refused : ∀ {s s' now why}, R s → P s → m.refused s now why = ok s' → P s'
  call : ∀ {s s' now q x}, R s → P s → api.call s now q = ok (x, s') → P s'
  pull : ∀ {s s' now p}, R s → P s → m.pull s now = ok (p, s') → P s'
  header : ∀ {s s' rq answer}, R s → P s → m.LayerInst.header s rq = ok (answer, s') → P s'
  wrap : ∀ {s s' now rq out out'}, R s → P s → m.LayerInst.wrap s now rq out = ok (s', out') →
    P s'
  want : ∀ {s s' now rq}, R s → P s → m.LayerInst.want s now rq = ok s' → P s'
  prepare : ∀ {s s' now o}, R s → P s → m.LayerInst.prepare s now = ok (o, s') → P s'
  emit : ∀ {s s' now out out'}, R s → P s → m.LayerInst.emit s now out = ok (s', out') → P s'
  unsent : ∀ {s s' now f}, R s → P s → m.LayerInst.unsent s now f = ok s' → P s'
  deferred : ∀ {s s' now}, R s → P s → m.LayerInst.deferred s now = ok s' → P s'
  unblocked : ∀ {s s'}, R s → P s → m.LayerInst.unblocked s = ok s' → P s'
  release : ∀ {s s' now k}, P s → m.HoldsInst.release s now k = ok s' → P s'

/-- Nothing went down but a refusal of what came from below. -/
def NoneDown (xs : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : Prop := ∀ item, .down item ∈ xs → ∃ why, item = .refusal why

/-- The layer took nothing from below. -/
def NoneHeard (xs : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : Prop := ∀ b, .below b ∉ xs

/-- Every call of `m` and of `api` from a state `Rel` holds of keeps `P`, a fact of the state, its log and
what crossed. `P` stays when these grow and nothing goes down or comes from below (`grows`), so a call that sends nothing
says so of the log and what crossed before it. An arrival, which may make `P` hold of something new, and a call that sends
say what they add; an arrival takes one unit, and what it adds is of its time, unless the layer holds the unit back;
`returned` is for a unit from above that the layer below can never send. `emit`, `unsent` and `deferred` come right after
the `prepare` that gave their header, at its time. -/
structure KeepsLog (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (api : Api S Q A) (r : Rfc E B U W D)
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf))
    (Rel P : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop) : Prop where
  grows : ∀ {s l h} (es xs), Rel s (l ++ es) (h ++ xs) → NoneHeard xs → NoneDown xs → P s l h →
    P s (l ++ es) (h ++ xs)
  arrive : ∀ {s s' l h now b a} (es xs), Rel s l h → P s l h → m.arrive s now b = ok (a, s') →
    NoneHeard xs → NoneDown xs →
    (a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: xs) ∧ r.At (r.clock l now) es) → P s' (l ++ es) (h ++ .below b :: xs)
  offered : ∀ {s s' l h now b} (es), Rel s l h → P s l h → m.arrive s now b = ok (.Done, s') →
    r.controlOnly l (rd.below (downs h) (.record b)) → Rel s' (l ++ es) (h ++ [.offered b]) →
    r.At (r.clock l now) es → P s' (l ++ es) (h ++ [.offered b])
  refused : ∀ {s s' l h now why}, Rel s l h → P s l h → m.refused s now why = ok s' → P s' l h
  call : ∀ {s s' l h now q x}, Rel s l h → P s l h → api.call s now q = ok (x, s') → P s' l h
  pull : ∀ {s s' l h now p}, Rel s l h → P s l h → m.pull s now = ok (p, s') → P s' l h
  header : ∀ {s s' l h rq answer}, Rel s l h → P s l h → m.LayerInst.header s rq = ok (answer, s') →
    P s' l h
  wrap : ∀ {s s' l h now rq out out'} (es xs), Rel s l h → P s l h →
    m.LayerInst.wrap s now rq out = ok (s', out') → Rel s' (l ++ es) (h ++ xs) → P s' (l ++ es) (h ++ xs)
  returned : ∀ {s l h rq hd why told} (es), Rel s l h → P s l h → m.LayerInst.header s rq = ok (.Now hd, s) →
    Rel s (l ++ es) (h ++ [.above (.request rq), .down (.request hd.requested), .unsent why, .up (.never told)]) →
    P s (l ++ es) (h ++ [.above (.request rq), .down (.request hd.requested), .unsent why, .up (.never told)])
  want : ∀ {s s' l h now rq}, Rel s l h → P s l h → m.LayerInst.want s now rq = ok s' → P s' l h
  prepare : ∀ {s s' l h now o}, Rel s l h → P s l h → m.LayerInst.prepare s now = ok (o, s') → P s' l h
  emit : ∀ {s₀ l₀ h₀ hd s s' l h now out out'} (es xs), Rel s₀ l₀ h₀ →
    m.LayerInst.prepare s₀ now = ok (some hd, s) → out.length = hd.len.val → Rel s l h → P s l h →
    m.LayerInst.emit s now out = ok (s', out') → Rel s' (l ++ es) (h ++ xs) → NoneHeard xs →
    P s' (l ++ es) (h ++ xs)
  unsent : ∀ {s₀ l₀ h₀ hd s s' l h now f} (es xs), Rel s₀ l₀ h₀ → m.LayerInst.prepare s₀ now = ok (some hd, s) →
    Rel s l h → P s l h → m.LayerInst.unsent s now f = ok s' → Rel s' (l ++ es) (h ++ xs) → NoneHeard xs →
    P s' (l ++ es) (h ++ xs)
  deferred : ∀ {s₀ l₀ h₀ hd s s' l h now}, Rel s₀ l₀ h₀ → m.LayerInst.prepare s₀ now = ok (some hd, s) →
    Rel s l h → P s l h → m.LayerInst.deferred s now = ok s' → P s' l h
  unblocked : ∀ {s s' l h}, Rel s l h → P s l h → m.LayerInst.unblocked s = ok s' → P s' l h
  release : ∀ {s s' l h now k}, P s l h → m.HoldsInst.release s now k = ok s' → P s' l h

theorem KeepsLog.later {P : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    (kp : KeepsLog m api r rd Rel P) {s : S} {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (es : List E) (rel : Rel s (l ++ es) h) (p : P s l h) : P s (l ++ es) h := by
  simpa only [List.append_nil] using
    kp.grows es [] (by simpa only [List.append_nil] using rel) (fun _ no => nomatch no) (fun _ no => nomatch no) p

/-- A fact of the state alone. -/
theorem Keeps.log {P : S → Prop} (kp : Keeps m api (fun s => ∃ l h, Rel s l h) P) :
    KeepsLog m api r rd Rel (fun s _ _ => P s) where
  grows _ _ _ _ _ p := p
  arrive _ _ rel p e _ _ _ := kp.arrive ⟨_, _, rel⟩ p e
  offered _ rel p e _ _ _ := kp.arrive ⟨_, _, rel⟩ p e
  refused rel p e := kp.refused ⟨_, _, rel⟩ p e
  call rel p e := kp.call ⟨_, _, rel⟩ p e
  pull rel p e := kp.pull ⟨_, _, rel⟩ p e
  header rel p e := kp.header ⟨_, _, rel⟩ p e
  wrap _ _ rel p e _ := kp.wrap ⟨_, _, rel⟩ p e
  returned _ _ p _ _ := p
  want rel p e := kp.want ⟨_, _, rel⟩ p e
  prepare rel p e := kp.prepare ⟨_, _, rel⟩ p e
  emit _ _ _ _ _ rel p e _ _ := kp.emit ⟨_, _, rel⟩ p e
  unsent _ _ _ _ rel p e _ _ := kp.unsent ⟨_, _, rel⟩ p e
  deferred _ _ rel p e := kp.deferred ⟨_, _, rel⟩ p e
  unblocked rel p e := kp.unblocked ⟨_, _, rel⟩ p e
  release := kp.release

theorem HeldThen.restrict {P : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    (kp : KeepsLog m api r rd Rel P) {s : S} {l : List E}
    {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {now : U64} (held : HeldThen m r backUp Rel s l h now)
    (p : P s l h) : HeldThen m r backUp (fun s l h => Rel s l h ∧ P s l h) s l h now := by
  obtain ⟨⟨s', es, e, rel, at_, on⟩, ⟨o, eo, x⟩⟩ := held
  refine ⟨⟨s', es, e, ⟨rel, kp.grows _ _ rel (by simp [NoneHeard]) (by simp [NoneDown]) (kp.release p e)⟩, at_, on⟩,
    ⟨o, eo, fun y hy => ?_⟩⟩
  obtain ⟨⟨s₁, es₁, e₁, rel₁, at₁, on₁⟩, ref⟩ := x y hy
  refine ⟨⟨s₁, es₁, e₁, ⟨rel₁, kp.grows _ _ rel₁ (by simp [NoneHeard]) (by simp [NoneDown]) (kp.release p e₁)⟩, at₁, on₁⟩, fun why bu => ?_⟩
  obtain ⟨k, ek, s₂, es₂, e₂, rel₂, at₂, on₂⟩ := ref why bu
  exact ⟨k, ek, s₂, es₂, e₂, ⟨rel₂, kp.grows _ _ rel₂ (by simp [NoneHeard]) (by simp [NoneDown]) (kp.release p e₂)⟩, at₂, on₂⟩

/-- What a call keeps does not depend on which calls the API admits. -/
theorem Keeps.admitting {R P : S → Prop} (kp : Keeps m api R P) (a : S → Q → Prop) :
    Keeps m { api with admits := a } R P := by
  cases kp; constructor <;> assumption

/-- What a call keeps from the states `R` it keeps from fewer. -/
theorem Keeps.of_sub {R R' P : S → Prop} (kp : Keeps m api R P) (sub : ∀ {s}, R' s → R s) :
    Keeps m api R' P where
  arrive r := kp.arrive (sub r)
  refused r := kp.refused (sub r)
  call r := kp.call (sub r)
  pull r := kp.pull (sub r)
  header r := kp.header (sub r)
  wrap r := kp.wrap (sub r)
  want r := kp.want (sub r)
  prepare r := kp.prepare (sub r)
  emit r := kp.emit (sub r)
  unsent r := kp.unsent (sub r)
  deferred r := kp.deferred (sub r)
  unblocked r := kp.unblocked (sub r)
  release := kp.release

/-- Facts each kept are kept for the one that holds. -/
theorem Keeps.some {I : Type} {R : S → Prop} {given : I → Prop} {P : I → S → Prop}
    (kp : ∀ i, Keeps m api R (P i)) : Keeps m api R (fun s => ∃ i, given i ∧ P i s) where
  arrive := fun r ⟨i, is, p⟩ e => ⟨i, is, (kp i).arrive r p e⟩
  refused := fun r ⟨i, is, p⟩ e => ⟨i, is, (kp i).refused r p e⟩
  call := fun r ⟨i, is, p⟩ e => ⟨i, is, (kp i).call r p e⟩
  pull := fun r ⟨i, is, p⟩ e => ⟨i, is, (kp i).pull r p e⟩
  header := fun r ⟨i, is, p⟩ e => ⟨i, is, (kp i).header r p e⟩
  wrap := fun r ⟨i, is, p⟩ e => ⟨i, is, (kp i).wrap r p e⟩
  want := fun r ⟨i, is, p⟩ e => ⟨i, is, (kp i).want r p e⟩
  prepare := fun r ⟨i, is, p⟩ e => ⟨i, is, (kp i).prepare r p e⟩
  emit := fun r ⟨i, is, p⟩ e => ⟨i, is, (kp i).emit r p e⟩
  unsent := fun r ⟨i, is, p⟩ e => ⟨i, is, (kp i).unsent r p e⟩
  deferred := fun r ⟨i, is, p⟩ e => ⟨i, is, (kp i).deferred r p e⟩
  unblocked := fun r ⟨i, is, p⟩ e => ⟨i, is, (kp i).unblocked r p e⟩
  release := fun ⟨i, is, p⟩ e => ⟨i, is, (kp i).release p e⟩

/-- A conclusion that implies another keeps the arrival evidence it asks for. -/
theorem withArrivalEvidence_mono {ev : Option (Bl → Prop)} {b : Bl} {P Q : Prop} (f : P → Q)
    (h : withArrivalEvidence ev b P) : withArrivalEvidence ev b Q := by
  cases ev with
  | none => exact f h
  | some e => exact fun he => f (h he)

/-- **`MeetsRfc` on a relation with a kept fact of the state, its log and what crossed.** -/
theorem MeetsRfc.restrict_log {P : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {ev : Option (Bl → Prop)}
    (hm : MeetsRfc m api r rd bound back backUp Rel sized sizedDown (arrivalEvidence := ev) (fills := fills))
    (kp : KeepsLog m api r rd Rel P) :
    MeetsRfc m api r rd bound back backUp (fun s l h => Rel s l h ∧ P s l h) sized sizedDown
      (arrivalEvidence := ev) (fills := fills) where
  kept := fun rel => hm.kept rel.1
  arrive := by
    intro s l h now b ⟨rel, p⟩
    refine withArrivalEvidence_mono (fun res => ?_) (hm.arrive now b rel)
    obtain ⟨a, s', e, hands, rest⟩ := res
    refine ⟨a, s', e, hands, ?_⟩
    have quiet : NoneDown (answer a : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) := by cases a <;> simp [NoneDown, answer]
    have deaf : NoneHeard (answer a : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) := by cases a <;> simp [NoneHeard, answer]
    rcases rest with ⟨es, relA, at_, on, held, up⟩ | ⟨done, owes, ctrl, es, relD, at_, on⟩
    · refine Or.inl ⟨es, fun ne => ⟨relA ne, kp.arrive _ _ rel p e deaf quiet fun ne => ⟨relA ne, at_⟩⟩, at_, on,
        fun ha => (held ha).restrict kp (kp.arrive _ _ rel p e (by simp [NoneHeard]) (by simp [NoneDown])
          fun ne => (ne ha).elim), ?_⟩
      intro x hx why bu
      obtain ⟨s'', es', e₂, rel₂, at₂, on₂⟩ := up x hx why bu
      exact ⟨s'', es', e₂, ⟨rel₂, kp.grows _ _ rel₂ (by simp [NoneHeard]) (by simp [NoneDown])
        (kp.refused (relA (by rw [hx]; nofun)) (kp.arrive _ _ rel p e deaf quiet fun ne => ⟨relA ne, at_⟩) e₂)⟩, at₂, on₂⟩
    · subst done
      exact Or.inr ⟨rfl, owes, ctrl, es, ⟨relD, kp.offered _ rel p e ctrl relD at_⟩, at_, on⟩
  call := by
    intro s l h now q ad ⟨rel, p⟩
    obtain ⟨x, s', es, e, rel', at_, on⟩ := hm.call now q ad rel
    exact ⟨x, s', es, e, ⟨rel', kp.grows _ _ rel' (by simp [NoneHeard]) (by simp [NoneDown]) (kp.call rel p e)⟩, at_, on⟩
  pull := by
    intro s l h now ⟨rel, p⟩
    obtain ⟨pl, s', es, e, rel', at_, on, up⟩ := hm.pull now rel
    have p' := kp.grows es (pulled pl) rel' (by cases pl <;> simp [NoneHeard, pulled])
      (by cases pl <;> simp [NoneDown, pulled]) (kp.pull rel p e)
    refine ⟨pl, s', es, e, ⟨rel', p'⟩, at_, on, fun x hx why bu => ?_⟩
    obtain ⟨s'', es', e₂, rel₂, at₂, on₂⟩ := up x hx why bu
    subst hx
    have p'' := kp.grows es' [.above (.refusal why)] (by simpa [pulled] using rel₂) (by simp [NoneHeard])
      (by simp [NoneDown]) (kp.refused rel' p' e₂)
    exact ⟨s'', es', e₂, ⟨rel₂, by simpa [pulled] using p''⟩, at₂, on₂⟩
  header := by
    intro s l h rq ⟨rel, p⟩
    obtain ⟨o, prepared, e, related, stable, ready, later, never⟩ := hm.header rq rel
    have keeps := kp.header rel p e
    refine ⟨o, prepared, e, ⟨related, keeps⟩, stable, fun hd ho => ?_, later, fun f hf now => ?_⟩
    · obtain ⟨b1, b2, wraps, unsends⟩ := ready hd ho
      refine ⟨b1, b2, fun now out le sz => ?_, fun f selected => ?_⟩
      · obtain ⟨s', out', es, ew, len, drop, szd, rel', at_, on⟩ := wraps now out le sz
        exact ⟨s', out', es, ew, len, drop, szd, ⟨rel', kp.wrap _ _ related keeps ew rel'⟩, at_, on⟩
      · obtain ⟨g, forwarded, unsent⟩ := unsends f selected
        refine ⟨g, forwarded, fun now => ?_⟩
        obtain ⟨es, rel', at_, on⟩ := unsent now
        exact ⟨es, ⟨rel', kp.returned _ related keeps (ho ▸ stable) rel'⟩, at_, on⟩
    · obtain ⟨es, rel', at_, on⟩ := never f hf now
      exact ⟨es, ⟨rel', kp.grows _ _ rel' (by simp [NoneHeard]) (by simp [NoneDown]) keeps⟩, at_, on⟩
  want := by
    intro s l h now rq ⟨rel, p⟩
    obtain ⟨s', es, e, rel', at_, on⟩ := hm.want now rq rel
    exact ⟨s', es, e, ⟨rel', kp.later _ rel' (kp.want rel p e)⟩, at_, on⟩
  prepare := by
    intro s l h now ⟨rel, p⟩
    obtain ⟨o, s', es, e, rel', at_, some', none'⟩ := hm.prepare now rel
    have p' := kp.later es rel' (kp.prepare rel p e)
    refine ⟨o, s', es, e, ⟨rel', p'⟩, at_, fun hd ho => ?_, none'⟩
    obtain ⟨b1, b2, on, emits, unsents, ⟨s'', es', ed, ⟨reld, defs⟩, atd, ond⟩⟩ := some' hd ho
    refine ⟨b1, b2, on, fun out len => ?_, fun f => ?_,
      ⟨s'', es', ed, ⟨⟨reld, kp.grows _ _ reld (by simp [NoneHeard]) (by simp [NoneDown])
        (kp.deferred rel (ho ▸ e) rel' p' ed)⟩, defs⟩, atd, ond⟩⟩
    · obtain ⟨s'', out', es', ee, len', rel'', at₂, on₂⟩ := emits out len
      exact ⟨s'', out', es', ee, len', ⟨rel'', kp.emit _ _ rel (ho ▸ e) len rel' p' ee rel'' (by simp [NoneHeard])⟩, at₂, on₂⟩
    · obtain ⟨s'', es', eu, rel'', at₂, on₂⟩ := unsents f
      exact ⟨s'', es', eu, ⟨rel'', kp.unsent _ _ rel (ho ▸ e) rel' p' eu rel'' (by simp [NoneHeard])⟩, at₂, on₂⟩
  unblocked := by
    intro s l h ⟨rel, p⟩
    obtain ⟨s', e, rel'⟩ := hm.unblocked rel
    exact ⟨s', e, ⟨rel', kp.unblocked rel p e⟩⟩
  wake := fun rel => hm.wake rel.1
  progress := by
    obtain ⟨rank, burst, taken, nothing, none', wakes, emits, unsents⟩ := hm.progress
    exact ⟨rank, burst, fun now s' rel e => taken now s' rel.1 e,
      fun now s' rel e => nothing now s' rel.1 e, fun now s' rel e => none' now s' rel.1 e,
      fun now s' s'' w rel e pl ew ne lt => wakes now s' s'' w rel.1 e pl ew ne lt,
      fun now hd s' out s'' out' rel e len w => emits now hd s' out s'' out' rel.1 e len w,
      fun now hd s' f s'' rel e u => unsents now hd s' f s'' rel.1 e u⟩

/-- **`MeetsRfc` on a relation with a kept fact.** -/
theorem MeetsRfc.restrict {P : S → Prop} {ev : Option (Bl → Prop)}
    (hm : MeetsRfc m api r rd bound back backUp Rel sized sizedDown (arrivalEvidence := ev) (fills := fills))
    (kp : Keeps m api (fun s => ∃ l h, Rel s l h) P) :
    MeetsRfc m api r rd bound back backUp (fun s l h => Rel s l h ∧ P s) sized sizedDown
      (arrivalEvidence := ev) (fills := fills) :=
  hm.restrict_log kp.log

end Restrict

#print axioms HeldThen.restrict
#print axioms MeetsRfc.restrict

end Calls
end Machines
