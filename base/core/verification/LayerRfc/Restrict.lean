import LayerRfc

/-! # `MeetsRfc` on a relation with a kept fact

`MeetsRfc.restrict`: a layer that meets its RFC spec on `Rel`, and every
call of which keeps a fact `Q` of its state, meets it on
`fun s l h => Rel s l h ∧ Q s`. The calls are those `MeetsRfc` makes: the
layer's `arrive`, `refused`, `pull`, `wrap`, `want`, `prepare`, `emit`,
`unsent`, `deferred`, `unblocked` and `release`, and the API's calls.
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
  {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}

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

theorem HeldThen.restrict {R P : S → Prop} (kp : Keeps m api R P) {s : S} {l : List E}
    {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {now : U64} (held : HeldThen m r backUp Rel s l h now)
    (p : P s) : HeldThen m r backUp (fun s l h => Rel s l h ∧ P s) s l h now := by
  obtain ⟨⟨s', es, e, rel, at_, on⟩, ⟨o, eo, x⟩⟩ := held
  refine ⟨⟨s', es, e, ⟨rel, kp.release p e⟩, at_, on⟩, ⟨o, eo, fun y hy => ?_⟩⟩
  obtain ⟨⟨s₁, es₁, e₁, rel₁, at₁, on₁⟩, ref⟩ := x y hy
  refine ⟨⟨s₁, es₁, e₁, ⟨rel₁, kp.release p e₁⟩, at₁, on₁⟩, fun why bu => ?_⟩
  obtain ⟨k, ek, s₂, es₂, e₂, rel₂, at₂, on₂⟩ := ref why bu
  exact ⟨k, ek, s₂, es₂, e₂, ⟨rel₂, kp.release p e₂⟩, at₂, on₂⟩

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

/-- **`MeetsRfc` on a relation with a kept fact.** -/
theorem MeetsRfc.restrict {P : S → Prop} {ev : Option (Bl → Prop)}
    (hm : MeetsRfc m api r rd bound back backUp Rel sized sizedDown (arrivalEvidence := ev))
    (kp : Keeps m api (fun s => ∃ l h, Rel s l h) P) :
    MeetsRfc m api r rd bound back backUp (fun s l h => Rel s l h ∧ P s) sized sizedDown
      (arrivalEvidence := ev) where
  kept := fun rel => hm.kept rel.1
  arrive := by
    intro s l h now b ⟨rel, p⟩
    refine withArrivalEvidence_mono (fun res => ?_) (hm.arrive now b rel)
    obtain ⟨a, s', e, hands, rest⟩ := res
    have p' := kp.arrive ⟨l, h, rel⟩ p e
    refine ⟨a, s', e, hands, ?_⟩
    rcases rest with ⟨es, relA, at_, on, held, up⟩ | ⟨done, owes, ctrl, es, relD, at_, on⟩
    · refine Or.inl ⟨es, fun ne => ⟨relA ne, p'⟩, at_, on, fun ha => (held ha).restrict kp p', ?_⟩
      intro x hx why bu
      obtain ⟨s'', es', e₂, rel₂, at₂, on₂⟩ := up x hx why bu
      exact ⟨s'', es', e₂, ⟨rel₂, kp.refused ⟨_, _, relA (by rw [hx]; nofun)⟩ p' e₂⟩, at₂, on₂⟩
    · exact Or.inr ⟨done, owes, ctrl, es, ⟨relD, p'⟩, at_, on⟩
  call := by
    intro s l h now q ad ⟨rel, p⟩
    obtain ⟨x, s', es, e, rel', at_, on⟩ := hm.call now q ad rel
    exact ⟨x, s', es, e, ⟨rel', kp.call ⟨l, h, rel⟩ p e⟩, at_, on⟩
  pull := by
    intro s l h now ⟨rel, p⟩
    obtain ⟨pl, s', es, e, rel', at_, on, up⟩ := hm.pull now rel
    have p' := kp.pull ⟨l, h, rel⟩ p e
    refine ⟨pl, s', es, e, ⟨rel', p'⟩, at_, on, fun x hx why bu => ?_⟩
    obtain ⟨s'', es', e₂, rel₂, at₂, on₂⟩ := up x hx why bu
    exact ⟨s'', es', e₂, ⟨rel₂, kp.refused ⟨_, _, rel'⟩ p' e₂⟩, at₂, on₂⟩
  header := by
    intro s l h rq ⟨rel, p⟩
    obtain ⟨o, prepared, e, related, stable, ready, later, never⟩ := hm.header rq rel
    have keeps := kp.header ⟨l, h, rel⟩ p e
    refine ⟨o, prepared, e, ⟨related, keeps⟩, stable, fun hd ho => ?_, later, fun f hf now => ?_⟩
    · obtain ⟨b1, b2, wraps, unsends⟩ := ready hd ho
      refine ⟨b1, b2, fun now out le sz => ?_, fun f selected => ?_⟩
      · obtain ⟨s', out', es, ew, len, drop, szd, rel', at_, on⟩ := wraps now out le sz
        exact ⟨s', out', es, ew, len, drop, szd, ⟨rel', kp.wrap ⟨l, h, related⟩ keeps ew⟩, at_, on⟩
      · obtain ⟨g, forwarded, unsent⟩ := unsends f selected
        refine ⟨g, forwarded, fun now => ?_⟩
        obtain ⟨es, rel', at_, on⟩ := unsent now
        exact ⟨es, ⟨rel', keeps⟩, at_, on⟩
    · obtain ⟨es, rel', at_, on⟩ := never f hf now
      exact ⟨es, ⟨rel', keeps⟩, at_, on⟩
  want := by
    intro s l h now rq ⟨rel, p⟩
    obtain ⟨s', es, e, rel', at_, on⟩ := hm.want now rq rel
    exact ⟨s', es, e, ⟨rel', kp.want ⟨l, h, rel⟩ p e⟩, at_, on⟩
  prepare := by
    intro s l h now ⟨rel, p⟩
    obtain ⟨o, s', es, e, rel', at_, some', none'⟩ := hm.prepare now rel
    have p' := kp.prepare ⟨l, h, rel⟩ p e
    refine ⟨o, s', es, e, ⟨rel', p'⟩, at_, fun hd ho => ?_, none'⟩
    obtain ⟨b1, b2, on, emits, unsents, ⟨s'', es', ed, ⟨reld, defs⟩, atd, ond⟩⟩ := some' hd ho
    refine ⟨b1, b2, on, fun out len => ?_, fun f => ?_,
      ⟨s'', es', ed, ⟨⟨reld, kp.deferred ⟨_, _, rel'⟩ p' ed⟩, defs⟩, atd, ond⟩⟩
    · obtain ⟨s'', out', es', ee, len', rel'', at₂, on₂⟩ := emits out len
      exact ⟨s'', out', es', ee, len', ⟨rel'', kp.emit ⟨_, _, rel'⟩ p' ee⟩, at₂, on₂⟩
    · obtain ⟨s'', es', eu, rel'', at₂, on₂⟩ := unsents f
      exact ⟨s'', es', eu, ⟨rel'', kp.unsent ⟨_, _, rel'⟩ p' eu⟩, at₂, on₂⟩
  unblocked := by
    intro s l h ⟨rel, p⟩
    obtain ⟨s', e, rel'⟩ := hm.unblocked rel
    exact ⟨s', e, ⟨rel', kp.unblocked ⟨l, h, rel⟩ p e⟩⟩
  wake := fun rel => hm.wake rel.1
  progress := by
    obtain ⟨rank, burst, taken, nothing, none', wakes, emits, unsents⟩ := hm.progress
    exact ⟨rank, burst, fun now s' rel e => taken now s' rel.1 e,
      fun now s' rel e => nothing now s' rel.1 e, fun now s' rel e => none' now s' rel.1 e,
      fun now s' s'' w rel e pl ew ne lt => wakes now s' s'' w rel.1 e pl ew ne lt,
      fun now hd s' out s'' out' rel e len w => emits now hd s' out s'' out' rel.1 e len w,
      fun now hd s' f s'' rel e u => unsents now hd s' f s'' rel.1 e u⟩

end Restrict

#print axioms HeldThen.restrict
#print axioms MeetsRfc.restrict

end Calls
end Machines
