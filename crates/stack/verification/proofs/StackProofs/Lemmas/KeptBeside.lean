import StackProofs.Lemmas.OneCall
import LayerRfc.Restrict

/-! # A fact of the log and of what crossed, kept beside the relation of a layer

`MeetsRfc.beside`: a layer that meets its rules keeps a fact `P` of its log and of what crossed, when `P` stays by
whatever one call adds (`Grows`). Only a packet left alone is asked of the layer itself (`ArrivesBeside`). -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

variable {S Bl Ab Rq Rd Rf Ur N K E B U W D Q A : Type}
  {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A} {r : Rfc E B U W D}
  {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
  {bound : Nat} {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
  {Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop} {wait : Bool} {ev : Option (Bl → Prop)}
  {fills : Option (Rq → Nat)} {P : List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}

/-- `P` stays when one call adds to a log and to what crossed, both kept by the rules. -/
def Grows (r : Rfc E B U W D) (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf))
    (P : List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop) : Prop :=
  ∀ {l es h hs}, Kept r rd l h → Kept r rd (l ++ es) (h ++ hs) → OneCall hs → P l h → P (l ++ es) (h ++ hs)

/-- An arrival as `MeetsRfc.arrive` says it, where a packet left alone keeps `P`. -/
def ArrivesBeside (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (r : Rfc E B U W D)
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf))
    (back : Rf → Bl → Prop) (backUp : Ur → Ab → Prop)
    (Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (P : List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (ev : Option (Bl → Prop)) : Prop :=
  ∀ {s l h} (now : U64) (b : Bl), Rel s l h → withArrivalEvidence ev b
    (∃ a s', m.arrive s now b = ok (a, s') ∧ Hands back b a ∧
      ((∃ es, (a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: answer a)) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
        (a = .Held → HeldThen m r backUp Rel s' (l ++ es) (h ++ [.below b]) now) ∧
        ∀ x, a = .Up x → ∀ why, backUp why x → ∃ s'' es', m.refused s' now why = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
       (a = .Done ∧ (OwesPrepare m s now ∨ HeldBack m s now) ∧
        r.controlOnly l (rd.below (downs h) (.record b)) ∧
        ∃ es, Rel s' (l ++ es) (h ++ [.offered b]) ∧
        (P l h → P (l ++ es) (h ++ [.offered b])) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now))))

private theorem heldThen_beside {s : S} {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {now : U64}
    (held : HeldThen m r backUp Rel s l h now)
    (grow : ∀ {s' es hs}, Rel s' (l ++ es) (h ++ hs) → (∀ e ∈ hs, PlainItem e) → P (l ++ es) (h ++ hs)) :
    HeldThen m r backUp (fun s l h => Rel s l h ∧ P l h) s l h now := by
  obtain ⟨⟨s₁, es₁, ran₁, rel₁, at₁, on₁⟩, ⟨o, holds, each⟩⟩ := held
  refine ⟨⟨s₁, es₁, ran₁, ⟨rel₁, grow rel₁ (by simp [PlainItem])⟩, at₁, on₁⟩, ⟨o, holds, fun x is => ?_⟩⟩
  obtain ⟨⟨s₂, es₂, ran₂, rel₂, at₂, on₂⟩, refusals⟩ := each x is
  refine ⟨⟨s₂, es₂, ran₂, ⟨rel₂, grow rel₂ (by simp [PlainItem])⟩, at₂, on₂⟩, fun why holds => ?_⟩
  obtain ⟨k, keeps, s₃, es₃, ran₃, rel₃, at₃, on₃⟩ := refusals why holds
  exact ⟨k, keeps, s₃, es₃, ran₃, ⟨rel₃, grow rel₃ (by simp [PlainItem])⟩, at₃, on₃⟩

/-- **A layer that meets its rules keeps `P` too**, when `P` grows with its calls and its arrivals keep it. -/
theorem MeetsRfc.beside
    (meets : MeetsRfc m api r rd bound back backUp Rel sized sizedDown wait ev fills) (grows : Grows r rd P)
    (arrives : ArrivesBeside m r rd back backUp Rel P ev) :
    MeetsRfc m api r rd bound back backUp (fun s l h => Rel s l h ∧ P l h) sized sizedDown wait ev fills := by
  have grow {s l h s' es hs} (rel : Rel s l h ∧ P l h) (after : Rel s' (l ++ es) (h ++ hs)) (call : OneCall hs) :
      P (l ++ es) (h ++ hs) := grows (meets.kept rel.1) (meets.kept after) call rel.2
  have plain {s l h s' es hs} (rel : Rel s l h ∧ P l h) (after : Rel s' (l ++ es) (h ++ hs))
      (each : ∀ e ∈ hs, PlainItem e) : P (l ++ es) (h ++ hs) := grow rel after (.plain each)
  have log {s l h s' es} (rel : Rel s l h ∧ P l h) (after : Rel s' (l ++ es) h) : Rel s' (l ++ es) h ∧ P (l ++ es) h :=
    ⟨after, by simpa using plain (hs := []) rel (by simpa using after) (by simp)⟩
  have answers (a : layer.Arrival Ab Rf) : ∀ e ∈ (answer a : List (Ev Bl Ab Rq Ur Rd Rf Q A N)), PlainItem e := by
    cases a <;> simp [answer, PlainItem]
  constructor
  case kept => exact fun rel => meets.kept rel.1
  case arrive =>
    intro s l h now b rel
    refine withArrivalEvidence_mono (fun taken => ?_) (arrives now b rel.1)
    obtain ⟨a, s', ran, hands, ⟨es, after, at_, on, held, refused⟩ | ⟨done, owes, control, es, after, left, at_, on⟩⟩ :=
      taken
    · refine ⟨a, s', ran, hands, .inl ⟨es, fun open_ => ⟨after open_, plain rel (after open_) ?_⟩, at_, on,
        fun is => heldThen_beside (held is) fun later each => ?_, fun x is why holds => ?_⟩⟩
      · simpa [PlainItem] using answers a
      · simpa [List.append_assoc] using
          plain rel (by simpa [List.append_assoc] using later) (by simpa [PlainItem] using each)
      · obtain ⟨s'', es', ran', after', at', on'⟩ := refused x is why holds
        refine ⟨s'', es', ran', ⟨after', ?_⟩, at', on'⟩
        subst is
        simpa [List.append_assoc] using
          plain rel (by simpa [List.append_assoc] using after') (by simp [answer, PlainItem])
    · exact ⟨a, s', ran, hands, .inr ⟨done, owes, control, es, ⟨after, left rel.2⟩, at_, on⟩⟩
  case call =>
    intro s l h now q adm rel
    obtain ⟨x, s', es, ran, after, at_, on⟩ := meets.call now q adm rel.1
    exact ⟨x, s', es, ran, ⟨after, plain rel after (by simp [PlainItem])⟩, at_, on⟩
  case pull =>
    intro s l h now rel
    obtain ⟨p, s', es, ran, after, at_, on, ref⟩ := meets.pull now rel.1
    refine ⟨p, s', es, ran, ⟨after, plain rel after (by cases p <;> simp [pulled, PlainItem])⟩, at_, on,
      fun x up why back => ?_⟩
    obtain ⟨s'', es', refused, after', at', on'⟩ := ref x up why back
    refine ⟨s'', es', refused, ⟨after', ?_⟩, at', on'⟩
    simpa [List.append_assoc] using plain rel (by simpa [List.append_assoc] using after') (by simp [PlainItem])
  case header =>
    intro s l h rq rel
    obtain ⟨o, prepared, ran, after, again, answered, later, never⟩ := meets.header rq rel.1
    refine ⟨o, prepared, ran, ⟨after, rel.2⟩, again, fun hd given => ?_, later, fun f given now => ?_⟩
    · obtain ⟨len, least, wrap, ref⟩ := answered hd given
      refine ⟨len, least, fun now out fits sized => ?_, fun f selected => ?_⟩
      · obtain ⟨s', out', es, wrapped, same, kept, padded, after', at_, on⟩ := wrap now out fits sized
        exact ⟨s', out', es, wrapped, same, kept, padded, ⟨after', plain rel after' (by simp [PlainItem])⟩, at_, on⟩
      · obtain ⟨g, refused, each⟩ := ref f selected
        refine ⟨g, refused, fun now => ?_⟩
        obtain ⟨es, after', at_, on⟩ := each now
        exact ⟨es, ⟨after', grow rel after' (.handedOn ..)⟩, at_, on⟩
    · obtain ⟨es, after', at_, on⟩ := never f given now
      exact ⟨es, ⟨after', plain rel after' (by simp [PlainItem])⟩, at_, on⟩
  case want =>
    intro s l h now rq rel
    obtain ⟨s', es, ran, after, at_, on⟩ := meets.want now rq rel.1
    exact ⟨s', es, ran, log rel after, at_, on⟩
  case prepare =>
    intro s l h now rel
    obtain ⟨o, s', es, ran, after, at_, answered, quiet⟩ := meets.prepare now rel.1
    have ready := log rel after
    refine ⟨o, s', es, ran, ready, at_, fun hd given => ?_, quiet⟩
    obtain ⟨len, sized, on, emit, unsent, deferred⟩ := answered hd given
    refine ⟨len, sized, on, fun out room => ?_, fun f => ?_, ?_⟩
    · obtain ⟨s'', out', es', emitted, length, after', at', on'⟩ := emit out room
      exact ⟨s'', out', es', emitted, length, ⟨after', plain ready after' (by simp [PlainItem])⟩, at', on'⟩
    · obtain ⟨s'', es', dropped, after', at', on'⟩ := unsent f
      exact ⟨s'', es', dropped, ⟨after', grow ready after' (.refused ..)⟩, at', on'⟩
    · obtain ⟨s'', es', marked, ⟨after', deferral⟩, at', on'⟩ := deferred
      exact ⟨s'', es', marked, ⟨⟨after', plain ready after' (by simp [PlainItem])⟩, deferral⟩, at', on'⟩
  case unblocked =>
    intro s l h rel
    obtain ⟨s', ran, after⟩ := meets.unblocked rel.1
    exact ⟨s', ran, after, rel.2⟩
  case wake => exact fun rel => meets.wake rel.1
  case progress =>
    obtain ⟨rank, burst, taken, nothing, none_, wakes, emits, unsents⟩ := meets.progress
    exact ⟨rank, burst, fun now s_ rel => taken now s_ rel.1, fun now s_ rel => nothing now s_ rel.1,
      fun now s_ rel => none_ now s_ rel.1, fun now s_ t_ w rel => wakes now s_ t_ w rel.1,
      fun now hd s_ out t_ out_ rel => emits now hd s_ out t_ out_ rel.1,
      fun now hd s_ f t_ rel => unsents now hd s_ f t_ rel.1⟩

end StackAccept
