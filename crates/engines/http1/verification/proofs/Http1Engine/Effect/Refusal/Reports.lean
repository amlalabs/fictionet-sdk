import Http1Engine.Refusals

/-! # Reporting a refusal on a FIFO that also carries other events -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Pushed Benign)
open fictionet_proto_http1.http1.head (RequestError)

set_option autoImplicit false

namespace Http1Reports

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE
variable {s mid next : Http1 B H K C HEAD LINES PENDING USER WIRE}

variable {answer : Result (Option RequestError)} {es : List (Event B)}

def Ordinary (event : Event B) : Prop :=
  match event with
  | .RequestHead .. | .RequestRejected .. => False
  | _ => True

theorem ordinary_of_benign {event : Event B} (h : Benign event) : Ordinary event := by
  cases event <;> simp [Ordinary, Benign] at *

theorem refusals_append (xs ys : List (Event B)) :
    refusals (xs ++ ys) = refusals xs ++ refusals ys := by simp [refusals]

theorem ordinary (all : ∀ e ∈ es, Ordinary e) : refusals es = [] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have head := all e (by simp)
    have tail := ih (fun item mem => all item (by simp [mem]))
    unfold refusals at *
    cases e <;> simp_all [Ordinary]

theorem Reports.quiet (push : Pushed s.user next.user es) (none : refusals es = []) :
    Reports s next (ok Option.none) := ⟨es, push, .inl ⟨rfl, none⟩⟩

theorem Reports.same (eq : next.user = s.user) : Reports s next (ok none) :=
  .quiet (es := []) (by rw [eq]; exact Pushed.refl _) rfl

theorem Reports.benign (push : Pushed s.user next.user es) (all : ∀ e ∈ es, Benign e) :
    Reports s next (ok none) :=
  .quiet push (ordinary fun e he => ordinary_of_benign (all e he))

theorem Reports.after (report : Reports s mid answer) (added : Reports mid next (ok none)) :
    Reports s next answer := by
  obtain ⟨xs, first, events⟩ := report
  obtain ⟨ys, last, quiet⟩ := added
  have zero : refusals ys = [] := by
    simpa using quiet
  refine ⟨_, first.trans last, ?_⟩
  rwa [refusals_append, zero, List.append_nil]

theorem Reports.change_source (report : Reports mid next answer) (user : mid.user = s.user)
    (num : mid.rules.next_number = s.rules.next_number) : Reports s next answer := by
  unfold Reports at *
  rwa [user, num] at report

def atHead (r : Read) (answer : Result (Option RequestError)) : Result (Option RequestError) :=
  match r with
  | .Head => answer
  | _ => ok none

def reading (s : Engine) : Result (Option RequestError) :=
  atHead s.read (inspect aR s)

def whenReady (s : Engine) : Result (Option RequestError) :=
  atHead s.read (do
    let ready ← rules.Http1.readable aR aM cB hH kK cC s
    if ready then inspect aR s else ok none)

end Http1Reports
