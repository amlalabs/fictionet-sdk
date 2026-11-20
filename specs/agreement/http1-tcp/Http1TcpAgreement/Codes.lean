import Http1TcpAgreement.Lives

/-!
# Failure codes, and the shapes `Http1Host` states its side in

`eventOf` gives every failure one code (`gone`). The `Http1Host` spec
(`Http1HostSpec.eventOf`, `streamOf`) carries the code of the last `.error`
notice into the `.failed` of the reset that follows it. The two histories
differ only in failure codes (`coded_alike`), and neither `Legal` nor
`Lives` reads a code (`Legal.alike`, `Lives.alike`), so every theorem here
holds for the coded history too (`coded_legal`, `coded_lives`).

`Http1HostSpec`'s `GuaranteesDown` gives a pair's calls as runs of
byte-stream commands through `callOf`, flattened. Such a list is orderly
(`orderly_runs`), with or without the OPEN that made the connection.
-/

namespace Http1Tcp

open TcpSpec

set_option pp.structureInstances false

/-- The same event but for a failure's code. -/
def Alike : Ev → Ev → Prop
  | .failed _, .failed _ => True
  | a, b => a = b

theorem Alike.next {a b : Ev} (h : Alike a b) (p : Phase) : p.next a = p.next b := by
  cases a <;> cases b <;> first
    | rfl
    | (cases p <;> rfl)
    | cases h

theorem Phase.run_alike {xs ys : List Ev} (h : List.Forall₂ Alike xs ys) (p : Phase) :
    p.run xs = p.run ys := by
  induction h generalizing p with
  | nil => rfl
  | cons a _ ih =>
    simp only [Phase.run, a.next p]
    cases p.next _ with
    | none => rfl
    | some q => exact ih q

theorem Lives.run_alike {xs ys : List Ev} (h : List.Forall₂ Alike xs ys) (p : Phase) :
    Lives.run p xs = Lives.run p ys := by
  induction h generalizing p with
  | nil => rfl
  | cons a _ ih =>
    simp only [Lives.run, a.next p.again]
    cases p.again.next _ with
    | none => rfl
    | some q => exact ih q

/-- Legality does not read failure codes. -/
theorem Legal.alike {xs ys : List Ev} (h : List.Forall₂ Alike xs ys) (l : Legal xs) : Legal ys := by
  unfold Legal at l ⊢
  rw [← Phase.run_alike h]
  exact l

theorem Lives.alike {xs ys : List Ev} (h : List.Forall₂ Alike xs ys) (l : Lives xs) : Lives ys := by
  unfold Lives at l ⊢
  rw [← Lives.run_alike h]
  exact l

/-- A notice as a byte-stream event, a failure carrying `cause`
(`Http1HostSpec.eventOf`). -/
def codedOne (cause : UInt64) : Effect → Option Ev
  | .data span => some (.data span)
  | .endOfStream => some (.ended .normal)
  | .reset => some (.failed ⟨cause⟩)
  | .closed => some .closed
  | _ => none

/-- The cause after a notice: an error's code, else unchanged. -/
def nextCause (code : Error → UInt64) (cause : UInt64) : Effect → UInt64
  | .error err => code err
  | _ => cause

/-- A connection's notices as byte-stream events, each failure carrying the
code of the last error before it (`Http1HostSpec.streamOf`, for one pair). -/
def coded (code : Error → UInt64) : UInt64 → List Effect → List Ev
  | _, [] => []
  | cause, e :: es => (codedOne cause e).toList ++ coded code (nextCause code cause e) es

theorem coded_alike (code : Error → UInt64) (cause : UInt64) (es : List Effect) :
    List.Forall₂ Alike (stream es) (coded code cause es) := by
  induction es generalizing cause with
  | nil => exact .nil
  | cons e es ih =>
    cases e with
    | data span => exact .cons rfl (ih _)
    | endOfStream => exact .cons rfl (ih _)
    | reset => exact .cons trivial (ih _)
    | closed => exact .cons rfl (ih _)
    | _ => exact ih _

theorem coded_legal (code : Error → UInt64) (cause : UInt64) {es : List Effect}
    (l : Legal (stream es)) : Legal (coded code cause es) :=
  l.alike (coded_alike code cause es)

theorem coded_lives (code : Error → UInt64) (cause : UInt64) {es : List Effect}
    (l : Lives (stream es)) : Lives (coded code cause es) :=
  l.alike (coded_alike code cause es)

/-- Runs of byte-stream commands through `callOf`, one after another, are
orderly. -/
theorem orderly_runs (runs : List (List Call)) :
    Orderly ((runs.map (fun run => run.map callOf)).flatten) := by
  intro w m
  obtain ⟨l, hl, hw⟩ := List.mem_flatten.mp (List.mem_of_mem_tail m)
  obtain ⟨run, -, rfl⟩ := List.mem_map.mp hl
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hw
  exact callOf_revives c

/-- The same behind the OPEN that made the connection. -/
theorem orderly_opened_runs (opener : Command) (runs : List (List Call)) :
    Orderly (opener :: (runs.map (fun run => run.map callOf)).flatten) := by
  intro w m
  obtain ⟨l, hl, hw⟩ := List.mem_flatten.mp m
  obtain ⟨run, -, rfl⟩ := List.mem_map.mp hl
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hw
  exact callOf_revives c

#print axioms coded_legal
#print axioms coded_lives
#print axioms orderly_opened_runs

end Http1Tcp
