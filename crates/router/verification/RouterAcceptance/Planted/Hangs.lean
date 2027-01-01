import RouterAcceptance.Answers

/-! # Planted routers that hang

One that loops on a packet, one whose calls may take any number of steps, and one that asks to be polled at once for
ever. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterAccept.Planted

/-- A call that was taken and does nothing but read these frames at every port. -/
def idle (came : List Octets) : Seen := ⟨true, fun _ => came, fun _ => [], none, false, fun _ => false, 1⟩

/-- A router that does nothing with what comes in, and loops on `planted`. A poll finds the frame its program last
gave to a device. -/
def loops (planted : Octets) : Router Octets Unit where
  State := Octets
  Fits _ _ := True
  Can _ _ := True
  Made _ _ _ made steps := made = some [] ∧ steps = 1
  Does frame call seen after := match call with
    | .deviceMut _ new => seen = idle [] ∧ after = new
    | .poll _ => frame ≠ planted ∧ seen = idle [frame] ∧ after = []
    | _ => seen = idle [] ∧ after = frame
  PollAt _ _ answer steps := answer = none ∧ steps = 1

theorem loops_refused (planted : Octets) (steps routeSteps : Sizes → Nat) (rounds : Nat) :
    ¬ Answers (loops planted) steps routeSteps rounds := fun answers => by
  have given : Runs (loops planted) [] [(.deviceMut 0#usize planted, idle [])] planted :=
    .next (r := loops planted) ⟨rfl, rfl⟩ (.none (r := loops planted) planted)
  obtain ⟨⟨_, _, does⟩, _⟩ := answers.returns (ports := []) (routes := []) (program := ()) ⟨rfl, rfl⟩ given
    (.poll ⟨0#u64⟩) trivial
  exact does.1 rfl

/-- A router whose calls may return after one step, and after any other number of them. -/
def anySteps : Router Unit Unit where
  State := Unit
  Fits _ _ := True
  Can _ _ := True
  Made _ _ _ made steps := made = some () ∧ steps = 1
  Does _ _ seen _ := ∃ steps, seen = { idle [] with steps }
  PollAt _ _ answer steps := answer = none ∧ steps = 1

theorem anySteps_refused (steps routeSteps : Sizes → Nat) (rounds : Nat) :
    ¬ Answers anySteps steps routeSteps rounds := fun answers => by
  have slow := (answers.returns (ports := []) (routes := []) (program := ()) ⟨rfl, rfl⟩ (.none (r := anySteps) ())
    .release trivial).2 { idle [] with steps := steps ⟨0, 0, 0⟩ + 1 } () ⟨0, 0, 0⟩ ⟨_, rfl⟩ (by simp [Small]) (by simp [Within])
    (by simp [Within, idle, Call.Small])
  exact absurd slow (by simp [Call.setsRoutes])

/-- A router that does nothing and always asks to be polled at once. -/
def neverRests : Router Unit Unit where
  State := Unit
  Fits _ _ := True
  Can _ _ := True
  Made _ _ _ made steps := made = some () ∧ steps = 1
  Does _ _ seen _ := seen = idle []
  PollAt _ now answer steps := answer = some now ∧ steps = 1

theorem neverRests_runs (now : Instant) : ∀ rounds, Runs neverRests () (List.replicate rounds (.poll now, idle [])) ()
  | 0 => .none (r := neverRests) ()
  | rounds + 1 => .next (r := neverRests) rfl (neverRests_runs now rounds)

theorem neverRests_refused (steps routeSteps : Sizes → Nat) (rounds : Nat) :
    ¬ Answers neverRests steps routeSteps rounds := fun answers => by
  have quiet : ∀ step ∈ List.replicate rounds (Call.poll ⟨0#u64⟩, idle []), Quiet (D := Unit) (R := Unit) ⟨0#u64⟩ step :=
    fun step mem => List.eq_of_mem_replicate mem ▸ ⟨rfl, fun _ => rfl⟩
  exact lt_irrefl _ (answers.settles (ports := []) (routes := []) (program := ()) (took := 1) ⟨rfl, rfl⟩
    (.none (r := neverRests) ()) List.length_replicate quiet (neverRests_runs _ rounds) ⟨rfl, rfl⟩ _ rfl)

end RouterAccept.Planted
