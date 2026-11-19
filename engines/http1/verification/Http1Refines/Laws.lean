import Http1Refines.Machine

/-!
# The HTTP/1.1 machine keeps its laws (`Http1Machine.laws`)

`Machines.Spec.Laws` for `Http1Machine.spec`: the ghost trace records exactly
what each step took and each pull gave, and every reachable state is within
the machine's capacity (`Fits`) with everything given so far as promised.
-/

namespace Http1Machine

open Machines Aeneas.Std
open HttpSpec HttpSpec.Interface

set_option autoImplicit false

variable {ε : Type} {P : Setup ε}

/-! ## What the pieces of a step leave alone -/

theorem AppliesWith.frame {sf : SendFacts} {a a' : Conn ε} {i : Input} {es : List Entry}
    (h : AppliesWith P sf a i es a') : a'.reader = a.reader ∧ a'.trace = a.trace := by
  obtain ⟨t, us, kept, outs, w', -, -, -, -, -, -, -, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem Lowers.trace {a a' : Conn ε} {i : Input} (h : Lowers P a i a') : a'.trace = a.trace := by
  obtain ⟨-, es, a₁, applies, rfl⟩ := h
  exact applies.frame.2

theorem UpTo.trace {a a' : Conn ε} (h : UpTo P a a') : a'.trace = a.trace := by
  rcases h with rfl | ⟨i, lowers⟩
  · rfl
  · exact lowers.trace

theorem Reported.trace {a a' : Conn ε} {said : Bool} (h : Reported P a said a') :
    a'.trace = a.trace := by
  cases h with
  | nothing => rfl
  | input _ lowers => exact lowers.trace
  | kept _ _ => rfl
  | content _ _ _ lowers => exact lowers.trace

theorem Nexts.trace {a a' : Conn ε} (h : Nexts P a a') : a'.trace = a.trace := by
  obtain ⟨side, rest, -, -, -, -, rfl⟩ := h
  rfl

theorem Reads.trace {a a' : Conn ε} (h : Reads P a a') : a'.trace = a.trace := by
  cases h with
  | release _ _ _ _ => rfl
  | eof _ _ _ first second => exact second.trace.trans first.trace
  | carry _ _ _ lowers => exact lowers.trace
  | discard _ _ _ lowers => exact lowers.trace
  | extra _ _ _ _ _ _ lowers => exact lowers.trace
  | step _ _ _ reported next _ =>
    rcases next with rfl | next
    · exact reported.trace
    · exact next.trace.trans reported.trace

theorem Does.trace {a a' : Conn ε} {w : Work} (h : Does P a w a') : a'.trace = a.trace := by
  cases w with
  | release =>
    have e : a' = released a := h
    rw [e]
    rfl
  | failed =>
    obtain ⟨es, a₁, applies, rfl⟩ := h
    exact applies.frame.2
  | tick =>
    obtain ⟨es, applies⟩ := h
    exact applies.frame.2
  | drive =>
    obtain ⟨es, applies⟩ := h
    exact applies.frame.2
  | read => exact Reads.trace h

theorem Run.keeps {a a' : Conn ε} (h : Run P a a') :
    a'.trace = a.trace ∧ (Fits P a → Fits P a') := by
  induction h with
  | rest => exact ⟨rfl, id⟩
  | step first _ ih =>
    obtain ⟨w, -, does, fits⟩ := first
    exact ⟨ih.1.trans does.trace, fun _ => ih.2 fits⟩

/-- `Fits` reads only the two queues and the pending exchanges. -/
theorem Fits.congr {a b : Conn ε} (ups : b.ups = a.ups) (downs : b.downs = a.downs)
    (pending : b.core.pending = a.core.pending) (h : Fits P a) : Fits P b := by
  unfold Fits userOctets wireOctets wireLen at h ⊢
  rw [ups, downs, pending]
  exact h

theorem Take.frame (P : Setup ε) (a : Conn ε) (x : StreamEvent) :
    (Take P a x).core = a.core ∧ (Take P a x).ups = a.ups ∧ (Take P a x).downs = a.downs ∧
      (Take P a x).trace = a.trace := by
  cases x with
  | data span =>
    simp only [Take]
    split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | ended why =>
    simp only [Take]
    split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | readFailed why => exact ⟨rfl, rfl, rfl, rfl⟩
  | writeFailed why => exact ⟨rfl, rfl, rfl, rfl⟩
  | failed why => exact ⟨rfl, rfl, rfl, rfl⟩
  | writeFinished => exact ⟨rfl, rfl, rfl, rfl⟩
  | closed => exact ⟨rfl, rfl, rfl, rfl⟩

/-- The invariant moves to a state that fits and has given nothing more. -/
theorem Inv.of {a b : Conn ε} (inv : Inv P a) (fits : Fits P b)
    (up : b.trace.up = a.trace.up) (down : b.trace.down = a.trace.down) : Inv P b := by
  refine ⟨fits, ?_, ?_⟩
  · rw [up]
    exact inv.2.1
  · rw [down]
    exact inv.2.2

/-! ## One input -/

theorem moves_below {a a' : Conn ε} {now : U64} {x : StreamEvent} {o : List Unit}
    (h : Moves P a (.below now x) o a') :
    a'.trace = { a.trace with below := a.trace.below ++ [x] } ∧ (Inv P a → Inv P a') := by
  obtain ⟨a₁, ⟨run, -⟩, rfl⟩ := h
  have frame := Take.frame P (timed a now) x
  have kept : a₁.trace = a.trace := run.keeps.1.trans frame.2.2.2
  refine ⟨?_, fun inv => ?_⟩
  · show ({ a₁.trace with below := a₁.trace.below ++ [x] } : Trace _ _ _ _) = _
    rw [kept]
  · have fits : Fits P a₁ :=
      run.keeps.2 (Fits.congr frame.2.1 frame.2.2.1 (congrArg State.pending frame.1) inv.1)
    exact Inv.of inv (Fits.congr rfl rfl rfl fits)
      (congrArg Trace.up kept : a₁.trace.up = a.trace.up)
      (congrArg Trace.down kept : a₁.trace.down = a.trace.down)

theorem Commands.trace {b a' : Conn ε} {c : Cmd} (h : Commands P b c a') :
    a'.trace = b.trace := by
  obtain ⟨-, ⟨-, rfl⟩ | ⟨sf, i, es, -, applies⟩ | ⟨-, -, rfl⟩⟩ := h
  · rfl
  · exact applies.frame.2
  · rfl

theorem moves_above {a a' : Conn ε} {now : U64} {c : Cmd} {o : List Unit}
    (h : Moves P a (.above now c) o a') :
    a'.trace = { a.trace with above := a.trace.above ++ [c] } ∧ (Inv P a → Inv P a') := by
  obtain ⟨a₁, commands, rfl⟩ := h
  have kept : a₁.trace = a.trace := commands.trace
  refine ⟨?_, fun inv => ?_⟩
  · show ({ a₁.trace with above := a₁.trace.above ++ [c] } : Trace _ _ _ _) = _
    rw [kept]
  · exact Inv.of inv (Fits.congr rfl rfl rfl commands.1)
      (congrArg Trace.up kept : a₁.trace.up = a.trace.up)
      (congrArg Trace.down kept : a₁.trace.down = a.trace.down)

theorem tick_keeps {a a' : Conn ε} {now : U64} {did : Bool} (h : Tick P a now did a') :
    a'.trace = a.trace ∧ (Inv P a → Inv P a') := by
  rcases h with ⟨-, -, run, -⟩ | ⟨-, -, rfl⟩
  · have kept : a'.trace = a.trace := run.keeps.1
    exact ⟨kept, fun inv => Inv.of inv (run.keeps.2 (Fits.congr rfl rfl rfl inv.1))
      (congrArg Trace.up kept) (congrArg Trace.down kept)⟩
  · exact ⟨rfl, fun inv => Inv.of inv (Fits.congr rfl rfl rfl inv.1) rfl rfl⟩

/-! ## A whole step -/

theorem takes_below {room : Conn ε → Prop} {a a' : Conn ε} {now : U64} {xs : List StreamEvent}
    {did : Bool} (h : Spec.Takes (Moves P) In.below room (Tick P) now a xs did a') :
    a'.trace = { a.trace with below := a.trace.below ++ xs } ∧ (Inv P a → Inv P a') := by
  induction h with
  | done tick =>
    refine ⟨?_, (tick_keeps tick).2⟩
    rw [(tick_keeps tick).1]
    simp
  | take _ move _ ih =>
    have first := moves_below move
    refine ⟨?_, fun inv => ih.2 (first.2 inv)⟩
    rw [ih.1, first.1]
    simp

theorem takes_above {room : Conn ε → Prop} {a a' : Conn ε} {now : U64} {cs : List Cmd}
    {did : Bool} (h : Spec.Takes (Moves P) In.above room (Tick P) now a cs did a') :
    a'.trace = { a.trace with above := a.trace.above ++ cs } ∧ (Inv P a → Inv P a') := by
  induction h with
  | done tick =>
    refine ⟨?_, (tick_keeps tick).2⟩
    rw [(tick_keeps tick).1]
    simp
  | take _ move _ ih =>
    have first := moves_above move
    refine ⟨?_, fun inv => ih.2 (first.2 inv)⟩
    rw [ih.1, first.1]
    simp

/-! ## Pulls -/

theorem octets_le_sum {u : Up} {us : List Up} (h : u ∈ us) :
    u.octets ≤ (us.map Up.octets).sum := by
  induction us with
  | nil => cases h
  | cons v vs ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

theorem sum_drop_le (us : List Up) : ((us.drop 1).map Up.octets).sum ≤ (us.map Up.octets).sum := by
  cases us with
  | nil => exact Nat.le_refl _
  | cons u rest =>
    rw [List.drop_one, List.tail_cons, List.map_cons, List.sum_cons]
    omega

theorem inv_give_up {a a' : Conn ε} {o : Option Up} (inv : Inv P a) (h : upOut.give a o a') :
    Inv P a' := by
  obtain ⟨⟨f1, f2, f3, f4, f5⟩, ups, downs⟩ := inv
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨⟨?_, f2, ?_, f4, f5⟩, ?_, downs⟩
  · show (a.ups.drop 1).length ≤ P.lim.user
    rw [List.length_drop]
    omega
  · show ((a.ups.drop 1).map Up.octets).sum ≤ P.lim.userOctets
    exact Nat.le_trans (sum_drop_le a.ups) f3
  · intro u mem
    have mem' : u ∈ a.trace.up ++ a.ups.head?.toList := mem
    rcases List.mem_append.mp mem' with old | new
    · exact ups u old
    · have head : a.ups.head? = some u := by
        cases q : a.ups.head? with
        | none => rw [q] at new; cases new
        | some v =>
          rw [q] at new
          rw [Option.toList_some, List.mem_singleton] at new
          rw [new]
      have inside : u ∈ a.ups := List.mem_of_head? head
      have bound := Nat.le_trans (octets_le_sum inside) f3
      cases u with
      | content n span => exact bound
      | _ => trivial

theorem giveDown_keeps (segment : Nat) (es : List Entry) :
    (giveDown segment es).2.length ≤ es.length ∧
      ((giveDown segment es).2.map Entry.charge).sum ≤ (es.map Entry.charge).sum ∧
      ∀ span, (giveDown segment es).1 = some (.write span) → span.bytes.length ≤ segment := by
  cases es with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _, fun span h => by cases h⟩
  | cons e rest =>
    cases e with
    | octets span content =>
      simp only [giveDown]
      split
      · rename_i short
        refine ⟨Nat.le_succ _, ?_, fun s h => ?_⟩
        · show (rest.map Entry.charge).sum ≤
            ((Entry.octets span content :: rest).map Entry.charge).sum
          rw [List.map_cons, List.sum_cons]
          omega
        · cases h
          exact short
      · refine ⟨Nat.le_refl _, ?_, fun s h => ?_⟩
        · rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
          cases content with
          | true =>
            show (span.bytes.drop segment).length + _ ≤ span.bytes.length + _
            rw [List.length_drop]
            omega
          | false => exact Nat.le_refl _
        · cases h
          exact List.length_take_le _ _
    | finish =>
      refine ⟨Nat.le_succ _, ?_, fun s h => by cases h⟩
      rw [List.map_cons, List.sum_cons]
      exact Nat.le_add_left _ _
    | close =>
      refine ⟨Nat.le_succ _, ?_, fun s h => by cases h⟩
      rw [List.map_cons, List.sum_cons]
      exact Nat.le_add_left _ _

/-- A pull of the writes never gives an abort. -/
theorem giveDown_no_abort (segment : Nat) (es : List Entry) :
    (giveDown segment es).1 ≠ some .abort := by
  cases es with
  | nil => intro h; cases h
  | cons e rest =>
    cases e with
    | octets span content =>
      simp only [giveDown]
      split <;> intro h <;> cases h
    | finish => intro h; cases h
    | close => intro h; cases h

theorem inv_give_down {a a' : Conn ε} {o : Option StreamCommand} (inv : Inv P a)
    (h : (downOut P).give a o a') : Inv P a' := by
  obtain ⟨⟨f1, f2, f3, f4, f5⟩, ups, downs⟩ := inv
  obtain ⟨rfl, rfl⟩ := h
  have keeps := giveDown_keeps P.lim.segment a.downs
  refine ⟨⟨f1, ?_, f3, ?_, f5⟩, ups, ?_⟩
  · show (giveDown P.lim.segment a.downs).2.length - 1 ≤ P.lim.wire
    have : a.downs.length - 1 ≤ P.lim.wire := f2
    have := keeps.1
    omega
  · show ((giveDown P.lim.segment a.downs).2.map Entry.charge).sum ≤ P.lim.wireOctets
    exact Nat.le_trans keeps.2.1 f4
  · intro d mem
    have mem' : d ∈ a.trace.down ++ (giveDown P.lim.segment a.downs).1.toList := mem
    rcases List.mem_append.mp mem' with old | new
    · exact downs d old
    · have given : (giveDown P.lim.segment a.downs).1 = some d := by
        cases q : (giveDown P.lim.segment a.downs).1 with
        | none => rw [q] at new; cases new
        | some v =>
          rw [q] at new
          rw [Option.toList_some, List.mem_singleton] at new
          rw [new]
      cases d with
      | write span => exact keeps.2.2 span given
      | abort => exact giveDown_no_abort _ _ given
      | finishWrite => trivial
      | close => trivial

/-! ## The laws -/

theorem start_inv (P : Setup ε) : Inv P (start P) := by
  refine ⟨⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, ?_, ?_⟩
  · intro u mem
    cases mem
  · intro d mem
    cases mem

/-- The HTTP/1.1 machine's traces, invariant and promises. -/
theorem laws (P : Setup ε) : (spec P).Laws where
  init_trace := by
    rintro a rfl
    rfl
  takeBelow h := (takes_below h).1
  takeAbove h := (takes_above h).1
  giveUp := by
    rintro a o a' ⟨-, rfl⟩
    rfl
  giveDown := by
    rintro a o a' ⟨-, rfl⟩
    rfl
  inv_init := by
    rintro a rfl
    exact start_inv P
  inv_takeBelow inv h := (takes_below h).2 inv
  inv_takeAbove inv h := (takes_above h).2 inv
  inv_giveUp inv h := inv_give_up inv h
  inv_giveDown inv h := inv_give_down inv h
  guarantees inv := ⟨inv.2.1, inv.2.2⟩

#print axioms laws

end Http1Machine
