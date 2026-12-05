import FictionetLayerTcp
import TcpLayer.Effect.Seq.Reached
import ReceiveBufferProofs

/-! # `Tcp::tick_row_for_take`, the one place proofs read it

`tick_row_for_take` is the tick `take_general` runs on the row a segment is
for before the segment arrives: it reads the row at `at_`, moves the row's
clock to `max row.now now`, runs `Conn::tick` when the row's wake is reached
(or at `now = FAR` with a TIME-WAIT deadline at `FAR`), writes the row back,
answers whether the row is now CLOSED, and raises the host's `reports_owed` /
`advice_owed` from the row. An empty slot is written back as it was.

`tick_row_for_take_effect` states what a run of it does as `Ticked`: one
constructor for the empty slot, one for the live row with the row's run
(`TickRun`). It is the only proof that unfolds `Tcp.tick_row_for_take`. A
proof that needs a run's result builds the `Ticked` from the facts it has
(`tick_row_for_take_spec` is the equation for a live row; `tickRun_due`,
`tickRun_quiet` and `tickRun_iff_bool` build the `TickRun`); a proof that
starts from a run reads the facts off it
(`cases (tick_row_for_take_effect mem ..).mp h`). A change to how the Rust
body is written changes this file; a change to what it does changes the
constructor that says so, and the proofs that build or read it.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTickRowForTake

/-- Whether a row state is CLOSED. -/
def stateClosed : conn.State → Bool
  | .Closed => true
  | _ => false

/-- The row after the clock step and the tick of `tick_row_for_take`. -/
def TickRun {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) (row1 : conn.Conn B E) : Prop :=
  let row0 : conn.Conn B E := { row with now := if now > row.now then now else row.now }
  if (row.incarnation.timers.wake.val ≤ now.val ∧ row.incarnation.timers.wake.val < seq.FAR.val) ∨
      (now = seq.FAR ∧ row.incarnation.tw_at_far = true)
  then output.Conn.tick bR bM eR eM row0 now = ok row1
  else row1 = row0

variable {M Bf Rn Rw Ow : Type}

/-- Raising the host's report and advice flags from the ticked row. -/
def raiseFlags (row1 : conn.Conn Bf Rn) (s2 : Tcp M Bf Rn Rw Ow) :
    Tcp M Bf Rn Rw Ow :=
  { s2 with
    reports_owed := row1.reports.pending || s2.reports_owed
    advice_owed := row1.incarnation.retrans.negative_advice_owed || s2.advice_owed }

variable (mem : memory.Memory M Bf Rn Rw Ow)

/-- A run of `tick_row_for_take` on the slot at `at_`: an empty slot written
back as it was, or a live row ticked (`TickRun`), written back, and its flags
raised on the host. -/
inductive Ticked (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) :
    Bool → Tcp M Bf Rn Rw Ow → Prop
  | vacant {back : Option (conn.Conn Bf Rn) → Rw}
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (none, back)) :
      Ticked s at_ now false { s with rows := back none }
  | live {row row1 : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
      (run : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1) :
      Ticked s at_ now (stateClosed row1.incarnation.state)
        (raiseFlags row1 { s with rows := back (some row1) })

/-- `TickRun` as a computation. -/
private def tickStep {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) : Result (conn.Conn B E) :=
  if (row.incarnation.timers.wake.val ≤ now.val ∧ row.incarnation.timers.wake.val < seq.FAR.val) ∨
      (now = seq.FAR ∧ row.incarnation.tw_at_far = true)
  then output.Conn.tick bR bM eR eM { row with now := if now > row.now then now else row.now } now
  else ok { row with now := if now > row.now then now else row.now }

private theorem tickRun_iff_step {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) (row1 : conn.Conn B E) :
    TickRun bR bM eR eM row now row1 ↔ tickStep bR bM eR eM row now = ok row1 := by
  unfold TickRun tickStep
  dsimp only
  split
  · exact Iff.rfl
  · exact ⟨fun h => h ▸ rfl, fun h => (Result.ok_injective h).symm⟩

/-- The translation's two ways into `Conn::tick` are `tickStep`. -/
private theorem chain_eq {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) :
    (if decide (row.incarnation.timers.wake.val ≤ now.val ∧ row.incarnation.timers.wake.val < seq.FAR.val) = true
      then output.Conn.tick bR bM eR eM
        { row with now := if now > row.now then now else row.now } now
      else if ((now = seq.FAR) && row.incarnation.tw_at_far) = true
        then output.Conn.tick bR bM eR eM
          { row with now := if now > row.now then now else row.now } now
        else ok { row with now := if now > row.now then now else row.now }) =
      tickStep bR bM eR eM row now := by
  unfold tickStep
  by_cases hw : row.incarnation.timers.wake.val ≤ now.val ∧ row.incarnation.timers.wake.val < seq.FAR.val
  · have hd : decide (row.incarnation.timers.wake.val ≤ now.val ∧
        row.incarnation.timers.wake.val < seq.FAR.val) = true := decide_eq_true hw
    have hor : (row.incarnation.timers.wake.val ≤ now.val ∧ row.incarnation.timers.wake.val < seq.FAR.val) ∨
        (now = seq.FAR ∧ row.incarnation.tw_at_far = true) := Or.inl hw
    simp only [hd, hor, ↓reduceIte]
  · have hd : ¬ decide (row.incarnation.timers.wake.val ≤ now.val ∧
        row.incarnation.timers.wake.val < seq.FAR.val) = true := by
      simp only [decide_eq_true_eq]; exact hw
    by_cases ht : now = seq.FAR ∧ row.incarnation.tw_at_far = true
    · have hb : ((now = seq.FAR) && row.incarnation.tw_at_far) = true := by
        rw [ht.2]; simp only [Bool.and_true, decide_eq_true_eq]; exact ht.1
      have hor : (row.incarnation.timers.wake.val ≤ now.val ∧ row.incarnation.timers.wake.val < seq.FAR.val) ∨
          (now = seq.FAR ∧ row.incarnation.tw_at_far = true) := Or.inr ht
      simp only [hd, hb, hor, Bool.false_eq_true, ↓reduceIte]
    · have hb : ¬ ((now = seq.FAR) && row.incarnation.tw_at_far) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ht
      have hnor : ¬ ((row.incarnation.timers.wake.val ≤ now.val ∧ row.incarnation.timers.wake.val < seq.FAR.val) ∨
          (now = seq.FAR ∧ row.incarnation.tw_at_far = true)) := by
        rintro (h | h); exact hw h; exact ht h
      simp only [hd, hb, hnor, Bool.false_eq_true, ↓reduceIte]

private theorem clock_eq (row : conn.Conn Bf Rn) (now : U64) :
    (if now > row.now then (ok now : Result U64) else ok row.now) =
      ok (if now > row.now then now else row.now) := by
  split <;> rfl

private theorem vacant_eq (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64)
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (none, back)) :
    Tcp.tick_row_for_take mem s at_ now = ok (false, { s with rows := back none }) := by
  unfold Tcp.tick_row_for_take
  rw [hmut, bind_ok]
  simp

private theorem live_eq (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64)
    {row row1 : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hstep : tickStep mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok row1) :
    Tcp.tick_row_for_take mem s at_ now =
      ok (stateClosed row1.incarnation.state, raiseFlags row1 { s with rows := back (some row1) }) := by
  have hrow1 : ∀ x, row1.incarnation.state = x →
      ({ row1 with incarnation.state := x } : conn.Conn Bf Rn) = row1 := by
    intro x hx; rw [← hx]
  unfold Tcp.tick_row_for_take
  rw [hmut, bind_ok]
  simp only [bind_ok, uncurry_apply_pair, clock_eq, TcpLayerTier1.seq_reached_eq]
  rw [chain_eq, hstep, bind_ok]
  rcases hst1 : row1.incarnation.state <;>
    simp only [hst1, bind_ok, uncurry_apply_pair, hrow1 _ hst1, stateClosed, ↓reduceIte]
  all_goals
    unfold raiseFlags
    cases row1.reports.pending <;> cases row1.incarnation.retrans.negative_advice_owed <;> simp

/-- What a run of `tick_row_for_take` does. -/
theorem tick_row_for_take_effect (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64)
    (b : Bool) (s' : Tcp M Bf Rn Rw Ow) :
    Tcp.tick_row_for_take mem s at_ now = ok (b, s') ↔ Ticked mem s at_ now b s' := by
  constructor
  · intro h
    have h0 := h
    unfold Tcp.tick_row_for_take at h0
    obtain ⟨p, hm, h1⟩ := ReceiveBufferProofs.bind_ok_inv h0
    obtain ⟨o, back⟩ := p
    cases o with
    | none =>
      rw [vacant_eq mem s at_ now hm] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact .vacant hm
    | some row =>
      simp only [bind_ok, uncurry_apply_pair, clock_eq, TcpLayerTier1.seq_reached_eq] at h1
      rw [chain_eq] at h1
      obtain ⟨x, hx, -⟩ := ReceiveBufferProofs.bind_ok_inv h1
      obtain ⟨row1, hstep, -⟩ := ReceiveBufferProofs.bind_ok_inv hx
      rw [live_eq mem s at_ now hm hstep] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact .live hm ((tickRun_iff_step _ _ _ _ _ _ _).mpr hstep)
  · intro h
    cases h with
    | vacant slot => exact vacant_eq mem s at_ now slot
    | live slot run => exact live_eq mem s at_ now slot ((tickRun_iff_step _ _ _ _ _ _ _).mp run)

/-- The live row's run as an equation. -/
theorem tick_row_for_take_spec
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (row row1 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1) :
    Tcp.tick_row_for_take mem s at_ now =
      ok (stateClosed row1.incarnation.state, raiseFlags row1 { s with rows := back (some row1) }) :=
  (tick_row_for_take_effect mem s at_ now _ _).mpr (.live hmut hrun)

/-! ## Building a `TickRun` -/

section Run

variable {B E : Type}
  (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- A row with a timer due (or the TIME-WAIT at `FAR` case) is run through
`Conn::tick` at the stepped clock. -/
theorem tickRun_due (row : conn.Conn B E) (now : U64) (row1 : conn.Conn B E)
    (due : (row.incarnation.timers.wake.val ≤ now.val ∧ row.incarnation.timers.wake.val < seq.FAR.val) ∨
      (now = seq.FAR ∧ row.incarnation.tw_at_far = true)) :
    TickRun bR bM eR eM row now row1 ↔
      output.Conn.tick bR bM eR eM
        { row with now := if now > row.now then now else row.now } now = ok row1 := by
  unfold TickRun
  simp only [due, ↓reduceIte]

/-- A row with no timer due (and not the TIME-WAIT at `FAR` case) only has
its clock stepped. -/
theorem tickRun_quiet (row : conn.Conn B E) (now : U64)
    (wake : ¬ (row.incarnation.timers.wake.val ≤ now.val ∧ row.incarnation.timers.wake.val < seq.FAR.val))
    (far : ¬ (now = seq.FAR ∧ row.incarnation.tw_at_far = true)) :
    TickRun bR bM eR eM row now { row with now := if now > row.now then now else row.now } := by
  have hnor : ¬ ((row.incarnation.timers.wake.val ≤ now.val ∧
      row.incarnation.timers.wake.val < seq.FAR.val) ∨
      (now = seq.FAR ∧ row.incarnation.tw_at_far = true)) := by
    rintro (h | h); exact wake h; exact far h
  unfold TickRun
  simp only [hnor, ↓reduceIte]

/-- `TickRun` with the translation's Boolean guard. -/
theorem tickRun_iff_bool (row : conn.Conn B E) (now : U64) (row1 : conn.Conn B E) :
    TickRun bR bM eR eM row now row1 ↔
      (if ((row.incarnation.timers.wake <= now) && (row.incarnation.timers.wake < seq.FAR)) ||
          ((now = seq.FAR) && row.incarnation.tw_at_far) then
        output.Conn.tick bR bM eR eM
          { row with now := if now > row.now then now else row.now } now
      else ok { row with now := if now > row.now then now else row.now }) = ok row1 := by
  rw [tickRun_iff_step]
  unfold tickStep
  have hc : ((((row.incarnation.timers.wake <= now) && (row.incarnation.timers.wake < seq.FAR)) ||
        ((now = seq.FAR) && row.incarnation.tw_at_far)) = true) ↔
      ((row.incarnation.timers.wake.val ≤ now.val ∧ row.incarnation.timers.wake.val < seq.FAR.val) ∨
        (now = seq.FAR ∧ row.incarnation.tw_at_far = true)) := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact Iff.rfl
  by_cases h : (row.incarnation.timers.wake.val ≤ now.val ∧ row.incarnation.timers.wake.val < seq.FAR.val) ∨
      (now = seq.FAR ∧ row.incarnation.tw_at_far = true)
  · have hb := hc.mpr h
    simp only [h, hb, Bool.false_eq_true, ↓reduceIte]
  · have hb : ¬ (((row.incarnation.timers.wake <= now) && (row.incarnation.timers.wake < seq.FAR)) ||
        ((now = seq.FAR) && row.incarnation.tw_at_far)) = true := fun h' => h (hc.mp h')
    simp only [h, hb, Bool.false_eq_true, ↓reduceIte]

end Run

/-- Raising flags the host already has changes nothing. -/
theorem raiseFlags_of_raised (row1 : conn.Conn Bf Rn) (s2 : Tcp M Bf Rn Rw Ow)
    (rep : row1.reports.pending = true → s2.reports_owed = true)
    (adv : row1.incarnation.retrans.negative_advice_owed = true → s2.advice_owed = true) :
    raiseFlags row1 s2 = s2 := by
  unfold raiseFlags
  cases s2
  cases hp : row1.reports.pending <;> cases ha : row1.incarnation.retrans.negative_advice_owed <;>
    simp_all

#print axioms tick_row_for_take_effect
#print axioms tick_row_for_take_spec
#print axioms tickRun_iff_bool
#print axioms raiseFlags_of_raised

end TcpLayerTickRowForTake
