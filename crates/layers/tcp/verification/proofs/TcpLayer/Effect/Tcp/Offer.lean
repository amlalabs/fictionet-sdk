import FictionetLayerTcp.Groups.tick_if_not_deferred
import FictionetLayerTcp.Groups.Tcp_offer
import FictionetLayerTcp.Groups.Tcp_offer_after_tick

/-! # `Tcp::offer`, the one place proofs read it

`Tcp.offer_eq` states the call as the translation writes it. It is the only
proof that unfolds `fictionet_layer_tcp.Tcp.offer`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTier1

/-- A finite wake or an exact closing deadline can trigger a tick in offer. -/
def offerWakeActive {B E : Type} (row : conn.Conn B E) : Bool :=
  decide (row.incarnation.timers.wake < seq.FAR) ||
    (row.incarnation.tw_at_far &&
      (match row.incarnation.state with | .TimeWait | .FinWait2 => true | _ => false))

theorem offerWakeActive_of_finite {B E : Type} {row : conn.Conn B E}
    (finite : row.incarnation.timers.wake < seq.FAR) : offerWakeActive row = true := by
  simp [offerWakeActive, finite]

theorem offerWakeActive_iff {B E : Type} {row : conn.Conn B E} :
    offerWakeActive row = true ↔ row.incarnation.timers.wake < seq.FAR ∨
      ((row.incarnation.state = .TimeWait ∨ row.incarnation.state = .FinWait2) ∧
        row.incarnation.tw_at_far = true) := by
  cases state : row.incarnation.state <;> simp [offerWakeActive, state]

end TcpLayerTier1

namespace TcpEffect

/-- `Tcp::offer` as the translation writes it. -/
theorem Tcp.offer_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) («at» : Std.Usize) (now : Std.U64) :
    fictionet_layer_tcp.Tcp.offer memoryMemoryInst self «at» now =
      ((do
      let (o, row_mut_back) ←
        memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
          self.rows «at»
      match o with
      | none => let t := row_mut_back none
                ok (none, { self with rows := t })
      | some row =>
        if TcpLayerTier1.offerWakeActive row
        then
          let eff ← if now < self.clock
                      then ok self.clock
                      else ok now
          if row.incarnation.timers.wake <= eff
          then
            let t := row_mut_back o
            Tcp.offer_after_tick memoryMemoryInst { self with rows := t } «at»
              now eff
          else
            if row.owes
            then
              let (r, b1) ←
                match row.reset with
                | conn.Reset.None => ok (conn.Reset.None, true)
                | conn.Reset.Owed _ _ _ _ _ _ _ => ok (row.reset, false)
              if b1
              then
                let (i, eff1) ←
                  if now > self.clock
                  then ok (now, now)
                  else ok (self.clock, self.clock)
                let (planned, row1, b2) ←
                  plan_row memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                    memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                    memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                    memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                    { row with reset := r } self.key self.micros self.built eff1
                let (b3, row2, planned1) ←
                  if planned = PLAN_AGAIN
                  then
                    do
                    let (planned2, row3, b4) ←
                      plan_row
                        memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                        memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                        memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                        memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst row1
                        self.key self.micros b2 eff1
                    ok (b4, row3, planned2)
                  else ok (b2, row1, planned)
                if planned1 != 1#u8
                then
                  let t := row_mut_back (some row2)
                  ok (none, { self with rows := t, built := b3, clock := i })
                else
                  let i1 ← output.Built.length b3
                  let t := row_mut_back (some row2)
                  ok (some i1,
                    {
                      self
                        with
                        rows := t,
                        prepared := (Prepared.Row «at»),
                        built := b3,
                        clock := i
                    })
              else
                let t := row_mut_back (some { row with reset := r })
                Tcp.offer_reset memoryMemoryInst { self with rows := t } «at» now
            else let t := row_mut_back o
                 ok (none, { self with rows := t })
        else
          if row.owes
          then
            let (r, b1) ←
              match row.reset with
              | conn.Reset.None => ok (conn.Reset.None, true)
              | conn.Reset.Owed _ _ _ _ _ _ _ => ok (row.reset, false)
            if b1
            then
              let (i, eff) ←
                if now > self.clock
                then ok (now, now)
                else ok (self.clock, self.clock)
              let (planned, row1, b2) ←
                plan_row memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                  memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                  { row with reset := r } self.key self.micros self.built eff
              let (b3, row2, planned1) ←
                if planned = PLAN_AGAIN
                then
                  do
                  let (planned2, row3, b4) ←
                    plan_row
                      memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                      memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                      memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                      memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst row1
                      self.key self.micros b2 eff
                  ok (b4, row3, planned2)
                else ok (b2, row1, planned)
              if planned1 != 1#u8
              then
                let t := row_mut_back (some row2)
                ok (none, { self with rows := t, built := b3, clock := i })
              else
                let i1 ← output.Built.length b3
                let t := row_mut_back (some row2)
                ok (some i1,
                  {
                    self
                      with
                      rows := t,
                      prepared := (Prepared.Row «at»),
                      built := b3,
                      clock := i
                  })
            else
              let t := row_mut_back (some { row with reset := r })
              Tcp.offer_reset memoryMemoryInst { self with rows := t } «at» now
          else let t := row_mut_back o
               ok (none, { self with rows := t })
      ) : Result ((Option Std.Usize) × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := by
  unfold fictionet_layer_tcp.Tcp.offer
  congr 1
  funext ⟨row, back⟩
  cases row with
  | none => rfl
  | some row =>
    dsimp only
    simp only [uncurry_apply_pair]
    by_cases finite : row.incarnation.timers.wake < seq.FAR
    · have act : TcpLayerTier1.offerWakeActive row = true := TcpLayerTier1.offerWakeActive_of_finite finite
      simp only [finite, act, ↓reduceIte]
      rfl
    · by_cases far : row.incarnation.tw_at_far = true
      · have act : TcpLayerTier1.offerWakeActive row =
            (match row.incarnation.state with | .TimeWait | .FinWait2 => true | _ => false) := by
          cases h : row.incarnation.state <;> simp [TcpLayerTier1.offerWakeActive, finite, far, h]
        cases state : row.incarnation.state <;>
        · simp only [state] at act
          simp only [finite, eq_true far, act, bind_ok, uncurry_apply_pair, ↓reduceIte,
            Bool.false_eq_true]
          try (rw [← state]; rfl)
      · have far' : row.incarnation.tw_at_far = false := by simpa using far
        have act : TcpLayerTier1.offerWakeActive row = false := by
          simp only [TcpLayerTier1.offerWakeActive, finite, far', decide_false, Bool.false_or,
            Bool.false_and]
        simp only [finite, eq_false far, act, ↓reduceIte, Bool.false_eq_true]
        rfl

end TcpEffect
