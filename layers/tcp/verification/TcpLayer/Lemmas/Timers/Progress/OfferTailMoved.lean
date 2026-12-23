import TcpLayer.Effect.Tcp.PlanRow
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts

/-! # The planning tail of an offer reads its row at the offer's time

`plan_row` first moves the row's clock up to the offer's time. So a tail on a
row whose clock is behind ends as the tail on that row at the offer's time does,
from any host with the same key, builder and effective clock. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpLayerStepClock (effNow)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

namespace TcpLayerTopTimersProgress

theorem offer_tail_moved {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    {s t : Tcp M Bf Rn Rw Ow} {i : Usize} {row : conn.Conn Bf Rn}
    {back back' : Option (conn.Conn Bf Rn) → Rw} {now : U64}
    {length : Option Usize} {after : Tcp M Bf Rn Rw Ow}
    (owes : row.owes = true) (noReset : row.reset = .None)
    (before : row.now.val ≤ (effNow s now).val)
    (sameKey : t.key = s.key) (sameBuilt : t.built = s.built)
    (sameTime : effNow t now = effNow s now)
    (run : offerTail mem t i (TcpLayerStepClock.clockAt now) { row with now := effNow s now } back' =
      ok (length, after)) :
    ∃ (selected : conn.Conn Bf Rn) (built : output.Built),
      (offerTail mem s i (TcpLayerStepClock.clockAt now) row back =
          ok (length, { s with rows := back (some selected), built := built, clock := effNow s now }) ∧
        after = { t with rows := back' (some selected), built := built, clock := effNow s now }) ∨
      (offerTail mem s i (TcpLayerStepClock.clockAt now) row back =
          ok (length, { s with
            rows := back (some selected), prepared := .Row i, built := built, clock := effNow s now }) ∧
        after = { t with
          rows := back' (some selected), prepared := .Row i, built := built, clock := effNow s now }) := by
  have clocks (x : Tcp M Bf Rn Rw Ow) :
      (if TcpLayerStepClock.clockAt now > x.clock
        then ok (TcpLayerStepClock.clockAt now, TcpLayerStepClock.clockAt now)
        else ok (x.clock, x.clock) : Result (U64 × U64)) = ok (effNow x now, effNow x now) := by
    unfold effNow
    split <;> rfl
  have same : ({ row with owes := true, reset := conn.Reset.None } : conn.Conn Bf Rn) = row := by
    rw [← owes, ← noReset]
  have moved := TcpEffect.plan_row_moved (bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
    (bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
    (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst) (key := s.key) (built := s.built) before
  unfold offerTail at run ⊢
  simp only [owes, noReset, ↓reduceIte, bind_ok, uncurry_apply_pair, clocks, sameTime, sameKey,
    sameBuilt, offerReplan] at run ⊢
  rw [same, moved]
  obtain ⟨⟨flags, first, firstBuilt⟩, planned, run⟩ := bind_ok_inv run
  have planned' : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := effNow s now } s.key s.built
      (effNow s now) = ok (flags, first, firstBuilt) := by
    rw [← planned, ← owes, ← noReset]
  rw [planned']
  simp only [bind_ok, uncurry_apply_pair] at run ⊢
  obtain ⟨⟨built, selected, code⟩, replanned, run⟩ := bind_ok_inv run
  rw [replanned]
  simp only [bind_ok, uncurry_apply_pair] at run ⊢
  refine ⟨selected, built, ?_⟩
  split at run
  · rename_i silent
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj run)
    exact Or.inl ⟨by rw [ite_eq_left silent], rfl⟩
  · rename_i sends
    obtain ⟨len, measured, run⟩ := bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj run)
    exact Or.inr ⟨by rw [ite_eq_right sends, measured, bind_ok], rfl⟩

#print axioms offer_tail_moved

end TcpLayerTopTimersProgress
