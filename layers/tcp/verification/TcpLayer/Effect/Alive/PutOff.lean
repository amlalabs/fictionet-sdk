import FictionetLayerTcp.Groups.alive_Conn_put_off
import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Alive.HalfOpenPassive
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Conn.Constants

/-! # `Conn::put_off`, the one place proofs read it

Marks the row's segment as put off by the layer below, or takes the mark off
(`marked`), and arms the idle timer again for a listener's half-open
connection, whose user timeout reads the mark (`putOff`: every field but those of `putOffParts` is the old one by
definition). `put_off_eq` is the
only proof that unfolds `alive.Conn.put_off`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row with the mark set or taken off. -/
def marked (waits : Bool) (row : conn.Conn B E) : conn.Conn B E :=
  { row with incarnation.cold_mask :=
      if waits then row.incarnation.cold_mask ||| conn.COLD_DEFERRED
      else row.incarnation.cold_mask &&& ~~~conn.COLD_DEFERRED }

/-- Taking the mark off leaves the mask's other bits. -/
theorem cold_clear_and (m k : U8) (apart : conn.COLD_DEFERRED.bv &&& k.bv = 0#8) :
    (m &&& ~~~conn.COLD_DEFERRED).val &&& k.val = m.val &&& k.val := by
  change ((m.bv &&& ~~~conn.COLD_DEFERRED.bv) &&& k.bv).toNat = (m.bv &&& k.bv).toNat
  congr 1
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  have h := congrArg (·.getLsbD i) apart
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
  revert h
  generalize m.bv.getLsbD i = x, k.bv.getLsbD i = y, conn.COLD_DEFERRED.bv.getLsbD i = z
  cases x <;> cases y <;> cases z <;> simp [hi]

/-- A row whose mark was taken off has none. -/
theorem cold_clear (m : U8) : (m &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_DEFERRED.val = 0 := by
  change ((m.bv &&& ~~~conn.COLD_DEFERRED.bv) &&& conn.COLD_DEFERRED.bv).toNat = 0
  rw [BitVec.and_assoc, show ~~~conn.COLD_DEFERRED.bv &&& conn.COLD_DEFERRED.bv = 0#8 by ext i; simp,
    BitVec.and_zero]
  rfl

theorem cold_mark (m : U8) : (m ||| conn.COLD_DEFERRED).val &&& conn.COLD_DEFERRED.val ≠ 0 := by
  rw [UScalar.val_or, conn.COLD_DEFERRED_val]
  intro none_
  have bit : ((m.val ||| 4) &&& 4).testBit 2 = (0 : Nat).testBit 2 := congrArg (·.testBit 2) none_
  rw [Nat.testBit_and, Nat.testBit_or, show (4 : Nat).testBit 2 = true from rfl, Bool.or_true, Bool.true_and] at bit
  cases bit

/-- A row with no mark is as it was once the mark is taken off. -/
theorem marked_clear {row : conn.Conn B E}
    (none : row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val = 0) : marked false row = row := by
  have same : row.incarnation.cold_mask &&& ~~~conn.COLD_DEFERRED = row.incarnation.cold_mask := by
    apply UScalar.eq_of_val_eq
    change (row.incarnation.cold_mask.bv &&& ~~~conn.COLD_DEFERRED.bv).toNat = row.incarnation.cold_mask.bv.toNat
    have zero : row.incarnation.cold_mask.bv &&& conn.COLD_DEFERRED.bv = 0#8 :=
      BitVec.eq_of_toNat_eq none
    congr 1
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    have h := congrArg (·.getLsbD i) zero
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
    revert h
    generalize row.incarnation.cold_mask.bv.getLsbD i = x, conn.COLD_DEFERRED.bv.getLsbD i = z
    cases x <;> cases z <;> simp [hi]
  unfold marked
  simp only [Bool.false_eq_true, ↓reduceIte, same]

/-- The fields `put_off` writes. -/
structure MarkParts where
  cold : U8
  keepAlive : U64
  userTimeout : U64
  idle : U64
  wake : U64

/-- The row with the fields `put_off` writes replaced. -/
abbrev withMark (row : conn.Conn B E) (p : MarkParts) : conn.Conn B E :=
  { row with
    incarnation :=
      { row.incarnation with
        timers := { row.incarnation.timers with idle := p.idle, wake := p.wake },
        keep_alive_at := p.keepAlive,
        user_timeout_at := p.userTimeout,
        cold_mask := p.cold } }

/-- Whether `put_off` arms the idle timer again. -/
def rearms (row : conn.Conn B E) : Bool :=
  halfOpenPassive row && TcpLayerIdleOn.idleOn row

/-- What `put_off` writes. -/
def putOffParts (waits : Bool) (row : conn.Conn B E) : MarkParts where
  cold := (marked waits row).incarnation.cold_mask
  keepAlive := if rearms row then keepAliveAt (marked waits row) else row.incarnation.keep_alive_at
  userTimeout := if rearms row then userTimeoutAt (marked waits row) else row.incarnation.user_timeout_at
  idle := if rearms row then idleAt (marked waits row) else row.incarnation.timers.idle
  wake := if rearms row then wakeOf { row.incarnation.timers with idle := idleAt (marked waits row) }
    else row.incarnation.timers.wake

/-- The row after `put_off`. -/
def putOff (waits : Bool) (row : conn.Conn B E) : conn.Conn B E := withMark row (putOffParts waits row)

/-- A half-open row that keeps its idle state has its idle timer armed again. -/
theorem putOff_armed (waits : Bool) {row : conn.Conn B E} (h : rearms row = true) :
    putOff waits row = armed (marked waits row) := by
  unfold putOff putOffParts
  simp only [h, ↓reduceIte]
  rfl

/-- Any other row only has its mark moved. -/
theorem putOff_marked (waits : Bool) {row : conn.Conn B E} (h : rearms row = false) :
    putOff waits row = marked waits row := by
  unfold putOff putOffParts
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- A row that is no listener's half-open connection only has its mark moved. -/
theorem putOff_of_not_half_open (waits : Bool) {row : conn.Conn B E} (h : halfOpenPassive row = false) :
    putOff waits row = marked waits row :=
  putOff_marked waits (by simp only [rearms, h, Bool.false_and])

/-- The effect lemma of `Conn::put_off`. -/
theorem put_off_eq (waits : Bool) (row : conn.Conn B E) :
    alive.Conn.put_off iR iM eR eM row waits = ok (putOff waits row) := by
  have same : ∀ m : U8, halfOpenPassive { row with incarnation.cold_mask := m } = halfOpenPassive row := fun _ => rfl
  have on : ∀ m : U8, TcpLayerIdleOn.idleOn { row with incarnation.cold_mask := m } = TcpLayerIdleOn.idleOn row :=
    fun _ => rfl
  by_cases h : rearms row = true
  · rw [putOff_armed waits h]
    obtain ⟨half, idle⟩ := Bool.and_eq_true_iff.mp h
    unfold alive.Conn.put_off marked
    cases waits <;>
      simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok, half_open_passive_eq, TcpLayerIdleOn.idle_on_eq,
        arm_idle_eq, same, on, half, idle, Bool.and_self]
  · rw [putOff_marked waits (Bool.not_eq_true _ ▸ h)]
    unfold rearms at h
    unfold alive.Conn.put_off marked
    cases waits <;>
      simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok, half_open_passive_eq, TcpLayerIdleOn.idle_on_eq,
        arm_idle_eq, same, on] <;>
      cases half : halfOpenPassive row <;> cases idle : TcpLayerIdleOn.idleOn row <;>
      simp_all

end TcpEffect
