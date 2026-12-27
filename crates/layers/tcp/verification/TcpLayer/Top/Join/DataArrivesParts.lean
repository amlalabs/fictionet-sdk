import TcpLayer.Lemmas.Timers.Waited
import TcpLayer.Top.Join.ConnReadings
import TcpLayer.Lemmas.DataArrives.Statement
import TcpLayer.Effect.Seq.Arm
import TcpLayer.Effect.Conn.TimersSettle

/-! # Parts of the theorem on a segment with text

From the row TCP writes back (`DataTaken`): when the ACK goes out, and that the row after
stays quiet. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerPureAck TcpLayerTopDataRing TcpLayerDataArrives

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- The clock the row steps to is at least the call's. -/
theorem rowTime_ge (b : conn.Conn Bf Rn) (clock : U64) : clock.val ≤ (rowTime b clock).val := by
  unfold rowTime; split <;> scalar_tac

/-- `seq::arm` lands past its base when the delay is set and the base is below `FAR - 1`. -/
theorem armAt_val {base delay : U64} (delayed : delay ≠ 0#u64) (below : base.val < seq.FAR.val - 1) :
    (TcpEffect.armAt base delay).val = min (base.val + delay.val) (seq.FAR.val - 1) ∧
      base.val < (TcpEffect.armAt base delay).val := by
  have far : seq.FAR.val = 18446744073709551615 := seq.FAR_val
  have pos : 0 < delay.val := by
    by_contra z; apply delayed; apply UScalar.eq_of_val_eq; show delay.val = 0; omega
  have sat := Library.u64_saturating_add_val base delay
  have max : U64.max = 18446744073709551615 := by scalar_tac
  unfold TcpEffect.armAt
  split
  · rename_i e
    have v := congrArg UScalar.val e
    rw [sat, max, far] at v
    constructor
    · show 18446744073709551614 = _; omega
    · show base.val < 18446744073709551614; omega
  · rename_i e
    have v : (core.num.U64.saturating_add base delay).val ≠ seq.FAR.val := fun v => e (UScalar.eq_of_val_eq v)
    rw [sat, max, far] at v ⊢
    omega

/-- The unacknowledged count after one more segment reaches two exactly when it was not zero. -/
theorem unacked_two (b : conn.Conn Bf Rn) :
    2 ≤ (TcpEffect.textTakenUnacked b).val ↔ 0 < b.recv.unacknowledged.val := by
  unfold TcpEffect.textTakenUnacked
  rw [core.num.U8.saturating_add_val_eq]
  have : b.incarnation.recv.unacknowledged.val < 256 := b.incarnation.recv.unacknowledged.hBounds
  have m : UScalar.max .U8 = 255 := by scalar_tac
  have one : (1#u8 : U8).val = 1 := rfl
  simp only [m, one]
  change _ ↔ 0 < b.incarnation.recv.unacknowledged.val
  omega

local notation "bR" => mem.coreconvertAsRefSelf_BufferSliceU8Inst
local notation "bM" => mem.coreconvertAsMutSelf_BufferSliceU8Inst
local notation "eR" => mem.coreconvertAsRefSelf_RunsSliceRunInst
local notation "eM" => mem.coreconvertAsMutSelf_RunsSliceRunInst

/-- `text_taken` in its three arms, read as the row it gives. -/
theorem textTaken_arms {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR' : core.convert.AsRef E (Slice assemble.Run)) (eM' : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ((c.settings.ack_delay_ms = 0#u64 ∨ 2 ≤ (TcpEffect.textTakenUnacked c).val ∨
        seq.FAR.val - 1 ≤ c.now.val) →
      (TcpEffect.textTaken c).incarnation.ack_owed = true ∧
        (TcpEffect.textTaken c).incarnation.timers = c.incarnation.timers) ∧
    (c.settings.ack_delay_ms ≠ 0#u64 → (TcpEffect.textTakenUnacked c).val < 2 →
      c.now.val < seq.FAR.val - 1 → c.incarnation.timers.ack = seq.FAR →
      (TcpEffect.textTaken c).incarnation.ack_owed = c.incarnation.ack_owed ∧
        (TcpEffect.textTaken c).incarnation.timers = TcpEffect.textTakenTimers c.incarnation.timers
          (TcpEffect.textTakenArm c.now c.settings.ack_delay_ms)) ∧
    (c.settings.ack_delay_ms ≠ 0#u64 → (TcpEffect.textTakenUnacked c).val < 2 →
      c.now.val < seq.FAR.val - 1 → c.incarnation.timers.ack ≠ seq.FAR →
      (TcpEffect.textTaken c).incarnation.ack_owed = c.incarnation.ack_owed ∧
        (TcpEffect.textTaken c).incarnation.timers = c.incarnation.timers) := by
  have base := TcpEffect.text_taken_eq iR iM eR' eM' c
  refine ⟨fun imm => ?_, fun d f n t => ?_, fun d f n t => ?_⟩
  · rw [Library.ok_inj (base.symm.trans (TcpEffect.text_taken_immediate_eq iR iM eR' eM' imm))]
    exact ⟨rfl, rfl⟩
  · rw [Library.ok_inj (base.symm.trans (TcpEffect.text_taken_arm_eq iR iM eR' eM' d f n t))]
    exact ⟨rfl, rfl⟩
  · rw [Library.ok_inj (base.symm.trans (TcpEffect.text_taken_keep_timer_eq iR iM eR' eM' d f n t))]
    exact ⟨rfl, rfl⟩

/-- When TCP next sends an ACK after taking the text (RFC 9293 3.8.6.3, RFC 1122 4.2.3.2). -/
theorem ack_after (laws : TcpStorageLaws mem) {b a : conn.Conn Bf Rn} {text : List U8} {window : U16}
    {clock : U64} (taken : DataTaken laws b text window clock a) :
    ∃ t, ackAt a (connTime b clock) = some t ∧
      (AckAtOnce b (connTime b clock) → t = connTime b clock) ∧
      (¬ AckAtOnce b (connTime b clock) → b.timers.ack = seq.FAR →
        t.val = min ((connTime b clock).val + b.settings.ack_delay_ms.val) (seq.FAR.val - 1)) ∧
      (¬ AckAtOnce b (connTime b clock) → b.timers.ack ≠ seq.FAR → t = b.timers.ack) := by
  obtain ⟨owed, timers, -⟩ := taken.acked
  have waited := TcpLayerTopInv.TimersWaited.of_waited
    ({ b with now := rowTime b clock, incarnation.send := a.incarnation.send } : conn.Conn Bf Rn)
  have ackKept : (TcpLayerDataArrives.started b a clock).incarnation.timers.ack = b.incarnation.timers.ack := waited.ack
  have owedKept : (TcpLayerDataArrives.started b a clock).incarnation.ack_owed = b.incarnation.ack_owed := rfl
  obtain ⟨imm, arm, keep⟩ := textTaken_arms bR bM eR eM (TcpLayerDataArrives.started b a clock)
  have two := unacked_two b
  have sameUnacked : TcpEffect.textTakenUnacked (TcpLayerDataArrives.started b a clock) =
    TcpEffect.textTakenUnacked b := rfl
  rw [sameUnacked] at imm arm keep
  rw [ackKept, owedKept] at arm keep
  change (b.settings.ack_delay_ms = 0#u64 ∨ _ ∨ seq.FAR.val - 1 ≤ (rowTime b clock).val) → _ at imm
  change b.settings.ack_delay_ms ≠ 0#u64 → _ → (rowTime b clock).val < seq.FAR.val - 1 → _ → _ ∧
    _ = TcpEffect.textTakenTimers _ (TcpEffect.textTakenArm (rowTime b clock) b.settings.ack_delay_ms) at arm
  change b.settings.ack_delay_ms ≠ 0#u64 → _ → (rowTime b clock).val < seq.FAR.val - 1 → _ → _ at keep
  unfold ackAt connTime
  by_cases once : AckAtOnce b (rowTime b clock)
  · have owedA : a.incarnation.ack_owed = true := by
      rcases once with z | u | o | n
      · rw [owed]; exact (imm (Or.inl z)).1
      · rw [owed]; exact (imm (Or.inr (Or.inl (two.mpr u)))).1
      · by_cases late : b.settings.ack_delay_ms = 0#u64 ∨
            2 ≤ (TcpEffect.textTakenUnacked b).val ∨ seq.FAR.val - 1 ≤ (rowTime b clock).val
        · rw [owed]; exact (imm late).1
        · simp only [not_or] at late
          obtain ⟨d, f, e⟩ := late
          by_cases t : b.incarnation.timers.ack = seq.FAR
          · rw [owed, (arm d (by omega) (by omega) t).1]; exact o
          · rw [owed, (keep d (by omega) (by omega) t).1]; exact o
      · rw [owed]; exact (imm (Or.inr (Or.inr n))).1
    refine ⟨rowTime b clock, ?_, fun _ => rfl, fun late => absurd once late, fun late => absurd once late⟩
    change (if a.incarnation.ack_owed = true then _ else _) = _
    rw [owedA]; rfl
  · have late := once
    unfold AckAtOnce segmentsUnacked at late
    simp only [not_or] at late
    obtain ⟨d, f, o, e⟩ := late
    have o' : b.incarnation.ack_owed = false := by simpa using o
    have f' : (TcpEffect.textTakenUnacked b).val < 2 := by
      have := mt two.mp f; omega
    have e' : (rowTime b clock).val < seq.FAR.val - 1 := by omega
    by_cases t : b.incarnation.timers.ack = seq.FAR
    · obtain ⟨ao, tm⟩ := arm d f' e' t
      have armed := armAt_val (base := rowTime b clock) d e'
      have far : seq.FAR.val = 18446744073709551615 := seq.FAR_val
      have ne : TcpEffect.textTakenArm (rowTime b clock) b.settings.ack_delay_ms ≠ seq.FAR := by
        intro x; have := congrArg UScalar.val x; unfold TcpEffect.textTakenArm at this; omega
      refine ⟨TcpEffect.textTakenArm (rowTime b clock) b.settings.ack_delay_ms, ?_, fun x => absurd x once,
        fun _ _ => armed.1, fun _ x => absurd t x⟩
      change (if a.incarnation.ack_owed = true then _ else
        if a.incarnation.timers.ack = seq.FAR then none else some a.incarnation.timers.ack) = _
      rw [owed, ao, o', timers, tm]
      simp only [Bool.false_eq_true, ↓reduceIte, TcpEffect.textTakenTimers]
      simp [ne]
    · obtain ⟨ao, tm⟩ := keep d f' e' t
      refine ⟨b.incarnation.timers.ack, ?_, fun x => absurd x once, fun _ x => absurd x t, fun _ _ => rfl⟩
      change (if a.incarnation.ack_owed = true then _ else
        if a.incarnation.timers.ack = seq.FAR then none else some a.incarnation.timers.ack) = _
      rw [owed, ao, o', timers, tm]
      simp only [Bool.false_eq_true, ↓reduceIte, ackKept]
      simp [t]

/-- The send window after the segment is open: the segment's when it sets the window, else
the row's. -/
theorem window_open_after (laws : TcpStorageLaws mem) {b a : conn.Conn Bf Rn} {text : List U8}
    {window : U16} {clock : U64} (taken : DataTaken laws b text window clock a)
    (sending : 0 < b.send.window.val) (opened : 0 < window.val) : 0 < a.send.window.val := by
  cases h : TcpEffect.updateWindowNewer b b.recv.next b.send.una
  · rw [(taken.older h).1]; exact sending
  · rw [(taken.newer h).1]; exact Nat.mul_pos opened (Nat.two_pow_pos _)

/-- The timers after the segment: none due at `clock`, and `wake` the first of them. -/
theorem timers_after (laws : TcpStorageLaws mem) {b a : conn.Conn Bf Rn} {text : List U8}
    {window : U16} {clock : U64} (taken : DataTaken laws b text window clock a)
    (rto : 0 < (TcpEffect.rtoMs b).val) (wake : clock.val < b.timers.wake.val)
    (first : b.timers.wake.val = min b.timers.retransmit.val (min b.timers.ack.val
      (min b.timers.time_wait.val (min b.timers.persist.val b.timers.idle.val)))) :
    clock.val < a.timers.wake.val ∧
      a.timers.wake.val = min a.timers.retransmit.val (min a.timers.ack.val
        (min a.timers.time_wait.val (min a.timers.persist.val a.timers.idle.val))) := by
  obtain ⟨-, timers, -⟩ := taken.acked
  let at_ : conn.Conn Bf Rn := { b with now := rowTime b clock, incarnation.send := a.incarnation.send }
  have waited : TcpLayerTopInv.TimersWaited at_ (TcpLayerDataArrives.started b a clock) :=
    .of_waited at_
  have ge := rowTime_ge b clock
  have below : clock.val < seq.FAR.val := by
    have := b.timers.wake.hBounds; have := seq.FAR_val; have := wake; scalar_tac
  have firstS := waited.wake_eq first
  have wakeS : clock.val < (TcpLayerDataArrives.started b a clock).incarnation.timers.wake.val := by
    have persistLater : clock.val < (TcpLayerDataArrives.started b a clock).timers.persist.val := by
      rcases waited.persist with same | ⟨-, later, -⟩
      · rw [same]; rw [first] at wake; simp only [Nat.lt_min] at wake; exact wake.2.2.2.1
      · have := later (by have := TcpEffect.rtoMs_val b; change 1 ≤ b.incarnation.rtt.rto.val; omega)
        change min ((rowTime b clock).val + 1) seq.FAR.val ≤ _ at this
        omega
    rw [first] at wake
    refine Nat.lt_of_lt_of_eq ?_ firstS.symm
    rw [waited.retransmit, waited.ack, waited.time_wait, waited.idle]
    simp only [Nat.lt_min] at wake ⊢
    exact ⟨wake.1, wake.2.1, wake.2.2.1, persistLater, wake.2.2.2.2⟩
  have ackKept : (TcpLayerDataArrives.started b a clock).incarnation.timers.ack = b.incarnation.timers.ack :=
    waited.ack
  obtain ⟨imm, arm, keep⟩ := textTaken_arms bR bM eR eM (TcpLayerDataArrives.started b a clock)
  have sameUnacked : TcpEffect.textTakenUnacked (TcpLayerDataArrives.started b a clock) =
    TcpEffect.textTakenUnacked b := rfl
  rw [sameUnacked] at imm arm keep
  rw [ackKept] at arm keep
  change (b.settings.ack_delay_ms = 0#u64 ∨ _ ∨ seq.FAR.val - 1 ≤ (rowTime b clock).val) → _ at imm
  change b.settings.ack_delay_ms ≠ 0#u64 → _ → (rowTime b clock).val < seq.FAR.val - 1 → _ → _ ∧
    _ = TcpEffect.textTakenTimers _ (TcpEffect.textTakenArm (rowTime b clock) b.settings.ack_delay_ms) at arm
  change b.settings.ack_delay_ms ≠ 0#u64 → _ → (rowTime b clock).val < seq.FAR.val - 1 → _ → _ at keep
  change clock.val < a.incarnation.timers.wake.val ∧ a.incarnation.timers.wake.val =
    min a.incarnation.timers.retransmit.val (min a.incarnation.timers.ack.val
      (min a.incarnation.timers.time_wait.val (min a.incarnation.timers.persist.val a.incarnation.timers.idle.val)))
  by_cases late : b.settings.ack_delay_ms = 0#u64 ∨ 2 ≤ (TcpEffect.textTakenUnacked b).val ∨
      seq.FAR.val - 1 ≤ (rowTime b clock).val
  · rw [timers, (imm late).2]; exact ⟨wakeS, firstS⟩
  · simp only [not_or] at late
    obtain ⟨d, f, e⟩ := late
    by_cases t : b.incarnation.timers.ack = seq.FAR
    · rw [timers, (arm d (by omega) (by omega) t).2]
      have armed := armAt_val (base := rowTime b clock) d (by omega)
      unfold TcpEffect.textTakenTimers
      dsimp only
      rw [TcpEffect.wakeOf_val]
      refine ⟨?_, rfl⟩
      have wakeS := Nat.lt_of_lt_of_eq wakeS firstS
      simp only [Nat.lt_min] at wakeS ⊢
      change _ ∧ _ < (TcpEffect.textTakenArm _ _).val ∧ _
      unfold TcpEffect.textTakenArm
      exact ⟨wakeS.1, by omega, wakeS.2.2⟩
    · rw [timers, (keep d (by omega) (by omega) t).2]; exact ⟨wakeS, firstS⟩

/-- The row after the segment keeps the quiet clauses of the row before. -/
theorem quiet_after_data (laws : TcpStorageLaws mem) {b a : conn.Conn Bf Rn} {text : List U8}
    {window : U16} {clock : U64} (taken : DataTaken laws b text window clock a)
    (quiet : QuietRow laws b clock) (sending : 0 < b.send.window.val) (opened : 0 < window.val)
    (limit : b.recv.next.val + text.length < seq.LIMIT.val) : QuietRow laws a clock := by
  have openA := window_open_after laws taken sending opened
  obtain ⟨wakeA, firstA⟩ := timers_after laws taken quiet.rto quiet.timers quiet.first
  have frame := taken.frame
  have sound := quiet.sound
  have recvA : a.recv.next.val < seq.LIMIT.val := by rw [taken.next]; exact limit
  have maskA : ColdMaskSound a := by
    rw [frame]
    refine ⟨fun tx => sound.mask.1 ?_, fun rx => sound.mask.2 rx⟩
    have closed : (a.incarnation.send.window == 0#u64) = false :=
      beq_eq_false_iff_ne.mpr (fun z => by
        change 0 < a.incarnation.send.window.val at openA
        rw [z] at openA; exact absurd openA (by decide))
    have closedB : (b.incarnation.send.window == 0#u64) = false :=
      beq_eq_false_iff_ne.mpr (fun z => by
        change 0 < b.incarnation.send.window.val at sending
        rw [z] at sending; exact absurd sending (by decide))
    unfold coldTx at tx ⊢
    dsimp only at tx
    rw [closed] at tx
    rw [closedB]
    exact tx
  have plain := quiet.plain
  rw [frame] at maskA recvA wakeA firstA ⊢
  exact {
    sound := { sound with
      mask := maskA, flight := ⟨sound.flight.bounds, sound.flight.beforeSyn⟩, recvLimit := recvA,
      recvRing := taken.ring }
    plain := plain.frame rfl plain.mask
    stamps := quiet.stamps, early := quiet.early, idle := quiet.idle,
    keepAlive := quiet.keepAlive, timers := wakeA, first := firstA, notFar := quiet.notFar,
    rto := quiet.rto, mask := quiet.mask, tx := quiet.tx }

/-- Taking the text leaves the retransmission timer as it was. -/
theorem retransmit_after (laws : TcpStorageLaws mem) {b a : conn.Conn Bf Rn} {text : List U8}
    {window : U16} {clock : U64} (taken : DataTaken laws b text window clock a) :
    a.timers.retransmit = b.timers.retransmit := by
  obtain ⟨-, timers, -⟩ := taken.acked
  change a.incarnation.timers.retransmit = b.incarnation.timers.retransmit
  rw [timers]
  have kept := (TcpLayerTopInv.TimersWaited.of_waited
    ({ b with now := rowTime b clock, incarnation.send := a.incarnation.send } : conn.Conn Bf Rn)).retransmit
  unfold TcpEffect.textTaken
  dsimp only
  split
  · exact kept
  · split <;> exact kept

/-- The code's test of the segment's age, read in RFC terms: a segment the code takes as newer
is newer (RFC 9293 3.10.7.4). -/
theorem newer_of_wire (b : conn.Conn Bf Rn) (ack : U64)
    (wire : TcpEffect.updateWindowNewer b b.recv.next ack = true) : Newer b ack := by
  rw [TcpEffect.updateWindowNewer_iff] at wire
  dsimp only at wire
  have e : b.recv.next.val = b.incarnation.recv.next.val := rfl
  unfold Newer wireGap
  right; right
  rcases wire with ⟨same, age⟩ | ⟨pos, half⟩
  · right
    constructor
    · change (b.incarnation.recv.next.val % 2 ^ 32 + 2 ^ 32 - b.incarnation.send.wl1.val % 2 ^ 32) % 2 ^ 32 = 0
      omega
    · change (ack.val % 2 ^ 32 + 2 ^ 32 - b.incarnation.send.wl2.val % 2 ^ 32) % 2 ^ 32 < 2 ^ 31
      omega
  · left
    exact ⟨by change 0 < (b.incarnation.recv.next.val % 2 ^ 32 + 2 ^ 32 - b.incarnation.send.wl1.val % 2 ^ 32) % 2 ^ 32; omega,
      by change (b.incarnation.recv.next.val % 2 ^ 32 + 2 ^ 32 - b.incarnation.send.wl1.val % 2 ^ 32) % 2 ^ 32 < 2 ^ 31; omega⟩

/-- Past SYN-RECEIVED and with our SYN acknowledged, the RFC's test is the code's. -/
theorem wire_of_newer (b : conn.Conn Bf Rn) (ack : U64) (open_ : b.state ≠ .SynReceived)
    (synAcked : b.send.una ≠ b.send.iss) (newer : Newer b ack) :
    TcpEffect.updateWindowNewer b b.recv.next ack = true := by
  rw [TcpEffect.updateWindowNewer_iff]
  dsimp only
  have e : b.recv.next.val = b.incarnation.recv.next.val := rfl
  unfold Newer wireGap at newer
  rcases newer with s | u | ⟨pos, half⟩ | ⟨same, age⟩
  · exact absurd s open_
  · exact absurd u synAcked
  · right
    change 0 < (b.incarnation.recv.next.val % 2 ^ 32 + 2 ^ 32 - b.incarnation.send.wl1.val % 2 ^ 32) % 2 ^ 32 at pos
    change (b.incarnation.recv.next.val % 2 ^ 32 + 2 ^ 32 - b.incarnation.send.wl1.val % 2 ^ 32) % 2 ^ 32 < 2 ^ 31 at half
    omega
  · left
    change (b.incarnation.recv.next.val % 2 ^ 32 + 2 ^ 32 - b.incarnation.send.wl1.val % 2 ^ 32) % 2 ^ 32 = 0 at same
    change (ack.val % 2 ^ 32 + 2 ^ 32 - b.incarnation.send.wl2.val % 2 ^ 32) % 2 ^ 32 < 2 ^ 31 at age
    have l1 : b.incarnation.recv.next.val % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have l2 : b.incarnation.send.wl1.val % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    constructor <;> omega

end TcpLayerTopJoin
