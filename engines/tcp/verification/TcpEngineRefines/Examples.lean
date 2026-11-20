import TcpEngineRefines.Outlets
import TcpEngineRefines.Congestion
import TcpEngineRefines.Acks
import TcpEngineRefines.Lift
import TcpEngineRefines.Bits

/-! # The hypotheses of the refinement theorems are met

Each example meets a theorem's hypotheses with concrete values and draws
its conclusion, so no theorem here holds only vacuously. The queue that
the drain theorems need is built by the translated code itself: core's
`Queue.new` followed by a `push`, as the engine's constructor and its
`finish_effects` build theirs.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

/-- A notice queue built by the translated `new` and `push` holds one
notice, and a pull from an engine holding it is `EngineStep.drainUser`
giving that notice. -/
example {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ DEFER : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (asMut : core.convert.AsMut B (Slice U8))
    (clone : core.clone.Clone B) (services : types.Services S B)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ 8#usize DEFER)
    (e : TcpSpec.Engine) (m : types.Notice B → TcpSpec.Effect) (src : TcpSpec.IssSource) :
    ∃ q, (∃ q0, fictionet_core.queue.Queue.new (types.Notice B) 8#usize = ok q0 ∧
        ∃ r, fictionet_core.queue.Queue.push q0 types.Notice.Established = ok (r, q)) ∧
      ∃ o s', TcpConnection.Insts.Fictionet_coreSourceUpNotice.next asRef asMut clone services
          { s with user := q } = ok (o, s') ∧ o = some types.Notice.Established ∧
        TcpSpec.EngineStep src { e with userQueue := [m .Established] } .drainUser
          (.user (some (m .Established))) { e with userQueue := [] } := by
  obtain ⟨q0, made, empty⟩ := QueueProofs.new_spec (types.Notice B) 8#usize
  obtain ⟨r, q, pushed, outcome⟩ := QueueProofs.push_spec q0 [] empty types.Notice.Established
  rcases outcome with ⟨_, _, held⟩ | ⟨full, _, _⟩
  · refine ⟨q, ⟨q0, made, r, pushed⟩, ?_⟩
    obtain ⟨o, s', pulled, head, _, _, step, _⟩ := drainUser_refines asRef asMut clone services src
      { s with user := q } { e with userQueue := [m .Established] } m [.Established] held rfl
    simp only [List.head?_cons] at head
    subst head
    exact ⟨_, s', pulled, rfl, by simpa using step⟩
  · simp at full

/-- The bounds of `new_ack_spec` hold for a connection with a 1460-octet
MSS and a ten-segment window, so the translated function computes the
spec's next state there. -/
example (ch : control.Choice) (bc : Bool) :
    let c : control.Congestion :=
      { cwnd := 14600#u64, ssthresh := 65535#u64, mss := 1460#u64, initial := 4380#u64,
        duplicate_acks := 0#u64, fast_recovery := false, timeout_recovery := false,
        limited_sent := 0#u64, limited_allowance := 0#u64, bytes_acked := 0#u64 }
    control.new_ack c ch bc 1460#u64 ⦃ r =>
      cong r = TcpSpec.newAck (cong c) (choice ch) bc 1460 ⦄ := by
  intro c
  exact new_ack_spec c ch bc 1460#u64 (by decide) (by decide) (by decide) (by decide)

/-- The same for the third duplicate ACK, which enters fast recovery. -/
example (ch : control.Choice) :
    let c : control.Congestion :=
      { cwnd := 14600#u64, ssthresh := 65535#u64, mss := 1460#u64, initial := 4380#u64,
        duplicate_acks := 2#u64, fast_recovery := false, timeout_recovery := false,
        limited_sent := 0#u64, limited_allowance := 2920#u64, bytes_acked := 0#u64 }
    control.duplicate_ack c ch 14600#u64 true ⦃ r =>
      cong r = TcpSpec.duplicateAck (cong c) (choice ch) 14600 true ⦄ := by
  intro c
  exact duplicate_ack_spec c ch 14600#u64 true (by decide) (by decide) (by decide) (by decide)

/-- A receiving-side position (the spec's `100` held at `2^32 + 100`)
meets `lift_seq_spec`'s bounds; a wire value ten below it lifts to the
spec's position ten below, as the spec computes. -/
example : control.lift_seq 4294967396#u64 90#u32 ⦃ r =>
    (r.val : Int) = TcpSpec.liftSeq 4294967396 (seq 90#u32) ⦄ :=
  lift_seq_spec 4294967396#u64 90#u32 (by decide) (by decide)

example : TcpSpec.liftSeq 4294967396 (UInt32.ofNat 90) = 4294967386 := by decide

/-- The receive window's bit operations: a word offset 61 meets
`mask_spec`'s bounds with a three-bit run, the most the drain asks for
there; `trailing_ones` of the run moved down reads its length back. -/
example : send.mask 61#u64 3#u64 ⦃ r => ∀ i, r.val.testBit i = decide (61 ≤ i ∧ i < 64) ⦄ :=
  mask_spec 61#u64 3#u64 (by decide) (by decide)

example : ∃ r, receive.trailing_ones 7#u64 = ok r ∧ r.val = 3 := by
  obtain ⟨r, hr, le, ones, clear⟩ := TableProofs.ok_of_spec (trailing_ones_spec 7#u64)
  refine ⟨r, hr, ?_⟩
  have seven : (7#u64 : U64).val = 7 := rfl
  rw [seven] at ones clear
  have h3 : r.val ≤ 3 := by
    by_contra h
    exact absurd (ones 3 (by omega)) (by decide)
  have h3' : 3 ≤ r.val := by
    by_contra h
    have bit := clear (by omega)
    have : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 := by omega
    rcases this with e | e | e <;> rw [e] at bit <;> exact absurd bit (by decide)
  exact Nat.le_antisymm h3 h3'

end TcpEngineRefines
