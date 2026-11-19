import TcpEngineRefines.Events.Paws
import TcpEngineRefines.Lift

/-! # TS.Recent (RFC 7323 sections 4.3 and 5.3)

The reads `update_recent` makes, for its step theorem against the spec's
`updateRecent` (`update_recent_mid`, `Events/RecentMid.lean`):

- `seq_eq_iff`: two wire numbers are equal exactly when their spec
  values are (the `==` of TS.Recent against SEG.TSval).
- `rcv_lift_rpos_spec`: `rcv_lift` is the spec's `liftSeq` around RCV.NXT, as
  a receive position (the test of SEG.SEQ against Last.ACK.sent). The
  premise `rcvBound` places RCV.NXT where `lift_seq` lifts a wire number
  exactly (`lift_seq_spec`): the engine holds it at the spec's plus 2^32,
  below 2^63.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

theorem seq_eq_iff (a b : U32) : seq a = seq b ↔ a = b := by
  constructor
  · intro h
    have ha : a.val < 2 ^ 32 := by scalar_tac
    have hb : b.val < 2 ^ 32 := by scalar_tac
    have := congrArg UInt32.toNat h
    simp only [seq, UInt32.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact UScalar.eq_of_val_eq this
  · intro h; rw [h]

/-- `rcv_lift` is the spec's `liftSeq` around RCV.NXT, as a receive position. -/
theorem rcv_lift_rpos_spec (W : World B S)
    (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) {t : TcpSpec.Tcb}
    (r : TcbRel s.tcb t) (rcvBound : 0 ≤ t.rcvNext ∧ t.rcvNext + 2 ^ 32 < 2 ^ 63) (w : U32) :
    ∃ x, rules.Tcp.rcv_lift W.asRef W.asMut W.clone W.services s w = ok x ∧
      rpos x (TcpSpec.liftSeq t.rcvNext (seq w)) := by
  have hr := r.rcvNext
  unfold rpos at hr
  obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec
    (lift_seq_spec s.tcb.rcv_next w (by omega) (by omega))
  refine ⟨x, by unfold rules.Tcp.rcv_lift; exact hx, ?_⟩
  unfold rpos
  rw [hxv, hr]
  have h := liftSeq_shift t.rcvNext (seq w)
  norm_num at h ⊢
  exact h


#print axioms seq_eq_iff
#print axioms rcv_lift_rpos_spec

end TcpEngineRefines
