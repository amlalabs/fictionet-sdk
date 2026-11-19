import TcpEngineRefines.View.Tcb
import TcpEngineRefines.Serial
import TcpEngineSpec.Room

/-! # The TCB reads `decorate`, `holdAcks` and `finishEffects` share

Step 5 of the TCP completion plan (the trunk). `finish_segment` and
`hold_acks(false)` write the current ACK, the window and the timestamp
into a segment. These are the translated reads they use, each equal to the
spec's function of the related TCB (`TcbRel`):

- `control::wire` is `TcpSpec.wireSeq` (RFC 9293 section 3.4: the low 32
  bits of a position), and a position and its spec value (`spos`, `rpos`)
  give the same wire number;
- `Tcb::advertised` is `TcpSpec.advertised` (RFC 7323 section 2.3), for a
  receive shift of at most 14 (`Tcb.Wf`);
- `Tcb::window_cap` is `TcpSpec.windowCap`, under the same bound;
- `Tcb::timestamp` is `TcpSpec.timestamp` (RFC 7323 sections 4.1 and 5.4),
  inside the clock's domain (`Rel.body.clock`).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

/-- `control::wire` keeps the low 32 bits. -/
theorem wire_spec (p : U64) : ∃ r, control.wire p = ok r ∧ r.val = p.val % 2 ^ 32 := by
  refine ⟨_, by unfold control.wire; simp only [lift, bind_ok]; rfl, ?_⟩
  rw [UScalar.cast_val_eq, masked]
  simp only [UScalarTy.numBits]
  omega

/-- A wire number whose value is `n` modulo 2^32 is `TcpSpec.wireSeq n`. -/
theorem seq_wireSeq (r : U32) (n : Int) (h : (r.val : Int) = n % 2 ^ 32) :
    seq r = TcpSpec.wireSeq n := by
  unfold seq TcpSpec.wireSeq TcpSpec.modulus SerialArithmetic.modulus SerialArithmetic.tcpBits
  congr 1
  omega

/-- The wire number of an engine position is the spec's, for both
position kinds (send positions `spos`, receive positions `rpos`, which sit
2^32 above the spec's). -/
theorem wire_spos (x : U64) (p : Int) (h : spos x p) :
    ∃ r, control.wire x = ok r ∧ seq r = TcpSpec.wireSeq p := by
  obtain ⟨r, hr, hv⟩ := wire_spec x
  refine ⟨r, hr, seq_wireSeq r p ?_⟩
  unfold spos at h
  omega

theorem wire_rpos (x : U64) (p : Int) (h : rpos x p) :
    ∃ r, control.wire x = ok r ∧ seq r = TcpSpec.wireSeq p := by
  obtain ⟨r, hr, hv⟩ := wire_spec x
  refine ⟨r, hr, seq_wireSeq r p ?_⟩
  unfold rpos at h
  omega

/-- RFC 7323 section 2.3: the window field of a segment that is not a SYN. -/
theorem advertised_spec {tc : control.Tcb} {t : TcpSpec.Tcb} (r : TcbRel tc t)
    (scale : t.receiveScale ≤ 14) :
    ∃ x, tc.advertised = ok x ∧ x.val = TcpSpec.advertised t := by
  have hs : tc.receive_scale.val < 64 := by rw [r.receiveScale]; omega
  obtain ⟨z, hz, hzv, -⟩ := TableProofs.ok_of_spec (U64.ShiftRight_spec tc.rcv_window tc.receive_scale hs)
  obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec (min64_spec 65535#u64 z)
  refine ⟨m, by unfold control.Tcb.advertised; rw [hz, bind_ok, hm], ?_⟩
  rw [hmv, hzv, Nat.shiftRight_eq_div_pow, r.rcvWindow, r.receiveScale]
  rfl

/-- RFC 7323 section 2.3: the largest window this connection can advertise. -/
theorem window_cap_spec {tc : control.Tcb} {t : TcpSpec.Tcb} (r : TcbRel tc t)
    (scale : t.receiveScale ≤ 14) :
    ∃ x, tc.window_cap = ok x ∧ x.val = TcpSpec.windowCap t := by
  have hs : tc.receive_scale.val < 64 := by rw [r.receiveScale]; omega
  obtain ⟨z, hz, hzv, -⟩ := TableProofs.ok_of_spec (U64.ShiftLeft_spec 65535#u64 tc.receive_scale hs)
  refine ⟨z, by unfold control.Tcb.window_cap; exact hz, ?_⟩
  have c : (65535#u64 : U64).val = 65535 := rfl
  rw [hzv, Nat.shiftLeft_eq, r.receiveScale, c]
  unfold TcpSpec.windowCap
  have hp : 2 ^ t.receiveScale ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) scale
  have hsz : U64.size = 18446744073709551616 := by scalar_tac
  rw [hsz]
  exact Nat.mod_eq_of_lt (by omega)

/-- RFC 7323 sections 4.1 and 5.4: the timestamp clock, inside the clock's
domain. -/
theorem timestamp_spec {tc : control.Tcb} {t : TcpSpec.Tcb} (r : TcbRel tc t)
    (clock : t.now < TcpSpec.horizon) :
    ∃ x, tc.timestamp = ok x ∧ seq x = TcpSpec.timestamp t := by
  have hoff : (UScalar.cast .U64 tc.ts_offset).val = tc.ts_offset.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by have := tc.ts_offset.hBounds; simp only [UScalarTy.numBits] at *; omega)
  have hnow := r.now
  have hlt : tc.now.val + (UScalar.cast .U64 tc.ts_offset).val ≤ U64.max := by
    rw [hoff, hnow]
    have := tc.ts_offset.hBounds
    have c0 : @LT.lt Nat instLTNat t.now TcpSpec.horizon := clock
    have c : @LT.lt Nat instLTNat t.now 4611686001247518720 := by
      norm_num [TcpSpec.horizon] at c0; exact c0
    have hm : U64.max = 18446744073709551615 := by scalar_tac
    simp only [UScalarTy.numBits] at this
    rw [hm]
    omega
  obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec (U64.add_spec hlt)
  obtain ⟨w, hw, hwv⟩ := wire_spec i
  refine ⟨w, by unfold control.Tcb.timestamp; simp only [lift, bind_ok, hi, hw], ?_⟩
  apply seq_wireSeq
  have ho := r.tsOffset
  have off : t.tsOffset.toNat = tc.ts_offset.val := by
    rw [← ho]
    unfold seq
    have := tc.ts_offset.hBounds
    simp only [UScalarTy.numBits] at this
    simp
  rw [hwv, hiv, hoff, hnow, off]
  omega

#print axioms wire_spos
#print axioms wire_rpos
#print axioms advertised_spec
#print axioms window_cap_spec
#print axioms timestamp_spec

end TcpEngineRefines
