import FictionetLayerTcp.Groups.Owed_wire_len
import Library
import TcpSegmentRfc.Constants

/-! # `Owed::wire_len`, the one place proofs read it

`wire_len` answers how many octets an owed control segment takes on the wire
(`wireLen`): the 20-octet fixed header, plus 12 for a Timestamps option, or
else plus 4 for the MSS option a cookie `<SYN,ACK>` carries (`syn_mss` not
zero), or nothing more.

`owed_wire_len_eq` states the call. It is the only proof that unfolds
`Owed.wire_len`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The wire length of an owed control segment. -/
def wireLen (o : Owed) : Usize :=
  if o.ts_present then 32#usize else if o.syn_mss != 0#u16 then 24#usize else 20#usize

/-- The effect lemma of `Owed::wire_len`. -/
theorem owed_wire_len_eq (o : Owed) : Owed.wire_len o = ok (wireLen o) := by
  unfold Owed.wire_len wireLen; rewrite [fictionet_proto_tcp.segment.FIXED_LEN_eq]
  by_cases ts : o.ts_present
  · simp only [ts, ↓reduceIte]
    exact (Library.add_iff _ _ _).mpr (by simp)
  · by_cases mss : o.syn_mss != 0#u16
    · simp only [ts, mss, Bool.false_eq_true, ↓reduceIte]
      exact (Library.add_iff _ _ _).mpr (by simp)
    · simp only [ts, mss, Bool.false_eq_true, ↓reduceIte]

theorem wireLen_val (o : Owed) :
    (wireLen o).val = if o.ts_present then 32 else if o.syn_mss != 0#u16 then 24 else 20 := by
  unfold wireLen
  split
  · rfl
  · split <;> rfl

/-- The wire length of a reset (`syn_mss` zero) as the code computed it before
cookies: the fixed header, plus 12 octets with a Timestamps option. -/
theorem owed_wire_len_reset_eq {o : Owed} (reset : o.syn_mss = 0#u16) :
    Owed.wire_len o =
      (if o.ts_present then fictionet_proto_tcp.segment.FIXED_LEN + 12#usize
       else ok fictionet_proto_tcp.segment.FIXED_LEN) := by
  rw [owed_wire_len_eq]
  unfold wireLen; rewrite [fictionet_proto_tcp.segment.FIXED_LEN_eq]
  by_cases ts : o.ts_present
  · simp only [ts, ↓reduceIte]
    exact ((Library.add_iff _ _ _).mpr (by simp)).symm
  · simp only [ts, reset, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

end TcpEffect
