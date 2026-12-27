import FictionetProtoTcp.Groups.segment_FIXED_LEN
import FictionetProtoTcp.Groups.segment_PROTOCOL
import FictionetProtoTcp.Groups.segment_Permitted
import FictionetProtoTcp.Groups.segment_TIMESTAMPS_HEAD
import FictionetProtoTcp.Groups.segment_Summary_absent

/-! # The constants of `segment.rs`

`C_eq` states a constant's value as the translation writes it, and `C_val`
its value as a number. These are the only proofs that unfold the constants.
-/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace fictionet_proto_tcp

theorem segment.FIXED_LEN_eq : segment.FIXED_LEN = 20#usize := by unfold segment.FIXED_LEN; rfl

theorem segment.FIXED_LEN_val : segment.FIXED_LEN.val = 20 := by rw [segment.FIXED_LEN_eq]; rfl

theorem segment.PROTOCOL_eq : segment.PROTOCOL = 6#u8 := by unfold segment.PROTOCOL; rfl

theorem segment.PROTOCOL_val : segment.PROTOCOL.val = 6 := by rw [segment.PROTOCOL_eq]; rfl

theorem segment.TIMESTAMPS_HEAD_eq : segment.TIMESTAMPS_HEAD = 2058#u64 := by
  unfold segment.TIMESTAMPS_HEAD; rfl

/-- `Summary::absent` holds no option. -/
theorem segment.Summary.absent_eq :
    segment.Summary.absent = ok
      { mss := none, window_scale := none, timestamps := none, sack_permitted := .No,
        sack := Array.repeat 4#usize { left := 0#u32, right := 0#u32 }, sack_len := 0#u8 } := by
  unfold segment.Summary.absent; rfl

end fictionet_proto_tcp
