import FictionetEngineDhcp.Groups.option_bytes
import FictionetEngineDhcp.Groups.word_at
import DhcpEngine.Effect.Client.Inside
import DhcpEngine.Effect.Values.ValidLoops
import DhcpWriter

/-! # Option reads check the slice borrowed at the point of use -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

theorem option_bytes_inside (sl : Slice U8) (pos n : Usize)
    (fits : pos.val + n.val ≤ sl.val.length) :
    ∃ s, option_bytes sl pos n = ok (some s) ∧
      s.val = sl.val.slice pos.val (pos.val + n.val) := by
  obtain ⟨stop, add, hv⟩ := ok_of_spec
    (Usize.add_spec (x := pos) (y := n) (by scalar_tac))
  obtain ⟨s, sub, val⟩ := DhcpValues.range_index sl pos stop (by scalar_tac) (by scalar_tac)
  refine ⟨s, ?_, val.trans (by rw [hv])⟩
  simp only [option_bytes, DhcpEngineClient.inside_eq, fits, decide_true, bind_ok,
    ↓reduceIte, add, sub]

theorem option_bytes_returns (sl : Slice U8) (pos n : Usize) :
    ∃ r, option_bytes sl pos n = ok r := by
  by_cases fits : pos.val + n.val ≤ sl.val.length
  · obtain ⟨s, run, -⟩ := option_bytes_inside sl pos n fits
    exact ⟨_, run⟩
  · simp [option_bytes, DhcpEngineClient.inside_eq, fits]

theorem word_at_inside {sl : Slice U8} {pos : Usize} {w : U32}
    (fits : pos.val + 3 < sl.val.length) (word : values.be32 sl pos = ok w) :
    word_at sl pos = ok (some w) := by
  have room : pos.val + (4#usize).val ≤ sl.val.length := by scalar_tac
  simp only [word_at, DhcpEngineClient.inside_eq, room, decide_true, bind_ok,
    ↓reduceIte, word]

theorem word_at_returns (sl : Slice U8) (pos : Usize) :
    ∃ r, word_at sl pos = ok r := by
  by_cases fits : pos.val + 3 < sl.val.length
  · obtain ⟨w, word, -⟩ := DhcpEngineValues.values_be32_spec sl pos fits
    exact ⟨_, word_at_inside fits word⟩
  · have short : ¬ pos.val + 4 ≤ sl.val.length := by omega
    simp [word_at, DhcpEngineClient.inside_eq, short]

end DhcpEffect
