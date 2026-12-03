import FictionetEngineDhcp
import Library

/-! # `nak_backoff_next` never fails

The wait after a DHCPNAK (dhcpcd `dhcp_handledhcp` back-off) is computed without overflow:
`max / 2` divides by a nonzero constant, and `2 * wait` runs only when `wait ≤ max / 2`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpEngineClient

theorem nak_backoff_next_ok (wait max : U64) : ∃ i, nak_backoff_next wait max = ok i := by
  unfold nak_backoff_next
  have hcap : ∀ next : U64, ∃ i, (if next > max then ok max else ok next : Result U64) = ok i :=
    fun next => by split <;> exact ⟨_, rfl⟩
  split
  · simp only [bind_ok]; exact hcap _
  · have h2 : (2#u64 : U64).val = 2 := rfl
    obtain ⟨h, hh, hhv⟩ := Library.ok_of_spec (U64.div_spec max (y := 2#u64) (by simp))
    rw [hh, bind_ok]
    split
    · simp only [bind_ok]; exact hcap _
    · rename_i hgt
      have hle : wait.val ≤ h.val := by
        have := (UScalar.lt_equiv h wait).not.mp hgt; omega
      obtain ⟨m, hm, -⟩ := Library.ok_of_spec (U64.mul_spec (x := 2#u64) (y := wait)
        (by have := max.hBounds; scalar_tac))
      rw [hm, bind_ok]; exact hcap _

end DhcpEngineClient
