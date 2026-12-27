import FictionetEngineDhcp.Groups.host_requirement
import DhcpEngine.Effect.Client.HostRequirementBytes

/-! # `host_requirement`, the one place proofs read it

Form: Run + iff (`HostRequirementRun`, `host_requirement_effect`), three
outcomes.

The value RFC 1122 asks a host to use for a code: off for the flags 19, 20,
30, 36 and 39 (`hostFlag`), the host's keepalive interval for option 38,
and nothing for any other code. `host_requirement_effect` and the three
equations it is read from are the only proofs that unfold
`host_requirement`; `host_requirement_ok` reads the run. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- A run of `host_requirement`, one constructor per outcome. -/
inductive HostRequirementRun (host : HostContext) (code : U8) : Option Value → Prop
  | flag (flag : hostFlag code) : HostRequirementRun host code (some (.Flag false))
  | keepalive (keepalive : code.val = 38) :
      HostRequirementRun host code (some (.U32 host.keepalive_interval_seconds))
  | none (not_flag : ¬ hostFlag code) (not_keepalive : ¬ code.val = 38) :
      HostRequirementRun host code none

theorem host_requirement_flag (host : HostContext) (code : U8) (hf : hostFlag code) :
    host_requirement host code = ok (some (.Flag false)) := by
  rcases hf with h | h | h | h | h
  · obtain rfl : code = 19#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    rfl
  · obtain rfl : code = 20#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    rfl
  · obtain rfl : code = 30#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    rfl
  · obtain rfl : code = 36#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    rfl
  · obtain rfl : code = 39#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    rfl

theorem host_requirement_keepalive (host : HostContext) (code : U8) (h38 : code.val = 38) :
    host_requirement host code = ok (some (.U32 host.keepalive_interval_seconds)) := by
  obtain rfl : code = 38#u8 := UScalar.eq_of_val_eq (by rw [h38]; rfl)
  rfl

theorem host_requirement_none (host : HostContext) (code : U8) (hf : ¬ hostFlag code)
    (h38 : ¬ code.val = 38) : host_requirement host code = ok none := by
  unfold hostFlag at hf
  unfold host_requirement
  split
  all_goals first
    | rfl
    | (exfalso
       first
        | exact hf (by decide)
        | exact h38 (by decide))

/-- The effect lemma of `host_requirement`. -/
theorem host_requirement_effect (host : HostContext) (code : U8) (o : Option Value) :
    host_requirement host code = ok o ↔ HostRequirementRun host code o := by
  constructor
  · intro h
    by_cases hf : hostFlag code
    · rw [host_requirement_flag host code hf] at h
      cases ok_inj h
      exact .flag hf
    · by_cases h38 : code.val = 38
      · rw [host_requirement_keepalive host code h38] at h
        cases ok_inj h
        exact .keepalive h38
      · rw [host_requirement_none host code hf h38] at h
        cases ok_inj h
        exact .none hf h38
  · intro run
    cases run with
    | flag hf => exact host_requirement_flag host code hf
    | keepalive h38 => exact host_requirement_keepalive host code h38
    | none hf h38 => exact host_requirement_none host code hf h38

/-- `host_requirement` answers for every code. -/
theorem host_requirement_ok (h : HostContext) (code : U8) :
    ∃ o, host_requirement h code = ok o := by
  by_cases hf : hostFlag code
  · exact ⟨_, (host_requirement_effect h code _).mpr (.flag hf)⟩
  · by_cases h38 : code.val = 38
    · exact ⟨_, (host_requirement_effect h code _).mpr (.keepalive h38)⟩
    · exact ⟨_, (host_requirement_effect h code _).mpr (.none hf h38)⟩

end DhcpEffect
