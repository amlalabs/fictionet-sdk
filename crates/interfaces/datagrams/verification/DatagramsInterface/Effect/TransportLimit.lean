import DatagramsInterface.Effect.TooBig
import FictionetInterfaceDatagrams.Groups.ErroredSharedASliceU8_transport_limit

/-! # `Errored::transport_limit`, the one place proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- A path MTU no host acts on: none given, or one below IPv6's least. -/
def Unusable (self : Errored (Slice U8)) (mtu : U32) : Prop :=
  mtu.val = 0 ∨ (erroredIsIpv6 self = true ∧ mtu.val < 1280)

/-- What `transport_limit` answers. -/
inductive TransportLimitRun (self : Errored (Slice U8)) : Option U32 → Prop
  | limited {report : TooBig} {limit : U32} (reports : erroredTooBigOf self = some report)
      (usable : ¬ Unusable self report.mtu)
      (value : limit.val = max report.mtu.val 68 - self.quoted_header_len.val) :
      TransportLimitRun self (some limit)
  | unlimited (unusable : ∀ report, erroredTooBigOf self = some report →
        Unusable self report.mtu) :
      TransportLimitRun self none

theorem transport_limit_effect (self : Errored (Slice U8)) :
    ∃ limit, ErroredSharedASliceU8.transport_limit self = ok limit ∧
      TransportLimitRun self limit := by
  generalize run : ErroredSharedASliceU8.transport_limit self = result
  unfold ErroredSharedASliceU8.transport_limit at run
  rw [errored_too_big_eq, bind_ok] at run
  cases reports : erroredTooBigOf self with
  | none =>
    rw [reports] at run
    exact ⟨_, run.symm, .unlimited (by simp [reports])⟩
  | some report =>
    simp only [reports, errored_ipv6_eq, lift, bind_ok] at run
    have value (mtu : U32) : (core.num.U32.saturating_sub mtu
        (UScalar.cast .U32 self.quoted_header_len)).val =
        mtu.val - self.quoted_header_len.val := by
      have header : (UScalar.cast .U32 self.quoted_header_len).val =
        self.quoted_header_len.val := by scalar_tac
      simp only [core.num.U32.saturating_sub, UScalar.saturating_sub, UScalar.val,
        BitVec.toNat_ofNat, Nat.zero_max] at header ⊢
      rw [header]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) mtu.bv.isLt)
    split at run
    · exact ⟨_, run.symm, .unlimited fun other is => by
        cases Option.some.inj (reports.symm.trans is)
        exact .inl (by simp [*])⟩
    split at run
    · split at run
      · exact ⟨_, run.symm, .unlimited fun other is => by
          cases Option.some.inj (reports.symm.trans is)
          exact .inr ⟨‹_›, by scalar_tac⟩⟩
      split at run <;> rw [bind_ok] at run <;>
        exact ⟨_, run.symm, .limited reports (by unfold Unusable; scalar_tac)
          (by rw [value]; scalar_tac)⟩
    · split at run <;> rw [bind_ok] at run <;>
        exact ⟨_, run.symm, .limited reports (by unfold Unusable; simp [*]; scalar_tac)
          (by rw [value]; scalar_tac)⟩

end DatagramsEffect
