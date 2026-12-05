import FictionetEngineDhcp.Groups.Client_schedule_renewal
import DhcpEngine.Effect.Result

/-! # `Client::schedule_renewal`, the one place proofs read it

`schedule_renewal` sets only the retransmission moment: none without a
target, else half the time left to the target from now, at least 60 s
(RFC 2131 §4.4.5). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- A `schedule_renewal` that answered `ok`, read back: only the
retransmission moment changed, and a moment it set is at least 60 s from
now. -/
theorem schedule_renewal_reads {c c' : Client B M V D W S OFFERS OUT} {tg : Option U64}
    (h : Client.schedule_renewal asRef cl inst c tg = ok c') :
    ∃ na, c' = { c with next_at := na } ∧ ∀ i, na = some i → c.now.val + 60000 ≤ i.val := by
  unfold Client.schedule_renewal at h
  cases tg with
  | none =>
    simp only [Result.ok.injEq] at h
    exact ⟨none, h.symm, fun _ e => nomatch e⟩
  | some t =>
    obtain ⟨half, -, h⟩ := bind_eq_ok.mp h
    obtain ⟨w, hw, h⟩ := bind_eq_ok.mp h
    obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
    simp only [Result.ok.injEq] at h
    refine ⟨some i, h.symm, fun j e => ?_⟩
    obtain rfl := Option.some.inj e
    have h1 := add_val hi
    have h6 : (60000#u64).val = 60000 := rfl
    have hw' : 60000 ≤ w.val := by
      split at hw
      · rename_i hge
        simp only [Result.ok.injEq] at hw
        subst hw
        have := (UScalar.le_equiv _ _).1 hge
        omega
      · simp only [Result.ok.injEq] at hw
        subst hw
        omega
    omega

end DhcpEffect
