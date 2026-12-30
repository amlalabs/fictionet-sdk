import FictionetEngineDhcp.Groups.Client_within
import DhcpEngine.Effect.Client.Limit

/-! # `Client::within`, the one place proofs read it

Form: one outcome, `within_eq`: the clock, the entropy index and the tries
are each at most `LIMIT`. `within_eq` is the only proof that unfolds
`Client.within`; `within_true` is read from it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpEngineClient

variable {B M O Q V W S : Type}

theorem within_eq
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (inst : Memory M B O Q V W S)
    (self : Client B M O Q V W S) :
    Client.within asRef cl inst self =
      ok ((self.now ≤ 4611686018427387904#u64) &&
          (self.entropy_index ≤ 4611686018427387904#u64) &&
          (self.tries ≤ 4611686018427387904#u64)) := by
  unfold Client.within
  rw [limit_eq, bind_ok]

theorem within_true
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (inst : Memory M B O Q V W S)
    (self : Client B M O Q V W S)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (ht : self.tries.val ≤ 2 ^ 62) :
    Client.within asRef cl inst self = ok true := by
  rw [within_eq]
  have h1 : self.now ≤ 4611686018427387904#u64 :=
    (UScalar.le_equiv _ _).2 (by simpa [limit_val] using hn)
  have h2 : self.entropy_index ≤ 4611686018427387904#u64 :=
    (UScalar.le_equiv _ _).2 (by simpa [limit_val] using he)
  have h3 : self.tries ≤ 4611686018427387904#u64 :=
    (UScalar.le_equiv _ _).2 (by simpa [limit_val] using ht)
  simp [h1, h2, h3]

end DhcpEngineClient

namespace DhcpClientView

variable {B M O Q V W S : Type}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S)

/-- `Client.within` passed: every counter is at most `LIMIT`. -/
theorem within_fresh (c : Client B M O Q V W S)
    (h : Client.within asRef cl inst c = ok true) :
    c.now.val ≤ 2 ^ 62 ∧ c.entropy_index.val ≤ 2 ^ 62 ∧ c.tries.val ≤ 2 ^ 62 := by
  rw [DhcpEngineClient.within_eq] at h
  simp only [Result.ok.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have e1 := (UScalar.le_equiv _ _).1 h1
  have e2 := (UScalar.le_equiv _ _).1 h2
  have e3 := (UScalar.le_equiv _ _).1 h3
  rw [DhcpEngineClient.limit_val] at e1 e2 e3
  exact ⟨e1, e2, e3⟩

end DhcpClientView
