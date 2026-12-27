import FictionetEngineDhcp.Groups.Client_within
import DhcpEngine.Effect.Client.Limit

/-! # `Client::within`, the one place proofs read it

Form: one outcome, `within_eq`: the clock, the entropy index and the tries
are each at most `LIMIT`. `within_eq` is the only proof that unfolds
`Client.within`; `within_true` is read from it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpEngineClient

variable {B M V D W S : Type}

theorem within_eq {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) :
    Client.within asRef cl inst self =
      ok ((self.now ≤ 4611686018427387904#u64) &&
          (self.entropy_index ≤ 4611686018427387904#u64) &&
          (self.tries ≤ 4611686018427387904#u64)) := by
  unfold Client.within
  rw [limit_eq, bind_ok]

theorem within_true {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT)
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
