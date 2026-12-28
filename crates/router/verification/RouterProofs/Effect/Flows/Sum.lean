import FictionetRouter.Groups.flows_sum
import CodecMeaning.Checksum.Internet
import Library

/-! # Effect of `flows::sum`

`flows::sum` returns the ones' complement sum of `octets` without error for
every slice. -/

open Aeneas Aeneas.Std Result
open fictionet_router

set_option autoImplicit false

namespace RouterProofs.Flows

theorem sum_spec (octets : Slice U8) :
    flows.sum octets ⦃ _ => True ⦄ := by
  unfold flows.sum
  step with CodecMeaning.internet_spec octets as ⟨i, _⟩

theorem sum_ok (octets : Slice U8) :
    ∃ v, flows.sum octets = ok v := by
  obtain ⟨v, hv, _⟩ := Library.ok_of_spec (sum_spec octets)
  exact ⟨v, hv⟩

end RouterProofs.Flows
