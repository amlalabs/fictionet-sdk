import IpLayer.Effect.Constants
import IpLayer.Inv.Roomy

/-! # The longest reply owed (`Icmp::longest`) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire

set_option autoImplicit false

namespace IpLayerQueue

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {data : Nat} {refused : List Machines.Storage.Refusal}

/-- The longest reply fills a slot behind the longest header, as far as its Payload Length can say. -/
theorem Roomy.longest_spec (roomy : Roomy mem q data refused) (places : 0 < q.most.val) :
    ∃ most, icmp.Icmp.longest mem q = ok most ∧ most.val = min data 65535 + 40 := by
  obtain ⟨octets, sub, value⟩ := ok_of_spec (Usize.sub_spec (x := q.limit) (y := q.kept) (by have := roomy.limit; scalar_tac))
  obtain ⟨most, div, is⟩ := ok_of_spec (Usize.div_spec octets (y := q.most) (Nat.ne_of_gt places))
  obtain ⟨said, add, sum⟩ := ok_of_spec (Usize.add_spec (x := 40#usize) (y := 65535#usize) (by scalar_tac))
  have place : most.val = data + 40 := by
    rw [← roomy.longest places, IpLayerQueue.longest, is, show octets.val = q.limit.val - q.kept.val by have := value.1; omega]
  refine ⟨if most > said then said else most, ?_, ?_⟩
  · simp only [icmp.Icmp.longest, sub, bind_ok, div, IpLayerTop.v6_header_eq, IpEffect.LENGTH_MAX_eq, add]
    split <;> rfl
  · split <;> scalar_tac

end IpLayerQueue
