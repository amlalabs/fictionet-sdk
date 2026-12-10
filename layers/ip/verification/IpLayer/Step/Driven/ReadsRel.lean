import IpLayer.Step.Driven.Reads
import IpLayer.Top.Rfc.IpRelCore

open Aeneas Aeneas.Std Result
open fictionet_layer_ip ct IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerDriven

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-! ## From IP's relation -/

section Rel

variable (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
  (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
  {ct : Whole.State → Prop}
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv}

/-- **Bridge I3.** From a state related by `IpRelCore`, the four size reads the stack makes
return, and the payload ceilings leave room for their header in a `u32`. -/
theorem ip_reads_return (hrel : IpRelCore mem c e4 e6 g4 g6 ct s l h) :
    (∀ now qy, ∃ x, Ip.max_sizes4 mem s now qy = ok x) ∧
    (∀ d, ∃ x, Ip.max_sizes6 mem s d = ok x) ∧
    (∀ d, ∃ r, Host.payload_max4 mem s.host d = ok r ∧ r.val + 20 ≤ 65535) ∧
    (∀ d, ∃ r, Host.payload_max6 mem s.host d = ok r ∧ r.val + 40 ≤ 65575) := by
  obtain ⟨q, hrq⟩ := hrel
  have hinv := hrq.inv
  refine ⟨fun now qy => max_sizes4_returns hinv now qy, fun d => ?_, payload_max4_returns hinv,
    payload_max6_returns hinv⟩
  obtain ⟨recv, r, hx, _⟩ := max_sizes6_returns hinv d
  exact ⟨(recv, r), hx⟩

end Rel

end IpLayerDriven
