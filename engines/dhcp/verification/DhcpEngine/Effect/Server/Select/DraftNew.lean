import DhcpEngine.Lemmas.Server.Select.Items

/-! # `select::Draft::new`, the one place proofs read it

`Draft::new`: a draft with no options.

Form: straight-line (one outcome). `new_spec` states its answer. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerDraft

/-- `Draft::new`: no options. -/
theorem new_spec :
    ∃ d, server.select.Draft.new = ok d ∧ DraftOk d ∧ itemsOf d = [] := by
  obtain ⟨d, hd⟩ : ∃ d, server.select.Draft.new = ok d := ⟨_, rfl⟩
  have hc : d.count.val = 0 := by
    unfold server.select.Draft.new at hd
    simp only [Result.ok.injEq] at hd
    rw [← hd]; rfl
  have hu : d.used.val = 0 := by
    unfold server.select.Draft.new at hd
    simp only [Result.ok.injEq] at hd
    rw [← hd]; rfl
  have hi : itemsOf d = [] := by simp only [itemsOf, hc, List.take_zero, List.map_nil]
  refine ⟨d, hd, ⟨by omega, by omega, by rw [hi, hu]; rfl, fun e he => ?_⟩, hi⟩
  rw [hc, List.take_zero] at he
  cases he

end DhcpServerDraft
