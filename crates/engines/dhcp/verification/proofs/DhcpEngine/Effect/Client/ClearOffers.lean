import FictionetEngineDhcp.Groups.Client_clear_offers_loop
import DhcpEngine.Effect.Result
import StorageLaws

/-! # `Client::clear_offers`, the one place proofs read it

Form: the one outcome (`clear_offers_ok`), and that a lawful memory has it
(`clear_offers_spec`).

`clear_offers` empties every row of the offer table and sets `offer_count` to
0. The lemmas below are the only proofs that unfold it or its loop. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEngineSend

variable {B M O Q V W S : Type}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S)

/-- `Client::clear_offers`: another offer table with no offer counted. -/
theorem clear_offers_ok {c c₁ : Client B M O Q V W S}
    (h : Client.clear_offers asRef cl inst c = ok c₁) :
    ∃ a, c₁ = { c with offers := a, offer_count := 0#usize } := by
  unfold Client.clear_offers at h
  obtain ⟨⟨rows, back⟩, -, h⟩ := DhcpEffect.bind_eq_ok.mp h
  obtain ⟨rows₁, -, h⟩ := DhcpEffect.bind_eq_ok.mp h
  exact ⟨back rows₁, (DhcpEffect.ok_inj h).symm⟩

/-- The memory of the offers gives back what is written to it. -/
def OffersLawful (inst : Memory M B O Q V W S) : Prop :=
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_OffersSliceOptionOfferInst
    inst.coreconvertAsMutSelf_OffersSliceOptionOfferInst

private theorem clear_offers_loop_answers (n : Nat) : ∀ (rows : Slice (Option (Offer B)))
    (i : Usize), rows.val.length - i.val = n → ∃ out, Client.clear_offers_loop rows i = ok out := by
  induction n with
  | zero =>
    intro rows i left
    refine ⟨rows, ?_⟩
    rw [Client.clear_offers_loop]
    simp [show ¬ i < Slice.len rows by scalar_tac]
  | succ n ih =>
    intro rows i left
    have inside : i.val < rows.val.length := by omega
    obtain ⟨j, add, next⟩ :=
      DhcpEffect.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    obtain ⟨out, run⟩ := ih (rows.set i none) j (by simp; scalar_tac)
    refine ⟨out, ?_⟩
    rw [Client.clear_offers_loop]
    simpa [show i < Slice.len rows by scalar_tac, Slice.index_mut_usize, Slice.index_usize,
      List.getElem?_eq_getElem inside, core.option.Option.take, add] using run

/-- On a lawful memory `Client::clear_offers` answers. -/
theorem clear_offers_spec (law : OffersLawful inst) (c : Client B M O Q V W S) :
    ∃ a, Client.clear_offers asRef cl inst c =
      ok { c with offers := a, offer_count := 0#usize } := by
  obtain ⟨rows, back, -, write, -⟩ := law c.offers
  obtain ⟨out, run⟩ := clear_offers_loop_answers _ rows 0#usize rfl
  refine ⟨back out, ?_⟩
  unfold Client.clear_offers
  simp only [write, bind_ok, uncurry_apply_pair, run]

end DhcpEngineSend
