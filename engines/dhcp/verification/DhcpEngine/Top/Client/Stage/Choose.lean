import DhcpEngine.Step.Client.Stage.Choose.Select

/-! # `ChooseOk`: a choice is the spec's `select` step

The pump round that fires `Timer.Choose` (SELECTING with an offer, the
collection window closed) takes the first offer kept: the spec's `select`
step on it. Clones of payloads hold the same octets (`CloneLaw`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)
open DhcpClientView

namespace DhcpClientStart

section Choose

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- `ChooseOk`: the choice step of every run whose payload clones hold the
same octets. -/
theorem choose_ok_stage : ChooseOk (OFFERS := OFFERS) (OUT := OUT) asRef cl inst EInst := by
  intro hlaw _ config vals entropy c c₁ g T hI hF ht hf
  obtain ⟨hp, hcand, hlt, -⟩ := timer_choose asRef cl inst c ht
  obtain ⟨o, ho, -⟩ := hI.shape.offer_rows hp 0 hlt
  rw [fire_ordinary_of asRef cl inst EInst entropy c .Choose ht (Or.inr (Or.inl rfl))] at hf
  obtain ⟨hroomb, hch⟩ := fire_ordinary_true asRef cl inst EInst entropy c c₁ .Choose hf
  have hroom := output_room_true asRef cl inst c hroomb _ hI.queue
  have hcfg := hI.config_eq
  subst hcfg
  have hev : eventOf asRef c .Choose = some (.select (msgOf asRef o.message) c.now.val) := by
    simp only [eventOf, ho]
  rw [hev]
  exact choose_select_step asRef cl inst EInst hlaw vals entropy c c₁ g T hI hF hp hcand hroom
    o ho hlt hch

end Choose

end DhcpClientStart
