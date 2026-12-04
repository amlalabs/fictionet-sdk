import DhcpEngine.Step.Client.Stage.Start.Discover
import DhcpEngine.Step.Client.Stage.Start.Reboot

/-! # `StartOk`: a start is the spec's `discover` or `reboot` step

The pump round that fires `Timer.Start` runs `Client.start` from INIT or
INIT-REBOOT. With a remembered lease to verify (INIT-REBOOT) it is the
spec's `reboot` step (RFC 2131 §4.4.2), else its `discover` step
(§4.4.1). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)
open DhcpClientView

namespace DhcpClientStart

section Start

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- `StartOk`: the start step of every run. -/
theorem start_ok :
    StartOk (OFFERS := OFFERS) (OUT := OUT) asRef cl inst EInst := by
  intro _ config vals entropy c c₁ g T hI hF ht hf
  obtain ⟨hph, hcand, -⟩ := timer_start asRef cl inst c ht
  rw [fire_ordinary_of asRef cl inst EInst entropy c .Start ht (Or.inl rfl)] at hf
  obtain ⟨hroomb, hst⟩ := fire_ordinary_true asRef cl inst EInst entropy c c₁ .Start hf
  have hroom := output_room_true asRef cl inst c hroomb _ hI.queue
  have hcfg := hI.config_eq
  subst hcfg
  by_cases hrb : c.phase = .InitReboot ∧ c.remembered.isSome = true
  · obtain ⟨hp, hs⟩ := hrb
    obtain ⟨L, hL⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨a, w, ei, ⟨send, hd⟩⟩ := start_reboot_spec asRef cl inst EInst entropy c c₁ L hst
      (itemsOf c.outputs) hI.queue (room_lt _ _ hroom) hF.1 hF.2.1 hp hL
    have hev : eventOf asRef cl inst c .Start = some (.boot (some (leaseOf L)) c.now.val) := by
      unfold eventOf; rw [hp, hL]; rfl
    rw [hev]
    exact start_reboot_ok asRef cl inst EInst vals entropy c c₁ g T hI hp L hL hcand hroom a w ei
      send hd
  · have hr : c.phase = .InitReboot → c.remembered = none := by
      intro hp
      cases hrm : c.remembered with
      | none => rfl
      | some _ => exact absurd ⟨hp, by rw [hrm]; rfl⟩ hrb
    obtain ⟨a, w, ei, ⟨send, hd⟩⟩ := start_discover_spec asRef cl inst EInst entropy c c₁ hst
      (itemsOf c.outputs) hI.queue (room_lt _ _ hroom) hF.1 hF.2.1 hr
    have hev : eventOf asRef cl inst c .Start = some (.boot none c.now.val) := by
      unfold eventOf
      rcases hph with hp | hp
      · rw [hp]
      · rw [hp, hr hp]; rfl
    rw [hev]
    exact start_discover_ok asRef cl inst EInst vals entropy c c₁ g T hI hph hcand hroom a w ei
      send hd

end Start

end DhcpClientStart
