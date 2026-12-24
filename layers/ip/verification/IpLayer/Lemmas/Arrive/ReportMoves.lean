import IpLayer.Effect.Address6
import IpLayer.Effect.Ip.Unblocked
import IpLayer.Effect.Router6
import IpLayer.Lemmas.NativeApply6Owed
import IpLayer.Step.DropTo

/-! # What a report of the link may do to IP -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
set_option autoImplicit false

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

theorem ip_address6_moves {report : fictionet_interface_packets.AddressReport}
    (ran : Ip.address6 mem ip now report = ok ip') : LinkMoves mem now ip ip' := by
  obtain ⟨_, places, again | rfl⟩ := IpLayerSix.address6_ran ran
  · exact .marked places (ip_apply6_moves again)
  · exact .marked places (IpMoves.refl _).link

theorem ip_router6_moves {router : U128} (ran : Ip.router6 mem ip now router = ok ip') :
    LinkMoves mem now ip ip' := by
  by_cases same : ip.host.six.router = router
  · rw [IpLayerSix.router6_same same] at ran
    cases Library.ok_inj ran; exact (IpMoves.refl _).link
  · rw [IpLayerSix.router6_new same] at ran
    exact .marked (six := { ip.host.six with router }) ⟨rfl, rfl⟩ (ip_apply6_moves ran)

theorem ip_unreachable_moves {hop : fictionet_core.addresses.Address} {resolution : U64}
    (ran : Ip.unreachable mem ip hop resolution = ok ip') : IpMoves mem now ip ip' := by
  obtain ⟨_, _, rfl⟩ := IpLayerDropTo.unreachable_ran ran
  exact .of_host (.same rfl rfl ⟨rfl, rfl⟩) rfl

theorem ip_lower_progress_moves
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem ip = ok ip') :
    IpMoves mem now ip ip' := by
  rcases IpEffect.ip_lower_progress_effect mem ip with same | cleared
  · rw [same] at ran; cases Library.ok_inj ran; exact .refl _
  · rw [cleared] at ran; cases Library.ok_inj ran; exact .of_host (.refl _) rfl (.inr ⟨rfl, rfl⟩)

end IpLayerMoves
