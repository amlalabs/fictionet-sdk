import IpLayer.Effect.Address6
import IpLayer.Effect.Ip.Unblocked
import IpLayer.Effect.Router6
import IpLayer.Lemmas.NativeApply6Owed
import IpLayer.Step.DropTo

/-! # What a report of the link may do to IP -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerWire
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

/-- A next hop that the link gave up ends the Redirect through it. -/
theorem ip_unreachable_moves {hop : fictionet_core.addresses.Address} {resolution : U64}
    (ran : Ip.unreachable mem ip hop resolution = ok ip') :
    IpMoves mem now ip ip' (redirOf ip'.host = none) := by
  obtain ⟨_, -, rfl⟩ := IpLayerDropTo.unreachable_ran ran
  unfold IpLayerDropTo.gaveUp
  dsimp only
  refine .of_host ⟨rfl, Nat.le_refl _, Nat.le_max_left _ _, .inl ⟨rfl, rfl⟩, rfl, ?_⟩ rfl
    (by unfold DeferralKept; split <;> [exact .inr ⟨rfl, rfl⟩; exact .inl ⟨rfl, rfl⟩])
  rw [IpLayerDropTo.redirOf_past]
  unfold IpLayerDropTo.redirectPast
  cases redirOf ip.host with
  | none => exact .inl rfl
  | some r => rw [Option.filter_some]; split <;> simp

/-- Progress of the link leaves the host as the moves before it did. -/
theorem IpMoves.progressed {before : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {learns : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Prop}
    (moves : IpMoves mem now before ip (learns ip.host))
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem ip = ok ip') :
    IpMoves mem now before ip' (learns ip'.host) := by
  rcases IpEffect.ip_lower_progress_effect mem ip with same | cleared
  · rw [same] at ran; cases Library.ok_inj ran; exact moves
  · rw [cleared] at ran; cases Library.ok_inj ran
    exact ⟨moves.host, moves.slots, moves.deferral.trans (.inr ⟨rfl, rfl⟩)⟩

theorem ip_lower_progress_moves {learns : Prop}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem ip = ok ip') :
    IpMoves mem now ip ip' learns := IpMoves.progressed (learns := fun _ => learns) (.refl _) ran

end IpLayerMoves
