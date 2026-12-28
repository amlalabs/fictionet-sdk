import TcpLayer.Lemmas.Late.PrefixFront
import TcpLayer.Lemmas.Late.SameView
import TcpLayer.Lemmas.NothingLeft.SameScale

/-! # The same segments show the sender the same under two agreements

The rules read what the sides agreed on through the window scale in force (`sndState_same_shift`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerNothingLeft

set_option autoImplicit false

namespace TcpLayerLate

theorem SameProto.of_scale {a₁ a₂ : Agreed} {p : List Event}
    (scale : windowScaleSeen p = true → a₁.sndShift = a₂.sndShift) : SameProto a₁ a₂ p p := by
  have state {q : List Event} (front : q <+: p) : sndState a₁ q = sndState a₂ q := by
    obtain ⟨rest, rfl⟩ := front
    exact sndState_same_shift fun both => scale (Uniq.windowScaleSeen_mono _ _ both)
  have zero {q : List Event} (front : q <+: p) : adoptedZero a₁ q = adoptedZero a₂ q := by
    unfold adoptedZero effectiveWindow; rw [state front]
  have front {pe : List Event × Event} (member : pe ∈ withPrefix p) : pe.1 <+: p :=
    (List.prefix_append _ _).trans (withPrefix_front member)
  have before {pe : List Event × Event} (member : pe ∈ withPrefix p) : sndState a₁ pe.1 = sndState a₂ pe.1 :=
    state (front member)
  have step {pe : List Event × Event} (member : pe ∈ withPrefix p) :
      sndStep a₁ (sndState a₂ pe.1) pe = sndStep a₂ (sndState a₂ pe.1) pe := by
    unfold sndStep
    obtain ⟨rest, split⟩ := front member
    simp only [sndShiftNow_same (split.symm ▸ scale) (.inl rfl)]
  have now := state List.prefix_rfl
  have octets : sentOctets a₁ p = sentOctets a₂ p := by
    unfold sentOctets
    refine List.foldl_ext _ _ _ fun held pe member => ?_
    unfold peerAckWindow
    simp only [TcpProtoSpec.ZeroWindow.sndState_append, before member, step member]
  constructor
  case core => rw [now]; exact ⟨rfl, rfl, rfl, rfl⟩
  case octets => intro s; unfold newOctets sentBefore streamSend; rw [now, octets]
  case acked =>
    unfold ackedStreamOffset
    exact List.foldl_ext _ _ _ fun acc pe member => by simp only [before member, step member]
  case marks | sacks | peer | fin => rfl
  case dup => intro x; unfold isDuplicateAck; rw [now]
  case repeats => intro s; unfold repeatsOutstandingSynAck; rw [now]
  case zero => unfold zeroWindowRegime; rw [now, zero List.prefix_rfl]
  case adopted => exact zero List.prefix_rfl
  case answered =>
    unfold probesAnswered
    have opens (n : Nat) : ((withPrefix p).drop n).any (fun pe => opensWindow a₁ pe.1 pe.2) =
        ((withPrefix p).drop n).any fun pe => opensWindow a₂ pe.1 pe.2 := by
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      refine exists_congr fun pe => and_congr_right fun member => ?_
      unfold opensWindow
      rw [zero (withPrefix_front (List.mem_of_mem_drop member))]
    simp only [zero List.prefix_rfl, opens]
    congr 3
    refine List.filter_congr fun pe member => ?_
    cases pe.2 with
    | sent x => unfold isEffProbe; rw [before member, zero (front member)]
    | _ => rfl
  case half => unfold relistens phase TcpProtoSpec.established; rw [now]

end TcpLayerLate
