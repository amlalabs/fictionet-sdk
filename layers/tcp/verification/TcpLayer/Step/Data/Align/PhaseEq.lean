import RfcFormTcpUniq
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SendStream
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.AgreedIndep
import TcpLayer.Lemmas.Data.Align.AcksRxOfTx
import TcpLayer.Lemmas.Data.Align.RecReadsPrefixProtoAlign

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopDataAgreedIndep TcpLayerTopDataRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataAlign

variable {Message : Type}

theorem ProtoEquiv.dropLast {p₁ p₂ : List Event} (h : ProtoEquiv p₁ p₂) :
    ProtoEquiv p₁.dropLast p₂.dropLast := by
  rcases h with rfl | ⟨y₁, y₂, tail, h1, h2, ht, hb, ha, hd1, hd2, hq1, hf1⟩
  · exact Or.inl rfl
  · cases tail with
    | nil => rw [h1, h2]; exact Or.inl rfl
    | cons e rest =>
      exact Or.inr ⟨y₁, y₂, (e :: rest).dropLast, by rw [h1]; rfl, by rw [h2]; rfl,
        ht, hb, ha, hd1, hd2, hq1, hf1⟩

theorem ProtoEquiv.phase_eq (a₁ a₂ : Agreed) {p₁ p₂ : List Event} (h : ProtoEquiv p₁ p₂) :
    phase a₁ p₁ = phase a₂ p₂ := by
  have hest := h.established_eq a₁ a₂
  have hps := h.peerSyn_isSome_eq
  rcases h with rfl | ⟨y₁, y₂, tail, h1, h2, -⟩
  · exact phase_agreed_indep a₁ a₂ p₁
  · rw [h1, h2] at hest hps ⊢
    unfold phase
    have hos : (ourSyns (.received y₁ :: tail)).isEmpty = (ourSyns (.received y₂ :: tail)).isEmpty := rfl
    have hfin : ourFinSeq (.received y₁ :: tail) = ourFinSeq (.received y₂ :: tail) := rfl
    rw [hest, hps, hos, hfin]

end TcpLayerTopDataAlign
