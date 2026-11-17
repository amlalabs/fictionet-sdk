import DnsSatisfiable
import DnsSemantics

namespace DnsEngine.Satisfiable

def anyNoDataQuestion : Dns.Question := ⟨www, 28, 255⟩

def anyNoDataQuery : Dns.Message := { wwwQuery with question := [anyNoDataQuestion] }

def oldAnyNoDataResponse : Dns.Message :=
  responseMessage modelConfig anyNoDataQuery ⟨false, 0, [], []⟩

theorem anyNoData_old_selection :
    responseMessage modelConfig anyNoDataQuery
      ⟨false, 0, [], distinct ((answerIn [zone] 28 1 modelConfig.workLimit www [] none).authority.filter
        fun r => r.type.val != 6)⟩ =
        oldAnyNoDataResponse := by
  decide +kernel

theorem anyNoData_old_rejected :
    ¬ Dns.NegativeSoaTtl (Semantics.protocolZone zone) zone.records anyNoDataQuery oldAnyNoDataResponse := by
  intro h
  have hterminal : ¬ Dns.TerminalAnswer anyNoDataQuery oldAnyNoDataResponse soaRecord.rclass := by
    intro ht
    obtain ⟨r, hr, _⟩ := ht anyNoDataQuestion (by simp [anyNoDataQuery]) (Or.inr rfl)
    cases hr
  have hc : (Semantics.protocolZone zone).Contains www := by
    constructor
    · exact ⟨[[119, 119, 119]], rfl⟩
    · intro cut hcut
      cases hcut
  obtain ⟨_, _, _, _, _, _, _, _, sent, hs, _⟩ := h soaRecord
    (by simp [zone]) rfl rfl (Or.inr ⟨rfl, hterminal⟩)
    ⟨anyNoDataQuestion, by simp [anyNoDataQuery], Or.inr rfl, www,
      Dns.AnswerName.question _ rfl, hc, by simp [oldAnyNoDataResponse, responseMessage, distinct]⟩
  cases hs

theorem anyNoData_selection :
    authorityPlan [zone] modelConfig.workLimit anyNoDataQuestion =
      ⟨false, 0, [], negativeSoa zone⟩ := by
  decide +kernel

theorem anyNoData_negative_contract :
    Dns.NegativeSoaTtl (Semantics.protocolZone zone) zone.records anyNoDataQuery
      (responseMessage modelConfig anyNoDataQuery
        (authorityPlan [zone] modelConfig.workLimit anyNoDataQuestion)) := by
  exact Semantics.negative_response_contract (zones_valid.1 zone (by simp))
    modelConfig anyNoDataQuery _ (by rw [anyNoData_selection])

theorem anyNoData_old_output_rejected :
    serverOutput modelConfig serverRoute anyNoDataQuery
      (authorityPlan [zone] modelConfig.workLimit anyNoDataQuestion) [] ≠
        serverOutput modelConfig serverRoute anyNoDataQuery ⟨false, 0, [], []⟩ [] := by
  decide +kernel

#print axioms anyNoData_old_selection
#print axioms anyNoData_old_rejected
#print axioms anyNoData_selection
#print axioms anyNoData_negative_contract
#print axioms anyNoData_old_output_rejected

end DnsEngine.Satisfiable
