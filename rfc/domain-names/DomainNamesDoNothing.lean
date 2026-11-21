import DomainNames

/-!
# An implementation that answers nothing does not conform

Every obligation of `DomainNames.Conforms` asks for an answer. The
implementation that gives none fails them, whatever its inputs and policy:
there is always an octet to fold (RFC 4343 3).
-/

namespace DomainNamesDoNothing

open DomainNames

/-- Answers nothing. -/
def silent (input : Inputs) : Implementation input where
  labelValid _ := none
  nameValid _ := none
  uncompressed _ := none
  foldCase _ := none
  caseEqual _ _ := none
  sameName _ _ := none
  preferredLabel _ := none
  preferredName _ := none
  hostLabel _ := none
  hostName _ := none
  absoluteHostName _ := none
  sniHostName _ := none
  sniListValid _ := none
  certificateDnsName _ _ _ := none
  dnsIdMatch _ _ := none
  commonNameMatch _ _ _ := none
  regName _ := none
  uriHost _ := none
  httpHost _ := none
  httpUriHost _ := none
  sameRegName _ _ := none

theorem silent_fails (input : Inputs) (choices : Choices) :
    ¬ Conforms input choices (silent input) := by
  intro h
  have := h.octetCase (Wire.byte 65)
  cases this

#print axioms silent_fails

end DomainNamesDoNothing
