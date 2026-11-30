import HttpSemantics.Facts.ListMeaning
import HttpSemantics.Facts.Wire
import HttpSemantics.Witnesses.Fixtures

section

/-!
# What the properties rest on

Only `propext`, `Classical.choice` and `Quot.sound` may appear.
-/

open HttpSemantics.Properties

#print axioms silent_framingErrors
#print axioms silent_closeAfterAmbiguity
#print axioms silent_closeAfterOldTransfer
#print axioms silent_incompleteBodies
#print axioms silent_serverMethods
#print axioms silent_oversizedRequests
#print axioms silent_quotedPairs
#print axioms silent_receivedWhitespace
#print axioms silent_connectTargets
#print axioms silent_interimForwarding
#print axioms silent_responseOrder
#print axioms silent_cookies
#print axioms silent_authoritySelection
#print axioms silent_hostTranslation
#print axioms silent_refused
#print axioms send_list_received
#print axioms quoted_unique
#print axioms quoted_escape
#print axioms decimal_numeral
#print axioms receiveList_parts
#print axioms receiveList_unique
#print axioms receiveList_unique_premise
#print axioms plain_tokens
#print axioms comma_two_readings
#print axioms whitespace_two_readings

end
