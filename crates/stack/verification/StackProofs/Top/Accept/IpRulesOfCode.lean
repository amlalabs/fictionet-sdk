import StackProofs.Acceptance.Rules
import StackProofs.Top.Glue.PollEntryIpPlaces6

/-! # IP's rules in the text are the form IP is proved against -/

open Aeneas Aeneas.Std Result
open IpLayerTop StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

theorem ipRules_code (s : Settings) : ipRules s = ipNativeRoutedRfc s.ip [] [] [] publicInitialSix :=
  ipRoutedExceptIds4_counted ..

#print axioms ipRules_code

end StackAccept
