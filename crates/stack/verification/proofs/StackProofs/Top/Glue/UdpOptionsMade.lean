import IpLayer.Top.SendOptionsNew
import StackProofs.Acceptance.PublicCall
import StackProofs.Top.Glue.UdpOptionsFit

/-! # The options `Ipv4Options::new` makes are whole words, at most 40 octets, and counted -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace StackGlue.Poll

theorem MadeByNew.words {options : fictionet_layer_ip.options4.SendOptions} (made : MadeByNew options) :
    OptionsCounted options := by
  rcases made with rfl | ⟨octets, made⟩
  · exact .none
  · obtain ⟨_, ran, is⟩ := Library.ok_of_spec (IpLayer.sendOptions_new octets)
    cases Library.ok_inj (ran.symm.trans made)
    obtain ⟨same_, -, size, short, -⟩ := is
    rw [DatagramsEffect.padded_length] at size
    exact { short := by rw [same_]; omega, words := by rw [same_]; omega, counted := same_ }

#print axioms MadeByNew.words

end StackGlue.Poll
