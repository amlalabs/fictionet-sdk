import IpLayer.Lemmas.Host.TakenSource4
import IpLayer.Lemmas.SpecFields.Icmp4Error
import IpLayer.Top.Form.EndOwes4
import IpLayer.Top.Runs.TakenState

/-! When an IPv4 reassembly that ends by its timeout owes no Time Exceeded (RFC 1122 3.2.2), and
what of the state decides that and the error about an address the host takes in under `any_ip`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config} {st : IpEvolvedState}

/-- About a datagram that RFC 1122 3.2.2 allows no error for, the host owes none, whatever it
takes in. -/
theorem IpEvolvedState.QuietEnd4.of_suppressed {now : Nat} {z : Zero}
    (suppressed : Icmp4ErrorSuppressed false
      (errorContext4 (st.hostConfig c₀) (st.hostConfig c₀).upper4).srcIsBroadcast
      ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
        broadcastTo4 (st.hostConfig c₀) (destination4 z.header)⟩) : st.QuietEnd4 c₀ now z := by
  by_cases taken : ∃ at_ : U64, at_.val = now ∧ (st.takenFor4 at_ z.invoking).v4.isSome = true
  · obtain ⟨at_, isNow, taken⟩ := taken
    exact .inr (.inl ⟨at_, isNow, taken, fun ⟨_, _, _, _, _, _, response, _⟩ =>
      response.fields.not_suppressed suppressed⟩)
  · exact .inr (.inr ⟨fun at_ isNow => Option.not_isSome_iff_eq_none.mp fun some_ => taken ⟨at_, isNow, some_⟩,
      .inr fun ⟨_, _, _, _, _, _, response, _⟩ => response.fields.not_suppressed suppressed⟩)

/-- About an ICMP message Linux sends no error about, the host owes none, whatever it takes in. -/
theorem IpEvolvedState.QuietEnd4.of_noErrorAbout {now : Nat} {z : Zero} (none_ : zeroNoErrorAbout4 z) :
    st.QuietEnd4 c₀ now z := by
  by_cases taken : ∃ at_ : U64, at_.val = now ∧ (st.takenFor4 at_ z.invoking).v4.isSome = true
  · obtain ⟨at_, isNow, taken⟩ := taken
    exact .inr (.inl ⟨at_, isNow, taken, fun ⟨_, _, owed, _⟩ => owed none_⟩)
  · exact .inr (.inr ⟨fun at_ isNow => Option.not_isSome_iff_eq_none.mp fun some_ => taken ⟨at_, isNow, some_⟩,
      .inr fun ⟨_, _, owed, _⟩ => owed none_⟩)

end IpLayerTop
