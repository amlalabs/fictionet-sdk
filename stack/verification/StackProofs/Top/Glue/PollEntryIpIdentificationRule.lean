import StackProofs.Top.Glue.PollEntryIpEvolvedState
import Ip.Facts.Machines

/-! The identifications of the IPv4 datagrams a host sent, when its reassembly timeout
changes. The maximum datagram lifetime of the host follows the smallest timeout set so far,
so a change never makes it longer, and a history that was right before is right after. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

/-- Identifications that do not repeat within a lifetime do not repeat within a shorter one. -/
theorem identificationUnique_shorter {short long : Nat} {sent : List (Nat × Ipv4Datagram)}
    (unique : Ipv4IdentificationUnique long sent) (positive : 0 < short) (shorter : short ≤ long) :
    Ipv4IdentificationUnique short sent :=
  ⟨positive, fun i j t1 t2 d1 d2 other first second free1 free2 order within =>
    unique.2 i j t1 t2 d1 d2 other first second free1 free2 order (by omega)⟩

/-- The same for the history with the table of sequences that are still held. -/
theorem identificationHistory_shorter {short long now : Nat} {windows : Ipv4IdWindows}
    {sent : List (Nat × Ipv4Datagram)} (history : Ipv4IdHistory long now windows sent)
    (positive : 0 < short) (shorter : short ≤ long) : Ipv4IdHistory short now windows sent :=
  ⟨identificationUnique_shorter history.unique positive shorter,
    fun t d inside free live => history.covered t d inside free (by omega)⟩

/-- The maximum datagram lifetime of the host: two minutes, or the smallest reassembly
timeout set so far when that is longer. -/
theorem IpEvolvedState.hostConfig_lifetime (c₀ : Config) (st : IpEvolvedState) :
    (st.hostConfig c₀).mdl = max 120000 (max 1 st.leastTimeout4.val) := rfl

/-- A change that keeps or lowers the smallest timeout keeps the host's history right. -/
theorem IpEvolvedState.identifications_kept {c₀ : Config} {before after : IpEvolvedState}
    {sent : List (Nat × Ipv4Datagram)} (lower : after.leastTimeout4.val ≤ before.leastTimeout4.val)
    (unique : Ipv4IdentificationUnique (before.hostConfig c₀).mdl sent) :
    Ipv4IdentificationUnique (after.hostConfig c₀).mdl sent := by
  refine identificationUnique_shorter unique ?_ ?_ <;>
    simp only [IpEvolvedState.hostConfig_lifetime] <;> omega

#print axioms identificationHistory_shorter
#print axioms IpEvolvedState.identifications_kept

end StackGlue.Poll
