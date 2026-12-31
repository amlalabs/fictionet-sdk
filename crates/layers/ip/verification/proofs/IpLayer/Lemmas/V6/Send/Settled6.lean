import IpLayer.Lemmas.ReportPrefixInv
import IpLayer.Lemmas.V6.Send.Owing6
import IpLayer.Lemmas.V6.Send.V6ReportParts

/-! # The message of a report beside the ring its room check left -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerTop IpLayerFrontFitting
open FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q left : Whole.State} {now : U64} {t : Nat}
  {h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {owe : Option StackBoundary.Frame}
  {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {drops : List StackBoundary.Frame}

/-- What the host owes beside `s` it owes beside the host whose ring the check left. -/
theorem Owing6.settled (owing : Owing6 mem c e6 r6 s left now h' owe)
    (prefix_ : ReportPrefix mem (hostOf c e4 e6 g4 g6) s.host q now t ring left drops) :
    Owing6 mem c e6 r6 { s with host := { s.host with icmp := ring } } left now h' owe := {
  owing with
  core := { owing.core with
    icmp_count := owing.core.icmp_count.trans prefix_.count.symm
    icmp_most := owing.core.icmp_most.trans prefix_.most.symm }
  size := owing.size.trans prefix_.size.symm }

/-- A message that is no Time Exceeded goes in a ring with room. -/
theorem ReportLeft6.roomy
    (reported : ReportLeft6 mem (hostOf c e4 e6 g4 g6) s.host q now t false h' owe ring left drops)
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) : owe = none ∨ left.messages < left.ring := by
  have after := reported.prefix_.routed_inv inv
  rw [after.ringFrozen, after.messages]
  exact reported.room rfl

end IpLayerV6
