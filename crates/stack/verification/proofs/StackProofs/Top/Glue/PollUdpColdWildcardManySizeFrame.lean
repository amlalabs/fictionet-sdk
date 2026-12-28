import StackProofs.Top.Glue.PollUdpColdWildcardManySizeDrops

/-! # Frames for the many-wildcard UDP table

Each lemma changes one thing in `ColdWildcardManyBody` and keeps the rest:
the history's handles (`with_ups`), the size limits (`with_sizes`), the stored
sources (`with_sources`), the owed report (`with_report_taken`), and the front
entry of one row (`pop_row`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- One entry gone from the front of row `i`. -/
abbrev coldWildcardOneGone (i : Usize) : Usize → Nat := fun j => if j = i then 1 else 0

section ColdWildcardManySizeFrame

/-- The run left when only `tagged'` is still queued. -/
abbrev coldWildcardRunWith (q : Udp.Host.RunWithResolution)
    (tagged' : List (Usize × Udp.Host.PendingSend)) (sent' : Nat)
    (errs' : List StackBoundary.SendRefusal) : Udp.Host.RunWithResolution :=
  { udp := { q.udp with
      host := { q.udp.host with sent := sent' }
      sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.taken
      errors := errs' }
    pending := tagged'.map Prod.snd }

end ColdWildcardManySizeFrame

end StackGlue.Poll
