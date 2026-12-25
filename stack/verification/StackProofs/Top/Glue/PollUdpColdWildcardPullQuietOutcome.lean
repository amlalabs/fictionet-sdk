import StackProofs.Top.Glue.PollUdpColdWildcardState

/-! # What `Udp.pull` leaves of the rows, and what it answers of an ordinary packet it drops -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- The phase a native recheck gives a queued wildcard. -/
def ColdWildcardOccurrence.recheckedPhase (occ : ColdWildcardOccurrence) (c : Cfg) : ColdWildcardPhase :=
  if coldWildcardFallbackOk occ.family c.s4 c.s6 then .syncedHeld else .unchecked

section ColdWildcardPullQuietOutcome

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsPq (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Row `i` is as it was, except for its deferral mark. -/
def UdpRowKept (mem : memory.Memory UM U P Rows Addr) (rows rows' : Rows) (i : Usize) : Prop :=
  ((uRowsPq mem).row rows i = ok none → (uRowsPq mem).row rows' i = ok none) ∧
  ∀ sock, (uRowsPq mem).row rows i = ok (some sock) →
    ∃ d, (uRowsPq mem).row rows' i = ok (some { sock with deferred := d })

/-- Only the rows and the sender selection fields may differ. -/
def UdpPullFrame (u u' : UdpState) : Prop :=
  u' = { u with rows := u'.rows, deferred_at := u'.deferred_at, turn := u'.turn, chosen := u'.chosen }

/-- The ordinary send `packet` refused with `why`, as the run records it. -/
def coldWildcardOrdinaryRefusal (c₀ : Cfg) (q : RunWithConfig) (packet : Udp.Host.PendingSend)
    (why : Udp.Host.SendRefusal) : RetainedUdpEvent :=
  .retainedRefuse (sendFactsOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap
    packet.request) packet.request packet.taken.source packet.ended why

/-- The answer `p` of the pull that drops the ordinary `packet`, first on row `i`:
the row, the native reason for `why`, and the packet's destination. -/
def UdpRefusalAnswer (p : layer.Pulled Ab) (i : Usize) (packet : Udp.Host.PendingSend)
    (why : Udp.Host.SendRefusal) : Prop :=
  ∃ destination, toAddress destination = packet.request.destination ∧
    ((p = .Up (.Unsent i .DoesNotFit destination) ∧ why = .doesNotFit) ∨
      (p = .Up (.Unsent i .SourceNotLocal destination) ∧ why = .sourceNotLocal))

end ColdWildcardPullQuietOutcome

end StackGlue.Poll
