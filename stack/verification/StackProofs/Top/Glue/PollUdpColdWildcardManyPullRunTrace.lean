import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuietOutcome
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullOwedOutcome
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailedOutcome

/-! # Which send an answer of `Udp.pull` reports, with any number of queued cold wildcards

`ColdWildcardManyAt` is the state of the many-wildcard table between two pulls. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- Which send one answer of `Udp.pull` reports. -/
inductive ColdWildcardPullSource where
  /-- None: the answer is `Nothing`. -/
  | silent
  /-- A send of the ordinary run. -/
  | ordinary
  /-- `occ` was still queued and does not fit. -/
  | queued (occ : ColdWildcardOccurrence)
  /-- `occ` had left its queue, and IP refused it with `why`. -/
  | unsent (occ : ColdWildcardOccurrence) (why : fictionet_interface_datagrams.SendRefusal)

/-- The send whose report the `send_error` slot holds. -/
def ColdWildcardPullSource.ofOwed :
    Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal) → ColdWildcardPullSource
  | none => .ordinary
  | some (occ, why) => .unsent occ why

/-- What the ordinary pull history gains from the answer `p`. -/
def ColdWildcardPullSource.ordinaryItems (p : layer.Pulled Ab) :
    ColdWildcardPullSource → List UdpPullHistoryItem
  | .ordinary => pulled p
  | _ => []

/-- What the wildcard log gains. -/
def ColdWildcardPullSource.logItems : ColdWildcardPullSource → List ColdWildcardEvent
  | .unsent occ why => [.drainUnsentRefusal occ why (.IpResult (some occ.slot) (.Refused why))]
  | _ => []

/-- The wildcard that leaves its queue. -/
def ColdWildcardPullSource.leaves : ColdWildcardPullSource → Option ColdWildcardOccurrence
  | .queued occ => some occ
  | _ => none

/-- The answer a source allows. -/
def ColdWildcardPullSource.Answers (p : layer.Pulled Ab) : ColdWildcardPullSource → Prop
  | .silent => p = .Nothing
  | .ordinary => ∃ report, p = .Up report
  | .queued occ => p = .Up (.Unsent occ.slot .DoesNotFit occ.remote)
  | .unsent occ why => p = .Up (.IpResult (some occ.slot) (.Refused why))

/-- The native UDP state with everything the many-wildcard table says about it. -/
structure ColdWildcardManyAt (UM U P Rows Addr : Type) where
  u : Udp UM U P Rows Addr
  l : List RetainedUdpEvent
  h : List UdpPullHistoryItem
  q : RunWithConfig
  tagged : List (Usize × Udp.Host.PendingSend)
  tracked : List ColdWildcardTracked
  refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)
  wcLog : List ColdWildcardEvent

section ColdWildcardManyPullTrace

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem
private abbrev uRowsTr (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `a` is a state of the many-wildcard table. -/
abbrev ColdWildcardManyAt.Table (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg)
    (facts₀ : Udp.Host.Facts) (n : Usize) (a : ColdWildcardManyAt UM U P Rows Addr) : Prop :=
  ColdWildcardManyTableState mem c₀ facts₀ n a.u a.l a.h a.q a.tagged a.tracked a.refusal a.wcLog

end ColdWildcardManyPullTrace

end StackGlue.Poll
