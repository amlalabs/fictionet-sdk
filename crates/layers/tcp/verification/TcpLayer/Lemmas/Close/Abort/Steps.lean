import TcpLayer.Effect.Output.EmptySeq
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Close.User.Rfc.ValidTraceUntimedSnocAbortRst
import TcpLayer.Lemmas.Close.User.Rfc2.RangeFilterSnoc
import TcpLayer.Lemmas.RowsInvPlus.Host.Steps

/-! # The log steps of ABORT, named from the run

ABORT owes the peer a reset in the states of `AbortSends`. Every field of that reset is a field of the
row: the ends, the sequence number, the timestamp, the traffic class and the hop limit. The source
route is a field of the log alone, and no log of this host has one (`routeFree_of_kept`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopCloseSpec
open TcpLayerTopCloseUserRfc TcpLayerTopCloseUserRfc2
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow : Type}

/-- The addresses of a row. -/
def abortNet (row : conn.Conn Bf Rn) : TcpProtoSpec.Network :=
  match row.ends.network with
  | .V4 l r => .ipv4 l.bv r.bv
  | .V6 l r => .ipv6 l.bv r.bv

/-- The reset that ABORT owes the peer of `row` at `t` (`Conn::queue_active_reset`). -/
def abortReset (row : conn.Conn Bf Rn) (t : Nat) : Tx :=
  abortRstTx (abortNet row) (UInt16.ofNat row.ends.local_port.val) (UInt16.ofNat row.ends.remote_port.val)
    (if row.send.iss.val < row.send.max.val then UInt32.ofNat (TcpEffect.emptySeqOf row.send).val else 0) t
    (match row.agreed.stamps with
      | .On => some (UInt32.ofNat t + UInt32.ofNat row.send_cold.ts_offset.val, 0)
      | .Off => none)

/-- What IP is told with that reset. -/
def abortMore (row : conn.Conn Bf Rn) : SendMore where
  diffserv := row.tos.val / 4
  ttl := match row.hop_limit with
    | none => tcpEndpointConfig.ttl
    | some v => v.val
  sourceRoute := none
  localAddress := (abortNet row).localAddress

/-- ABORT. Taken, the state of the row says whether a reset is owed. The code refuses a row that is not
CLOSED in one case, a TIME-WAIT that is over (`Conn::time_wait_due`): the connection ends first. -/
def abortSteps (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (nm : TcpName) (data : Slice U8)
    (t : Nat) (x : HostA) : List (CallsEv Msg) :=
  match x.1, liveRow mem s nm with
  | .Taken, some row =>
    match row.state with
    | .SynReceived | .Established | .FinWait1 | .FinWait2 | .CloseWait =>
      [.abortOwe t (tcpNameId nm) (endsToPair row.ends) (abortReset row t) (abortMore row)]
    | _ => [onRecord nm (.user t .abort), onRecord nm (.wire (.closed t .abort))]
  | .Refused te, some _ =>
    onRecord nm (.wire (.closed t .timeWaitDone)) :: .queueReport (tcpNameId nm) t .closedNormally ::
      refusedSteps t (.Abort nm, data) te
  | .Refused te, none => refusedSteps t (.Abort nm, data) te
  | _, _ => []

section Arms

variable {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {nm : TcpName}
  {row : conn.Conn Bf Rn} {data : Slice U8} {t : Nat} {out : List U8}

theorem liveRow_none
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok none) :
    liveRow mem s nm = none := by
  rw [liveRow, namedRow_none read, Option.filter_none]

theorem abortSteps_stale (none : liveRow mem s nm = none) :
    abortSteps mem s nm data t (.Refused .ConnectionDoesNotExist, out) =
      [.hostRefused t (.call (tcpNameId nm) .abort) .connectionDoesNotExist] := by
  simp only [abortSteps, none]
  rfl

variable (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
  (owned : TcpEffect.ownsName row nm.generation) (live : row.state ≠ .Closed)
include read owned live

theorem abortSteps_expired :
    abortSteps mem s nm data t (.Refused .ConnectionDoesNotExist, out) =
      [onRecord nm (.wire (.closed t .timeWaitDone)), .queueReport (tcpNameId nm) t .closedNormally,
        .hostRefused t (.call (tcpNameId nm) .abort) .connectionDoesNotExist] := by
  simp only [abortSteps, liveRow_live read owned live]
  rfl

theorem abortSteps_sends (sends : AbortSends row.state) :
    abortSteps mem s nm data t (.Taken, out) =
      [.abortOwe t (tcpNameId nm) (endsToPair row.ends) (abortReset row t) (abortMore row)] := by
  simp only [abortSteps, liveRow_live read owned live]
  cases is : row.state <;> first | rfl | (rw [is] at sends; exact sends.elim)

theorem abortSteps_silent (silent : ¬ AbortSends row.state) :
    abortSteps mem s nm data t (.Taken, out) =
      [onRecord nm (.user t .abort), onRecord nm (.wire (.closed t .abort))] := by
  simp only [abortSteps, liveRow_live read owned live]
  cases is : row.state <;> first | rfl | (rw [is] at silent; exact (silent trivial).elim)

end Arms

/-- The reset of the record is the reset of the row. -/
theorem abortReset_eq {row : conn.Conn Bf Rn} {net : TcpProtoSpec.Network} {lp rp : UInt16}
    {seqNo : UInt32} {w tv : U32} {t : Nat} (netIs : net = abortNet row)
    (local_ : lp = UInt16.ofNat row.ends.local_port.val) (remote : rp = UInt16.ofNat row.ends.remote_port.val)
    (seqIs : UInt32.ofNat w.val = seqNo)
    (value : w.val = if row.send.iss.val < row.send.max.val
      then (TcpEffect.emptySeqOf row.send).val % 4294967296 else 0)
    (stamp : UInt32.ofNat tv.val = UInt32.ofNat t + UInt32.ofNat row.send_cold.ts_offset.val) :
    abortRstTx net lp rp seqNo t
      (match row.agreed.stamps with
        | .On => some (UInt32.ofNat tv.val, UInt32.ofNat (0#u32 : U32).val)
        | .Off => none) = abortReset row t := by
  subst netIs local_ remote seqIs
  have number : UInt32.ofNat w.val = if row.send.iss.val < row.send.max.val
      then UInt32.ofNat (TcpEffect.emptySeqOf row.send).val else 0 := by
    rw [value]
    split
    · apply UInt32.toNat_inj.mp
      simp only [UInt32.toNat_ofNat']
      omega
    · rfl
  rw [abortReset, number, stamp]
  rfl

/-- What the record tells IP with the reset is what the row says. -/
theorem abortMore_eq {row : conn.Conn Bf Rn} {net : TcpProtoSpec.Network} {tr : List (Entry Msg)} {t : Nat}
    (netIs : net = abortNet row) (diffserv : diffservNow tcpEndpointConfig tr = row.tos.val / 4)
    (ttl : ttlNow tcpEndpointConfig tr =
      match row.hop_limit with | none => tcpEndpointConfig.ttl | some v => v.val)
    (routes : returnRoutes tr = [] ∧ userRoute tr = none) :
    abortRstMore net tcpEndpointConfig (tr ++ [.user t .abort]) = abortMore row := by
  subst netIs
  have settings : settingsNow tcpEndpointConfig (tr ++ [.user t .abort]) = settingsNow tcpEndpointConfig tr := by
    unfold settingsNow
    rw [Settings.read_append]
    rfl
  have saved : returnRoutes (tr ++ [.user t .abort]) = [] := by
    have same : returnRoutes (tr ++ [.user t .abort]) = returnRoutes tr := by
      simp [returnRoutes, List.filterMap_append]
    rw [same, routes.1]
  have given : userRoute (tr ++ [.user t .abort]) = none := by
    have same : userRoute (tr ++ [.user t .abort]) = userRoute tr := by simp [userRoute, lastCall]
    rw [same, routes.2]
  unfold abortRstMore abortMore
  rw [diffservNow, ttlNow, settings, saved, given, ← diffserv, ← ttl]
  rfl

end TcpLayerTopRowsInvPlus
