import TcpLayer.Inv.PathRetry.RowRetry
import TcpLayer.Inv.TopInv.RowDefs.SlotWf
import TcpLayer.Lemmas.Data.Proc.Pos

/-! # Frames of the path retry for steps that log no transmission

* `RowRetry.of_silent_one`: the last log grows by one entry outside the
  protocol log (a user call other than CLOSE, a refusal, an ICMP note).
* `RowRetry.of_inert_snd`: the last log grows by inert entries and the
  send state of the log is the one before; `RowRetry.of_received` for one
  received segment (a segment dropped or answered without processing).
* `outstanding_of_matched`, `outstanding_of_slot`: every position from
  SND.UNA to SND.MAX is outstanding in the log a row matches, the premise
  of `RowRetry.of_inert` and `RowRetry.of_quiet` (`RowMatchesInc.snd_sync`
  with the slot's send bounds). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerPathRetry

variable {Bf Rn : Type}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwE : PoolProofs.Lawful eR eM}

/-- The frame of `RowRetry` when the last log grows by one entry outside the
protocol log. -/
theorem RowRetry.of_silent_one {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)}
    {inc inc' : Inc Msg} {e : Entry Msg}
    (retry : RowRetry lwE row (init ++ [inc]))
    (tracked : row'.flight = row.flight)
    (una : row'.send.una = row.send.una) (max : row'.send.max = row.send.max)
    (fin : row'.incarnation.send.fin = row.incarnation.send.fin)
    (mss : row'.agreed.send_mss = row.agreed.send_mss)
    (state : HasFourTuple row'.state → HasFourTuple row.state)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ [e])
    (silent : e.event? = none) :
    RowRetry lwE row' (init ++ [inc']) :=
  retry.of_silent tracked una max fin mss state agreed log
    (fun e' member => by rw [List.mem_singleton.mp member]; exact silent)

/-- The frame of `RowRetry` when the last log grows by inert entries and no
path confirmation while the send state of the log is the one before: every
position from SND.UNA to SND.MAX stays outstanding. -/
theorem RowRetry.of_inert_snd {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)}
    {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (retry : RowRetry lwE row (init ++ [inc]))
    (tracked : row'.flight = row.flight)
    (una : row'.send.una = row.send.una) (max : row'.send.max = row.send.max)
    (fin : row'.incarnation.send.fin = row.incarnation.send.fin)
    (mss : row'.agreed.send_mss = row.agreed.send_mss)
    (state : HasFourTuple row'.state → HasFourTuple row.state)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (snd : sndState inc'.agreed (proj (entries inc'.log)) =
      sndState inc.agreed (proj (entries inc.log)))
    (inert : Inert es)
    (unconfirmed : ∀ e ∈ es, ∀ t n, e ≠ .wire (.pathMtuConfirmed t n)) :
    RowRetry lwE row' (init ++ [inc']) := by
  refine retry.of_inert tracked una max fin mss state agreed log ?_ inert unconfirmed
  intro four pos low high
  rw [snd]
  rw [una] at low
  rw [max] at high
  exact (retry.last (state four)).history.outstanding pos low high

/-- The frame of `RowRetry` when the last log grows by one received segment
that leaves the send state of the log as it was (a segment dropped or
answered without processing). -/
theorem RowRetry.of_received {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)}
    {inc inc' : Inc Msg} {x : Rx} {m : RecvMore}
    (retry : RowRetry lwE row (init ++ [inc]))
    (tracked : row'.flight = row.flight)
    (una : row'.send.una = row.send.una) (max : row'.send.max = row.send.max)
    (fin : row'.incarnation.send.fin = row.incarnation.send.fin)
    (mss : row'.agreed.send_mss = row.agreed.send_mss)
    (state : HasFourTuple row'.state → HasFourTuple row.state)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.received x m])
    (snd : sndState inc'.agreed (proj (entries inc'.log)) =
      sndState inc.agreed (proj (entries inc.log))) :
    RowRetry lwE row' (init ++ [inc']) :=
  retry.of_inert_snd tracked una max fin mss state agreed log snd
    (Inert.of_unsent fun e member z m' same => by
      rw [List.mem_singleton.mp member] at same
      cases same)
    (fun e member t n same => by
      rw [List.mem_singleton.mp member] at same
      cases same)

/-- Every position from SND.UNA to SND.MAX of a row is outstanding in the log
the row matches. -/
theorem outstanding_of_matched {Bi : Type}
    {bR : core.convert.AsRef Bi (Slice U8)} {bM : core.convert.AsMut Bi (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM} {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bi Rn} {inc : Inc Msg}
    (matched : RowMatchesInc lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (issUna : row.send.iss.val ≤ row.send.una.val)
    (room : row.send.max.val - row.send.una.val < 4294967296) :
    ∀ pos : Nat, row.send.una.val ≤ pos → pos < row.send.max.val →
      TcpProtoSpec.outstanding (sndState inc.agreed (proj (entries inc.log)))
        (UInt32.ofNat pos) = true := by
  intro pos low high
  obtain ⟨iss, una, nxt, _⟩ := matched.snd_sync four (by omega)
  exact TcpLayerTopDataProcPos.outstanding_of_lifted iss una nxt room low high

variable {M Rw Ow : Type}

/-- `outstanding_of_matched` from the slot clause of a row with a four-tuple
whose `matched` clause is `RowMatchesInc` (`ProcRowOk.slot_wf`). -/
theorem outstanding_of_slot {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {P : Prop} {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (wf : RowSlotWfWith laws config (RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc ∧ P) row) :
    HasFourTuple row.state →
      ∀ pos : Nat, row.send.una.val ≤ pos → pos < row.send.max.val →
        TcpProtoSpec.outstanding (sndState inc.agreed (proj (entries inc.log)))
          (UInt32.ofNat pos) = true := by
  intro four
  have connected := wf.connected four
  exact outstanding_of_matched connected.matched.1 four connected.iss_le_una
    (by have := connected.send_room.1; omega)

/-- `outstanding_of_matched` from the slot clause of `RowsInv` at a record whose
last log is `inc`. -/
theorem outstanding_of_last {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    (wf : RowSlotWf laws config (init ++ [inc]).getLast? l nm row) :
    HasFourTuple row.state →
      ∀ pos : Nat, row.send.una.val ≤ pos → pos < row.send.max.val →
        TcpProtoSpec.outstanding (sndState inc.agreed (proj (entries inc.log)))
          (UInt32.ofNat pos) = true := by
  intro four
  have connected := wf.connected four
  obtain ⟨last, isLast, matched, _⟩ := connected.matched
  have same : last = inc := (Option.some.inj (by simpa using isLast)).symm
  subst same
  exact outstanding_of_matched matched four connected.iss_le_una
    (by have := connected.send_room.1; omega)

end TcpLayerPathRetry
