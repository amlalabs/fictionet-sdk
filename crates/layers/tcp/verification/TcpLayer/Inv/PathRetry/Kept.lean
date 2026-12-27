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

variable {deviceMtu : Aeneas.Std.U32}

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

/-- The frame of `RowPathRetry` across entries outside the protocol log, for a
table with no retry armed: the MSS may change, since only an armed retry
reads it (`ArmedAt.budget`). -/
theorem RowPathRetry.frame_idle {B E : Type}
    {eR' : core.convert.AsRef E (Slice assemble.Run)} {eM' : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR' eM'} {before after : conn.Conn B E}
    {agreed : Agreed} {tr es : List (Entry Msg)}
    (retry : RowPathRetry law before agreed tr)
    (tracked : after.flight = before.flight)
    (una : after.send.una = before.send.una) (max : after.send.max = before.send.max)
    (fin : after.incarnation.send.fin = before.incarnation.send.fin)
    (idle : before.flight.retry_end = 0#u64)
    (silent : ∀ e ∈ es, e.event? = none) :
    RowPathRetry law after agreed (tr ++ es) :=
  ⟨flightAtWireCut_frame retry.history tracked una max fin silent,
    by rw [tracked]; exact retry.marked,
    fun active => by rw [tracked] at active; exact (active idle).elim,
    by rw [tracked, max]; exact retry.pending⟩

/-- `RowRetry.of_silent_one` for a step that may change the MSS when no retry
is armed (a path-MTU report that arms none). -/
theorem RowRetry.of_silent_one_idle {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)}
    {inc inc' : Inc Msg} {e : Entry Msg}
    (retry : RowRetry lwE row (init ++ [inc]))
    (tracked : row'.flight = row.flight)
    (una : row'.send.una = row.send.una) (max : row'.send.max = row.send.max)
    (fin : row'.incarnation.send.fin = row.incarnation.send.fin)
    (mss : row'.agreed.send_mss = row.agreed.send_mss ∨ row.flight.retry_end = 0#u64)
    (state : HasFourTuple row'.state → HasFourTuple row.state)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ [e])
    (silent : e.event? = none) :
    RowRetry lwE row' (init ++ [inc']) := by
  rcases mss with same | idle
  · exact retry.of_silent_one tracked una max fin same state agreed log silent
  · refine RowRetry.snoc fun four => ?_
    rw [agreed, log]
    exact (retry.last (state four)).frame_idle tracked una max fin idle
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

/-- `RowPathRetry.inert` for a step that may queue a FIN: every FIN the new row
has sent the old row had sent. -/
theorem RowPathRetry.inert_fin {B E : Type}
    {eR' : core.convert.AsRef E (Slice assemble.Run)} {eM' : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR' eM'} {before after : conn.Conn B E}
    {agreed : Agreed} {tr es : List (Entry Msg)}
    (retry : RowPathRetry law before agreed tr)
    (tracked : after.flight = before.flight)
    (una : after.send.una = before.send.una) (max : after.send.max = before.send.max)
    (fin : ∀ at_ : U64, after.incarnation.send.fin = .Sent at_ →
      before.incarnation.send.fin = .Sent at_)
    (mss : after.agreed.send_mss = before.agreed.send_mss)
    (outstanding : ∀ pos : Nat, after.send.una.val ≤ pos → pos < after.send.max.val →
      TcpProtoSpec.outstanding (sndState agreed (proj (tr ++ es))) (UInt32.ofNat pos) = true)
    (inert : Inert es)
    (unconfirmed : ∀ e ∈ es, ∀ t n, e ≠ .wire (.pathMtuConfirmed t n)) :
    RowPathRetry law after agreed (tr ++ es) := by
  refine ⟨⟨outstanding, ?_, ?_⟩, by rw [tracked]; exact retry.marked, ?_,
    by rw [tracked, max]; exact retry.pending⟩
  · intro i pos indexed fromUna
    rw [tracked] at indexed ⊢
    rw [una] at fromUna
    intro group low high
    rw [lastTxOf_append_inert agreed tr es _ inert]
    exact retry.history.dataLast i pos indexed fromUna low high
  · intro at_ sent low stored
    have earlier := fin at_ sent
    rw [una] at low
    rw [tracked] at stored ⊢
    rw [lastTxOf_append_inert agreed tr es _ inert]
    exact retry.history.finLast at_ earlier low stored
  · intro active
    rw [tracked] at active
    obtain ⟨j, limit, armed⟩ := retry.armed active
    exact ⟨j, limit, armed.frame_inert tracked (by rw [una]) mss fin inert unconfirmed⟩

/-- `RowRetry.of_inert_snd` for a step that may queue a FIN (CLOSE). -/
theorem RowRetry.of_inert_snd_fin {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)}
    {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (retry : RowRetry lwE row (init ++ [inc]))
    (tracked : row'.flight = row.flight)
    (una : row'.send.una = row.send.una) (max : row'.send.max = row.send.max)
    (fin : ∀ at_ : U64, row'.incarnation.send.fin = .Sent at_ →
      row.incarnation.send.fin = .Sent at_)
    (mss : row'.agreed.send_mss = row.agreed.send_mss)
    (state : HasFourTuple row'.state → HasFourTuple row.state)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (snd : sndState inc'.agreed (proj (entries inc'.log)) =
      sndState inc.agreed (proj (entries inc.log)))
    (inert : Inert es)
    (unconfirmed : ∀ e ∈ es, ∀ t n, e ≠ .wire (.pathMtuConfirmed t n)) :
    RowRetry lwE row' (init ++ [inc']) := by
  refine RowRetry.snoc fun four => ?_
  have old := retry.last (state four)
  have out : ∀ pos : Nat, row'.send.una.val ≤ pos → pos < row'.send.max.val →
      TcpProtoSpec.outstanding (sndState inc.agreed (proj (entries inc.log ++ es)))
        (UInt32.ofNat pos) = true := by
    intro pos low high
    rw [← log, ← agreed, snd]
    rw [una] at low
    rw [max] at high
    exact old.history.outstanding pos low high
  rw [agreed, log]
  exact old.inert_fin tracked una max fin mss out inert unconfirmed

/-- `RowPathRetry.inert` for a table with no retry armed: the MSS may change. -/
theorem RowPathRetry.inert_idle {B E : Type}
    {eR' : core.convert.AsRef E (Slice assemble.Run)} {eM' : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR' eM'} {before after : conn.Conn B E}
    {agreed : Agreed} {tr es : List (Entry Msg)}
    (retry : RowPathRetry law before agreed tr)
    (tracked : after.flight = before.flight)
    (una : after.send.una = before.send.una) (max : after.send.max = before.send.max)
    (fin : after.incarnation.send.fin = before.incarnation.send.fin)
    (idle : before.flight.retry_end = 0#u64)
    (outstanding : ∀ pos : Nat, after.send.una.val ≤ pos → pos < after.send.max.val →
      TcpProtoSpec.outstanding (sndState agreed (proj (tr ++ es))) (UInt32.ofNat pos) = true)
    (inert : Inert es) :
    RowPathRetry law after agreed (tr ++ es) := by
  refine ⟨⟨outstanding, ?_, ?_⟩, by rw [tracked]; exact retry.marked,
    fun active => by rw [tracked] at active; exact (active idle).elim,
    by rw [tracked, max]; exact retry.pending⟩
  · intro i pos indexed fromUna
    rw [tracked] at indexed ⊢
    rw [una] at fromUna
    intro group low high
    rw [lastTxOf_append_inert agreed tr es _ inert]
    exact retry.history.dataLast i pos indexed fromUna low high
  · intro at_ sent low stored
    rw [fin] at sent
    rw [una] at low
    rw [tracked] at stored ⊢
    rw [lastTxOf_append_inert agreed tr es _ inert]
    exact retry.history.finLast at_ sent low stored

/-- `RowRetry.of_inert_snd` for a step that may lower the MSS when no retry is
armed (a path-MTU reduction that arms none). -/
theorem RowRetry.of_inert_snd_mss {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)}
    {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (retry : RowRetry lwE row (init ++ [inc]))
    (tracked : row'.flight = row.flight)
    (una : row'.send.una = row.send.una) (max : row'.send.max = row.send.max)
    (fin : row'.incarnation.send.fin = row.incarnation.send.fin)
    (mss : row'.agreed.send_mss = row.agreed.send_mss ∨ row.flight.retry_end = 0#u64)
    (state : HasFourTuple row'.state → HasFourTuple row.state)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (snd : sndState inc'.agreed (proj (entries inc'.log)) =
      sndState inc.agreed (proj (entries inc.log)))
    (inert : Inert es)
    (unconfirmed : ∀ e ∈ es, ∀ t n, e ≠ .wire (.pathMtuConfirmed t n)) :
    RowRetry lwE row' (init ++ [inc']) := by
  rcases mss with same | idle
  · exact retry.of_inert_snd tracked una max fin same state agreed log snd inert unconfirmed
  · refine RowRetry.snoc fun four => ?_
    have old := retry.last (state four)
    have out : ∀ pos : Nat, row'.send.una.val ≤ pos → pos < row'.send.max.val →
        TcpProtoSpec.outstanding (sndState inc.agreed (proj (entries inc.log ++ es)))
          (UInt32.ofNat pos) = true := by
      intro pos low high
      rw [← log, ← agreed, snd]
      rw [una] at low
      rw [max] at high
      exact old.history.outstanding pos low high
    rw [agreed, log]
    exact old.inert_idle tracked una max fin idle out inert

/-- Every position from SND.UNA to SND.MAX of a row is outstanding in the log
the row matches. -/
theorem outstanding_of_matched {Bi : Type}
    {bR : core.convert.AsRef Bi (Slice U8)} {bM : core.convert.AsMut Bi (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM} {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bi Rn} {inc : Inc Msg}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc) (four : HasFourTuple row.state)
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
    (wf : RowSlotWfWith laws config (RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc ∧ P) row) :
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
    (wf : RowSlotWf deviceMtu laws config (init ++ [inc]).getLast? l nm row) :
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

/-- The frame of `RowRetry` for a step that keeps the flight table, the send
record, the agreed options and the state, against the same record. -/
theorem RowRetry.of_send {row row' : conn.Conn Bf Rn} {L : List (Inc Msg)}
    (retry : RowRetry lwE row L) (tracked : row'.flight = row.flight)
    (send : row'.send = row.send) (agreed : row'.agreed = row.agreed)
    (state : row'.state = row.state) : RowRetry lwE row' L :=
  retry.of_kept tracked (congrArg (·.una) send) (congrArg (·.max) send)
    (congrArg (·.fin) send) (congrArg (·.send_mss) agreed)
    (fun four => by rwa [state] at four)

/-- The frame of `RowRetry` for a step that keeps the flight table, the send
record, the agreed options and the state, while the last log grows by
entries outside the protocol log. -/
theorem RowRetry.of_send_silent {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)}
    {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (retry : RowRetry lwE row (init ++ [inc])) (tracked : row'.flight = row.flight)
    (send : row'.send = row.send) (agreed : row'.agreed = row.agreed)
    (state : row'.state = row.state)
    (agreedInc : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (silent : ∀ e ∈ es, e.event? = none) :
    RowRetry lwE row' (init ++ [inc']) :=
  retry.of_silent tracked (congrArg (·.una) send) (congrArg (·.max) send)
    (congrArg (·.fin) send) (congrArg (·.send_mss) agreed)
    (fun four => by rwa [state] at four) agreedInc log silent

end TcpLayerPathRetry
