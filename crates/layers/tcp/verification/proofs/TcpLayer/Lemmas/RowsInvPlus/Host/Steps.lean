import TcpLayer.Effect.Conn.MatchesName
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-! # The log steps of a host call, named from the run

A host call puts events in TCP's log. The functions here say which, from what the call is, its
answer, the time `t` of the host's clock at the call, and, where the code reads it, the row the call
names. `CallSteps` is the obligation of a call with its steps named so. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open fictionet_interface_streams.tcp (TcpError TcpName TcpSetting)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlus

/-- The RFC's word for a refusal that the host answers with `te`. -/
def refusalOf : TcpError → Option CallError
  | .ConnectionDoesNotExist => some .connectionDoesNotExist
  | .ConnectionClosing => some .connectionClosing
  | .ConnectionAlreadyExists => some .connectionAlreadyExists
  | .ConnectionIllegal => some .connectionIllegal
  | .RemoteSocketUnspecified => some .remoteSocketUnspecified
  | .InvalidRemote => some .invalidRemote
  | .InsufficientResources => some .insufficientResources
  | .ConnectionReset => some .connectionReset
  | .ConnectionRefused => some .connectionRefused
  | .ConnectionTimedOut => some .connectionTimedOut
  | _ => none

theorem refusalOf_of_matches {te : TcpError} {why : CallError} (is : tcpErrorMatches te why) :
    refusalOf te = some why := by
  cases te <;> cases why <;> first | rfl | exact is.elim

/-- A call the host refuses by itself, outside every connection's record. -/
def refusedSteps (t : Nat) (q : HostQ) (te : TcpError) : List (CallsEv Msg) :=
  (refusalOf te).toList.map (.hostRefused t (tcpReading.above [] (.call q)))

theorem refusedSteps_of {t : Nat} {q : HostQ} {te : TcpError} {why : CallError}
    (is : tcpErrorMatches te why) :
    refusedSteps t q te = [.hostRefused t (tcpReading.above [] (.call q)) why] := by
  simp only [refusedSteps, refusalOf_of_matches is]
  rfl

/-- One entry in the record of the connection `nm`. -/
def onRecord (nm : TcpName) (e : Entry Msg) : CallsEv Msg :=
  .host (.conn (tcpNameId nm) ⟨none, none, .entry e⟩)

/-- A call that the connection `nm` refuses: its record keeps the call and the reason. -/
def recordRefused (t : Nat) (nm : TcpName) (call : UserCall) (te : TcpError) : List (CallsEv Msg) :=
  (refusalOf te).toList.map fun why => onRecord nm (.refused t call why)

theorem recordRefused_of {t : Nat} {nm : TcpName} {call : UserCall} {te : TcpError} {why : CallError}
    (is : tcpErrorMatches te why) :
    recordRefused t nm call te = [onRecord nm (.refused t call why)] := by
  simp only [recordRefused, refusalOf_of_matches is]
  rfl

/-- STATUS: the answer says whether a connection had the name. -/
def statusSteps (nm : TcpName) (data : Slice U8) (t : Nat) (x : HostA) : List (CallsEv Msg) :=
  match x.1 with
  | .Status _ => [onRecord nm (.user t .status)]
  | .Refused te => refusedSteps t (.Status nm, data) te
  | _ => []

/-- The call of RFC 9293 that sets what `ask` asks for; none for a setting of this host alone. -/
def settingCall : UserAsk → Option UserCall
  | .setNagle on => some (.setNagle on)
  | .setCubic on => some (.setCubic on)
  | .setTimestampOffer on => some (.setTimestampOffer on)
  | .setEcnOffer on => some (.setEcnOffer on)
  | .setAckDelay ms => some (.setAckDelay ms)
  | .setR2 r2 => some (.setR2 r2)
  | .setUserTimeout ms => some (.setUserTimeout ms)
  | .setFinTimeout ms => some (.setFinTimeout ms)
  | .setKeepAlive on ms => some (.setKeepAlive on ms)
  | .setReports on => some (.setReports on)
  | .setDiffserv v => some (.setDiffserv v)
  | .setTtl v => some (.setTtl v)
  | .setChallengeLimit n => some (.setChallengeLimit n)
  | .setChallengeInterval ms => some (.setChallengeInterval ms)
  | _ => none

theorem settingCall_toAsk {uc : UserCall} (is : uc.isSetting = true) : settingCall uc.toAsk = some uc := by
  cases uc <;> first | rfl | cases is

/-- A setting: taken, it is an entry of the record, or a setting of this host alone, as the setting
says. -/
def setSteps (nm : TcpName) (setting : TcpSetting) (data : Slice U8) (t : Nat) (x : HostA) :
    List (CallsEv Msg) :=
  match x.1 with
  | .Taken =>
    match settingCall (tcpSettingAsk setting) with
    | some call => [onRecord nm (.user t call)]
    | none => [.localSetting t (tcpNameId nm)]
  | .Refused te => refusedSteps t (.Set nm setting, data) te
  | _ => []

/-- The first entry of the connection `nm`, which the OPEN `call` made. -/
def opened (nm : TcpName) (how : Opens) (call : UserCall) (t : Nat) : CallsEv Msg :=
  .host (.conn (tcpNameId nm) ⟨none, some how, .entry (.user t call)⟩)

def openedPassive (nm : TcpName) (port : U16) (bound : fictionet_interface_streams.tcp.TcpBound)
    (t : Nat) : CallsEv Msg :=
  opened nm (.passive ⟨tcpBoundAddr bound, UInt16.ofNat port.val, none⟩)
    (.openPassive (tcpBoundAddr bound)) t

def openedActive (nm : TcpName) (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16) (t : Nat) : CallsEv Msg :=
  opened nm (.active (UInt16.ofNat lp.val) ⟨tcpToAddr ra, UInt16.ofNat rp.val⟩)
    (.openActive (some (tcpToAddr la)) false none) t

variable {M Bf Rn Rw Ow : Type}

/-- The row `i` as the host reads it; none past the end of the table. -/
def rowAt (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (i : Usize) :
    Option (conn.Conn Bf Rn) :=
  match (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i).match with
  | .ok found => found
  | _ => none

theorem rowAt_of_read {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {i : Usize}
    {found : Option (conn.Conn Bf Rn)}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok found) :
    rowAt mem s i = found := by
  simp only [rowAt, read, Result.match.ok]

/-- The row that the program names: the one with the name's generation that the program has not
released (`Conn::matches_name`). -/
def namedRow (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (nm : TcpName) :
    Option (conn.Conn Bf Rn) :=
  (rowAt mem s nm.row).filter fun row => decide (TcpEffect.ownsName row nm.generation)

/-- The row the program names, if it is not CLOSED. -/
def liveRow (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (nm : TcpName) :
    Option (conn.Conn Bf Rn) :=
  (namedRow mem s nm).filter fun row => match row.state with
    | .Closed => false
    | _ => true

/-- The row the program names, if an OPEN gave it its generation: a table starts at generation 0. -/
def openedRow (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (nm : TcpName) :
    Option (conn.Conn Bf Rn) :=
  (namedRow mem s nm).filter fun row => decide (row.generation ≠ 0#u64)

section Rows

variable {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {nm : TcpName}
  {row : conn.Conn Bf Rn}

theorem namedRow_none
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok none) :
    namedRow mem s nm = none := by
  simp only [namedRow, rowAt_of_read read, Option.filter_none]

variable (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
include read

theorem namedRow_stale (stale : ¬ TcpEffect.ownsName row nm.generation) : namedRow mem s nm = none := by
  simp only [namedRow, rowAt_of_read read, Option.filter_some, stale, decide_false, Bool.false_eq_true,
    ↓reduceIte]

theorem namedRow_owned (owned : TcpEffect.ownsName row nm.generation) : namedRow mem s nm = some row := by
  rw [namedRow, rowAt_of_read read, Option.filter_some, ite_eq_left (decide_eq_true owned)]

theorem liveRow_closed (closed : row.state = .Closed) : liveRow mem s nm = none := by
  by_cases owned : TcpEffect.ownsName row nm.generation
  · simp only [liveRow, namedRow_owned read owned, Option.filter_some, closed, Bool.false_eq_true, ↓reduceIte]
  · rw [liveRow, namedRow_stale read owned, Option.filter_none]

theorem liveRow_stale (stale : ¬ TcpEffect.ownsName row nm.generation) : liveRow mem s nm = none := by
  rw [liveRow, namedRow_stale read stale, Option.filter_none]

theorem liveRow_live (owned : TcpEffect.ownsName row nm.generation) (live : row.state ≠ .Closed) :
    liveRow mem s nm = some row := by
  rw [liveRow, namedRow_owned read owned, Option.filter_some, ite_eq_left]
  cases is : row.state <;> first | rfl | exact (live is).elim

theorem openedRow_opened (owned : TcpEffect.ownsName row nm.generation) (numbered : row.generation ≠ 0#u64) :
    openedRow mem s nm = some row := by
  simp only [openedRow, namedRow_owned read owned, Option.filter_some, ne_eq, numbered, not_false_eq_true,
    decide_true, ↓reduceIte]

theorem openedRow_fresh (fresh : row.generation = 0#u64) : openedRow mem s nm = none := by
  by_cases owned : TcpEffect.ownsName row nm.generation
  · simp only [openedRow, namedRow_owned read owned, Option.filter_some, ne_eq, fresh, not_true_eq_false,
      decide_false, Bool.false_eq_true, ↓reduceIte]
  · simp only [openedRow, namedRow_stale read owned, Option.filter_none]

end Rows

/-- An OPEN takes a row that still owes the reset of its last connection: the host queues that reset
first. The row's `reset` before the call says whether it does. -/
def resetSteps (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (t : Nat) :
    List (CallsEv Msg) :=
  match rowAt mem s at_ with
  | none => []
  | some row =>
    match row.reset with
    | .None => []
    | .Owed .. => [.flushAbort t (slotRecordId at_ row)]

/-- A passive OPEN: the answer carries the name of the new connection, or the refusal. -/
def openPassiveSteps (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (port : U16) (bound : fictionet_interface_streams.tcp.TcpBound) (data : Slice U8) (t : Nat)
    (x : HostA) : List (CallsEv Msg) :=
  match x.1 with
  | .Named nm => resetSteps mem s at_ t ++ [openedPassive nm port bound t]
  | .Refused te => refusedSteps t (.OpenPassive at_ port bound, data) te
  | _ => []

/-- The reset of the place `i`, if it leaves before the SYN of an active OPEN of `ends` in the place `at_`. -/
def resetFirstSteps (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (ends : conn.Ends)
    (t : Nat) (i : Usize) : List (CallsEv Msg) :=
  match (Tcp.reset_first mem s.rows i at_ ends).match with
  | .ok true => resetSteps mem s i t
  | _ => []

/-- An active OPEN queues the resets that leave before its SYN: that of its own row, and those of other closed rows
between the same two sockets. -/
def resetsFirstSteps (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (ends : conn.Ends)
    (t : Nat) : List (CallsEv Msg) :=
  match (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows).match with
  | .ok count => (List.range count.val).flatMap fun i => resetFirstSteps mem s at_ ends t ⟨BitVec.ofNat _ i⟩
  | _ => []

/-- Each of them is the reset of an ABORT, put into the queue at the time of the call. -/
theorem flushAbort_of_mem_resetsFirst {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {ends : conn.Ends} {t : Nat} {e : CallsEv Msg} (there : e ∈ resetsFirstSteps mem s at_ ends t) :
    ∃ n, e = .flushAbort t n := by
  unfold resetsFirstSteps at there
  split at there
  · obtain ⟨_, -, there⟩ := List.mem_flatMap.mp there
    unfold resetFirstSteps resetSteps at there
    grind
  · cases there

/-- An active OPEN: the answer carries the name of the new connection, or the refusal. -/
def openActiveSteps (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (la : fictionet_core.addresses.Address) (lp : U16) (ra : fictionet_core.addresses.Address)
    (rp : U16) (data : Slice U8) (t : Nat) (x : HostA) : List (CallsEv Msg) :=
  match x.1 with
  | .Named nm =>
    (match (network_of la ra).match with
      | .ok (some net) => resetsFirstSteps mem s at_ ⟨net, lp, rp⟩ t
      | _ => []) ++ [openedActive nm la lp ra rp t]
  | .Refused te => refusedSteps t (.OpenActive at_ la lp ra rp, data) te
  | _ => []

/-- SEND: a refusal is on the record of the connection as long as it is not CLOSED. -/
def sendSteps (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (nm : TcpName) (count : Usize)
    (urgent : Bool) (data : Slice U8) (t : Nat) (x : HostA) : List (CallsEv Msg) :=
  let call : UserCall := .send (tcpOcts data.val) urgent false
  match x.1 with
  | .Taken => [onRecord nm (.user t call)]
  | .Refused te =>
    match liveRow mem s nm with
    | some _ => recordRefused t nm call te
    | none => refusedSteps t (.SendWritten nm count urgent, data) te
  | _ => []

/-- RECEIVE: the octets given are the first `n` of those the caller reads in place. A refusal is on the
record of the connection as long as a row holds the name, CLOSED or not. -/
def receiveSteps (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (nm : TcpName) (q : HostQ)
    (t : Nat) (x : HostA) : List (CallsEv Msg) :=
  match x.1 with
  | .Received n => [onRecord nm (.user t (.receive (tcpOcts (x.2.take n.val))))]
  | .Refused te =>
    match openedRow mem s nm with
    | some _ => recordRefused t nm (.receive []) te
    | none => refusedSteps t q te
  | _ => []

theorem receiveSteps_refused {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {nm : TcpName}
    {row : conn.Conn Bf Rn} {q : HostQ} {t : Nat} {te : TcpError} {why : CallError} {out : List U8}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (owned : TcpEffect.ownsName row nm.generation) (numbered : row.generation ≠ 0#u64)
    (is : tcpErrorMatches te why) :
    receiveSteps mem s nm q t (.Refused te, out) = [onRecord nm (.refused t (.receive []) why)] := by
  simp only [receiveSteps, openedRow_opened read owned numbered, recordRefused_of is]

/-- CLOSE or RELEASE of this row starts a close: no close came before it (`Conn::close`). -/
def startsClose (row : conn.Conn Bf Rn) : Bool :=
  match row.send.fin, row.state with
  | .None, .Listen | .None, .SynSent | .None, .SynReceived | .None, .Established | .None, .CloseWait => true
  | _, _ => false

/-- What more a close that starts puts in the log. In LISTEN and SYN-SENT the connection ends at once,
and octets that wait in SYN-SENT are reported as lost. -/
def closedAtOnce (nm : TcpName) (row : conn.Conn Bf Rn) (t : Nat) : List (CallsEv Msg) :=
  match row.state with
  | .Listen => [onRecord nm (.wire (.closed t .userClose))]
  | .SynSent => onRecord nm (.wire (.closed t .userClose)) ::
      if 0 < row.send_buffer.len.val then [.queueReport (tcpNameId nm) t .closing] else []
  | _ => []

/-- CLOSE. -/
def closeSteps (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (nm : TcpName) (data : Slice U8)
    (t : Nat) (x : HostA) : List (CallsEv Msg) :=
  match x.1 with
  | .Taken => onRecord nm (.user t .close) :: ((namedRow mem s nm).map (closedAtOnce nm · t)).getD []
  | .Refused te => refusedSteps t (.Close nm, data) te
  | _ => []

/-- The host's clock moved to `t`, which is no step of a connection. -/
def movedClock (s : Tcp M Bf Rn Rw Ow) (t : Nat) : List (CallsEv Msg) :=
  if s.clock.val < t then [.clockTick t] else []

/-- The event of `step_clock`, by the clock it answers. -/
theorem movedClock_effNow (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    movedClock s (TcpLayerStepClock.effNow s now).val =
      if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else [] := by
  unfold movedClock TcpLayerStepClock.effNow
  split
  · rename_i later; exact ite_eq_left later
  · exact ite_eq_right (Nat.lt_irrefl _)

/-- RELEASE. A connection that it ends at once has the move of the clock as a step of its own. -/
def releaseSteps (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (nm : TcpName) (data : Slice U8)
    (t : Nat) (x : HostA) : List (CallsEv Msg) :=
  match x.1 with
  | .Taken =>
    match namedRow mem s nm with
    | none => []
    | some row =>
      let released := .release t (tcpNameId nm) (startsClose row)
      if startsClose row then
        match row.state with
        | .Listen | .SynSent => movedClock s t ++ released :: closedAtOnce nm row t
        | _ => [released]
      else [released]
  | .Refused te => refusedSteps t (.Release nm, data) te
  | _ => []

/-- A pull hands up one report. With none to give, it clears the mark that some row has one
(`reports_owed`), which moves the clock and is no step of a connection; without the mark it moves the clock alone, and
only while a segment is put off. -/
def pullSteps (s : Tcp M Bf Rn Rw Ow) (t : Nat) : fictionet_core.layer.Pulled Ab → List (CallsEv Msg)
  | .Up (.Report report) => [.pullReport t (tcpNameId report.name) (tcpReportOf report.report)]
  | .Nothing => if s.reports_owed then [.clockTick t] else if s.deferred_mask = 0#u8 then [] else movedClock s t
  | _ => []

section Closes

variable {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {nm : TcpName}
  {row : conn.Conn Bf Rn} {data : Slice U8} {t : Nat} {out : List U8}

theorem slotRecordId_owned (owned : TcpEffect.ownsName row nm.generation) :
    slotRecordId nm.row row = tcpNameId nm := by
  unfold slotRecordId
  rw [owned.1]

variable (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
  (owned : TcpEffect.ownsName row nm.generation)
include read owned

theorem closeSteps_taken :
    closeSteps mem s nm data t (.Taken, out) = onRecord nm (.user t .close) :: closedAtOnce nm row t := by
  simp only [closeSteps, namedRow_owned read owned, Option.map_some, Option.getD_some]

/-- A RELEASE of a connection that is closing already is the release alone. -/
theorem releaseSteps_closing (closing : startsClose row = false) :
    releaseSteps mem s nm data t (.Taken, out) = [.release t (tcpNameId nm) false] := by
  simp only [releaseSteps, namedRow_owned read owned, closing, Bool.false_eq_true, ↓reduceIte]

theorem releaseSteps_open (empty : row.send.fin = .None)
    (is : row.state = .SynReceived ∨ row.state = .Established ∨ row.state = .CloseWait) :
    releaseSteps mem s nm data t (.Taken, out) = [.release t (tcpNameId nm) true] := by
  rcases is with is | is | is <;>
    simp only [releaseSteps, namedRow_owned read owned, startsClose, empty, is, ↓reduceIte]

theorem releaseSteps_early (empty : row.send.fin = .None) (is : row.state = .Listen ∨ row.state = .SynSent) :
    releaseSteps mem s nm data t (.Taken, out) =
      movedClock s t ++ .release t (tcpNameId nm) true :: closedAtOnce nm row t := by
  rcases is with is | is <;>
    simp only [releaseSteps, namedRow_owned read owned, startsClose, empty, is, ↓reduceIte]

end Closes

/-- The obligation of the call `q` over the carried relation, with its log steps `steps` at the time
of the call and its answer. -/
def CallSteps (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64) (q : HostQ)
    (steps : Nat → HostA → List (CallsEv Msg)) : Prop :=
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let t := r.clock l now
  ∃ x s', (tcpHostApi mem).call s now q = ok (x, s') ∧
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ steps t x)
      (h ++ [.above (.call q), .up (.answer x)]) ∧
    r.At t (steps t x) ∧ OnTime r l (steps t x) t t

variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {q : HostQ}
  {steps : Nat → HostA → List (CallsEv Msg)}

theorem CallSteps.intro {x : HostA} {after : Tcp M Bf Rn Rw Ow} {es : List (CallsEv Msg)}
    (run : (tcpHostApi mem).call s now q = ok (x, after))
    (named : steps ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock
      l now) x = es)
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ es)
      (h ++ [.above (.call q), .up (.answer x)]))
    (at_ : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) es)
    (onTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)) :
    CallSteps mem laws config key cookieKey deviceMtu s l h now q steps := by
  subst named
  exact ⟨x, after, run, rel, at_, onTime⟩

/-- `CallSteps` at a named witness `cs`, with the step of the records. -/
def CallStepsRecords (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (deviceMtu : U32) (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (h : List LayerEv) (now : U64) (q : HostQ) (steps : Nat → HostA → List (CallsEv Msg)) : Prop :=
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  ∃ x s' es, es = steps (r.clock l now) x ∧ (tcpHostApi mem).call s now q = ok (x, s') ∧
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es)
      (h ++ [.above (.call q), .up (.answer x)]) ∧
    r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
    RecordsStep mem laws config key cookieKey deviceMtu s cs s' (l ++ es)

theorem CallStepsRecords.toObl {cs : Nat → List (Inc Msg)}
    (named : CallStepsRecords mem laws config key cookieKey deviceMtu s cs l h now q steps) :
    CallOblRecords mem laws config key cookieKey deviceMtu s cs l h now q :=
  let ⟨x, s', es, _, rest⟩ := named
  ⟨x, s', es, rest⟩

/-- A call whose steps are named at every witness has them over the carried relation. -/
theorem callSteps_of_records (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (step : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
        (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs l → NotBeforeInv deviceMtu mem laws s cs l →
      DueInv deviceMtu mem laws s cs l →
      CallStepsRecords mem laws config key cookieKey deviceMtu s cs l h now q steps) :
    CallSteps mem laws config key cookieKey deviceMtu s l h now q steps := by
  obtain ⟨cs, reads, rows, notBefore, due, records⟩ := H.witness_records
  obtain ⟨x, s', es, named, call, rel, at_, on, recs⟩ := step cs reads rows notBefore due
  exact .intro call named.symm (.of_step rel recs records) at_ on

theorem CallSteps.toObl (done : CallSteps mem laws config key cookieKey deviceMtu s l h now q steps) :
    CallOblPlus mem laws config key cookieKey deviceMtu s l h now q :=
  let ⟨x, s', run, rest⟩ := done
  ⟨x, s', _, run, rest⟩

end TcpLayerTopRowsInvPlus
