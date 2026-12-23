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

/-- One entry in the record of the connection `nm`. -/
def onRecord (nm : TcpName) (e : Entry Msg) : CallsEv Msg :=
  .host (.conn (tcpNameId nm) ⟨none, none, .entry e⟩)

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

/-- An active OPEN: the answer carries the name of the new connection, or the refusal. -/
def openActiveSteps (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (la : fictionet_core.addresses.Address) (lp : U16) (ra : fictionet_core.addresses.Address)
    (rp : U16) (data : Slice U8) (t : Nat) (x : HostA) : List (CallsEv Msg) :=
  match x.1 with
  | .Named nm => resetSteps mem s at_ t ++ [openedActive nm la lp ra rp t]
  | .Refused te => refusedSteps t (.OpenActive at_ la lp ra rp, data) te
  | _ => []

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

theorem CallSteps.toObl (done : CallSteps mem laws config key cookieKey deviceMtu s l h now q steps) :
    CallOblPlus mem laws config key cookieKey deviceMtu s l h now q :=
  let ⟨x, s', run, rest⟩ := done
  ⟨x, s', _, run, rest⟩

end TcpLayerTopRowsInvPlus
