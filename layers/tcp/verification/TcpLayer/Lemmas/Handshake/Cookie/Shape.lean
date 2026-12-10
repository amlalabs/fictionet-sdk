import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Handshake.Cookie.OpensOk

/-!
# The shape of a cookie open in the calls log and the record's log

RFC 4987 §3.6: a record in LISTEN that takes a confirming <ACK> logs the
rebuilt <SYN> `r`, the rebuilt <SYN,ACK> `s` and the <ACK> `y`, in one take
(`HostForm.CookieOpensOk`). These names are shared by the parts of the seated
step:

* `rebuiltRxEv`, `rebuiltTxEv`: the two rebuilt events as calls-log events;
  the <ACK> is the ordinary `procEv`.
* `openEvs`: the three, in order. `toHostLog` reads them as
  `TcpLayerCookieOpens.openEvents`.
* `openInc`: the record's connection log after the three entries and the
  <ACK>'s reaction entries `es`: the listener's log `inc` with the rebuilt
  pair and then `.received y ym :: es` appended.
-/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup

set_option autoImplicit false

namespace TcpLayerCookieShape

open TcpLayerTopInv

/-- The rebuilt <SYN> of record `nm` on pair `p`, as a calls-log event. -/
def rebuiltRxEv (nm : Nat) (p : Pair Address) (r : Rx) (rm : RecvMore) : CallsEv Msg :=
  .host (.conn nm ⟨some p, none, .rebuilt (.received r rm)⟩)

/-- The rebuilt <SYN,ACK> of record `nm` on pair `p`, as a calls-log event. -/
def rebuiltTxEv (nm : Nat) (p : Pair Address) (s : Tx) (sm : SendMore) : CallsEv Msg :=
  .host (.conn nm ⟨some p, none, .rebuilt (.sent s sm)⟩)

/-- The three events of a cookie open: rebuilt <SYN>, rebuilt <SYN,ACK>, the <ACK>. -/
def openEvs (nm : Nat) (p : Pair Address) (r : Rx) (rm : RecvMore) (s : Tx) (sm : SendMore)
    (y : Rx) (ym : RecvMore) : List (CallsEv Msg) :=
  [rebuiltRxEv nm p r rm, rebuiltTxEv nm p s sm, TcpLayerTopDataGeneralProcEvs.procEv nm p y ym]

theorem toHostLog_openEvs (nm : Nat) (p : Pair Address) (r : Rx) (rm : RecvMore) (s : Tx)
    (sm : SendMore) (y : Rx) (ym : RecvMore) :
    toHostLog (openEvs nm p r rm s sm y ym) = TcpLayerCookieOpens.openEvents nm p r rm s sm y ym :=
  rfl

/-- The record's connection log after a cookie open: the listener's log `inc`
on pair `p` with agreement `a`, then the rebuilt <SYN>, the rebuilt <SYN,ACK>,
the <ACK> and its reaction entries `es`. -/
def openInc (inc : Inc Msg) (p : Pair Address) (a : Agreed) (r : Rx) (rm : RecvMore) (s : Tx)
    (sm : SendMore) (y : Rx) (ym : RecvMore) (es : List (Entry Msg)) : Inc Msg :=
  { inc with
    pair := p
    agreed := a
    own := inc.own ++ [.rebuilt (.received r rm), .rebuilt (.sent s sm)] ++
      (Entry.received y ym :: es).map .entry }

end TcpLayerCookieShape
