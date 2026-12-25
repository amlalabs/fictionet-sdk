import TcpLayer.Top.Wake.TextSince

/-! # OPEN: text that waits keeps the time it waits from

NOT PROVED. `WaitedOn` says that the text of a connection waited through every entry that a call added to the log.
Each call of TCP then keeps `TextSince`. So text that waits since a poll still counts from that poll later on: a poll
is not in TCP's log. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo TcpLayerRtoWhole TcpLayerEcnEcho

set_option warningAsError false -- WIP
set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h h' : List LayerEvSettle} {now : U64} {nm since : Nat}

/-- The connection `nm` is open after the log `l ++ es`, and its text waited after `l` and after every entry since. -/
def WaitedOn (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (deviceMtu : U32) (l es : List TcpSettleEv) (nm : Nat) : Prop :=
  ∃ cs : Nat → List (Inc Msg), HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project (l ++ es))) cs (tcpCookieTags cookieKey) ∧
    ∃ (c : Inc Msg) (before after : List (Ev Msg)),
      current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, before) ∧
      current (cs nm) (subLog nm (toHostLog (project (l ++ es)))).length = some (c, after) ∧
      ended (proj (entries after)) = false ∧
      (∃ option : List Nat → Nat, (∀ v vs, option (v :: vs) = v) ∧
        TookScale option c.agreed (proj (entries after))) ∧
      StoodFrom (TextWaits c.agreed) (entries after) (entries before).length

/-- `prepare`, whatever it answers. -/
theorem TextSince.of_prepare (from_ : TextSince mem s nm since)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {answer : Option (fictionet_core.layer.Header Rd)}
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (answer, s'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h')
    (waited : WaitedOn config key cookieKey deviceMtu l es nm) : TextSince mem s' nm since := sorry

/-- `emit`, which writes the segment that `prepare` chose at the same time. -/
theorem TextSince.of_emit {s₀ : Tcp M Bf Rn Rw Ow} {chose : List TcpSettleEv} (from_ : TextSince mem s nm since)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s₀ l h)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (prep : (tcpTakes mem).LayerInst.prepare s₀ now = ok (some hd, s))
    (prepared : TcpRel mem laws config key cookieKey deviceMtu s (l ++ chose) h) {out out' : Slice U8}
    (len : out.length = hd.len.val) (run : (tcpTakes mem).LayerInst.emit s now out = ok (s', out'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ chose ++ es) h')
    (waited : WaitedOn config key cookieKey deviceMtu (l ++ chose) es nm) : TextSince mem s' nm since := sorry

/-- `unsent`, by which the layer below refuses the segment that `prepare` chose at the same time. -/
theorem TextSince.of_unsent {s₀ : Tcp M Bf Rn Rw Ow} {chose : List TcpSettleEv} (from_ : TextSince mem s nm since)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s₀ l h)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (prep : (tcpTakes mem).LayerInst.prepare s₀ now = ok (some hd, s))
    (prepared : TcpRel mem laws config key cookieKey deviceMtu s (l ++ chose) h)
    {why : fictionet_interface_datagrams.SendRefusal} (run : (tcpTakes mem).LayerInst.unsent s now why = ok s')
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ chose ++ es) h')
    (waited : WaitedOn config key cookieKey deviceMtu (l ++ chose) es nm) : TextSince mem s' nm since := sorry

/-- `deferred`, by which the layer below puts the segment off. -/
theorem TextSince.of_deferred (from_ : TextSince mem s nm since)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (run : (tcpTakes mem).LayerInst.deferred s now = ok s')
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h')
    (waited : WaitedOn config key cookieKey deviceMtu l es nm) : TextSince mem s' nm since := sorry

/-- `arrive`, for whatever comes from below. -/
theorem TextSince.of_arrive (from_ : TextSince mem s nm since)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {b} {answer}
    (run : (tcpTakes mem).arrive s now b = ok (answer, s'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h')
    (waited : WaitedOn config key cookieKey deviceMtu l es nm) : TextSince mem s' nm since := sorry

/-- A call of the application. -/
theorem TextSince.of_host_call (from_ : TextSince mem s nm since)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {q : TcpSettleCall} {a : TcpSettleAnswer}
    (admitted : (tcpHostApiWithSettleOn mem deviceMtu).admits s q)
    (run : (tcpHostApiWithSettleOn mem deviceMtu).call s now q = ok (a, s'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h')
    (waited : WaitedOn config key cookieKey deviceMtu l es nm) : TextSince mem s' nm since := sorry

end TcpTop
