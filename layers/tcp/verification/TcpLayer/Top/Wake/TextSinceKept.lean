import TcpLayer.Top.Wake.TextWaited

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

/-- `prepare`, whatever it answers. -/
theorem TextSince.of_prepare (from_ : TextSince mem s nm since)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {answer : Option (fictionet_core.layer.Header Rd)}
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (answer, s'))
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
