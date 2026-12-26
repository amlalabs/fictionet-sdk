import TcpLayer.Lemmas.Queue.PrepareLesson
import TcpLayer.Top.Join.ResolutionPrepare
import TcpLayer.Top.Wake.TextRows
import TcpLayer.Top.Wake.TextTimed

/-! # `prepare` keeps the time from which text waits

Each write of `prepare` to a row keeps it (`rest_steps`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLate

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h h' : List LayerEvSettle} {now : U64} {nm since : Nat}

/-- `prepare`, whatever it answers. -/
private theorem prepare_rows (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {answer : Option (fictionet_core.layer.Header Rd)}
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (answer, s')) : RowsRel mem (fun _ => Resting) s s' :=
  rows_resting rel ((rest_steps laws).prepare (laws := laws) (.of_rows (fun _ => .refl) rfl) run)

theorem TextSince.of_prepare (from_ : TextSince mem s nm since)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {answer : Option (fictionet_core.layer.Header Rd)}
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (answer, s'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h')
    (waited : WaitedOn config key cookieKey deviceMtu l es nm) : TextSince mem s' nm since :=
  from_.of_resting rel' waited (prepare_rows rel run)

theorem TextTimed.of_prepare (timed : TextTimed mem s) (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {answer : Option (fictionet_core.layer.Header Rd)}
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (answer, s'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') : TextTimed mem s' :=
  timed.of_resting rel rel' (congrArg Prod.snd (TcpEffect.PathLesson.prepare_keeps_aside mem run)) (prepare_rows rel run)

end TcpTop
