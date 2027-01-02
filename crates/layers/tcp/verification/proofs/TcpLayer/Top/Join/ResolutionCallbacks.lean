import TcpLayer.Lemmas.Start.ResolutionWaiters
import TcpLayer.Lemmas.Start.KeyedStart
import TcpLayer.Top.Join.NamesStart
import TcpLayer.Top.Join.ResolutionTrace
import TcpLayer.Top.Join.TooBigFrame
import TcpLayer.Inv.OrphansShut

/-! The constructor and local notifications for the open TCP join. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

theorem OpenResolutionRel.start {s : Tcp M Bf Rn Rw Ow}
    (initial : TcpTopInvPlus mem laws config key cookieKey deviceMtu s [] [])
    (untagged : TcpLayerTop.RowsUntagged mem s.rows) :
    OpenResolutionRel mem laws config key cookieKey deviceMtu s [] [] :=
  ⟨initial, .start fun i row ⟨_, _, _, read⟩ => (untagged i row read).2,
    _, ResolutionTrace.empty, rfl, WaitersAccounted.empty fun i row ⟨_, _, _, read⟩ =>
      (untagged i row read).1, .nil, List.forall_mem_nil _, fun _ _ _ named => (nomatch named), .start initial⟩

variable {settled : Nat → Nat → Prop}

theorem OpenResolutionRelOf.with_too_big {s : Tcp M Bf Rn Rw Ow}
    {log : List (CallsEv Msg)} {h : List LayerEv}
    (related : OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled s log h)
    (next : Option fictionet_interface_datagrams.TooBig) :
    OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled { s with too_big := next } log h := by
  obtain ⟨base, named, waits, trace, agrees, accounted, held, lost, skips, leads⟩ := related
  exact ⟨base.with_too_big next, { named with }, waits, trace, agrees,
    WaitersAccounted.of_same_rows rfl accounted, held.of_same_log (.of_rows rfl) (.of_rows rfl), lost, skips,
    { leads with known := { leads.known with } }⟩

theorem tcp_resolution_failed {s : Tcp M Bf Rn Rw Ow} {h : List LayerEv}
    (now : U64) (token : U128) (nonzero : token ≠ 0#u128)
    (related : ∃ log, OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled s log h)
    (lasting : Lasting settled := by exact fun _ _ _ _ still => still) :
    ∃ next, (tcpTakes mem).LayerInst.failed_v6 s now token = ok next ∧
      ∃ log, OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled next log
        (h ++ [.failed token.val]) := by
  obtain ⟨log, ready⟩ := related
  obtain ⟨next, _, run, _, after⟩ := ready.failed lasting now token nonzero
  exact ⟨next, run, _, after⟩

theorem tcp_resolution_waiting
    (prepareKeeps : ∀ {s log crossed} (now : U64),
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s log crossed →
      ∃ out next events, (tcpTakes mem).LayerInst.prepare s now = ok (out, next) ∧
        TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ events) crossed)
    {s offered : Tcp M Bf Rn Rw Ow} {prior h : List LayerEv} {now : U64}
    {hd : fictionet_core.layer.Header Rd} (token : U128) (nonzero : token ≠ 0#u128)
    (before : ∃ log, OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled s log prior)
    (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, offered))
    (related : ∃ log, OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled offered log h)
    (lasting : Lasting settled := by exact fun _ _ _ _ still => still) :
    ∃ marked next, (tcpTakes mem).LayerInst.waiting_for_v6 offered token = ok marked ∧
      (tcpTakes mem).LayerInst.deferred marked now = ok next ∧
      ∃ log, OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled next log
        (h ++ [.waiting token.val, .deferred (callTime now)]) := by
  obtain ⟨initialLog, initial⟩ := before
  obtain ⟨log, ready⟩ := related
  obtain ⟨marked, next, _, _, wait, defer, _, kept, _, _⟩ :=
    waiting_v6_extends_resolution_trace prepareKeeps token nonzero ⟨initialLog, initial.1⟩ prepared ready lasting
  exact ⟨marked, next, wait, defer, _, kept⟩

#print axioms OpenResolutionRel.start
#print axioms tcp_resolution_failed
#print axioms tcp_resolution_waiting

end TcpLayerTopJoin
