import TcpLayer.Lemmas.Start.ResolutionWaiters
import TcpLayer.Lemmas.Start.KeyedStart
import TcpLayer.Top.Join.ResolutionTrace
import TcpLayer.Top.Join.TooBigFrame

/-! The constructor and local notifications for the open TCP join. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

theorem RowsUntagged.on_cookie_key {s next : Tcp M Bf Rn Rw Ow}
    (untagged : TcpLayerTop.RowsUntagged mem s.rows)
    (installed : TcpLayerTopStart.InstallsCookieKey mem s next cookieKey) :
    TcpLayerTop.RowsUntagged mem next.rows := by
  cases cookieKey with
  | none =>
    change next = s at installed
    rw [installed]
    exact untagged
  | some key =>
    change Tcp.set_cookie_key mem s { seed := key } = ok next at installed
    rw [TcpEffect.set_cookie_key_eq] at installed
    obtain rfl := (Library.ok_inj installed).symm
    exact untagged

theorem OpenResolutionRel.start {s : Tcp M Bf Rn Rw Ow}
    (initial : TcpTopInvPlus mem laws config key cookieKey deviceMtu s [] [])
    (untagged : TcpLayerTop.RowsUntagged mem s.rows) :
    OpenResolutionRel mem laws config key cookieKey deviceMtu s [] [] :=
  ⟨initial, _, ResolutionTrace.empty, rfl,
    WaitersAccounted.empty (fun i row present => by
      obtain ⟨_, _, _, read⟩ := present
      exact untagged i row read)⟩

theorem OpenResolutionRel.with_too_big {s : Tcp M Bf Rn Rw Ow}
    {log : List (CallsEv Msg)} {h : List LayerEv}
    (related : OpenResolutionRel mem laws config key cookieKey deviceMtu s log h)
    (next : Option fictionet_interface_datagrams.TooBig) :
    OpenResolutionRel mem laws config key cookieKey deviceMtu { s with too_big := next } log h := by
  obtain ⟨base, waits, trace, agrees, accounted⟩ := related
  exact ⟨base.with_too_big next, waits, trace, agrees, accounted.of_same_rows rfl⟩

theorem tcp_resolution_failed {s : Tcp M Bf Rn Rw Ow} {h : List LayerEv}
    (now token : U64) (nonzero : token ≠ 0#u64)
    (related : ∃ log, OpenResolutionRel mem laws config key cookieKey deviceMtu s log h) :
    ∃ next, (tcpTakes mem).LayerInst.failed_v6 s now token = ok next ∧
      ∃ log, OpenResolutionRel mem laws config key cookieKey deviceMtu next log
        (h ++ [.failed token.val]) := by
  obtain ⟨log, base, waits, trace, agrees, accounted⟩ := related
  obtain ⟨next, _, run, kept, nextTrace, crossing, written⟩ :=
    failed_v6_keeps_open now token nonzero base trace agrees accounted
  exact ⟨next, run, _, kept, _, nextTrace, crossing, written⟩

theorem tcp_resolution_waiting
    (prepareKeeps : ∀ {s log crossed} (now : U64),
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s log crossed →
      ∃ out next events, (tcpTakes mem).LayerInst.prepare s now = ok (out, next) ∧
        TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ events) crossed)
    {s offered : Tcp M Bf Rn Rw Ow} {prior h : List LayerEv} {now : U64}
    {hd : fictionet_core.layer.Header Rd} (token : U64) (nonzero : token ≠ 0#u64)
    (before : ∃ log, OpenResolutionRel mem laws config key cookieKey deviceMtu s log prior)
    (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, offered))
    (related : ∃ log, OpenResolutionRel mem laws config key cookieKey deviceMtu offered log h) :
    ∃ marked next, (tcpTakes mem).LayerInst.waiting_for_v6 offered token = ok marked ∧
      (tcpTakes mem).LayerInst.deferred marked now = ok next ∧
      ∃ log, OpenResolutionRel mem laws config key cookieKey deviceMtu next log
        (h ++ [.waiting token.val, .deferred (callTime now)]) := by
  obtain ⟨initialLog, initial⟩ := before
  obtain ⟨log, ready⟩ := related
  obtain ⟨marked, next, _, _, wait, defer, _, kept, _, _⟩ :=
    waiting_v6_extends_resolution_trace prepareKeeps token nonzero ⟨initialLog, initial.1⟩ prepared ready
  exact ⟨marked, next, wait, defer, _, kept⟩

#print axioms OpenResolutionRel.start
#print axioms tcp_resolution_failed
#print axioms tcp_resolution_waiting

end TcpLayerTopJoin
