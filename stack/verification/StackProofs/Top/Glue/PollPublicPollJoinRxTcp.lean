import StackProofs.Top.Glue.PollPublicPollJoinSince
import TcpLayer.Top.Join.ResolutionSettleMeets

/-! # TCP's lookups, with the log before kept in front

The two steps of TCP at an IPv6 lookup only add to its log. The theorems of the layer
say that some log follows; a step of the model needs to know that it goes on from the
one before. -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls
open fictionet_layer_tcp
open TcpLayerTopJoin TcpLayerTopInv TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackGlue.Poll

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
variable {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

/-- The same as the layer's own step over its base relation, which is private there. -/
private theorem grown_base {s s' : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {es}
    {h : List LayerEvSettle} {hBase xs : List LayerEv}
    (before : Kept (openResolutionFormWithSettle config deviceMtu key cookieKey) tcpReadingWithSettle log h)
    (baseBefore : OpenResolutionRel mem laws config key cookieKey deviceMtu s (project log) hBase)
    (baseAfter : OpenResolutionRel mem laws config key cookieKey deviceMtu s' (project log ++ es) (hBase ++ xs)) :
    OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s'
      (log ++ es.map TcpSettleEv.base) (h ++ xs.map liftEv) := by
  refine ⟨kept_append_base before (open_resolution_kept baseBefore) (open_resolution_kept baseAfter),
    hBase ++ xs, ?_⟩
  simpa only [project_append, project_map_base] using baseAfter

theorem tcp_lookup_failed_grows {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}
    (now token : U64) (nonzero : token ≠ 0#u64)
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h) :
    ∃ next es, (tcpTakes mem).LayerInst.failed_v6 s now token = ok next ∧
      OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu next (log ++ es) (h ++ [.failed token.val]) := by
  obtain ⟨hk, hBase, baseRel⟩ := related
  obtain ⟨topInv, waits, trace, agrees, accounted⟩ := baseRel
  obtain ⟨next, names, run, kept, nextTrace, crossing, written⟩ :=
    failed_v6_keeps_open now token nonzero topInv trace agrees accounted
  have baseAfter : OpenResolutionRel mem laws config key cookieKey deviceMtu next
      (project log ++ [.resolution (.failed token.val names)]) (hBase ++ [.failed token.val]) :=
    ⟨kept, _, nextTrace, crossing, written⟩
  exact ⟨next, [.base (.resolution (.failed token.val names))], run,
    grown_base hk ⟨topInv, waits, trace, agrees, accounted⟩ baseAfter⟩

theorem tcp_lookup_waiting_grows {s selected : Tcp M Bf Rn Rw Ow} {priorLog log : List TcpSettleEv}
    {prior h : List LayerEvSettle} {now : U64} {hd} (token : U64) (nonzero : token ≠ 0#u64)
    (before : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s priorLog prior)
    (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, selected))
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu selected log h) :
    ∃ marked next es, (tcpTakes mem).LayerInst.waiting_for_v6 selected token = ok marked ∧
      (tcpTakes mem).LayerInst.deferred marked now = ok next ∧
      OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu next (log ++ es)
        (h ++ [.waiting token.val, .deferred (callTime now)]) := by
  obtain ⟨_, _, priorBase⟩ := before
  obtain ⟨hk, hBase, readyBase⟩ := related
  obtain ⟨marked, next, events, record, waitRun, deferRun, _, kept, _, _⟩ :=
    waiting_v6_extends_resolution_trace tcp_prepare_keeps token nonzero
      ⟨project priorLog, priorBase.1⟩ prepared readyBase
  have baseAfter : OpenResolutionRel mem laws config key cookieKey deviceMtu next
      (project log ++ (events ++ [.resolution (.waiting token.val record)]))
      (hBase ++ [.waiting token.val, .deferred (callTime now)]) := by
    simpa only [List.append_assoc] using kept
  exact ⟨marked, next, _, waitRun, deferRun, grown_base hk readyBase baseAfter⟩

#print axioms tcp_lookup_failed_grows
#print axioms tcp_lookup_waiting_grows

end StackGlue.Poll
