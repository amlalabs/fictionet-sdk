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

theorem tcp_lookup_failed {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}
    (now token : U64) (nonzero : token ≠ 0#u64)
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h) :
    ∃ next es, (tcpTakes mem).LayerInst.failed_v6 s now token = ok next ∧
      OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu next (log ++ es) (h ++ [.failed token.val]) := by
  obtain ⟨hk, hBase, baseRel⟩ := related
  obtain ⟨next, names, run, _, baseAfter⟩ := baseRel.failed (lasting_settledBefore log) now token nonzero
  exact ⟨next, [.base (.resolution (.failed token.val names))], run, step_base hk baseRel baseAfter⟩

theorem tcp_lookup_failed_grows {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}
    (now token : U64) (nonzero : token ≠ 0#u64)
    (related : TcpLeftRel mem laws config key cookieKey deviceMtu s log h) :
    ∃ next es, (tcpTakes mem).LayerInst.failed_v6 s now token = ok next ∧
      TcpLeftRel mem laws config key cookieKey deviceMtu next (log ++ es) (h ++ [.failed token.val]) :=
  let ⟨next, es, run, after⟩ := tcp_lookup_failed now token nonzero related.1
  ⟨next, es, run, after, related.2.append (by simp)⟩

theorem tcp_lookup_waiting_grows {s selected : Tcp M Bf Rn Rw Ow} {priorLog log : List TcpSettleEv}
    {prior h : List LayerEvSettle} {now : U64} {hd} (token : U64) (nonzero : token ≠ 0#u64)
    (before : TcpLeftRel mem laws config key cookieKey deviceMtu s priorLog prior)
    (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, selected))
    (related : TcpLeftRel mem laws config key cookieKey deviceMtu selected log h) :
    ∃ marked next es, (tcpTakes mem).LayerInst.waiting_for_v6 selected token = ok marked ∧
      (tcpTakes mem).LayerInst.deferred marked now = ok next ∧
      TcpLeftRel mem laws config key cookieKey deviceMtu next (log ++ es)
        (h ++ [.waiting token.val, .deferred (callTime now)]) := by
  obtain ⟨⟨_, _, priorBase⟩, _⟩ := before
  obtain ⟨⟨hk, hBase, readyBase⟩, left⟩ := related
  obtain ⟨marked, next, events, record, waitRun, deferRun, _, kept, _, _⟩ :=
    waiting_v6_extends_resolution_trace tcp_prepare_keeps token nonzero
      ⟨project priorLog, priorBase.1⟩ prepared readyBase (lasting_settledBefore log)
  have baseAfter : OpenResolutionRelOf mem laws config key cookieKey deviceMtu (SettledBefore log) next
      (project log ++ (events ++ [.resolution (.waiting token.val record)]))
      (hBase ++ [.waiting token.val, .deferred (callTime now)]) := by
    simpa only [List.append_assoc] using kept
  exact ⟨marked, next, _, waitRun, deferRun, step_base hk readyBase baseAfter, left.append (by simp)⟩

#print axioms tcp_lookup_failed_grows
#print axioms tcp_lookup_waiting_grows

end StackGlue.Poll
