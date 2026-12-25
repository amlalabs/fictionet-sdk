import StackProofs.Top.Glue.PollPublicPollJoinSince
import TcpLayer.Top.Join.ResolutionSettleMeets

/-! # TCP's lookups offer it no packet

The two steps of TCP at an IPv6 lookup keep `TcpLeftRel`: they take nothing from below. -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls
open fictionet_layer_tcp
open TcpLayerTopJoin TcpLayerTopInv TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackGlue.Poll

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
variable {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

theorem tcp_lookup_failed_grows {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}
    (now token : U64) (nonzero : token ≠ 0#u64)
    (related : TcpLeftRel mem laws config key cookieKey deviceMtu s log h) :
    let r := openResolutionFormWithSettle config deviceMtu key cookieKey
    ∃ next es, (tcpTakes mem).LayerInst.failed_v6 s now token = ok next ∧
      TcpLeftRel mem laws config key cookieKey deviceMtu next (log ++ es) (h ++ [.failed token.val]) ∧
      r.At (r.clock log now) es ∧ OnTime r log es (r.clock log now) (r.clock log now) :=
  let ⟨next, es, run, after, timed⟩ := tcp_resolution_failed_with_settle now token nonzero related.1
  ⟨next, es, run, ⟨after, related.2.append (by simp)⟩, timed⟩

theorem tcp_lookup_waiting_grows {s selected : Tcp M Bf Rn Rw Ow} {priorLog log : List TcpSettleEv}
    {prior h : List LayerEvSettle} {now : U64} {hd} (token : U64) (nonzero : token ≠ 0#u64)
    (before : TcpLeftRel mem laws config key cookieKey deviceMtu s priorLog prior)
    (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, selected))
    (related : TcpLeftRel mem laws config key cookieKey deviceMtu selected log h) :
    let r := openResolutionFormWithSettle config deviceMtu key cookieKey
    ∃ marked next es, (tcpTakes mem).LayerInst.waiting_for_v6 selected token = ok marked ∧
      (tcpTakes mem).LayerInst.deferred marked now = ok next ∧
      TcpLeftRel mem laws config key cookieKey deviceMtu next (log ++ es)
        (h ++ [.waiting token.val, .deferred (callTime now)]) ∧
      r.At (r.clock log now) es ∧ OnTime r log es (r.clock log now) (r.clock log now) :=
  let ⟨marked, next, es, waits, defers, after, timed⟩ :=
    tcp_resolution_waiting_with_settle tcp_prepare_keeps token nonzero ⟨_, before.1⟩ prepared related.1
  ⟨marked, next, es, waits, defers, ⟨after, related.2.append (by simp)⟩, timed⟩

#print axioms tcp_lookup_failed_grows
#print axioms tcp_lookup_waiting_grows

end StackGlue.Poll
