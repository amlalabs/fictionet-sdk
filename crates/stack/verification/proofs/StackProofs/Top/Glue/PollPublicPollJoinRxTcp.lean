import StackProofs.Top.Glue.PollPublicPollJoinSince
import TcpLayer.Top.Join.ResolutionSettleMeets

/-! # TCP's lookups offer it no packet

The two steps of TCP at an IPv6 lookup keep `TcpSinceRel`: they take nothing from below. -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls
open fictionet_layer_tcp
open TcpLayerTopJoin TcpLayerTopInv TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackGlue.Poll

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
variable {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
variable {start : Tcp M Bf Rn Rw Ow} {began : List TcpSettleEv}

theorem tcp_lookup_failed_grows {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}
    (now : U64) (token : U128) (nonzero : token ≠ 0#u128)
    (related : TcpSinceRel mem laws config key cookieKey deviceMtu start began s log h) :
    let r := openResolutionFormWithSettle config deviceMtu key cookieKey
    ∃ next es, (tcpTakes mem).LayerInst.failed_v6 s now token = ok next ∧
      TcpSinceRel mem laws config key cookieKey deviceMtu start began next (log ++ es) (h ++ [.failed token.val]) ∧
      r.At (r.clock log now) es ∧ OnTime r log es (r.clock log now) (r.clock log now) :=
  let ⟨next, es, run, after, timed⟩ := tcp_resolution_failed_with_settle now token nonzero related.1.1
  ⟨next, es, run, ⟨related.1.passes after ((related.1.2.2.2.of_failed related.1.1 run).quiet (by simp [NoneDown]))
    (by simp [StackAccept.PlainItem]),
    (related.2.1.trans related.1.1 (.of_call (fun rel' timed => timed.of_failed related.1.1 run rel')
      fun _ _ from_ => from_.of_failed laws run)).later es,
    (related.2.2.kept (.of_numbers (.of_failed laws run) (RunsKept.of_failed laws run).holders)).grows after (by simp [NoneHeard])
      (by simp [NoneDown])⟩, timed⟩

theorem tcp_lookup_waiting_grows {s selected : Tcp M Bf Rn Rw Ow} {priorLog log : List TcpSettleEv}
    {prior h : List LayerEvSettle} {now : U64} {hd} (token : U128) (nonzero : token ≠ 0#u128)
    (before : TcpSinceRel mem laws config key cookieKey deviceMtu start began s priorLog prior)
    (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, selected))
    (related : TcpSinceRel mem laws config key cookieKey deviceMtu start began selected log h) :
    let r := openResolutionFormWithSettle config deviceMtu key cookieKey
    ∃ marked next es, (tcpTakes mem).LayerInst.waiting_for_v6 selected token = ok marked ∧
      (tcpTakes mem).LayerInst.deferred marked now = ok next ∧
      TcpSinceRel mem laws config key cookieKey deviceMtu start began next (log ++ es)
        (h ++ [.waiting token.val, .deferred (callTime now)]) ∧
      r.At (r.clock log now) es ∧ OnTime r log es (r.clock log now) (r.clock log now) :=
  let ⟨marked, next, es, waits, defers, after, timed⟩ :=
    tcp_resolution_waiting_with_settle tcp_prepare_keeps token nonzero ⟨_, before.1.1⟩ prepared related.1.1
  have marked_ := TcpTop.NumbersKept.of_waiting (scope := TcpTop.Untaking) laws waits
  ⟨marked, next, es, waits, defers, ⟨related.1.passes after
    ((related.1.2.2.2.of_waiting related.1.1 before.1.1 prepared waits defers).quiet (by simp [NoneDown]))
      (by simp [StackAccept.PlainItem]),
    (related.2.1.trans related.1.1 (.of_call (fun rel' timed => timed.of_waiting related.1.1 waits defers rel')
      fun rel' waited from_ => from_.of_waiting related.1.1 waits defers rel' waited)).later es,
    (related.2.2.kept (.of_numbers (marked_.trans (.of_deferred laws (marked_.counted (TcpTop.rows_counted related.1.1)) defers))
      ((RunsKept.of_marked laws waits).trans (.of_deferred laws defers)).holders)).grows after (by simp [NoneHeard])
        (by simp [NoneDown])⟩, timed⟩

#print axioms tcp_lookup_failed_grows
#print axioms tcp_lookup_waiting_grows

end StackGlue.Poll
