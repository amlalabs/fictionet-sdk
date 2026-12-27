import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Frame.Events

/-! # An advancing arrival leaves the record's await as it was

The host events of an arrival (`procEv`) and its reactions (`advRest`) are record
events that open nothing, so every record's await (`awaitsAt`) is the one before. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataHostBurst

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingGoClasses

theorem awaitsAt_proc_advRest_any (n nm : Nat) (l : List (CallsEv Msg)) (p : Lookup.Pair Address)
    (x : Rx) (m : RecvMore) (t : Nat) (optRtt optUrg : Option Nat) (optCong : Option CongestionVars)
    (emit : Bool) (rr : List (Entry Msg))
    (reactions : ∀ e ∈ rr, TcpLayerTopDataGeneralGoReact.Reaction e) :
    awaitsAt n (toHostLog (l ++ TcpLayerTopDataGeneralProcEvs.procEv nm p x m ::
      TcpLayerTopDataGeneralGoAdvReact.advRest nm t optRtt optUrg optCong emit rr)) =
      awaitsAt n (toHostLog l) := by
  rw [toHostLog_append]
  apply TcpLayerTopFrame.awaitsAt_append_nonOpen (nm := nm)
  intro h0 member
  rw [show TcpLayerTopDataGeneralProcEvs.procEv nm p x m ::
      TcpLayerTopDataGeneralGoAdvReact.advRest nm t optRtt optUrg optCong emit rr =
      [TcpLayerTopDataGeneralProcEvs.procEv nm p x m] ++
        TcpLayerTopDataGeneralGoAdvReact.advRest nm t optRtt optUrg optCong emit rr from rfl,
    toHostLog_append, TcpLayerTopDataGeneralGoAdvReact.toHostLog_advRest] at member
  rcases List.mem_append.mp member with arrival | reaction
  · rw [show toHostLog [TcpLayerTopDataGeneralProcEvs.procEv nm p x m] =
        [HostEv.conn nm ⟨some p, none, .entry (.received x m)⟩] from rfl,
      List.mem_singleton] at arrival
    subst arrival
    exact ⟨_, rfl, rfl⟩
  · obtain ⟨e, inBurst, rfl⟩ := List.mem_map.mp reaction
    refine ⟨_, rfl, ?_⟩
    rcases TcpLayerTopDataGeneralGoAdvReact.burstEs_reactEntry t optRtt optUrg optCong emit reactions
        e inBurst with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

/-- `awaitsAt_proc_advRest_any` without an urgent report. -/
theorem awaitsAt_proc_advRest (n nm : Nat) (l : List (CallsEv Msg)) (p : Lookup.Pair Address)
    (x : Rx) (m : RecvMore) (t : Nat) (optRtt : Option Nat) (optCong : Option CongestionVars)
    (emit : Bool) (rr : List (Entry Msg))
    (reactions : ∀ e ∈ rr, TcpLayerTopDataGeneralGoReact.Reaction e) :
    awaitsAt n (toHostLog (l ++ TcpLayerTopDataGeneralProcEvs.procEv nm p x m ::
      TcpLayerTopDataGeneralGoAdvReact.advRest nm t optRtt none optCong emit rr)) =
      awaitsAt n (toHostLog l) :=
  awaitsAt_proc_advRest_any n nm l p x m t optRtt none optCong emit rr reactions

/-- Closes `awaitsAt n (toHostLog (l ++ procEv … :: advRest … rs)) = awaitsAt n (toHostLog l)`
from a hypothesis in context that the reactions `rs` are reactions. -/
macro "awaits_rest" : tactic => `(tactic| first
  | rfl
  | (refine TcpLayerTopCloseArriveClosingGoClasses.awaitsAt_proc_advRest_any _ _ _ _ _ _ _ _ _ _ _ _ ?_
     intro e he
     first
       | exact (‹∀ e ∈ _, TcpLayerTopDataGeneralGoReact.Reaction e ∧ _› e he).1
       | exact ‹∀ e ∈ _, TcpLayerTopDataGeneralGoReact.Reaction e› e he))

end TcpLayerTopCloseArriveClosingGoClasses
