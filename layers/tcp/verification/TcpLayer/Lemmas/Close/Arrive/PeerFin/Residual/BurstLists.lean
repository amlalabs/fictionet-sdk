import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs
import TcpLayer.Lemmas.Close.Arrive.LastSend
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Rest
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Replies
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timers
import TcpLayer.Lemmas.Data.General.Go.Proc.Alive
import TcpLayer.Lemmas.Data.General.Go.Adv.Rtt
import TcpLayer.Lemmas.Data.General.Go.Adv.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn
import TcpLayer.Lemmas.Data.General.Go.Adv.Tail.Fields
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual
import TcpLayer.Lemmas.Data.General.Go.Proc.Answer
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong
import TcpLayer.Lemmas.OpenGo.Tail
import TcpLayer.Lemmas.Data.General.Go.SameAck.Entry
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Queue
import TcpLayer.Lemmas.Data.General.Go.Adv.SackStep
/-! # TcpLayerTopCloseArrivePeerFinResidual: burst entry and reaction list lemmas -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopPhases
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (IdleClauses)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact
  (AdvReactionOk CrossingAckCompatible burstEs advRest go_slice_trace_open_compatible)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoReactInputs (no_further_reactions)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (runSack runSackLen)
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open gen_mono_proc una_lt_max_of_earliest)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArrivePeerFin
  (PeerFinGoStep PeerFinGoInputs open_data_state_ne open_data_state6 open_data_has_four_tuple
   open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs
open TcpLayerTopCloseArriveFinLog (FinInOrder)
open TcpLayerTopCloseArriveFinStep
  (StateSyncAt RcvFinAt TwExactAt TwEntered FinTaken
   finWait1_fin_closing finWait1_fin_timeWait activeClose_of_closeRequested)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords TcpTopInvPlus)
set_option autoImplicit false

namespace TcpLayerTopCloseArrivePeerFinResidual

section Infrastructure
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem burstEs_react {t : Nat} {optRtt optUrg : Option Nat} {optCong : Option CongestionVars}
    {emitCwndRed : Bool} {rs : List (Entry Msg)} (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = t) :
    ∀ e ∈ burstEs t optRtt optUrg optCong emitCwndRed ++ rs, ReactEntry e := by
  intro e he
  rcases List.mem_append.mp he with h1 | h2
  · unfold burstEs at h1
    simp only [List.mem_append] at h1
    rcases h1 with ((h1 | h1) | h1) | h1
    · cases optRtt with
      | none => simp [TcpLayerTopDataProcBurst.optEntry] at h1
      | some rv =>
        simp only [TcpLayerTopDataProcBurst.optEntry, List.mem_singleton] at h1
        exact Or.inl ⟨t, rv, h1⟩
    · cases optUrg with
      | none => simp [TcpLayerTopDataProcBurst.optEntry] at h1
      | some n =>
        simp only [TcpLayerTopDataProcBurst.optEntry, List.mem_singleton] at h1
        exact Or.inr (Or.inl ⟨t, n, h1⟩)
    · cases optCong with
      | none => simp [TcpLayerTopDataProcBurst.optEntry] at h1
      | some cv =>
        simp only [TcpLayerTopDataProcBurst.optEntry, List.mem_singleton] at h1
        exact Or.inr (Or.inr (Or.inl ⟨t, cv, h1⟩))
    · cases emitCwndRed with
      | false => simp [TcpLayerTopDataProcBurst.optCwnd] at h1
      | true =>
        simp only [TcpLayerTopDataProcBurst.optCwnd, ↓reduceIte, List.mem_singleton] at h1
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, h1⟩)))
  · exact (hrs e h2).1.elim
      (fun h => Or.inl h)
      (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl h)))
        (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inr (Or.inl h))))
          (fun h => Or.inr (Or.inr (Or.inr (Or.inr h))))))

theorem burstEs_nortt {t : Nat} {optUrg : Option Nat} {optCong : Option CongestionVars}
    {emitCwndRed : Bool} {rs : List (Entry Msg)} (hrs_nortt : ∀ e ∈ rs, e.isRtt = false) :
    ∀ e ∈ burstEs t none optUrg optCong emitCwndRed ++ rs, e.isRtt = false := by
  intro e he
  rcases List.mem_append.mp he with h1 | h2
  · unfold burstEs at h1
    simp only [List.mem_append] at h1
    rcases h1 with ((h1 | h1) | h1) | h1
    · simp [TcpLayerTopDataProcBurst.optEntry] at h1
    · cases optUrg with
      | none => simp [TcpLayerTopDataProcBurst.optEntry] at h1
      | some n =>
        simp only [TcpLayerTopDataProcBurst.optEntry, List.mem_singleton] at h1
        rw [h1]; rfl
    · cases optCong with
      | none => simp [TcpLayerTopDataProcBurst.optEntry] at h1
      | some cv =>
        simp only [TcpLayerTopDataProcBurst.optEntry, List.mem_singleton] at h1
        rw [h1]; rfl
    · cases emitCwndRed with
      | false => simp [TcpLayerTopDataProcBurst.optCwnd] at h1
      | true =>
        simp only [TcpLayerTopDataProcBurst.optCwnd, ↓reduceIte, List.mem_singleton] at h1
        rw [h1]; rfl
  · exact hrs_nortt e h2

/-- The congestion records of a receive's burst: the one of `optCong`, if any. -/
theorem burstEs_filter_congestion (t : Nat) (optRtt optUrg : Option Nat)
    (optCong : Option CongestionVars) (emit : Bool) :
    (burstEs t optRtt optUrg optCong emit).filter Entry.isCongestion =
      TcpLayerTopDataProcBurst.optEntry optCong (Entry.congestion t) := by
  cases optRtt <;> cases optUrg <;> cases optCong <;> cases emit <;> rfl

/-- A burst followed by reactions records at most one congestion state when either
carries none and the other at most one. -/
theorem burst_single {t : Nat} {optRtt optUrg : Option Nat} {optCong : Option CongestionVars}
    {emit : Bool} {rs : List (Entry Msg)}
    (h : (optCong = none ∧ (rs.filter Entry.isCongestion).length ≤ 1) ∨
      rs.filter Entry.isCongestion = []) :
    ((burstEs t optRtt optUrg optCong emit ++ rs).filter Entry.isCongestion).length ≤ 1 := by
  rw [List.filter_append, List.length_append, burstEs_filter_congestion]
  rcases h with ⟨rfl, h⟩ | h
  · simpa [TcpLayerTopDataProcBurst.optEntry] using h
  · rw [h]
    cases optCong <;> simp [TcpLayerTopDataProcBurst.optEntry]

/-- The ECN window cut's entry records no congestion state. -/
theorem optCwnd_filter_congestion (b : Bool) (t : Nat) :
    (TcpLayerTopDataProcBurst.optCwnd (Message := Msg) b t).filter Entry.isCongestion = [] := by
  cases b <;> rfl

/-- The quiet reaction records at most one congestion state. -/
theorem quietReaction_single (c c' : conn.Conn Bf Rn) (t : Nat) (r : Bool) :
    ((TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' t r).filter
      Entry.isCongestion).length ≤ 1 := by
  unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
  split
  · simp
  · cases r <;> exact Nat.le_of_eq rfl

end Infrastructure

/-! ## Section 3: Per-slice discharges of `PeerFinOpenFields`, `AdvReactionOk`, & `ReactionStep` -/

section PerSlice

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ### The ECN state on an accepted peer-`<FIN>` arrival (S3) -/

/-- The burst of an advancing ACK with a congestion record, as the RTT sample and urgent report
(`headEs`), the congestion record and the window-reduction record. -/
theorem burstEs_some_eq (t : Nat) (optRtt optUrg : Option Nat) (cv : CongestionVars) (b : Bool) :
    burstEs t optRtt optUrg (some cv) b ++ [] =
      TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg ++ [Entry.congestion t cv] ++
        TcpLayerTopDataProcBurst.optCwnd b t := by
  simp [burstEs, TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry]

/-- The burst of an advancing ACK without a congestion record or window reduction of its own (the
SACK entry's reaction carries them), as its RTT sample and urgent report (`headEs`). -/
theorem burstEs_none_eq (t : Nat) (optRtt optUrg : Option Nat) (rs : List (Entry Msg)) :
    burstEs t optRtt optUrg none false ++ rs = TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg ++ rs := by
  simp [burstEs, TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry]

/-- The burst of an advancing ACK that takes the SACK entry: its RTT sample and urgent report
(`headEs`), then the pre-entry congestion record `pre` (`exitCong`), no window reduction of its
own (the entry's reaction carries it). -/
theorem burstEs_exit_eq (t : Nat) (optRtt optUrg : Option Nat) (pre : Option CongestionVars)
    (rs : List (Entry Msg)) :
    burstEs t optRtt optUrg pre false ++ rs =
      (TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg ++
        TcpLayerTopDataProcBurst.optEntry pre (Entry.congestion t)) ++ rs := by
  cases pre <;> simp [burstEs, TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry]

/-- The burst of an ACK of nothing new (no RTT sample, congestion record or window reduction of
its own): the urgent report, if any. -/
theorem burstEs_urg_eq (t : Nat) (u : Option Nat) (rs : List (Entry Msg)) :
    burstEs t none u none false ++ rs =
      TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report t (.urgent n)) ++ rs := by
  cases u <;> rfl

/-- An optional urgent report is no entry or one report. -/
theorem optEntry_urgent (t : Nat) (u : Option Nat) :
    TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report (Message := Msg) t (.urgent n)) = [] ∨
      ∃ tu n, TcpLayerTopDataProcBurst.optEntry u
        (fun n => Entry.report (Message := Msg) t (.urgent n)) = [Entry.report tu (.urgent n)] := by
  cases u with
  | none => exact Or.inl rfl
  | some n => exact Or.inr ⟨t, n, rfl⟩

/-- An entry of an optional urgent report is that report. -/
theorem mem_optEntry_urgent {t : Nat} {u : Option Nat} {e : Entry Msg}
    (h : e ∈ TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report t (.urgent n))) :
    ∃ n, e = Entry.report t (.urgent n) := by
  cases u with
  | none => simp [TcpLayerTopDataProcBurst.optEntry] at h
  | some n =>
    rw [TcpLayerTopDataProcBurst.optEntry_some, List.mem_singleton] at h
    exact ⟨n, h⟩

/-- An optional urgent report carries no protocol event. -/
theorem proj_optEntry_urgent (t : Nat) (u : Option Nat) :
    proj (TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report (Message := Msg) t (.urgent n))) =
      [] := by
  cases u <;> rfl

end PerSlice

end TcpLayerTopCloseArrivePeerFinResidual
