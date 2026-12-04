import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs
import TcpLayer.Lemmas.Close.Arrive.LastSend
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Rest
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Replies
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timers
import TcpLayer.Lemmas.Data.General.Go.Proc.Alive
import TcpLayer.Lemmas.Data.General.Go.Adv.Rtt
import TcpLayer.Lemmas.Data.General.Go.Adv.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn
import TcpLayer.Lemmas.Data.General.Go.Adv.Tail.Fields
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual
import TcpLayer.Lemmas.Data.General.Go.Proc.Answer
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong
import TcpLayer.Lemmas.OpenGo.Tail
import TcpLayer.Lemmas.Data.General.Go.SameAck.Entry
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Queue
import TcpLayer.Lemmas.Data.General.Go.Adv.SackStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BurstLists
/-! # TcpLayerTopCloseArrivePeerFinResidual: the pinned reaction, congestion and cwnd-reduction values of the leaf -/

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

section PerSlice
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Whether the SACK entry's loss reaction records the window reduction (`cwndReduced`, RFC 3168
section 6.1.2): on a `handle_ece` cut, or when the ACK check leaves the entry's marker with ECN on
(CWR owed, `reduced_until` at SND.MAX), as the native SACK entry does whenever ECN is on. -/
def pinEntryRed (c c2 : conn.Conn Bf Rn) (sg : arrive.Seg) : Bool :=
  decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg) ||
    (ecnOn c && c2.ecn.cwr_owed && decide (c2.ecn.reduced_until = c.send.max))

/-- The reaction list a leaf pins on an advancing ACK: none outside a SACK entry, the
entry's loss reaction (`entryReaction`) in one. Every entry is a reaction at the arrival's time
and none is an RTT sample. -/
theorem pinned_reactions {c c2 c' : conn.Conn Bf Rn} {ack : U64} {t : Nat} {red : Bool}
    {rs : List (Entry Msg)}
    (hpin : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack → rs = [])
    (hpinE : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack →
      rs = TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' t red) :
    ∀ e ∈ rs, (Reaction e ∧ e.time = t) ∧ e.isRtt = false := by
  by_cases hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
  · rw [hpinE hent]
    intro e he
    simp only [TcpLayerTopDataGeneralGoAdvCongCc.entryReaction, List.mem_cons] at he
    rcases he with rfl | rfl | he
    · exact ⟨⟨Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)), rfl⟩, rfl⟩
    · exact ⟨⟨Or.inr (Or.inl ⟨_, _, rfl⟩), rfl⟩, rfl⟩
    · cases red
      · simp [TcpLayerTopDataProcBurst.optCwnd] at he
      · simp only [TcpLayerTopDataProcBurst.optCwnd, ↓reduceIte, List.mem_singleton] at he
        subst he
        exact ⟨⟨Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)), rfl⟩, rfl⟩
  · rw [hpin hent]
    intro e he
    cases he

#print axioms pinned_reactions

/-- The pre-entry congestion record the ACK check keeps (`recovery_exit`): the values just
before `enter_sack_recovery` on an advancing ACK that takes the SACK entry. -/
def exitCong (c2 : conn.Conn Bf Rn) : Option CongestionVars :=
  c2.recovery_exit.map fun r => ⟨r.cwnd.val, r.ssthresh.val, r.mss.val⟩

/-- The congestion record a peer-`<FIN>` arrival's burst carries: the ACK check's values on an
advancing ACK that takes no SACK entry; on an advancing ACK that takes it, the values just
before the entry (`recovery_exit`, ahead of the new episode's `lossDetected`: RULING
2026-11-29 10:47:51); none on an ACK that does not advance. -/
def pinCong (c c2 c' : conn.Conn Bf Rn) (ack : U64) : Option CongestionVars :=
  if c.send.una.val < ack.val then
    if TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack then exitCong c2
    else some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
  else none

/-- Whether that burst carries `cwndReduced`: the ECN-Echo cut on an advancing ACK that takes no
SACK entry (`handle_ece`, RFC 3168 section 6.1.2), never otherwise (the cut then travels in the
reaction list). -/
def pinCwndRed (c c2 : conn.Conn Bf Rn) (ack : U64) (sg : arrive.Seg) : Bool :=
  if c.send.una.val < ack.val ∧ ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack then decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg) else false

/-- The reaction list after the burst: the SACK entry's loss reaction when the ACK check enters
recovery, nothing on another advancing ACK, the same-ACK quiet reaction on an ACK that does not
advance. -/
def pinReaction (c c2 c' : conn.Conn Bf Rn) (ack : U64) (sg : arrive.Seg) (t : Nat) :
    List (Entry Msg) :=
  if TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack then TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' t (pinEntryRed c c2 sg)
  else if c.send.una.val < ack.val then []
  else TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' t (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg))

theorem pinReaction_loss_una (c c2 c' : conn.Conn Bf Rn) (ack : U64) (sg : arrive.Seg)
    (time t : Nat) (y : UInt32) (member : Entry.lossDetected t y ∈ pinReaction c c2 c' ack sg time) :
    y = UInt32.ofNat c'.send.una.val := by
  unfold pinReaction at member
  split at member
  · exact TcpLayerTopDataGeneralGoAdvCongCc.entryReaction_loss_una c' _ _ member
  · split at member
    · cases member
    · exact False.elim (TcpLayerTopDataGeneralGoSameAckCong.quietReaction_no_loss c c' _ _ t y member)

/-- The fixed witnesses `pinCong`, `pinCwndRed`, `pinReaction`: every reaction is one at `t` and
no RTT sample, and they take the values the leaves pinned case by case. -/
theorem pin_facts {c c2 c' : conn.Conn Bf Rn} {ack : U64} {sg : arrive.Seg} {t : Nat} :
    (∀ e ∈ pinReaction c c2 c' ack sg t, (Reaction e ∧ e.time = t) ∧ e.isRtt = false) ∧
    (c.send.una.val < ack.val → ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack →
      pinCong c c2 c' ack = some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
        c'.congestion.mss.val⟩ ∧
      pinCwndRed c c2 ack sg = decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg) ∧ pinReaction c c2 c' ack sg t = []) ∧
    (TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack →
      (c.send.una.val < ack.val → pinCong c c2 c' ack = exitCong c2) ∧ pinCwndRed c c2 ack sg = false ∧
      pinReaction c c2 c' ack sg t =
        TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' t (pinEntryRed c c2 sg)) ∧
    (¬ c.send.una.val < ack.val → pinCong c c2 c' ack = none ∧ pinCwndRed c c2 ack sg = false) := by
  refine ⟨?_, fun hA hE => ?_, fun hE => ?_, fun hA => ?_⟩
  · by_cases hE : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
    · have heq : pinReaction c c2 c' ack sg t =
          TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' t (pinEntryRed c c2 sg) := by
        unfold pinReaction; exact ite_eq_left hE
      exact pinned_reactions (c := c) (c2 := c2) (ack := ack) (fun h => absurd hE h) (fun _ => heq)
    · by_cases hA : c.send.una.val < ack.val
      · have heq : pinReaction c c2 c' ack sg t = [] := by
          unfold pinReaction; rw [ite_eq_right hE, ite_eq_left hA]
        rw [heq]; intro e he; cases he
      · have heq : pinReaction c c2 c' ack sg t =
            TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' t (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) := by
          unfold pinReaction; rw [ite_eq_right hE, ite_eq_right hA]
        rw [heq]
        intro e he
        have hq := TcpLayerTopDataGeneralGoSameAckReact.quietReaction_quiet _ _ _ _ e he
        refine ⟨⟨TcpLayerTopDataGeneralGoSameAckReact.quietReact_reaction hq,
          TcpLayerTopDataGeneralGoSameAckFields.quietReaction_time _ _ _ _ e he⟩, ?_⟩
        rcases hq with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  · refine ⟨?_, ?_, ?_⟩
    · unfold pinCong; rw [ite_eq_left_of_eq_true _ _ (eq_true hA), ite_eq_right_of_eq_false _ _ (eq_false hE)]
    · unfold pinCwndRed; exact ite_eq_left ⟨hA, hE⟩
    · unfold pinReaction; rw [ite_eq_right hE, ite_eq_left hA]
  · refine ⟨fun hA => ?_, ?_, ?_⟩
    · unfold pinCong; rw [ite_eq_left_of_eq_true _ _ (eq_true hA), ite_eq_left_of_eq_true _ _ (eq_true hE)]
    · unfold pinCwndRed; exact ite_eq_right (fun h => h.2 hE)
    · unfold pinReaction; exact ite_eq_left hE
  · refine ⟨?_, ?_⟩
    · unfold pinCong; exact ite_eq_right_of_eq_false _ _ (eq_false hA)
    · unfold pinCwndRed; exact ite_eq_right (fun h => hA h.1)

/-- The SACK entry's reaction on a peer-`<FIN>` arrival at SEG.ACK = SND.UNA is the loss suffix
`same_ack_sack_entry_step` reasons about: the FIN tail keeps the ACK check's send and congestion
state (`FinTailKeep`), and SND.UNA does not move. -/
theorem peerFin_entryReaction_eq_lossSuffix {c c2 c' : conn.Conn Bf Rn} {t : Nat} {red : Bool}
    (huna : c'.send.una = c.send.una) (hcong : c'.congestion = c2.congestion) :
    TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' t red =
      TcpLayerTopDataGeneralGoReact.lossSuffix c c2 t red := by
  unfold TcpLayerTopDataGeneralGoAdvCongCc.entryReaction TcpLayerTopDataGeneralGoReact.lossSuffix
  rw [huna, hcong, TcpLayerTopDataProcBurst.optEntry_some]
  rfl

/-- The burst of a same-ACK arrival that takes the SACK entry: no RTT sample, no congestion
record, no `cwndReduced` (they travel in the entry's reaction): only the urgent report. -/
theorem peerFin_burstEs_entry (t : Nat) (optUrg : Option Nat) :
    burstEs t none optUrg none false =
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) t (.urgent n)) := by
  cases optUrg <;> rfl

/-- The pinned reaction records at most one congestion state. -/
theorem pinReaction_single {c c2 c' : conn.Conn Bf Rn} {ack : U64} {sg : arrive.Seg} {t : Nat} :
    ((pinReaction c c2 c' ack sg t).filter Entry.isCongestion).length ≤ 1 := by
  unfold pinReaction
  split_ifs
  · unfold TcpLayerTopDataGeneralGoAdvCongCc.entryReaction
    cases pinEntryRed c c2 sg <;> exact Nat.le_of_eq rfl
  · simp
  · exact quietReaction_single _ _ _ _

/-- The pinned burst and reaction record at most one congestion state off an advancing SACK
entry: a congestion record in the burst (`pinCong`, an advancing ACK without SACK entry)
comes with no reaction. (An advancing SACK entry records two: the pre-entry values and the
entry's.) -/
theorem pin_single {c c2 c' : conn.Conn Bf Rn} {ack : U64} {sg : arrive.Seg} {t t' : Nat}
    {optRtt optUrg : Option Nat} {emit : Bool}
    (hne : c.send.una.val < ack.val → ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) :
    ((burstEs t optRtt optUrg (pinCong c c2 c' ack) emit ++ pinReaction c c2 c' ack sg t').filter
      Entry.isCongestion).length ≤ 1 := by
  apply burst_single
  by_cases hA : c.send.una.val < ack.val
  · right
    unfold pinReaction
    simp only [hne hA, hA, ↓reduceIte]
    rfl
  · left
    refine ⟨by unfold pinCong; exact ite_eq_right_of_eq_false _ _ (eq_false hA), pinReaction_single⟩

end PerSlice

end TcpLayerTopCloseArrivePeerFinResidual
