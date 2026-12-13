import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.GoTextStageFinUntaken
import TcpLayer.Lemmas.Data.General.Go.Text.KeptFinOff
import TcpLayer.Lemmas.Data.General.Go.Text.Open.ReceiveFromPendingFinPrefix
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralGo

section Slice
open TcpProtoSpec.SackRecovery
open TcpLayerTopDataProcText
open TcpLayerTopDataGeneralRxRecv TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralGoTextSpec
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard boardSeqs)
variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

section TextStage

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

open TcpLayerTopInv

open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

/-- **`go_text_stage` for a FIN the run leaves untaken on a row keeping one** (`KeptFin`, no
text at RCV.NXT): the FIN-free run's stage (`go_text_stage`), then `hold_fin` at the FIN's place
(`TcpLayerTopDataGeneralGoTextKeptFinOff.arrive_text_kept_fin_off`). -/
theorem go_text_stage_kept_fin_untaken (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c5 c6 : conn.Conn B E} {inc : Inc Msg}
    {sg : arrive.Seg} {bytes : Slice U8}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (h5recv : c5.recv = c.recv) (h5st : TcpLayerTopDataGeneralGoTakesText.TakesText c5.state)
    (stageRing : c5.recv_buffer = c.recv_buffer) (stageRuns : c5.early = c.early)
    (stageFin : c5.recv_cold.early_fin = c.recv_cold.early_fin) (mask : ColdMaskSound c5)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hrfin : c.recv.fin = false)
    (hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hkept : TcpLayerArrive.KeptFin c) (htext : sg.text.val < 2 ^ 62)
    (hoff : sg.text.val = 0 ∨ c.recv.next.val < TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val ∨
      TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ≤ c.recv.next.val)
    (hc6 : arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6)
    (huntaken : c6.recv.fin = false) :
    c6 = { c5 with
      incarnation.ack_owed := c6.ack_owed
      changed := c6.changed
      incarnation.cold_mask := c6.cold_mask
      incarnation.timers := c6.timers
      reports := c6.reports
      incarnation.recv_cold := c6.recv_cold
      incarnation.recv := { c5.recv with
        next := c6.recv.next
        urgent := c6.recv.urgent
        unacknowledged := c6.recv.unacknowledged }
      recv_buffer := c6.recv_buffer
      early := c6.early } ∧
    c.recv.next.val ≤ c6.recv.next.val ∧ c6.recv.next.val ≤ c.recv.edge.val ∧
    c6.recv.edge = c.recv.edge ∧
    (sg.text = 0#usize → c6.recv.next = c.recv.next) ∧
    (TcpLayerArrive.KeptFin c → sg.text > 0#usize → c6.ack_owed = true) ∧
    (c5.ack_owed = true → c6.ack_owed = true) ∧
    c6.timers.retransmit = c5.timers.retransmit ∧
    c6.timers.time_wait = c5.timers.time_wait ∧
    c6.timers.persist = c5.timers.persist ∧
    c6.timers.idle = c5.timers.idle ∧
    (c6.timers.wake.val = min c6.timers.retransmit.val
      (min c6.timers.ack.val (min c6.timers.time_wait.val
        (min c6.timers.persist.val c6.timers.idle.val))) ∨ c6.timers = c5.timers) ∧
    (c6.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c5.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    TcpLayerTopDataGeneralGoTextOpen.PendingFinReceiveGeometry lwB lwE c5 c6 ∧
    ((TcpLayerTopInv.keptPeerFin c6).isSome = true →
      ∃ held ∈ boardOf (lwE.view c6.early.rows) c6.early.len, held.2 = c6.recv_cold.early_fin.val) ∧
    (TcpLayerArrive.KeptFin c → c6.recv.unacknowledged.val ≤ c5.recv.unacknowledged.val + 1) ∧
    (TcpLayerTopDataProcText.MarkerKept c5 c6 ∨ c6.recv_cold.early_fin.val < c6.recv.edge.val) := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val :=
    TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next hft)
  have kept5 : TcpLayerArrive.KeptFin c5 := by
    change c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
      c5.recv_cold.early_fin.val < c5.recv.edge.val
    rw [h5recv, stageFin]
    exact hkept
  have hsynF : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false :=
    flag_false_of_and_zero (TcpLayerArrive.has_syn sg.flags) hsyn0
  by_cases hff : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = false
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩ :=
      go_text_stage lwB lwE hm hest h5recv h5st stageRing stageRuns stageFin mask hwf hruns
        hroom hle hedge hrfin hsyn0 (and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) hff) hbytes
        (by
          rcases Nat.eq_zero_or_pos sg.text.val with h0 | h0
          · exact Or.inr (Or.inr (Or.inl ⟨hkept, fun h => by
              change 0 < sg.text.val at h; omega⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hkept, h0, by
              rcases hoff with h1 | h1
              · omega
              · exact h1⟩))) hc6
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, Or.inl a17⟩
  have hfinT : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true := by simpa using hff
  obtain ⟨c0, h0, -, -, -, -, ao, fin, hao, -, hhold⟩ :=
    TcpLayerTopDataGeneralGoTextKeptFinOff.arrive_text_kept_fin_off lwB lwE c5 c6 sg bytes h5st
      (by rw [h5recv]; exact hrfin) hfinT hsynF mask (by rw [stageRing]; exact hwf)
      (by rw [stageRuns, h5recv]; exact hruns) (by rw [h5recv, stageRing]; exact hroom)
      (by rw [h5recv]; exact hle) (by rw [h5recv]; exact hedge)
      (by rw [stageRuns, h5recv]; exact hnot) hbytes htext kept5 (by rw [h5recv]; exact hoff) hc6
      huntaken
  -- the FIN-free run `c0`
  have hsyn0' : ((TcpLayerTopCloseArriveFinTake.finFree sg).flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn _)
      (by rw [TcpLayerTopCloseArriveFinTake.finFree_syn]; exact hsynF)
  have hfin0' : ((TcpLayerTopCloseArriveFinTake.finFree sg).flags &&& arrive.FIN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_fin _) (TcpLayerTopCloseArriveFinTake.finFree_fin sg)
  have geomFree : TailGeometry lwB lwE c (TcpLayerTopCloseArriveFinTake.finFree sg) := by
    rcases Nat.eq_zero_or_pos sg.text.val with h0 | h0
    · exact Or.inr (Or.inr (Or.inl ⟨hkept, fun h => by
        change 0 < sg.text.val at h; omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hkept, h0, by
        rcases hoff with h1 | h1
        · omega
        · exact h1⟩))
  obtain ⟨heq0, ge0, le0, edge0, text0, kt0, ack0, rt0, tw0, per0, idl0, wake0, def0, geo0, backed0,
      unack0, mk0⟩ :=
    go_text_stage lwB lwE (sg := TcpLayerTopCloseArriveFinTake.finFree sg) hm hest h5recv h5st
      stageRing stageRuns stageFin mask hwf hruns hroom hle hedge hrfin hsyn0' hfin0' hbytes
      geomFree h0
  have hlen0 : c0.early.len.val ≤ (lwE.view c0.early.rows).length := geo0.runs.len_le
  obtain ⟨final, hhold', hcases⟩ := TcpLayerTier1.hold_fin_exact iR iM lwE
    { c0 with incarnation.ack_owed := ao } fin hlen0
  rw [hhold] at hhold'
  obtain rfl := TcpLayerArrive.ok_inj hhold'
  rcases hcases with ⟨hc1, -⟩ | ⟨-, hlt, -, index, run, hidx, hget, hend, -, harm2⟩
  · -- the FIN ignored: only the ACK bit
    subst hc1
    refine ⟨?_, ge0, le0, edge0, text0, fun k t => hao (kt0 k t), fun h => hao (ack0 h), rt0,
      tw0, per0, idl0, wake0, def0, ⟨geo0.progresses, geo0.next_le_edge, geo0.edge, geo0.irs,
        geo0.ring, geo0.receive_capacity, geo0.early_capacity, geo0.room, geo0.runs,
        geo0.early_above_next⟩,
      fun h => backed0 h, fun k => unack0 k, Or.inl mk0⟩
    conv_lhs => rw [heq0]
  rcases harm2 with ⟨hst, tbl, n, hn, hview, hc2⟩ | ⟨-, cm, href, hc3⟩
  · -- the FIN kept at the run reaching it, the run cut there
    subst hc2
    obtain ⟨runs', member, origin⟩ := runsInv_cut lwE hidx hget hst hend hn hview geo0.runs
    refine ⟨?_, ge0, le0, edge0, text0, fun k t => hao (kt0 k t), fun h => hao (ack0 h), rt0,
      tw0, per0, idl0, wake0, def0, ⟨geo0.progresses, geo0.next_le_edge, geo0.edge, geo0.irs,
        geo0.ring, geo0.receive_capacity, ?_, geo0.room, runs', ?_⟩,
      fun _ => ⟨_, member, rfl⟩, fun k => unack0 k, Or.inr ?_⟩
    · conv_lhs => rw [heq0]
    · show (lwE.view tbl).val.length = (lwE.view c5.early.rows).val.length
      rw [hview, List.length_set]; exact geo0.early_capacity
    · intro held hheld
      obtain ⟨y, hy, hy1⟩ := origin held hheld
      rw [← hy1]; exact geo0.early_above_next y hy
    · exact hlt
  · -- the FIN before a held run: it and the runs from it dropped
    obtain ⟨cm', href', hdef', -⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
      { c0 with incarnation.ack_owed := ao, incarnation.recv_cold.early_fin := seq.FAR, early.len := index }
    rw [href'] at href
    have hcm : cm' = cm := by
      have := congrArg (fun r : conn.Conn B E => r.cold_mask) (TcpLayerArrive.ok_inj href)
      rw [hc3] at this; exact this
    subst hc3
    have hlen0' : index.val ≤ c0.early.len.val := Nat.le_of_lt hidx
    refine ⟨?_, ge0, le0, edge0, text0, fun k t => hao (kt0 k t), fun h => hao (ack0 h), rt0,
      tw0, per0, idl0, wake0, ?_, ⟨geo0.progresses, geo0.next_le_edge, geo0.edge, geo0.irs,
        geo0.ring, geo0.receive_capacity, geo0.early_capacity, geo0.room,
        runsInv_prefix lwE index hlen0' geo0.runs, ?_⟩, ?_, fun k => unack0 k,
        Or.inl (Or.inr rfl)⟩
    · conv_lhs => rw [heq0]
    · rw [← hcm]; exact hdef'.trans def0
    · intro held hheld
      have hsub : boardOf (lwE.view c0.early.rows) index =
          (boardOf (lwE.view c0.early.rows) c0.early.len).take index.val := by
        simp only [boardOf, List.map_take, List.take_take, Nat.min_eq_left hlen0']
      change held ∈ boardOf (lwE.view c0.early.rows) index at hheld
      rw [hsub] at hheld
      exact geo0.early_above_next held (List.mem_of_mem_take hheld)
    · intro h
      have k := (keptFin_of_isSome h).2
      change seq.FAR.val < c0.recv.edge.val at k
      have e0 : c0.recv.edge.val < seq.LIMIT.val := by
        rw [edge0]; exact hedge
      have hfar : seq.LIMIT.val ≤ seq.FAR.val := by rewrite [seq.LIMIT_eq, seq.FAR_eq]; decide
      omega

/-- `go_text_stage` for a segment without FIN or one whose FIN the run leaves untaken on a row
keeping none (`go_text_stage_fin_untaken`). -/
theorem go_text_stage_any (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c5 c6 : conn.Conn B E} {inc : Inc Msg}
    {sg : arrive.Seg} {bytes : Slice U8}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (h5recv : c5.recv = c.recv) (h5st : TcpLayerTopDataGeneralGoTakesText.TakesText c5.state)
    (stageRing : c5.recv_buffer = c.recv_buffer) (stageRuns : c5.early = c.early)
    (stageFin : c5.recv_cold.early_fin = c.recv_cold.early_fin) (mask : ColdMaskSound c5)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hrfin : c.recv.fin = false)
    (hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8)
    (hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 ∨
      (c6.recv.fin = false ∧ ¬ TcpLayerArrive.KeptFin c ∧ sg.text.val < 2 ^ 62) ∨
      (c6.recv.fin = false ∧ TcpLayerArrive.KeptFin c ∧ sg.text.val < 2 ^ 62 ∧
        (sg.text.val = 0 ∨ c.recv.next.val < TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val ∨
          TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ≤ c.recv.next.val)))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgeometry : TailGeometry lwB lwE c sg)
    (hc6 : arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6) :
    c6 = { c5 with
      incarnation.ack_owed := c6.ack_owed
      changed := c6.changed
      incarnation.cold_mask := c6.cold_mask
      incarnation.timers := c6.timers
      reports := c6.reports
      incarnation.recv_cold := c6.recv_cold
      incarnation.recv := { c5.recv with
        next := c6.recv.next
        urgent := c6.recv.urgent
        unacknowledged := c6.recv.unacknowledged }
      recv_buffer := c6.recv_buffer
      early := c6.early } ∧
    c.recv.next.val ≤ c6.recv.next.val ∧ c6.recv.next.val ≤ c.recv.edge.val ∧
    c6.recv.edge = c.recv.edge ∧
    (sg.text = 0#usize → c6.recv.next = c.recv.next) ∧
    (TcpLayerArrive.KeptFin c → sg.text > 0#usize → c6.ack_owed = true) ∧
    (c5.ack_owed = true → c6.ack_owed = true) ∧
    c6.timers.retransmit = c5.timers.retransmit ∧
    c6.timers.time_wait = c5.timers.time_wait ∧
    c6.timers.persist = c5.timers.persist ∧
    c6.timers.idle = c5.timers.idle ∧
    (c6.timers.wake.val = min c6.timers.retransmit.val
      (min c6.timers.ack.val (min c6.timers.time_wait.val
        (min c6.timers.persist.val c6.timers.idle.val))) ∨ c6.timers = c5.timers) ∧
    (c6.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c5.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    TcpLayerTopDataGeneralGoTextOpen.PendingFinReceiveGeometry lwB lwE c5 c6 ∧
    ((TcpLayerTopInv.keptPeerFin c6).isSome = true →
      ∃ held ∈ boardOf (lwE.view c6.early.rows) c6.early.len, held.2 = c6.recv_cold.early_fin.val) ∧
    (TcpLayerArrive.KeptFin c → c6.recv.unacknowledged.val ≤ c5.recv.unacknowledged.val + 1) ∧
    (TcpLayerTopDataProcText.MarkerKept c5 c6 ∨ c6.recv_cold.early_fin.val < c6.recv.edge.val) := by
  rcases hfin0 with h | ⟨hu, hk, ht⟩ | ⟨hu, hk, ht, hoff⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩ :=
      go_text_stage lwB lwE hm hest h5recv h5st stageRing stageRuns stageFin mask hwf hruns
        hroom hle hedge hrfin hsyn0 h hbytes hgeometry hc6
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, Or.inl a17⟩
  · exact go_text_stage_fin_untaken lwB lwE hm hest h5recv h5st stageRing stageRuns stageFin mask
      hwf hruns hroom hle hedge hrfin hsyn0 hbytes hk ht hc6 hu
  · exact go_text_stage_kept_fin_untaken lwB lwE hm hest h5recv h5st stageRing stageRuns stageFin
      mask hwf hruns hroom hle hedge hrfin hsyn0 hbytes hk ht hoff hc6 hu

end TextStage
end Slice
end TcpLayerTopDataGeneralGo
