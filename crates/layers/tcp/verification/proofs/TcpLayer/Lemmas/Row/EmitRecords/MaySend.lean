import TcpLayer.Inv.PathRetry.Host
import TcpLayer.Lemmas.NoHangs.Unsent.SentRetry
import TcpLayer.Lemmas.PathRetry.Emit
import TcpLayer.Lemmas.PathRetry.EmitRow
import TcpLayer.Lemmas.Row.EmitRecords.Ctx.EmitRecCtx
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Karn

/-! # A row that sent SND.UNA does not send it again

`emit_may`: after a row's segment goes, the row may send SND.UNA next (`MaySendUna`) only if it
might before and the segment did not carry SND.UNA. The segment moves SND.NXT past what it
carried, or it moves the cursor of the path retry past it or ends the retry
(`crates/layers/tcp/src/flight.rs`, `repaired`, `retransmitted`, `record_fin`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowRecovery (MaySendUna)

set_option autoImplicit false

namespace TcpLayerTopRowEmitRecords

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- **The next send of SND.UNA across the emit.** -/
theorem emit_may (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (may : MaySendUna row') :
    MaySendUna row ∧ (end1 = s'.built.plan.seq ∨ row.send.una.val < s'.built.plan.seq.val) := by
  have slot := C.hRowsP.1.slot_wf at_ row C.hslot
  have issUna : row.send.iss.val ≤ row.send.una.val := (slot.connected C.hfour).iss_le_una
  have unaNext : row.send.una.val ≤ row.send.next.val := (slot.connected C.hfour).una_le_next
  have nextMax : row.send.next.val ≤ row.send.max.val := (slot.connected C.hfour).next_le_max
  have una : row'.send.una = row.send.una := C.hcur.una
  have next := C.hcur.next_sent
  have wf := slot.flight.bounds
  obtain ⟨_, retry, _, _⟩ := TcpLayerNoHangs.sent_retry _ _ _ _ C.hsent
    (TcpLayerPathRetry.ready_repair_selected C.ready)
  obtain ⟨_, _, _, ⟨_, _, _, dataEnd, _, added, _, _, _, _, _, _, _, _, fin⟩⟩ :=
    TcpLayerFlight.sent_flight_trace _ _ _ _ C.hsent
  have dataValue := Library.add_val added
  have finBit := TcpLayerPathRetry.sentHasFin_val s'.built.plan
  by_cases empty : end1 = s'.built.plan.seq
  · -- The segment carried nothing: SND.NXT, the FIN and the retry are as they were.
    have noFin : TcpEffect.sentHasFin s'.built.plan = 0#u64 := by
      by_contra some
      have none := mt C.hcur.end_ne.mpr (not_not.mpr empty)
      exact some (TcpLayerFlight.hasFin_of_none (not_not.mp (not_or.mp none).2))
    rw [ite_eq_left noFin] at fin
    exact ⟨may.of_le una (fun atUna => (next.stays empty).symm.trans (atUna.trans una)) fin retry, Or.inl empty⟩
  have past := next.past empty
  have sequence := C.hcur.end_ne.mp empty
  have unaSeq : row.send.una.val ≤ s'.built.plan.seq.val :=
    C.hplan.2.2.1 (runsLaw laws) issUna unaNext nextMax sequence
  have seqEnd : s'.built.plan.seq.val < end1.val := by
    have := C.hcur.end_val
    have : end1.val ≠ s'.built.plan.seq.val := mt UScalar.eq_of_val_eq empty
    omega
  rcases may with atUna | owes
  · have := congrArg UScalar.val (atUna.trans una)
    change row'.incarnation.send.next.val = _ at this
    omega
  have running : row'.flight.retry_end ≠ 0#u64 := by
    intro stopped
    rcases owes.2 with ⟨_, upper⟩ | ⟨_, _, on⟩
    · rw [stopped] at upper
      exact absurd upper (Nat.not_lt_zero _)
    · exact on stopped
  have sameEnd := (retry.resolve_left running).1
  have issBelow := wf.retry_after_syn fun zero =>
    running (sameEnd.trans (UScalar.eq_of_val_eq zero))
  have fromUna := (TcpLayerPathRetry.RowsInvPlus.retry C.hRowsP C.hslot C.hfour
    (by rw [C.hcs_nm, List.getLast?_concat])).cursor (sameEnd ▸ running)
  -- Text goes only before the FIN.
  have textFin (text : 0 < s'.built.plan.text.val) : row.send.fin ≠ .Sent row.send.una := fun finAt => by
    have queued := ((slot.connected C.hfour).fin_sent _ finAt).1 (Nat.le_refl _)
    obtain ⟨_, within, _⟩ := C.hspan text
    unfold textStart at queued
    dsimp only [conn.Conn.send] at *
    omega
  -- The segment did not start at SND.UNA.
  have above : row.send.una.val < s'.built.plan.seq.val := by
    refine Nat.lt_of_le_of_ne unaSeq fun atUna => ?_
    by_cases text : 0 < s'.built.plan.text.val
    · have notFin : row'.send.fin ≠ .Sent row'.send.una := by
        rw [una, show row'.send.fin = _ from fin]
        split
        · exact textFin text
        · intro same
          have := congrArg UScalar.val (conn.Fin.Sent.inj same)
          omega
      have upper := (owes.2.resolve_right (notFin ·.1)).2
      rw [una, sameEnd] at upper
      have unaMax := Nat.lt_of_lt_of_le upper wf.retry_end_le
      rcases TcpLayerNoHangs.sent_retry_past _ _ _ _ C.hsent text (atUna ▸ unaMax) (atUna ▸ fromUna)
        with ended | past
      · exact running ended
      · have cursor := owes.1
        rw [una] at cursor
        omega
    have noText : s'.built.plan.text = 0#u64 := UScalar.eq_of_val_eq (Nat.eq_zero_of_not_pos text)
    have noSyn : s'.built.plan.flags.val.testBit 1 = false := by
      by_contra syn
      have := congrArg UScalar.val (C.hplan.1.syn_at_iss (by simpa using syn)).1
      change _ = row.send.iss.val at this
      omega
    have finGoes : TcpEffect.sentHasFin s'.built.plan ≠ 0#u64 := by
      intro none
      have := C.hcur.end_val
      rw [TcpLayerTopTimersRowEmitActive.synMask_testBit, finMask_testBit', noSyn] at this
      rw [none] at finBit
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      change 0 = _ at finBit
      omega
    obtain ⟨stored, repair, _, _, finPaid⟩ := TcpLayerNoHangs.sent_retry_stages _ _ _ _ C.hsent
    have same : stored = row.flight := by
      cases repair with
      | repaired cond _ _ => simp [TcpEffect.sentRepairCond, noText] at cond
      | retransmitted _ hasText _ _ _ _ => exact absurd hasText text
      | skip _ => rfl
    rw [ite_eq_right finGoes] at fin
    have finAt : row'.send.fin = .Sent row'.send.una :=
      fin.trans (congrArg conn.Fin.Sent (UScalar.eq_of_val_eq (by rw [una]; omega)))
    have owed := (owes.2.resolve_left (·.1 finAt)).2.1
    rw [finPaid (runsLaw laws) _ _ _ _ (same ▸ wf) finGoes] at owed
    cases owed
  refine ⟨Or.inr (owes.of_le una ?_ retry), Or.inr above⟩
  -- A segment past SND.UNA neither puts the FIN at SND.UNA nor moves it from there.
  rw [show row'.send.fin = _ from fin]
  split
  · exact Iff.rfl
  · next finGoes =>
    have finSet : s'.built.plan.flags.val.testBit 0 = true := by
      by_contra unset
      rw [ite_eq_right unset] at finBit
      exact finGoes (UScalar.eq_of_val_eq finBit)
    refine iff_of_false (fun same => ?_) fun finAt => ?_
    · have := congrArg UScalar.val (conn.Fin.Sent.inj same)
      omega
    · rcases C.hplan.1.fin_sent_fresh finSet _ finAt with same | ⟨atNext, _⟩
      · omega
      · have := C.hplan.1.fin_sent_at_ge finSet _ finAt
        have := congrArg UScalar.val atNext
        dsimp only [conn.Conn.send] at *
        omega

#print axioms emit_may

end TcpLayerTopRowEmitRecords
