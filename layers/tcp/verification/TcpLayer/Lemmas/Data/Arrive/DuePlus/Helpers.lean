import TcpLayer.Lemmas.Timers.Progress.Wrap
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Close.Arrive.DeferredControl
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs
import TcpLayer.Lemmas.Data.Arrive.Due.Close
import TcpLayer.Lemmas.Data.CloseDueCompose
import TcpLayer.Lemmas.Close.Arrive.Open.DueClose
import TcpLayer.Lemmas.Timers.Tick.Residual
import TcpLayer.Lemmas.Timers.Tick.HeldFuture
import TcpLayer.Lemmas.Handshake.SynSent.DuePlus
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rel
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Waiting
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape
import TcpLayer.Lemmas.Timers.Tick.Close.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.R2
import TcpLayer.Lemmas.RowsInvPlus.Timers
import TcpLayer.Lemmas.RowsInvPlus.Close
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads
import TcpLayer.Lemmas.Row.Recovery
/-! # Due open-data arrival carrying `TcpTopInvPlus`

Discharges `dataDuePlus` (for open data rows in `.Established`, `.FinWait1`,
`.FinWait2`, `.CloseWait`) and `DataArrivePlus` cleanly over `TcpTopInvPlus`:

1. **Section 1 (`RowRecords` & `RecordsInv` across due open-data ticks):**
   Proves `RowRecords` across every kept tick branch (`TickCalm`,
   `TickRtoBackoff`, unheld/none `TickEcnRelease`, `heldFuture`, and deferred
   waiting RTO backoff for both `unheld` and `heldExpiry`), threading
   `TcpTopInvPlus` across `Tcp.step_clock` + `Tcp.tick_row_for_take` in
   `open_data_due_tick_plus` with zero `plusRecords` assumption.
2. **Section 2 (`dataStillDue_plus` & `open_data_kept_arm_plus`):**
   Re-proves `dataStillDue` over `TcpTopInvPlus` using `DataQuietGoPlusStep`
   (eliminating `challengeCountOk`, `unaIssCrossingOffers`, and
   `OpenDataGoInputs`), and shares the quiet open-data step.
3. **Section 3 (`dataDue_plus_of_residuals`):**
   Composes due open-data arrivals.
-/

/-! The parts, each its own module:

- `TcpLayerTopDataArriveDuePlusHelpers`: open-data state, far-deadline and record-id helpers
- `TcpLayerTopDataArriveDuePlusCalmTick`: open-data RowRecords across a calm due tick
- `TcpLayerTopDataArriveDuePlusRtoBackoff`: open-data RowRecords across an RTO backoff
- `TcpLayerTopDataArriveDuePlusEcnRelease`: open-data RowRecords across an ECN release
- `TcpLayerTopDataArriveDuePlusWaiting`: WaitingRowFields, the idle bounds and RowMatchesInc of a waiting deferred backoff
- `TcpLayerTopDataArriveDuePlusDeferredBackoff`: the deferred waiting RTO backoff keeping TcpTopInvPlus
- `TcpLayerTopDataArriveDuePlusDueTick`: the open-data due tick over TcpTopInvPlus
- `TcpLayerTopDataArriveDuePlusStillDue`: dataStillDue_plus and open_data_kept_arm_plus
- `TcpLayerTopDataArriveDuePlusTop`: dataDue_plus from the residuals
-/

/-! # TcpLayerTopDataArriveDuePlus: open-data state, far-deadline and record-id helpers -/

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

open TcpLayerTopInv

open TcpLayerTopRowsInvPlus

open TcpLayerTopRowsInvPlusSteps

open TcpLayerTopRowsInvPlusTimers

open TcpLayerTopRowRecovery

open TcpLayerTopRowReads

open TcpLayerTopRowPath

open TcpLayerTopRowSack

open TcpLayerTopTimersChosen

open TcpLayerStepClock
open TcpLayerTopTimersTickSlot

open TcpLayerTopTimersTickCalmIdle

open TcpLayerTopTimersTickCalmTail

open TcpLayerTopTimersTickRtoShape

open TcpLayerTopAssembly

open TcpLayerTopFrame

open TcpLayerTopTimersTickTake

open TcpLayerTopTimersTickRelOut

open TcpLayerTopTimersTickRto

open TcpLayerTopTimersRtoRfc

open TcpLayerTopTimersTickRtoCond

open TcpLayerTopTimersTickRtoRmiLog

open TcpLayerTopTimersTickRtoRmiQuiet

open TcpLayerTopTimersTickRtoOk

open TcpLayerTopTimersTickEcnShape

open TcpLayerTopTimersTickEcnRel

open TcpLayerTopTimersTickHeldFuture

open TcpLayerTopTimersTickDeferredReceipt

open TcpLayerTopTimersTickResidual

open TcpLayerTopTimersTickCloseLog

open TcpLayerTopCloseArriveCommon

open TcpLayerTopDataArriveDueClose

open TcpLayerTopDataArriveDueKeep

open TcpLayerTopDataCloseDueCompose

open TcpLayerTopDataArriveQuietInputs

open TcpLayerTopCloseArriveDeferredControl

open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopDataArriveDuePlus

section Helpers

/-- `RowSackCong` on any row with empty flight (`send.una = send.max`) given `SackBoardInv`
on a pre-row whose `sacked.len` is kept. -/
theorem rowSackCong_of_una_eq_max {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row row' : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hsack : TcpLayerSackInv.SackBoardInv lwE row)
    (huna : row.send.una = row.send.max)
    (hlen : row'.sacked.len = row.sacked.len)
    (hist : HasFourTuple row'.state → sackedBlocksSinceRto inc'.agreed (entries inc'.log) = [])
    (first : TcpLayerTopRowSack.FirstOwed lwE row' inc') :
    RowSackCong lwE row' inc' := by
  have hlen0 : row.sacked.len.val = 0 := by
    have hruns : TcpLayerSackInv.RunsInv lwE row.sacked row.send.una.val row.send.una.val := by
      have h' : TcpLayerSackInv.RunsInv lwE row.sacked row.send.una.val row.send.max.val :=
        TcpLayerSackInv.runsInv_mono hsack (Nat.le_succ _) (Nat.le_refl _)
      rwa [← huna] at h'
    exact TcpLayerTopRowsInvPlusClose.runs_len_zero_of_eq hruns
  exact RowSackCong.of_empty (by rw [hlen, hlen0]) hist first

/-- Appending `.timerExpired t` preserves `(rtoAfter p a tr).estimate`. -/
theorem rtoAfter_estimate_snoc_timer (p : RtoProfile) (a : Agreed)
    (tr : List (Entry Msg)) (t : Nat) :
    (rtoAfter p a (tr ++ [.timerExpired t])).estimate = (rtoAfter p a tr).estimate := by
  unfold rtoAfter
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only [rtoStep]
  rw [TcpLayerTopDataRfc.proj_snoc_none tr (.timerExpired t) rfl, Bool.and_assoc,
    Bool.and_not_self, Bool.and_false]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · cases h : (earliestRtoPosition a tr).isSome <;> rfl
  · cases h : (earliestRtoPosition a tr).isSome <;> rfl

/-- `ecnMayMark` under `cwOpt`. -/
private theorem ecnMayMark_cwOpt (cr : Bool) (t : Nat) (p : List Event) :
    ecnMayMark (cwOpt cr t p) = ecnMayMark p :=
  TcpLayerTopTimersTickRtoRmiQuiet.ecnMayMark_cw cr t p

theorem closingNoText_of_openData {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : IsOpenDataState row.state) : ClosingNoText row := by
  intro st
  rw [st] at h
  exact h.elim

theorem isOpenDataState_ne_synSent {st : conn.State} (h : IsOpenDataState st) :
    st ≠ .SynSent := (open_ne h).2.2.2.2

theorem isOpenDataState_ne_synReceived {st : conn.State} (h : IsOpenDataState st) :
    st ≠ .SynReceived := (open_ne h).2.2.1

theorem isOpenDataState_ne_timeWait {st : conn.State} (h : IsOpenDataState st) :
    st ≠ .TimeWait := (open_ne h).2.1

theorem synAck_mem_cw {cr : Bool} {t : Nat} {a : Agreed} {p : List Event}
    (h : Reply.synAck ∈ owedReplies a (cwOpt cr t p)) : Reply.synAck ∈ owedReplies a p := by
  cases cr with
  | false => exact h
  | true => exact TcpLayerTopRowSynUnacked.mem_snoc_noRx (e := Event.cwndReduced t) rfl h

theorem finAckOwed_of_tail {Bf Rn : Type} {row row1 r2 : conn.Conn Bf Rn}
    {now at' : U64} {a' : Bool}
    (old : FinAckOwed row)
    (hstate : row1.state = r2.state) (hstateR : r2.state = row.state)
    (hfin : row1.recv.fin = r2.recv.fin) (hfinR : r2.recv.fin = row.recv.fin)
    (hackR : r2.timers.ack = row.timers.ack)
    (howedR : r2.ack_owed = row.ack_owed)
    (htail : if r2.timers.ack.val ≤ now.val ∧ r2.timers.ack.val < seq.FAR.val
      then a' = true ∧ at' = seq.FAR
      else a' = r2.ack_owed ∧ at' = r2.timers.ack)
    (hack1 : row1.timers.ack = at')
    (howed1 : row1.ack_owed = a') :
    FinAckOwed row1 := by
  intro four ntw fin neFar
  rw [hack1] at neFar
  rw [howed1]
  split at htail
  · exact absurd htail.2 neFar
  · rw [htail.1, howedR]
    apply old (hstateR ▸ hstate ▸ four) (hstateR ▸ hstate ▸ ntw) (hfinR ▸ hfin ▸ fin)
    rw [← hackR, ← htail.2]
    exact neFar

theorem quiet_of_restKind {t : Nat} {e : Entry Msg}
    (h : RestKind t e) : TcpLayerTopRowRecovery.Quiet e := by
  rcases h with ⟨c, rfl⟩ | rfl | rfl | rfl
  · exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · exact ⟨Or.inr ⟨t, rfl⟩, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩

private theorem u64_le_far (u : U64) : u.val ≤ seq.FAR.val := by
  unfold seq.FAR; exact Nat.le_of_lt_succ u.hBounds

theorem u64_lt_far_iff (u : U64) : u.val < seq.FAR.val ↔ u ≠ seq.FAR :=
  ⟨fun h he => by rw [he] at h; exact Nat.lt_irrefl _ h,
   fun h => lt_of_le_of_ne (u64_le_far u)
     (fun he => h (UScalar.eq_of_val_eq he))⟩

theorem recordId_of_gen {Bf Rn : Type}
    {i : Usize} {r1 r2 : conn.Conn Bf Rn} (h : r1.generation = r2.generation) :
    slotRecordId i r1 = slotRecordId i r2 := by
  unfold slotRecordId tcpNameId; rw [h]

theorem lt32_of_nat_diff (a b : Nat) (h1 : a < b) (h2 : b - a < 2147483648) :
    TcpProtoSpec.lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  rw [TcpLayerArrive.lt32_nat]
  simp only [UInt32.toNat_ofNat', decide_eq_true_eq, Nat.reducePow]
  have ham : a % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  have hbm : b % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  have hdiv : a / 4294967296 ≤ b / 4294967296 := Nat.div_le_div_right (Nat.le_of_lt h1)
  have ha := (Nat.div_add_mod a 4294967296).symm
  have hb := (Nat.div_add_mod b 4294967296).symm
  have hmod : (b % 4294967296 + 4294967296 - a % 4294967296) % 4294967296 = b - a := by
    by_cases hle : a % 4294967296 ≤ b % 4294967296
    · have hdeq : b / 4294967296 = a / 4294967296 := by
        by_contra hne
        have hlt : a / 4294967296 + 1 ≤ b / 4294967296 := Nat.lt_of_le_of_ne hdiv (Ne.symm hne)
        have : 4294967296 ≤ b - a := by omega
        omega
      have hsub : b - a = b % 4294967296 - a % 4294967296 := by omega
      rw [show b % 4294967296 + 4294967296 - a % 4294967296 =
        (b % 4294967296 - a % 4294967296) + 4294967296 by omega]
      rw [Nat.add_mod_right, ← hsub]
      exact Nat.mod_eq_of_lt (by omega)
    · have hdeq : b / 4294967296 = a / 4294967296 + 1 := by
        by_cases h0 : b / 4294967296 = a / 4294967296
        · exfalso; omega
        · by_cases h1' : a / 4294967296 + 2 ≤ b / 4294967296
          · exfalso; omega
          · omega
      have hsub : b - a = b % 4294967296 + 4294967296 - a % 4294967296 := by omega
      rw [← hsub]
      exact Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  exact ⟨Nat.sub_pos_of_lt h1, h2⟩

theorem idleKept_now {B E : Type} {row rowI : conn.Conn B E} {now : U64}
    (hk : IdleKept row rowI now) : rowI.now = row.now := by
  rcases hk with rfl | ⟨_, r1, _, _, _, _, hr1, rfl, _⟩
  · rfl
  · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl

end Helpers

end TcpLayerTopDataArriveDuePlus
