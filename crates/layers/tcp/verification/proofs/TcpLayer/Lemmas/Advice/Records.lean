import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Advice.LogKept
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Note
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Frame

/-! # The records across a negative-advice entry

`recordsInv_snoc_advice`: the records of a table after one live row is written back with its
negative advice owed (`advised`) and its log gains the `.negativeAdvice` entry. The entry is quiet
(`rowRecords_of_icmp_note`) and no record reads the flag. The companion of `rel_snoc_advice`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath

set_option autoImplicit false

namespace TcpLayerTopAdviceEntry

variable {deviceMtu : Aeneas.Std.U32}

/-- **The row records across the advice entry.** -/
theorem rowRecords_snoc_advice {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {row : conn.Conn B E} {inc inc' : Inc Msg} {t : Nat}
    (old : RowRecords deviceMtu law row inc) (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.negativeAdvice t])
    (flag : inc.own.any Ev.isRebuilt = inc'.own.any Ev.isRebuilt := by cookie_flag) :
    RowRecords deviceMtu law (advised row) inc' := by
  obtain ⟨recovery, reads, path, sack⟩ :=
    TcpLayerTopHandshakeArriveIcmp.rowRecords_of_icmp_note row.changed row.soft_error row.reports old rfl
      (.inr (.inr (.inr ⟨t, rfl⟩))) agreed log (fun _ _ => nofun) flag
  refine ⟨rowRecovery_frame recovery [] (by rr_parts_by []) RFld.all (fun f _ => RFld.logKept_same rfl f)
      (by rr_fields),
    RowReads.frame reads [] (by parts_same) [] (by xparts_same) RObs.all
      (RObs.kept_of_eq rfl _) allStates (mem_allStates _) ?_,
    path.of_same (RowPathCong.same_state rfl) rfl rfl rfl rfl (fun _ => rfl),
    sack.of_same_hist id rfl (fun _ => rfl) rfl (Nat.le_refl _) rfl sack.first_owed sack.sack_dups_le
      (Nat.le_refl _)⟩
  reads_rest

variable {M B E W O : Type} {mem : memory.Memory M B E W O} {laws : TcpStorageLaws mem}

/-- **The records of the table across the advice entry.** -/
theorem recordsInv_snoc_advice {s s' : Tcp M B E W O} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row : conn.Conn B E} {init : List (Inc Msg)} {inc : Inc Msg} {t : Nat}
    (hold : RecordsInv deviceMtu laws s cs) (slot : SlotSome mem s at_ row)
    (update : TcpLayerTopTimersTickFrame.SlotUpdate mem s s' at_ (advised row))
    (four : HasFourTuple row.state) (selected : cs (slotRecordId at_ row) = init ++ [inc])
    (grown : ∀ n, cs' n = if n = slotRecordId at_ row then
      init ++ [{ inc with own := inc.own ++ [.entry (.negativeAdvice t)] }] else cs n) :
    RecordsInv deviceMtu laws s' cs' := by
  have log : entries (inc.carried ++ (inc.own ++ [.entry (.negativeAdvice t)])) =
      entries inc.log ++ [.negativeAdvice t] := TcpLayerTopFrame.appendOwn_entries inc _
  refine recordsInv_step hold update.count update.other
    (fun n other => (grown n).trans (ite_eq_right other)) slot update.at_row (fun old => ?_)
    (fun _ => .of_four four)
  rw [selected] at old
  rw [show slotRecordId at_ (advised row) = slotRecordId at_ row from rfl, grown, ite_eq_left rfl]
  exact old.of_snoc (rowRecords_snoc_advice · rfl log)
    (TcpLayerTopTimersTickCloseRow.orphanDeadlineStep_quiet log rfl rfl rfl rfl rfl rfl rfl)
    (retry := (·.of_silent_one rfl rfl rfl rfl rfl id rfl log rfl))
    (expiry := (·.frame_entries rfl rfl log rfl (TcpLayerSynExpiry.activeOpen_frame log rfl)
      (by simp [TcpLayerSynExpiry.Arm]) (by rw [rtoAfter_snoc])))

#print axioms recordsInv_snoc_advice

end TcpLayerTopAdviceEntry
