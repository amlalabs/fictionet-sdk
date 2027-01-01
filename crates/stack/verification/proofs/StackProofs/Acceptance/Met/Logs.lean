import StackProofs.Acceptance.EchoWrong
import StackProofs.Acceptance.LateWrong
import StackProofs.Acceptance.ProbeWrongAfterR2
import StackProofs.Acceptance.WrongAfterR2
import StackProofs.Acceptance.WrongBackOff
import StackProofs.Acceptance.WrongWake

/-! # Logs that a record has, and that the theorems on them refuse

Each example applies a theorem on one fixed log to the connection of a record that TCP's rules allow (`Stands`), so what is
refused can be read from a record. The logs are written by hand: they are no runs of our code. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept.Met

open HeldBack (settings offsets)
open Written

/-- The connection of this record is late at `now`. -/
private abbrev LateAt (seen : Nat → TcpEntries → Prop) (steps : List Move) (now : Nat) : Prop :=
  ConnectionNow offsets settings (records steps) connName fun c log => TcpLate seen c (entries log) now

private theorem late {seen : Nat → TcpEntries → Prop} {steps : List Move} {now : Nat} (stands : Stands steps)
    (is : TcpLate seen (connection steps) (logOf steps) now) : LateAt seen steps now :=
  stands.now (by rwa [entries_log])

/-- No segment of the connection of this record waits for its timer at `now`. -/
private abbrev NoneWaitsAt (steps : List Move) (now : Nat) : Prop :=
  ConnectionNow offsets settings (records steps) connName fun c log => ∀ x more, ¬ WaitsForTimer c.agreed (entries log) x more now

private theorem noneWaits {steps : List Move} {now : Nat} (stands : Stands steps)
    (none_ : ∀ x more, ¬ WaitsForTimer (connection steps).agreed (logOf steps) x more now) : NoneWaitsAt steps now :=
  stands.now (by rwa [entries_log])

variable (seen : Nat → TcpEntries → Prop)

example : LateAt seen putOffSteps 16000 := late putOff_stands (waitsForR2_refuted seen _ rfl _ (by decide))
example : LateAt seen outlivesSteps 32000 := late outlives_stands (outlivesR2_refuted seen _ rfl _)
example : LateAt seen (putsOffSteps 20) 37000 := late putsOff_stands (onlyPutsOff_refuted seen _ rfl _ (by decide))
example : LateAt seen crossedSteps 130000 := late crossed_stands (crossedUnanswered_refuted seen _ rfl _)
example : LateAt seen probeSteps 124022 := late probePutOff_stands (waitsForProbeR2_refuted seen _ rfl _ (by decide) (by decide))
example : LateAt seen probeSteps 125022 := late probePutOff_stands (neverExpires_refuted seen _ rfl _ (by decide))
example : LateAt seen againSteps 125022 := late expiresAgain_stands (outlivesProbeR2_refuted seen _ rfl _ (by decide))
example : LateAt seen stalledSteps 10030 := late stalled_stands (stopsAtEveryEcho_refuted seen _ rfl _ (by decide))
example : LateAt seen lostSteps 10030 := late lost_stands (neverResends_refuted seen _ rfl _ (by decide))
example : LateAt (pollsAt 2000) heldSteps 3002 := late held_stands (neverOverrides_refuted _ _ _ rfl (by decide))

/-- The host sends the text 1,100 ms after the poll at 2000 that found it. -/
example : ∃ steps, keeps 2000 3100 1100 = logOf steps ∧ Stands steps ∧
    ∃ now, TcpLate (pollsAt 2000) (connection steps) (keeps 2000 now 1100) now :=
  let ⟨steps, is, stands⟩ := keeps_stands
  ⟨steps, is, stands, keepsLong_refuted _ _ rfl _ (by decide)⟩

example : NoneWaitsAt silentSteps 1002 := noneWaits silent_stands (lost_silent_refuted _ le_rfl)
example : NoneWaitsAt expiredSteps 1001 := noneWaits expired_stands (expired_refuted _)
example : NoneWaitsAt backedOffSteps 17001 := noneWaits backedOff_stands (backedOff_refuted _ le_rfl)

/-- The host whose text waits from the first second on names no time to be called again. -/
example {g : Program} {step : Step} : ¬ WakesFor offsets settings (records (HeldBack.steps false .none)) g step 0 none :=
  neverNamesATime_refuted (text_waits _)

end StackAccept.Met
