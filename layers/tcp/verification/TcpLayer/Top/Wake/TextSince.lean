import TcpLayer.Lemmas.Late.Clock
import TcpLayer.Lemmas.Late.Connection
import TcpLayer.Lemmas.Late.TextFrom
import TcpLayer.Lemmas.Late.WaitingRow
import TcpLayer.Top.Calls.OpenNow
import TcpLayer.Top.Wake.PutOff

/-! # Since when the text of a connection waits for a larger window

`TextSince mem s nm since`: the row of the connection counts the wait of its text from `since` at the latest, and
SND.UNA has stood since then. It holds of the segment that came while the text went on waiting
(`text_since_of_arrival`), and of the host's clock while the wake is past it (`text_since_now`), as it is after a poll
that leaves the host nothing to send. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo TcpLayerRtoWhole TcpLayerEcnEcho

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {w : U64}

/-- The text of the connection `nm` has waited since `since` at the latest. -/
def TextSince (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (nm since : Nat) : Prop :=
  ∃ i row, SlotSome mem s i row ∧ slotRecordId i row = nm ∧ TcpLayerLate.TextFrom row since

theorem TextSince.later {nm since later : Nat} (from_ : TextSince mem s nm since) (le : since ≤ later) :
    TextSince mem s nm later :=
  let ⟨i, row, slot, called, waits⟩ := from_
  ⟨i, row, slot, called, waits.later le⟩

/-- In the invariant's reading of the row's log the text waits as in any other, from the same entry on. -/
theorem text_row {l : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {own cs : Nat → List (Inc Msg)}
    (reads₀ : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) own (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s own l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option inc.agreed inc.proto) (waits : TextWaits inc.agreed (entries inc.log)) :
    ∃ i row inc₀, ActiveRowInc deviceMtu mem laws s own l i row inc₀ ∧ slotRecordId i row = nm ∧
      HasFourTuple row.state ∧ TextWaits inc₀.agreed (entries inc₀.log) ∧
      ∀ {k e}, StoodFrom (TextWaits inc.agreed) (entries inc.log) (k + 1) → (entries inc.log)[k]? = some e →
        ∃ j, StoodFrom (TextWaits inc₀.agreed) (entries inc₀.log) (j + 1) ∧ (entries inc₀.log)[j]? = some e := by
  obtain ⟨i, row, inc₀, active, called, four, -, front₁, front₂, tail, log₁, log₂, one, along⟩ :=
    TcpLayerLate.row_of_wait rel reads₀ rows reads named member live first took waits.1
  have alike (n : Nat) (there : TextWaits inc.agreed (front₂ ++ tail.take n)) :
      TextWaits inc₀.agreed (front₁ ++ tail.take n) :=
    TcpLayerLate.textWaits_alike (along n).1.1 (along n).2 there
  have now_ := alike tail.length
  rw [List.take_length, ← log₁, ← log₂] at now_
  refine ⟨i, row, inc₀, active, called, four, now_ waits, fun stood at_ => ?_⟩
  rw [log₂] at stood at_
  rw [log₁]
  exact TcpLayerLate.stood_alike one alike (fun _ waits => waits.1.1) stood at_

/-- A segment that arrived left the text waiting. -/
theorem text_since_of_arrival (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false) {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option c.agreed (proj (entries log))) {k : Nat} {x : Rx} {m : RecvMore}
    (stood : StoodFrom (TextWaits c.agreed) (entries log) (k + 1))
    (from_ : (entries log)[k]? = some (.received x m)) : TextSince mem s nm x.t := by
  obtain ⟨-, _, inv, -⟩ := id rel
  obtain ⟨member, rfl⟩ := open_now reads named now_
  obtain ⟨own, reads₀, rows, -, due⟩ := inv.witness
  obtain ⟨i, row, inc, active, called, four, waits, alike⟩ :=
    text_row inv.toRel reads₀ rows.rows reads named member live first took stood.now
  obtain ⟨j, stood₀, from₀⟩ := alike stood from_
  have window := due.window_waits i row inc active
  have open_ : row.state ≠ .TimeWait := by
    rcases (TcpLayerLate.waits_open inv.toRel rows.rows active four waits.1).2 with is | is | is | is | is | is <;>
      rw [is] <;> nofun
  exact ⟨i, row, active.1, called, window.since open_ false j _ ⟨stood₀.1, fun n low high =>
    have waits := stood₀.2 n low high
    ⟨⟨waits.1.1, waits.1.2.1⟩, waits.2.2⟩⟩ from₀, window.text j x m stood₀ from₀⟩

/-- Text that waits now has waited since the host's time at the latest, or its persist timer stands still and its row
owes it, with no first segment put off. -/
theorem text_since_or_owed (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false) {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option c.agreed (proj (entries log))) (waits : TextWaits c.agreed (entries log)) :
    TextSince mem s nm s.clock.val ∨ ∃ i row, SlotSome mem s i row ∧ slotRecordId i row = nm ∧ row.state ≠ .Closed ∧
      row.retrans.first_handoff = .None ∧ row.timers.persist = seq.FAR ∧ row.owes = true ∧ OwesNow mem row := by
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨member, rfl⟩ := open_now reads named now_
  have host := inv.toRel
  obtain ⟨own, reads₀, rows, -, due⟩ := inv.witness
  obtain ⟨i, row, inc, active, called, four, waits, -⟩ :=
    text_row host reads₀ rows.rows reads named member live first took waits
  have window := due.window_waits i row inc active
  have live : row.state ≠ .TimeWait := by
    rcases (TcpLayerLate.waits_open host rows.rows active four waits.1).2 with h | h | h | h | h | h <;> rw [h] <;> nofun
  have since (timed : TextWaitsFrom row row.now.val) : TextSince mem s nm s.clock.val :=
    have clock := host.clock_inv.row_now_le i row active.1
    ⟨i, row, active.1, called, ((rows.rows.slot_wf i row active.1).connected four).una_since.trans clock, timed.later clock⟩
  cases handoff : row.retrans.first_handoff with
  | Deferred => exact .inl (since (window.put_off live waits handoff))
  | None =>
    rcases window.timed live ⟨⟨waits.1.1, waits.1.2.1⟩, waits.2.2⟩ handoff with ⟨far, owes⟩ | timed
    · exact .inr ⟨i, row, active.1, called, active.2.1, handoff, far, owes waits,
        TcpLayerLate.owes_now host rows.rows active four waits.1 (.inl (owes waits))⟩
    · exact .inl (since timed)

/-- Text that waits now has waited since the host's time at the latest, or TCP asks for a poll by that time, or the
layer below put the connection off. -/
theorem text_since_now (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false) {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option c.agreed (proj (entries log))) (waits : TextWaits c.agreed (entries log)) :
    TextSince mem s nm s.clock.val ∨ w.val ≤ s.clock.val ∨ PutOff mem s nm := by
  refine (text_since_or_owed rel reads named now_ live first took waits).imp_right
    fun ⟨i, row, slot, called, open_, -, -, -, owes⟩ => ?_
  by_cases putOff : RowPutOff s row
  · exact .inr ⟨putOff.2, i, row, slot, called, open_, putOff.1⟩
  · obtain ⟨-, _, inv, -⟩ := rel
    obtain ⟨own, -, rows, -⟩ := inv.witness
    have zero := ((wake_row rows.rows inv.toRel.host_queue slot open_ run).1 putOff).2 owes
    exact .inl (zero ▸ Nat.zero_le _)

end TcpTop
