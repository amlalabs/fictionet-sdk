import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Early
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Output.Tick
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickFrame
open TcpLayerTickRowForTake
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # Phase 4 (`TcpLayerTopTimersTickHost`): the host around a row's tick

* `slotUpdate_raise`: writing a row back through `row_mut` and raising the report
  and advice flags is a `SlotUpdate`;
* `output_tick_bumped`: `Conn::tick` first moves the row clock, so ticking a row whose
  clock was already moved gives the same row;
* `tick_row_quiet_rel`: the arrival tick when no timer is due (only the row clock
  moves) keeps `TcpTopRel` with nothing logged.
-/

/-- `Conn::tick` moves the row clock first: a row whose clock already moved ticks the
same. -/
theorem output_tick_bumped {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) :
    output.Conn.tick bR bM eR eM { row with now := if now > row.now then now else row.now } now =
      output.Conn.tick bR bM eR eM row now :=
  TcpEffect.tick_now_bumped bR bM eR eM row now

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

include laws in
/-- Writing `row1` back at `at_` and raising the flags from it is a slot update. -/
theorem slotUpdate_raise {s : Tcp M Bf Rn Rw Ow} {at_ : Usize} {row row1 : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back)) :
    SlotUpdate mem s (raiseFlags row1 { s with rows := back (some row1) }) at_ row1 := by
  obtain ⟨hcnt, hread⟩ := laws.rows.2.1 s.rows at_ row back hmut row1
  exact
    { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl, key_eq := rfl, turn := rfl,
      deferred_mask := rfl, deferred_at := rfl
      count := hcnt
      other := fun j hj => by
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row1)) j = _
        rw [hread j]; simp [hj]
      at_row := by
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row1)) at_ = _
        rw [hread at_]; simp }

theorem raiseFlags_ro {s2 : Tcp M Bf Rn Rw Ow} {row1 : conn.Conn Bf Rn} :
    s2.reports_owed = true → (raiseFlags row1 s2).reports_owed = true := by
  intro h; unfold raiseFlags; simp [h]

theorem raiseFlags_ao {s2 : Tcp M Bf Rn Rw Ow} {row1 : conn.Conn Bf Rn} :
    s2.advice_owed = true → (raiseFlags row1 s2).advice_owed = true := by
  intro h; unfold raiseFlags; simp [h]

/-- **The quiet arrival tick**, at a named witness `cs`. No timer is due: only the row
clock moves to `now` (the host clock); nothing is logged, and `cs` still reads the log. -/
theorem tick_row_quiet_rel_with_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {cs : Nat → List (Inc Msg)}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back)) :
    let row0 : conn.Conn Bf Rn := { row with now := if now > row.now then now else row.now }
    let after := raiseFlags row0 { s with rows := back (some row0) }
    TcpTopRel mem laws config key cookieKey deviceMtu after l h ∧ RowsInv mem laws config key cookieKey deviceMtu after cs l ∧
      NotBeforeInv deviceMtu mem laws after cs l ∧ DueInv deviceMtu mem laws after cs l := by
  intro row0 after
  have hup := slotUpdate_raise (laws := laws) (row1 := row0) hmut
  have hle : row.now.val ≤ row0.now.val := by
    change row.now.val ≤ (if now > row.now then now else row.now).val
    split
    · rename_i hg; have : row.now.val < now.val := hg; omega
    · exact le_refl _
  have hclk : row0.now.val ≤ s.clock.val := by
    change (if now > row.now then now else row.now).val ≤ s.clock.val
    have := hRel.clock_inv.row_now_le at_ row hslot
    split
    · rw [hnow]
    · exact this
  exact rel_of_slot_update_with_records hRel reads rows notBefore due hslot hup raiseFlags_ro
    raiseFlags_ao rfl rfl rfl rfl rfl rfl rfl rfl
    (fun inc hm => TcpLayerTopTimersTickRfc.rmi_now_bump hm hle)
    (fun hold => slotInv_host (slotInv_now_bump hold hle hclk) hup.clock raiseFlags_ro raiseFlags_ao)

/-- **The quiet arrival tick.** No timer is due: only the row clock moves to `now`
(the host clock); nothing is logged. -/
theorem tick_row_quiet_rel {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back)) :
    let row0 : conn.Conn Bf Rn := { row with now := if now > row.now then now else row.now }
    TcpTopRel mem laws config key cookieKey deviceMtu (raiseFlags row0 { s with rows := back (some row0) }) l h := by
  obtain ⟨cs, reads, rows, notBefore, due⟩ := hRel.witness
  exact (tick_row_quiet_rel_with_records hRel reads rows notBefore due hnow hslot hmut).1

end
end TcpLayerTopTimersTickHost
