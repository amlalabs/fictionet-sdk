import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Refusals.OwedRow
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.RowRuns
import TcpLayer.Lemmas.SendsNoText

/-! # TCP sends no text again that the peer reported (`SkipsReported`)

Only a step that hands a segment down has to show it (`SkipsReported.of_silent`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {sackRuns : Nat → Nat} {s next : Tcp M Bf Rn Rw Ow} {log es : List (CallsEv Msg)} {h h' : List LayerEv}

/-- No text is sent again that the peer reported (`HostSackedSkipOk`), for rows with `sackRuns` places for runs. -/
abbrev SkipsReported (sackRuns : Nat → Nat) (config : memory.Config) (key : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (deviceMtu : U32) (log : List (CallsEv Msg)) : Prop :=
  HostSackedSkipOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig sackRuns log
    (tcpCookieTags cookieKey)

/-- A step from the log `log` that logs `es` sends no reported text. -/
abbrev SkipsKept (sackRuns : Nat → Nat) (config : memory.Config) (key : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (deviceMtu : U32) (log es : List (CallsEv Msg)) : Prop :=
  SkipsReported sackRuns config key cookieKey deviceMtu log →
    SkipsReported sackRuns config key cookieKey deviceMtu (log ++ es)

/-- A step that sends no text keeps it. -/
theorem SkipsReported.append (skips : SkipsReported sackRuns config key cookieKey deviceMtu log)
    (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h) (quiet : SendsNoText es) :
    SkipsReported sackRuns config key cookieKey deviceMtu (log ++ es) := by
  obtain ⟨_, reads, rows, -⟩ := before.witness
  exact HostSackedSkipOk.append skips reads (TcpLayerTopRefusals.cleanStarts rows.1) quiet

/-- A step that hands nothing down keeps it. -/
theorem SkipsReported.of_silent (skips : SkipsReported sackRuns config key cookieKey deviceMtu log)
    (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (after : TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ es) h')
    (silent : downs h' = downs h) : SkipsReported sackRuns config key cookieKey deviceMtu (log ++ es) := by
  obtain ⟨_, reads', -⟩ := after.witness
  have made := after.kept.down.length_eq
  rw [silent, before.kept.down.length_eq, Rfc.madeDown, Rfc.madeDown, List.flatMap_append, List.length_append] at made
  exact SkipsReported.append skips before
    (sendsNoText_of_down reads' (fun e member => after.clock_inv.owed_resets e (List.mem_append_right _ member))
      (List.length_eq_zero_iff.mp (Nat.add_eq_left.mp made.symm)))

/-- The row that a name is of. -/
theorem nameRow_slotRecordId (at_ : Usize) (row : conn.Conn Bf Rn) : nameRow (slotRecordId at_ row) = at_.val := by
  have small : row.generation.val < 2 ^ 64 := row.generation.hBounds
  change (at_.val * 2 ^ 64 + row.generation.val) / 2 ^ 64 = at_.val
  omega

/-- A step of one row sends no reported text when the log of its connection shows none. -/
theorem SkipsKept.of_slot {cs cs' : Nat → List (Inc Msg)} {time : Nat} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc' : Inc Msg}
    (step : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s next cs cs' log es time at_ row row' init inc inc')
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog log) cs
      (tcpCookieTags cookieKey))
    (reads' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (log ++ es)) cs' (tcpCookieTags cookieKey))
    (rows' : RowsInv mem laws config key cookieKey deviceMtu next cs' (log ++ es))
    (grown : SackedSkipOk ((runsLaw laws).view row.sacked.rows).length inc.agreed (entries inc.log) →
      SackedSkipOk ((runsLaw laws).view row.sacked.rows).length inc'.agreed (entries inc'.log)) :
    SkipsKept (rowRuns mem s.rows) config key cookieKey deviceMtu log es := by
  intro skips
  have read := hostSackedSkipOk_of_reading (sackRuns := rowRuns mem s.rows) (es := []) reads' (TcpLayerTopRefusals.cleanStarts rows')
    fun n named c member => ?_
  · rwa [List.append_nil] at read
  have before := skips cs reads n ((TcpLayerTopFrameHost.names_after step n).mp named)
  by_cases same : n = slotRecordId at_ row
  · subst same
    obtain ⟨_, _, _, held⟩ := step.slot
    rw [nameRow_slotRecordId, TcpLayerSackInv.rowRuns_of_read laws held] at before ⊢
    rw [step.cs_nm] at before
    rw [step.cs'_nm] at member
    rcases List.mem_append.mp member with old | new
    · exact before c (List.mem_append_left _ old)
    · obtain rfl := List.mem_singleton.mp new
      exact grown (before inc (List.mem_append_right _ (List.mem_singleton_self _)))
  · rw [step.cs'_other n same] at member
    exact before c member

/-- The log of a connection that sends a segment without reported text. -/
theorem sackedSkipOk_sent {places : Nat} {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (old : SackedSkipOk places inc.agreed (entries inc.log))
    (skips : SackedSkipAtSend places inc.agreed (entries inc.log) tx) :
    SackedSkipOk places inc.agreed (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) := by
  rw [TcpLayerTopFrame.appendOwn_entries]
  exact sackedSkipOk_snoc.mpr ⟨old, fun _ _ same => by cases same; exact skips⟩

end TcpLayerTopRowsInvPlus
