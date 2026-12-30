import LayerTcpAcceptance.ReadsTags
import LayerTcpAcceptance.SettleFormMeets
import LayerTcpAcceptance.StackCalls
import RfcFormTcpHeldSettings
import TcpLayer.Top.Calls.PreparedIsRow
import TcpLayer.Top.Join.WaitersTold

/-! # What the layers below say, kept by the relation of the release theorem

A segment put off for want of the next hop's IPv6 address (`putOff`), and a lookup of it that failed
(`failed`): each is an event of the log, and `GivesRel` holds after it. `row_of_waiting`: in every reading
of the log a connection that waits by it has a row with the mark of what it waits for, and it is told when
the lookup fails, if its reports are on (`toldOk`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}

section steps

variable {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

theorem GivesRel.putOff (given : GivesRel mem laws config key cookieKey deviceMtu s l h)
    {offered : Tcp M Bf Rn Rw Ow} {now : U64} {token : U128} {hd : fictionet_core.layer.Header Rd}
    (nonzero : token ≠ 0#u128) (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, offered)) :
    let r := settleForm config key cookieKey deviceMtu
    ∃ row marked next es, Tcp.prepared_is_row mem offered = ok row ∧
      (tcpTakes mem).LayerInst.waiting_for_v6 offered token = ok marked ∧
      (tcpTakes mem).LayerInst.deferred marked now = ok next ∧
      GivesRel mem laws config key cookieKey deviceMtu next (l ++ es)
        (h ++ [.waiting token.val, .deferred (callTime now)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      (row = true ↔ ∃ nm, .base (.resolution (.waiting token.val (some nm))) ∈ es) := by
  obtain ⟨row, marked, next, es, isRow, waited, deferred, rel, at_, onTime, named⟩ :=
    preparedIsRow token nonzero given.1 prepared
  obtain ⟨-, _, base⟩ := given.1
  obtain ⟨-, -, chosen⟩ :=
    TcpLayerTopTimersBurstHost.prepare_retry_flight_spec now base.1.toRel prepared
  have holders : HoldersKept mem s next :=
    ((RowsKept.refl s).of_prepare (laws := laws) prepared).holders.trans
      ((RowsRel.of_waiting laws ((chosen hd rfl).imp_right fun ⟨i, row, chose, slot, _⟩ => ⟨i, row, chose, slot⟩)
        waited deferred).mono fun _ _ _ kept => kept.1)
  dsimp only
  simp only [settleForm_clock]
  exact ⟨row, marked, next, es, isRow, waited, deferred,
    given.of_quiet rel holders fun a member => (List.not_mem_nil (show a ∈ [] from member)).elim,
    at_, onTime, named⟩

/-- `told` are the connections whose row has the mark and its reports on. -/
theorem GivesRel.failed (given : GivesRel mem laws config key cookieKey deviceMtu s l h) (now : U64)
    {token : U128} (nonzero : token ≠ 0#u128) :
    ∃ next told, (tcpTakes mem).LayerInst.failed_v6 s now token = ok next ∧ ToldFrom mem s token told ∧
      GivesRel mem laws config key cookieKey deviceMtu next
        (l ++ [.base (.resolution (.failed token.val told))]) (h ++ [.failed token.val]) := by
  obtain ⟨kept, _, base⟩ := given.1
  obtain ⟨next, told, run, from_, after⟩ := base.failed (lasting_settledBefore l) now token nonzero
  obtain ⟨_, counted⟩ := counted_of_rel given.1
  exact ⟨next, told, run, from_, given.of_quiet (step_base kept base after)
    ((RowsRel.of_failed laws counted run).mono fun _ _ _ same => same.1.toHeldAs)
    fun a member => (List.not_mem_nil (show a ∈ [] from member)).elim⟩

end steps

section waiting

variable {cs : Nat → List (Inc Msg)} {l : List TcpSettleEv} {nm : Nat} {c : TcpInit M Bf Rn Rw Ow}
  {s : Tcp M Bf Rn Rw Ow} {h : List LayerEvSettle} {token : U128}

/-- `Waiting` says that the last wait of `nm` still stands, and that `nm` is open now. -/
theorem Waiting.last {token : Nat} (waits : Waiting cs l nm token) :
    LastWait (project l) nm token ∧ (recordAt cs (toHostLog (project l)) nm).tcbs ≠ [] := by
  obtain ⟨before, after, split, noWait, noFail, noSent, open_⟩ := waits
  refine ⟨⟨before, after, split, noWait, noFail, fun ⟨x, tx, more, member, sent⟩ => noSent x tx more member sent⟩, ?_⟩
  rw [split]
  exact open_ after [] (List.append_nil _).symm

/-- A wait accounted for by a reading stays with its own incarnation. -/
private theorem Waiting.live
    (given : GivesRel mem laws (c.host mem) c.key c.cookieKey c.deviceMtu.val s l h)
    (reads : Reads mem c l cs) {token : Nat} (waits : Waiting cs l nm token) :
    LiveWait (project l) nm token := by
  obtain ⟨-, _, base, -, _, _, -, -, held, -⟩ := given.1
  obtain ⟨_, _, split, noWait, noFail, noSent, open_⟩ := waits
  exact held.live_of_continuous base.toRel reads.tags split ⟨noWait, noFail, noSent⟩ open_

theorem row_of_waiting
    (given : GivesRel mem laws (c.host mem) c.key c.cookieKey c.deviceMtu.val s l h) (reads : Reads mem c l cs)
    (waits : Waiting cs l nm token.val) :
    ∃ i row, SlotSome mem s i row ∧ slotRecordId i row = nm ∧ HasFourTuple row.state ∧
      row.incarnation.wait_v6 = token := by
  obtain ⟨-, _, base, -, _, -, -, -, held, -⟩ := given.1
  exact held.row base.toRel reads.tags (waits.live given reads) waits.last.2

/-- An open connection whose last segment did not go for want of `token` is told that the lookup failed, if its
reports are on. Its settings are the same in every reading. -/
theorem told_of_lastWait (given : GivesRel mem laws (c.host mem) c.key c.cookieKey c.deviceMtu.val s l h)
    (reads : Reads mem c l cs) {told : List Nat} (from_ : ToldFrom mem s token told) {last : Inc Msg}
    (waiting : Waiting cs l nm token.val)
    (is : lastLog (cs nm) = some last) (on : reportsOn tcpEndpointConfig (entries last.log) = true) :
    nm ∈ told := by
  have wait := waiting.live given reads
  have open_ := waiting.last.2
  obtain ⟨-, _, base, -, _, -, -, -, held, -⟩ := given.1
  have rel := base.toRel
  obtain ⟨own, ownReads, rows, -, -⟩ := rel.witness
  have named := held.named nm _ wait.last.logged
  have ownOpen := recordAt_same_reading rel ownReads rows reads.tags named ▸ open_
  obtain ⟨i, row, slot, rfl, four, -⟩ := held.row rel ownReads wait ownOpen
  obtain ⟨inc, ownLast, -, -⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows slot four
  have settings := (Uniq.settingsNow_of_held ownReads named (rel.opened.first _) ownLast (.inl ownOpen)).trans
    (Uniq.settingsNow_of_held reads.tags named (rel.opened.first _) (reads.last_of_open named is open_) (.inl open_)).symm
  refine held.told rel ownReads rows from_ wait ownOpen ownLast ?_
  unfold reportsOn at on ⊢
  rw [settings]
  exact on

theorem toldOk (given : GivesRel mem laws (c.host mem) c.key c.cookieKey c.deviceMtu.val s l h) (reads : Reads mem c l cs)
    {told : List Nat} (from_ : ToldFrom mem s token told) : ToldOk cs l token.val told := fun _ _ waits is on =>
  told_of_lastWait given reads from_ waits is on

end waiting

end TcpLayerAcceptance
