import TcpLayer.Top.Join.NamesSteps

/-! # The names after a step on a row of the table

The table writes to a row and reads from it without a host call. The history reads such a
step as the SEND or the RECEIVE of the host, which gives no name and takes no setting. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {settled : Nat → Nat → Prop} {before after : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}

/-- A write that keeps who holds each row, with no event. -/
theorem NamesOk.of_same_log (ok : NamesOk mem settled before l) (kept : HoldersKept mem before after) :
    NamesOk mem settled after l where
  refused := ok.refused
  names nm := (ok.names nm).imp id (.imp id (·.of_kept kept))
  numbered i row slot given := by
    obtain ⟨old, prior, same, _⟩ := kept.back i row slot
    have id_ : slotRecordId i row = slotRecordId i old := by unfold slotRecordId; rw [same]
    exact id_ ▸ ok.numbered i old prior (same ▸ given)
  opened := ok.opened
  counted := ok.counted
  released i row slot gone := by
    obtain ⟨old, prior, _, owned, over, _⟩ := kept.back i row slot
    exact over (ok.released i old prior (owned.symm.trans gone))
  rows i row slot := by
    obtain ⟨old, prior, same, owned, _, closed, drained⟩ := kept.back i row slot
    simpa only [List.append_nil] using (ok.rows i old prior).of_same (es := []) same owned closed drained
      (fun _ _ => not_nameGiven_nil) NoneGiveUp.nil.unreleased fun _ _ => .nil

/-- The calls that the table makes on a row itself. -/
def OnRow (call : fictionet_interface_streams.tcp.TcpHostCall) : Prop :=
  (∃ nm count urgent, call = .SendWritten nm count urgent) ∨ ∃ nm count, call = .ReceiveRead nm count

theorem NamesOk.of_row_step (ok : NamesOk mem settled before l) (lasting : Lasting settled)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu before l h) {q : HostQ} {x : HostA} (onRow : OnRow q.1)
    (rel' : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ es)
      (h ++ [.above (.call q), .up (.answer x)]))
    (rows : RowsTaken mem (takenAt q.1 x.1) before after) {t : Nat}
    (timed : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At t es)
    (receive : ∀ nm count, q.1 = .ReceiveRead nm count → ∀ e ∈ es, e.receiveQuiet = false → es = [e] ∧ ∀ row,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows nm.row = .ok (some row) →
      TcpEffect.ownsName row nm.generation → tcpNameId nm ∉ HostForm.names (toHostLog l)) :
    NamesOk mem settled after (l ++ es) := by
  obtain ⟨call, data⟩ := q
  have opensNone : opensCall call = false := by
    rcases onRow with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  refine ok.of_call lasting rel rel' (.kept rows (fun opens => by rw [opensNone] at opens; cases opens)
    fun who same => ?_) receive (ok.opened.step rel' timed fun nm e member y is setting => ?_)
  · rcases onRow with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases same
  · obtain ⟨_, _, c, -, set, asked⟩ := setting_of_mem member is setting
    have above : es.flatMap CallsEv.above = tookAbove tcpReading h [.above (.call (call, data)), .up (.answer x)] :=
      (rel.kept.step rel'.kept).2.1
    rw [above] at asked
    have one : ∀ a ∈ tookAbove tcpReading h [.above (.call (call, data)), .up (.answer x)],
        a = tcpReading.above (ups h) (.call (call, data)) := fun a inside => by simpa [tookAbove] using inside
    rcases onRow with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases asked with asks | ⟨_, asks⟩ <;>
      have same := one _ asks <;> cases c <;> first | (cases set; done) | cases same

#print axioms NamesOk.of_row_step

end TcpLayerTopJoin
