import LayerTcpAcceptance.SendBuffers
import LayerTcpAcceptance.StackCalls
import TcpLayer.Lemmas.Data.Send.FreeRunsLeft
import TcpLayer.Lemmas.Frame.SendHeldWrite
import TcpLayer.Lemmas.NoHangs.Fixed.Host
import TcpLayer.Top.Join.RowsHeldRel

/-! # The free send room, whatever the caller leaves in it

`send_room` hands out the free room of a name's send buffer. Whatever octets the caller leaves there,
the host stands for the log it stood for: no call was made. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop TcpLayerNoHangs TcpLayerTopFrameSendHeld TcpLayerTopDataSendRoom
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {c : TcpInit M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

theorem SizedRel.of_rowsHeld (given : SizedRel mem laws c s l h) {rows : Rw} (held : RowsHeld mem laws s rows) :
    SizedRel mem laws c { s with rows := rows } l h := by
  obtain ⟨gives, start, made, kept⟩ := given
  have after := gives.of_quiet (es := []) (xs := [])
    (by simpa only [List.append_nil] using gives.1.of_rowsHeld held) (RowsKept.of_rowsHeld held).holders
    fun a member => (List.not_mem_nil (show a ∈ [] from member)).elim
  exact ⟨by simpa only [List.append_nil] using after, start, made,
    kept.of_frame held.count rfl (placeTicks_of_rowsHeld laws held)⟩

theorem SizedRel.rows (given : SizedRel mem laws c s l h) :
    ∃ cs, RowsInv mem laws c.config c.key c.cookieKey c.deviceMtu.val s cs (project l) := by
  obtain ⟨⟨⟨-, _, base, -⟩, -⟩, -⟩ := given
  obtain ⟨cs, _, rows, -⟩ := base.witness
  exact ⟨cs, rows.1⟩

theorem SizedRel.room (given : SizedRel mem laws c s l h) (who : TcpName) :
    ∃ o back, stream.Tcp.send_room mem s who = ok (o, back) ∧
      ∀ left, SameRuns o left → SizedRel mem laws c (back left) l h := by
  obtain ⟨seated, back, read, select⟩ := laws.rows.1 s.rows who.row
  cases seated with
  | none =>
    refine ⟨none, _, (TcpEffect.send_room_effect mem s who _ _).mpr
      (.missing (named := (TcpEffect.named_mut_effect mem s who _ _).mpr (.missing (lookup := select)))), fun _ _ => ?_⟩
    rw [laws.rows.2.2.2 _ _ _ select]
    exact given
  | some row =>
    by_cases live : TcpEffect.namesLiveRow who row
    · have present := slotSome_of_read laws (counted_of_rel given.1.1) read
      obtain ⟨_, rows⟩ := given.rows
      obtain ⟨runs, put, free, left⟩ :=
        free_runs_left (bufLaw laws) row.send_buffer (rows.slot_wf who.row row present).send_ring
      refine ⟨runs, _, (TcpEffect.send_room_effect mem s who _ _).mpr
        (.live (named := (TcpEffect.named_mut_effect mem s who _ _).mpr (.live (lookup := select) (current := live)))
          (free := free)), fun after same => ?_⟩
      obtain ⟨r', put', kept, len, bytes⟩ := left after same
      rw [put']
      exact given.of_rowsHeld (.of_write select ⟨r'.storage, by rw [← kept], len, bytes⟩)
    · exact ⟨none, _, (TcpEffect.send_room_effect mem s who _ _).mpr
        (.missing (named := (TcpEffect.named_mut_effect mem s who _ _).mpr (.stale (lookup := select) (expired := live)))),
        fun _ _ => given.of_rowsHeld (.of_write select (.refl row))⟩

/-- The clause of `BelowOk`. -/
theorem SizedRel.roomOk (given : SizedRel mem laws c s l h) (who : TcpName) :
    ∃ o back, stream.Tcp.send_room mem s who = ok (o, back) ∧
      match o with
      | none => SizedRel mem laws c (back none) l h
      | some (first, second) => ∀ first' second' : Slice U8, first'.length = first.length →
          second'.length = second.length → SizedRel mem laws c (back (some (first', second'))) l h := by
  obtain ⟨o, back, run, left⟩ := given.room who
  refine ⟨o, back, run, ?_⟩
  cases o with
  | none => exact left none trivial
  | some _ => exact fun first' second' first second => left (some (first', second')) ⟨first, second⟩

end TcpLayerAcceptance
