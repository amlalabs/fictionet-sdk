import LayerTcpAcceptance.SettleAnswers
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.ReceiveGives.Quiet
import TcpLayer.Lemmas.Readings.OpenRow
import TcpLayer.Top.Answers.Reading
import TcpLayer.Top.Calls.Relation

/-! # A place waits exactly when its row rests -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop
open TcpLayerAnswers (fin_of_closing)
open TcpLayerTopDataUserHelpers (peerFinSeq_none_of_peerSyn_none)

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
  {cs : Nat → List (Inc Msg)}

/-- A place rests exactly when its connection waits, in every reading of the log. -/
theorem placeWaits_iff (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey)) {at_ : Usize} :
    PlaceRests mem s at_ ↔ PlaceWaits cs l at_.val := by
  obtain ⟨-, _, base, named, -⟩ := rel
  obtain ⟨own, ownReads, rows, -⟩ := base.witness
  -- The last log of a row with a connection, in the reading `cs`.
  have last {i row} (slot : SlotSome mem s i row) (four : HasFourTuple row.state) :
      slotRecordId i row ∈ names (toHostLog (project l)) ∧ ∃ d,
        current (cs (slotRecordId i row)) (subLog (slotRecordId i row) (toHostLog (project l))).length = some (d, d.log) ∧
          ended d.proto = false ∧ (timeWait d.agreed d.proto = true ↔ row.state = .TimeWait) ∧
          (row.state = .TimeWait → row.orphaned = true → releasedIn d.log = true) := by
    obtain ⟨inc, active, -⟩ := active_of_open rows.1 slot fun shut => by rw [shut] at four; exact four
    obtain ⟨d, last, -, agree, -, -, -, released, proto⟩ := open_every_reading base.toRel ownReads rows.1 reads active
    have length := congrArg List.length (reads.1 _ active.in_names).2.2.2.2.2.1
    rw [List.length_map] at length
    refine ⟨active.in_names, d, length ▸ Uniq.current_last _ _ last,
      (Uniq.ended_protoRel proto).symm.trans active.2.2.2.not_ended, ?_, fun waits gone =>
        released (active.2.2.2.orphan_release four (fin_of_closing active (by rw [show row.incarnation.state = _ from waits]; trivial)) gone).releasedOpen⟩
    rw [← agree.timeWait, (active.2.2.2.state_sync four).1]
    cases row.state <;> simp
  constructor
  · rintro ⟨row, read, gone, waits⟩
    have slot := slotSome_of_read laws (rows.1.count_ok.imp fun _ found => found.1) read
    obtain ⟨inside, d, now, goes, same, released⟩ := last slot (by rw [conn.Conn.state, waits]; trivial)
    exact ⟨_, inside, slotRecordId_row .., d, d.log, now, goes, same.mpr waits, released waits gone⟩
  · rintro ⟨nm, inside, place, c, log, now, goes, waits, gone⟩
    have ofName := reads.1 nm inside
    obtain ⟨d, isLast⟩ : ∃ d, (cs nm).getLast? = some d := by
      obtain ⟨⟨_, _, is, -⟩, -⟩ := ofName
      exact ⟨_, List.getLast?_eq_some_getLast (by rw [is]; exact List.cons_ne_nil _ _)⟩
    have length := congrArg List.length ofName.2.2.2.2.2.1
    rw [List.length_map] at length
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (now.symm.trans (length ▸ Uniq.current_last _ _ isLast)))
    have begun : phase c.agreed c.proto ≠ .start := fun start => by
      obtain ⟨_, _, _, trace⟩ := ofName.2.2.2.2.2.2.2.2 c (List.mem_of_getLast? isLast)
      have unheard : peerSyn c.proto = none := by
        have := (Uniq.phase_eq_start_iff c.agreed c.proto).symm.trans (beq_iff_eq.mpr start)
        simpa using (Bool.and_eq_true_iff.mp this).1
      have waits : timeWait c.agreed c.proto = true := waits
      rw [timeWait, peerFinSeq_none_of_peerSyn_none c.agreed c.proto (fun _ => trace.valid_trace.event_ok) unheard,
        Option.isSome_none, Bool.and_false] at waits
      cases waits
    have holds : (recordAt cs (toHostLog (project l)) nm).tcbs ≠ [] := by
      have goes : ended c.proto = false := goes
      rw [Uniq.recordAt_tcbs ofName isLast]
      simp [Uniq.tcbsOf, goes, begun]
    rw [recordAt_same_reading base.toRel ownReads rows.1 reads inside] at holds
    rcases TcpLayerTopHandshakeArriveDispatch.recordAt_of_mem_names ownReads rows.1 inside with
      none_ | ⟨_, _, _, _, _, none_⟩ | ⟨i, row, slot, rfl, four, -⟩
    · exact (holds (by rw [none_])).elim
    · exact (holds (by rw [none_])).elim
    · obtain ⟨-, d, now', -, same, -⟩ := last slot four
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (now.symm.trans now'))
      obtain ⟨entry, logged, releases⟩ := List.any_eq_true.mp gone
      obtain rfl : i = at_ := UScalar.eq_of_val_eq ((slotRecordId_row ..).symm.trans place)
      refine ⟨row, slot.choose_spec.2.2, (named.rows i row slot).released.mpr ?_, same.mp waits⟩
      cases entry with
      | user t call =>
        cases call <;> cases releases
        obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp (List.mem_of_getLast? isLast)
        have event := Uniq.user_entry_mem (Uniq.rebuilt_call_not_mem ofName at_) logged
        obtain ⟨x, member, is⟩ := List.mem_map.mp ((Uniq.events_of_tl ofName k c at_ _ event).resolve_right fun ⟨_, _, is⟩ => nomatch is)
        exact ⟨x, member, t, is⟩
      | _ => cases releases

end TcpLayerAcceptance
