import TcpLayer.Lemmas.Close.FinNeedsClose
import TcpLayer.Top.Calls.ActiveLog
import TcpLayer.Top.Calls.DialNow
import TcpLayer.Top.Calls.LeftEntry
import TcpLayer.Top.Calls.RowStatus
import TcpLayer.Top.Calls.UnheardOver

/-! # What the user did of a connection whose row is in TIME-WAIT or in LISTEN

A connection gets to TIME-WAIT after the user's CLOSE alone (`TcpRel.left_of_timeWait`, RFC 9293 3.3.2), and one that
was opened actively is never in LISTEN (`TcpRel.not_listen_of_active`, 3.10.1). TCP takes back no memory, so where the
user left a connection, the user made a call (`TcpRel.asked_of_userLeft`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {nm : TcpName} {row : conn.Conn Bf Rn}

theorem TcpRel.left_of_timeWait (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (empty : ListensEmpty mem s)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (named : row.generation = nm.generation) (waits : row.incarnation.state = .TimeWait) :
    ∃ x ∈ subLog (tcpNameId nm) (toHostLog (project l)), UserLeft x.ev := by
  have open_ : row.incarnation.state ≠ .Closed := by rw [waits]; exact nofun
  obtain ⟨cs, c, log, inNames, reads, now, -, -⟩ :=
    active_connectionLog (P := fun _ _ => True) rel read named open_ fun _ _ _ _ _ => trivial
  obtain ⟨-, state⟩ := open_row_state rel empty read named open_ reads now
  rw [waits] at state
  have record := reads.1 _ inNames
  obtain ⟨inside, rfl⟩ := TcpLayerRowAsLog.current_is_last record now
  obtain ⟨_, -, -, trace⟩ := record.2.2.2.2.2.2.2.2 c inside
  have fin : (ourFinSeq (proj (entries c.log))).isSome = true := by
    have acked := state.2.1
    unfold timeWait ourFinAcked at acked
    cases is : ourFinSeq (proj (entries c.log)) <;> simp_all
  obtain ⟨e, member, is⟩ := List.any_eq_true.mp (TcpLayerTopCloseFin.closeCall_of_fin trace fin)
  obtain ⟨t, rfl⟩ : ∃ t, e = .user t .close := by
    cases e with
    | user t call => cases call <;> first | exact ⟨t, rfl⟩ | cases is
    | _ => cases is
  obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨x, told, is⟩ := TcpLayerRowAsLog.user_told record k c at_ member
  exact ⟨x, told, by rw [is]; exact .inl rfl⟩

theorem TcpRel.not_listen_of_active (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (empty : ListensEmpty mem s)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (named : row.generation = nm.generation) {t : Nat} {pair : Option (Lookup.Pair Address)} {here : Address}
    {port : UInt16} {remote : Lookup.Socket Address} {b : Bool} {route : Option (List Nat)}
    (opened : .conn (tcpNameId nm)
      ⟨pair, some (.active port remote), .entry (.user t (.openActive (some here) b route))⟩ ∈ toHostLog (project l)) :
    row.incarnation.state ≠ .Listen := by
  intro listens
  obtain ⟨i, place⟩ := List.mem_iff_getElem?.mp opened
  obtain ⟨cs, c, reads, now, -, stands⟩ := dial_now rel (·.headD 0) (fun _ _ => rfl) place
  obtain ⟨going, state⟩ := open_row_state rel empty read named (by rw [listens]; exact nofun) reads now
  rw [listens] at state
  rcases stands with over | ⟨-, begun | active, -⟩
  · exact nomatch going.symm.trans over
  · exact begun state.1
  · exact nomatch state.2.2.symm.trans (asked_of_active active)

/-- No connection ends because a resource manager asked for it. -/
theorem TcpRel.nothing_reclaimed (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (nm : Nat)
    (x : Tagged fictionet_interface_datagrams.IcmpMessage) (t : Nat) (entry : .conn nm x ∈ toHostLog (project l)) :
    x.ev ≠ .entry (.reclaimed t) := by
  obtain ⟨-, _, base, -⟩ := rel
  exact base.only_logged.nothing_reclaimed nm x t entry

theorem TcpRel.asked_of_userLeft (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm : Nat}
    {x : Tagged fictionet_interface_datagrams.IcmpMessage} (entry : .conn nm x ∈ toHostLog (project l))
    (left : UserLeft x.ev) : ∃ t user, x.ev = .entry (.user t user) ∧ Leaves user.toAsk := by
  unfold UserLeft at left
  split at left
  · next t user is => exact ⟨t, user, is, by rcases left with rfl | rfl | rfl | ⟨_, rfl⟩ <;> trivial⟩
  · next t is => exact (rel.nothing_reclaimed nm x t entry is).elim
  · exact left.elim

#print axioms TcpRel.left_of_timeWait
#print axioms TcpRel.not_listen_of_active
#print axioms TcpRel.nothing_reclaimed
#print axioms TcpRel.asked_of_userLeft

end TcpTop
