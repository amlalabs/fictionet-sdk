import TcpLayer.Lemmas.Close.Spec.HostCloseSpec
import TcpLayer.Top.Calls.NameOver

/-! # The row of an open connection after a CLOSE

A CLOSE is taken, or refused with "connection closing" where the FIN is queued or sent already (RFC 9293 3.10.4). Then
the row is as it was, so the connection is not over. Either way its send side is over. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerAcceptance TcpLayerStepClock TcpLayerTopCloseSpec
open fictionet_interface_streams.tcp (TcpHostAnswer TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {before after : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
  {nm : TcpName}

theorem close_open_row (rel : TcpRel mem laws config key cookieKey deviceMtu before l h) {old : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows nm.row = ok (some old))
    (owned : TcpEffect.ownsName old nm.generation) (open_ : old.incarnation.state ≠ .Closed)
    {now : U64} {answer : TcpHostAnswer} (run : Tcp.host_call mem before now (.Close nm) = ok (answer, after)) :
    ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows nm.row = ok (some row) ∧
      row.generation = nm.generation ∧ TcpEffect.SendShut row ∧
      (answer = .Taken ∨ answer = .Refused .ConnectionClosing ∧ row.incarnation.state ≠ .Closed) := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, -, rows, -⟩ := base.witness
  have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
  obtain ⟨_, active, -⟩ := active_of_open rows.rows slot open_
  rw [TcpEffect.Tcp.host_call_eq, step_clock_eq, bind_ok, uncurry_apply_pair] at run
  obtain ⟨_, _, _, ran, _, found, -, -, closes⟩ :=
    host_close_spec mem laws.rows (stepped before now) (effNow before now) nm
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run.symm.trans ran)
  rw [stepped_eq] at found
  obtain rfl := Library.ok_inj (found.symm.trans read)
  obtain ⟨_, next, ran, wrote, -, taken, refused⟩ := closes old rfl owned
  have there := (wrote.2 nm.row).trans (ite_eq_left rfl)
  obtain ⟨_, _, ran_, fin, -, -, listen, synSent, half, established⟩ :=
    close_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { old with now := if old.now.val < (effNow before now).val then effNow before now else old.now }
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran_.symm.trans ran)
  by_cases none_ : old.incarnation.send.fin = .None
  · cases state : old.incarnation.state with
    | Closed => exact absurd state open_
    | Listen =>
      obtain ⟨did, rfl⟩ := listen none_ state
      exact ⟨_, there, owned.1, .inl rfl, .inl (taken did)⟩
    | SynSent =>
      obtain ⟨did, rfl⟩ := synSent none_ state
      exact ⟨_, there, owned.1, .inl rfl, .inl (taken did)⟩
    | SynReceived =>
      obtain ⟨did, rfl⟩ := half none_ (.inl state)
      exact ⟨_, there, owned.1, .inr ⟨by simp [state], nofun⟩, .inl (taken did)⟩
    | CloseWait =>
      obtain ⟨did, rfl⟩ := half none_ (.inr state)
      exact ⟨_, there, owned.1, .inr ⟨by simp [state], nofun⟩, .inl (taken did)⟩
    | Established =>
      obtain ⟨did, off, on⟩ := established none_ state
      cases idle : old.incarnation.idle with
      | Off => obtain rfl := off idle; exact ⟨_, there, owned.1, .inr ⟨nofun, nofun⟩, .inl (taken did)⟩
      | On => obtain ⟨_, -, rfl⟩ := on idle; exact ⟨_, there, owned.1, .inr ⟨nofun, nofun⟩, .inl (taken did)⟩
    | FinWait1 | FinWait2 | Closing | LastAck | TimeWait =>
      exact absurd none_ (active.2.2.2.fin_in_closing (by rw [show old.state = _ from state]; simp))
  · obtain ⟨did, rfl⟩ := fin none_
    obtain ⟨_, told, said⟩ := refused _ did
    rw [TcpEffect.tcp_error_of_eq] at told
    obtain rfl := Library.ok_inj told
    exact ⟨_, there, owned.1,
      .inr ⟨fun listens => none_ ((rows.rows.pre_sync_clean nm.row old slot).2.1 listens).1, none_⟩,
      .inr ⟨said, open_⟩⟩

end TcpTop

#print axioms TcpTop.close_open_row
