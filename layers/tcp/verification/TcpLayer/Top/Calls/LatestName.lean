import LayerTcpAcceptance.NamedReadings
import LayerTcpAcceptance.StackCalls
import TcpLayer.Lemmas.ReceiveGives.Aborted
import TcpLayer.Lemmas.ReceiveGives.Quiet
import TcpLayer.Top.Calls.Relation

/-! # The row of the last name an OPEN gave its place

* `row_of_latest_name`: while the application has not released it, the row has that name, or is a new row in CLOSED
  with nothing unread, as after `Tcp::settle`.
* `no_receive_of_aborted`: after an ABORT the next RECEIVE on the name gives nothing, not even an empty answer,
  whatever its place holds (RFC 9293 3.10.5, 3.9.1.6). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerAcceptance TcpLayerReceiveGives
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {nm : TcpName}
  {row : conn.Conn Bf Rn}

theorem row_of_latest_name (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (given : NameGiven (project l) (tcpNameId nm))
    (latest : ∀ later, NameGiven (project l) later → nameRow later = nm.row.val → later ≤ tcpNameId nm)
    (kept : ¬ NameReleased (project l) (tcpNameId nm)) :
    TcpEffect.ownsName row nm.generation ∨
      (row.generation = 0#u64 ∧ row.incarnation.state = .Closed ∧ row.recv_buffer.len = 0#usize) := by
  obtain ⟨-, _, base, names, -⟩ := rel
  obtain ⟨cs, own, rows, -⟩ := base.witness
  have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
  by_cases zero : row.generation = 0#u64
  · have closed : row.incarnation.state = .Closed := by
      by_contra open_
      obtain ⟨_, -, positive⟩ := active_of_open rows.rows slot open_
      rw [zero] at positive
      exact absurd positive (by decide)
    exact .inr ⟨zero, closed, ((rows.2.ends nm.row row slot).fresh closed zero).1⟩
  have ours := names.rows nm.row row slot
  have same : slotRecordId nm.row row = tcpNameId nm :=
    Nat.le_antisymm (latest _ (names.numbered nm.row row slot zero) (slotRecordId_row nm.row row))
      (ours.latest zero _ given (slotRecordId_row nm.row { row with generation := nm.generation }))
  refine .inl ⟨congrArg TcpName.generation (tcpNameId_inj same), ?_⟩
  by_contra gone
  exact kept (same ▸ ours.released.mp (Bool.eq_true_of_not_eq_false gone))

theorem no_receive_of_aborted (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (aborted : Aborted l (tcpNameId nm))
    {more : List (HostEv Msg)} {between after : List (Tagged Msg)} {x : Tagged Msg} {t : Nat} {d : Bytes}
    (next : subLog (tcpNameId nm) more = between ++ x :: after) (quiet : Quiet (between.map Tagged.ev))
    (receive : x.ev = .entry (.user t (.receive d)))
    {ds : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l) ++ more) ds (tcpCookieTags cookieKey)) : False := by
  have before := rel
  obtain ⟨-, _, base, -, -⟩ := rel
  obtain ⟨cs, own, rows, -⟩ := base.witness
  have two := reads.1 (tcpNameId nm) (by
    refine TcpLayerCookie.mem_names_of_subLog_ne_nil' ?_
    rw [Uniq.subLog_append, next]
    simp)
  rw [Uniq.subLog_append, next] at two
  obtain ⟨⟨early, y, since, split, ⟨e, is, discards⟩, noOpen⟩, unreleased⟩ := id aborted
  have inside : y ∈ subLog (tcpNameId nm) (toHostLog (project l)) := by rw [split]; simp
  have inNames : tcpNameId nm ∈ HostForm.names (toHostLog (project l)) :=
    TcpLayerCookie.mem_names_of_subLog_ne_nil' (List.ne_nil_of_mem inside)
  have over : ∀ c, (cs (tcpNameId nm)).getLast? = some c → ended c.proto = true := fun c last => by
    refine (rows.1.closed_inc_ended _ inNames c (List.mem_of_getLast? last) ?_).1
    rintro ⟨i, found, slot, live, same, -⟩
    have positive := (rows.rows.gen_mono i found.generation (by rw [← same] at inNames; exact inNames)).1
    refine live (row_of_aborted before slot (fun zero => ?_) (same ▸ aborted)).2.1
    rw [zero] at positive
    exact absurd positive (by decide)
  have one := own.1 _ inNames
  rw [split] at one two
  refine no_receive_aborted one two (rows.rows.reopen_no_syn_data _ inNames)
    (rows.rows.listen_start_clean _ inNames) over (t := e.time) ?_ noOpen quiet.noOpen receive
  cases e with
  | user t call =>
    cases call with
    | abort => exact is
    | release =>
      have gone : NameReleased (project l) (tcpNameId nm) := ⟨y, inside, t, is⟩
      exact nomatch unreleased.symm.trans gone.releasedIn
    | _ => cases discards
  | reclaimed t => exact nomatch base.only_logged _ _ _ (Uniq.mem_subLog inside) is
  | _ => cases discards

end TcpTop
