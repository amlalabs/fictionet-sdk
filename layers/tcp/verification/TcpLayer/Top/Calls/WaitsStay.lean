import TcpLayer.Top.Calls.IoAnswersCore
import TcpLayer.Top.Calls.ReceiveAnswers
import TcpLayer.Top.Calls.ReceiveGivesGrows

/-! # What waits on a connection stays where no RECEIVE takes it

`waits_stay`: between two states of the host, where its row is held as it was and no RECEIVE of the name was asked,
the octets that could be read first can be read first still, or the connection is over and nothing waits. The second
is so after an ABORT (RFC 9293 3.10.5), and stays so. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerReceiveGives
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h more : List LayerEvSettle} {nm : TcpName}
  {row row' : conn.Conn Bf Rn} {first second first' second' : Slice U8}

private theorem setting_not_receive (setting : fictionet_interface_streams.tcp.TcpSetting) :
    tcpSettingAsk setting ≠ .receive := by
  cases setting <;> dsimp only [tcpSettingAsk] <;> (try split) <;> nofun

/-- Calls without a RECEIVE of the name ask for none. -/
private theorem asks_no_receive
    (none_ : ∀ who count data, .above (.call (.inl (.ReceiveRead who count, data))) ∈ more → who ≠ nm) :
    ∀ w ∈ tookAbove tcpReadingWithSettle h more,
      w ≠ .base (.call (tcpNameId nm) .receive) ∧ ∀ o, w ≠ .base (.opens o .receive) := by
  induction more generalizing h with
  | nil => simp [tookAbove]
  | cons e more ih =>
    intro w member
    rw [tookAbove] at member
    rcases List.mem_append.mp member with here | later
    · cases e with
      | above asked =>
        obtain rfl := List.mem_singleton.mp here
        rcases asked with ⟨rq, _⟩ | _ | (⟨call, data⟩ | _ | _) | rq
        · exact nomatch rq
        · simp [tcpReadingWithSettle, tcpReading]
        · cases call <;> simp [tcpReadingWithSettle, tcpReading, setting_not_receive]
          next who count => exact fun same => none_ who count data List.mem_cons_self (tcpNameId_inj same)
        · simp [tcpReadingWithSettle]
        · simp [tcpReadingWithSettle]
        · exact nomatch rq
      | _ => exact nomatch here
    · exact ih (fun who count data inside => none_ who count data (List.mem_cons_of_mem _ inside)) w later

private theorem none_received (before : Kept (tcpForm config key cookieKey deviceMtu) tcpReadingWithSettle l h)
    (after : Kept (tcpForm config key cookieKey deviceMtu) tcpReadingWithSettle (l ++ es) (h ++ more))
    (none_ : ∀ who count data, .above (.call (.inl (.ReceiveRead who count, data))) ∈ more → who ≠ nm) :
    receivedStream (entries ((subLog (tcpNameId nm) (toHostLog (project es))).map Tagged.ev)) = [] := by
  by_cases empty : subLog (tcpNameId nm) (toHostLog (project es)) = []
  · rw [empty]; rfl
  obtain ⟨x, member⟩ := List.exists_mem_of_ne_nil _ empty
  obtain ⟨-, above, -⟩ := before.step after
  obtain ⟨⟨⟨⟨_, reads⟩, -⟩, -⟩, -⟩ := after.allowed
  rw [project_append, toHostLog_append] at reads
  have named := mem_names_of_conn_mem
    (List.mem_append_right (toHostLog (project l)) (Uniq.mem_subLog member))
  refine none_given (reads.1 _ named) (fun e inside => ?_) fun t d inside => ?_
  · rw [Uniq.subLog_append, List.map_append]; exact List.mem_append_right _ inside
  · obtain ⟨y, here, is⟩ := List.mem_map.mp inside
    exact no_receive_event (config := config) (deviceMtu := deviceMtu) (key := key) (cookieKey := cookieKey)
      (by rw [above]; exact asks_no_receive none_) here is

private theorem readable_unread (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (owned : TcpEffect.ownsName row nm.generation) (runs : stream.Tcp.readable mem s nm = ok (first, second)) :
    first.val ++ second.val = TcpLayerTopDataRing.ringBytes (bufLaw laws) row.recv_buffer := by
  obtain ⟨_, _, found, -, holds⟩ :=
    TcpLayerTopDataRecv.tcp_readable_spec mem laws s nm fun _ read => (row_wf_of_rel rel read).2.1
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (found.symm.trans runs)
  exact (holds row read).1 owned

theorem waits_stay (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ more))
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (read' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows nm.row = ok (some row'))
    (owned : TcpEffect.ownsName row nm.generation) (numbered : nm.generation ≠ 0#u64) (held : HeldAs row row')
    (none_ : ∀ who count data, .above (.call (.inl (.ReceiveRead who count, data))) ∈ more → who ≠ nm)
    (runs : stream.Tcp.readable mem s nm = ok (first, second))
    (runs' : stream.Tcp.readable mem s' nm = ok (first', second')) {octets : List U8}
    (waits : octets <+: first.val ++ second.val ∨
      first.val ++ second.val = [] ∧ ¬ StillGoing config key cookieKey deviceMtu l nm) :
    octets <+: first'.val ++ second'.val ∨ first'.val ++ second'.val = [] ∧
      ConnectionLog config key cookieKey deviceMtu (l ++ es) nm fun _ log => ended (proj (entries log)) = true := by
  have owned' : TcpEffect.ownsName row' nm.generation :=
    ⟨held.generation.trans owned.1, held.orphaned.trans owned.2⟩
  have size := TcpLayerTopDataRecv.ringBytes_length (bufLaw laws) row.recv_buffer (row_wf_of_rel rel read).2.1
  have size' := TcpLayerTopDataRecv.ringBytes_length (bufLaw laws) row'.recv_buffer (row_wf_of_rel rel' read').2.1
  rw [readable_unread rel read owned runs] at waits
  rw [readable_unread rel' read' owned' runs']
  have spent (closed : row'.incarnation.state = .Closed) (empty : row'.recv_buffer.len = 0#usize) :
      TcpLayerTopDataRing.ringBytes (bufLaw laws) row'.recv_buffer = [] ∧ ConnectionLog config key cookieKey deviceMtu
        (l ++ es) nm fun _ log => ended (proj (entries log)) = true :=
    ⟨List.eq_nil_of_length_eq_zero (size'.trans (by rw [empty]; rfl)),
      closed_connectionLog rel' read' owned'.1 numbered closed⟩
  rcases waits with front | ⟨nothing, over⟩
  · by_cases gone : RecordGivenUp (subLog (tcpNameId nm) (toHostLog (project (l ++ es))))
    · have after := rel'
      obtain ⟨-, _, base, -⟩ := after
      obtain ⟨_, -, rows, -⟩ := base.witness
      have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read'
      obtain ⟨closed, empty, -⟩ := TcpLayerAcceptance.row_of_given_up rel' slot (owned'.1 ▸ numbered) owned'.2
        (by unfold slotRecordId; rw [owned'.1]; exact gone)
      exact .inr (spent closed empty)
    · have grown := unread_grows rel rel' read read' owned owned' gone
      rw [none_received rel.1 rel'.1 none_, List.nil_append] at grown
      exact .inl (front.trans (tcpOcts_injective grown))
  · have closed : row.incarnation.state = .Closed := by
      by_contra open_
      exact over (open_row_going rel read owned.1 open_)
    rw [nothing] at size
    exact .inr (spent (held.closed closed) (held.drained closed (UScalar.eq_of_val_eq size.symm)))

#print axioms waits_stay

end TcpTop
