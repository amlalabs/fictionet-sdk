import TcpLayer.Top.Calls.IoAnswersCore
import TcpLayer.Top.Calls.ReceiveAnswers
import TcpLayer.Top.Calls.ReceiveGivesGrows
import TcpLayer.Top.Calls.UnnamedRow

/-! # What waits on a connection stays until a RECEIVE takes it

Between two states of the host, where its row is held as it was, the octets that could be read first can be read
first still, but for those a RECEIVE of the name gave, or the connection is over and nothing waits. The second is so
after an ABORT (RFC 9293 3.10.5), and stays so.

* `Gave`: what RECEIVE gave of the name in the events of some calls.
* `waits_after`: the octets that waited wait less those. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerReceiveGives
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h more : List LayerEvSettle} {nm : TcpName}
  {row row' : conn.Conn Bf Rn} {first second first' second' : Slice U8} {octets : List U8}

private theorem setting_not_receive (setting : fictionet_interface_streams.tcp.TcpSetting) :
    tcpSettingAsk setting ≠ .receive := by
  unfold tcpSettingAsk
  repeat' split
  all_goals nofun

/-- Calls without a RECEIVE of the name ask for none. -/
private theorem asks_no_receive
    (none_ : ∀ who count data, .above (.call (.inl (.ReceiveRead who count, data))) ∈ more → who ≠ nm) :
    ∀ w ∈ tookAbove tcpReadingWithSettle h more,
      w ≠ .base (.call (tcpNameId nm) .receive) ∧ ∀ o, w ≠ .base (.opens o .receive) := by
  induction more generalizing h with
  | nil => simp [tookAbove]
  | cons e more ih =>
    intro w member
    rcases List.mem_append.mp (tookAbove.eq_def .. ▸ member) with here | later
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

/-- Calls without a RECEIVE of the name give none of its octets. -/
theorem none_received (before : Kept (tcpForm config key cookieKey deviceMtu) tcpReadingWithSettle l h)
    (after : Kept (tcpForm config key cookieKey deviceMtu) tcpReadingWithSettle (l ++ es) (h ++ more))
    (none_ : ∀ who count data, .above (.call (.inl (.ReceiveRead who count, data))) ∈ more → who ≠ nm) :
    receivedOn es nm = [] := by
  unfold receivedOn
  by_cases empty : subLog (tcpNameId nm) (toHostLog (project es)) = []
  · rw [empty]; rfl
  obtain ⟨x, member⟩ := List.exists_mem_of_ne_nil _ empty
  obtain ⟨-, above, -⟩ := before.step after
  obtain ⟨⟨⟨⟨_, reads, -⟩, -⟩, -⟩, -⟩ := after.allowed
  rw [project_append, toHostLog_append] at reads
  have named := mem_names_of_conn_mem
    (List.mem_append_right (toHostLog (project l)) (Uniq.mem_subLog member))
  refine none_given (reads.1 _ named) (fun e inside => ?_) fun t d inside => ?_
  · rw [Uniq.subLog_append, List.map_append]; exact List.mem_append_right _ inside
  · obtain ⟨y, here, is⟩ := List.mem_map.mp inside
    exact no_receive_event (config := config) (deviceMtu := deviceMtu) (key := key) (cookieKey := cookieKey)
      (by rw [above]; exact asks_no_receive none_) here is

/-- The octets `taken` that RECEIVE gave since are gone, and those after them wait. -/
private theorem waits_less (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ more))
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (read' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows nm.row = ok (some row'))
    (owned : TcpEffect.ownsName row nm.generation) (numbered : nm.generation ≠ 0#u64) (held : HeldAs row row')
    {taken : List U8} (gave : receivedOn es nm = tcpOcts taken)
    (runs : stream.Tcp.readable mem s nm = ok (first, second))
    (runs' : stream.Tcp.readable mem s' nm = ok (first', second'))
    (waits : taken ++ octets <+: first.val ++ second.val ∨
      first.val ++ second.val = [] ∧ ¬ StillGoing config key cookieKey deviceMtu l nm) :
    octets <+: first'.val ++ second'.val ∨ first'.val ++ second'.val = [] ∧
      ConnectionLog config key cookieKey deviceMtu (l ++ es) nm fun _ log => ended (proj (entries log)) = true := by
  have owned' : TcpEffect.ownsName row' nm.generation :=
    ⟨held.generation.trans owned.1, held.orphaned.trans owned.2⟩
  have size := TcpLayerTopDataRing.ringBytes_length (bufLaw laws) row.recv_buffer (row_wf_of_rel rel read owned.2).2.1
  have size' := TcpLayerTopDataRing.ringBytes_length (bufLaw laws) row'.recv_buffer (row_wf_of_rel rel' read' owned'.2).2.1
  obtain ⟨_, again, -, unread⟩ := readable_unread rel ⟨numbered, row, read, owned⟩ runs
  obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans again))
  obtain ⟨_, again', -, unread'⟩ := readable_unread rel' ⟨numbered, row', read', owned'⟩ runs'
  obtain rfl := Option.some.inj (Library.ok_inj (read'.symm.trans again'))
  rw [← unread] at waits
  rw [← unread']
  have spent (closed : row'.incarnation.state = .Closed) (empty : row'.recv_buffer.len = 0#usize) :
      TcpLayerTopDataRing.ringBytes (bufLaw laws) row'.recv_buffer = [] ∧ ConnectionLog config key cookieKey deviceMtu
        (l ++ es) nm fun _ log => ended (proj (entries log)) = true :=
    ⟨List.eq_nil_of_length_eq_zero (size'.trans (by rw [empty]; rfl)),
      closed_connectionLog rel' read' owned'.1 numbered closed⟩
  rcases waits with front | ⟨nothing, over⟩
  · unfold receivedOn at gave
    by_cases gone : RecordGivenUp (subLog (tcpNameId nm) (toHostLog (project (l ++ es))))
    · have after := rel'
      obtain ⟨-, _, base, -⟩ := after
      obtain ⟨_, -, rows, -⟩ := base.witness
      have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read'
      obtain ⟨closed, empty, -⟩ := TcpLayerAcceptance.row_of_given_up rel' slot (owned'.1 ▸ numbered) owned'.2
        (by unfold slotRecordId; rw [owned'.1]; exact gone)
      exact .inr (spent closed empty)
    · have grown := unread_grows rel rel' read read' owned owned' gone
      rw [gave] at grown
      unfold unreadOf at grown
      rw [show tcpOcts taken ++ tcpOcts _ = tcpOcts (taken ++ _) from (List.map_append ..).symm] at grown
      exact .inl ((List.prefix_append_right_inj _).mp (front.trans (tcpOcts_injective grown)))
  · have closed : row.incarnation.state = .Closed := by
      by_contra open_
      exact over (open_row_going rel read owned.1 open_)
    rw [nothing] at size
    exact .inr (spent (held.closed closed) (held.drained closed (UScalar.eq_of_val_eq size.symm)))

/-- What RECEIVE gave of `nm` in the events `more`: nothing where none of the name was asked, or the octets of the
one RECEIVE that the events are. -/
inductive Gave (nm : TcpName) : List LayerEvSettle → List U8 → Prop
  | nothing {more : List LayerEvSettle}
      (none_ : ∀ who count data, .above (.call (.inl (.ReceiveRead who count, data))) ∈ more → who ≠ nm) :
      Gave nm more []
  | octets (count n : Usize) (data : Slice U8) (out : List U8) :
      Gave nm [.above (.call (.inl (.ReceiveRead nm count, data))), .up (.answer (.inl (.Received n, out)))]
        (out.take n.val)

/-- The log has the octets that RECEIVE gave. -/
theorem Gave.received {taken : List U8} (gave : Gave nm more taken)
    (before : Kept (tcpForm config key cookieKey deviceMtu) tcpReadingWithSettle l h)
    (after : Kept (tcpForm config key cookieKey deviceMtu) tcpReadingWithSettle (l ++ es) (h ++ more)) :
    receivedOn es nm = tcpOcts taken := by
  cases gave with
  | nothing none_ => exact none_received before after none_
  | octets => exact received_adds before after

/-- What RECEIVE gave had waited. -/
theorem Gave.waited {taken : List U8} (gave : Gave nm more taken)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ more)) (owns : RowOwnsName mem s nm)
    (runs : stream.Tcp.readable mem s nm = ok (first, second)) : taken <+: first.val ++ second.val := by
  cases gave with
  | nothing => exact List.nil_prefix
  | octets =>
    obtain ⟨-, _, read, owned⟩ := owns
    exact (owned_runs rel read owned runs).1 ▸ received_gives_unread rel read owned rel'.1

/-- After calls the octets that waited wait less those RECEIVE gave (RFC 9293 3.10.3). -/
theorem waits_after {taken : List U8} (gave : Gave nm more taken)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ more))
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (read' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows nm.row = ok (some row'))
    (owned : TcpEffect.ownsName row nm.generation) (numbered : nm.generation ≠ 0#u64) (held : HeldAs row row')
    (runs : stream.Tcp.readable mem s nm = ok (first, second))
    (runs' : stream.Tcp.readable mem s' nm = ok (first', second'))
    (waits : octets <+: first.val ++ second.val ∨
      first.val ++ second.val = [] ∧ ¬ StillGoing config key cookieKey deviceMtu l nm) :
    octets.drop taken.length <+: first'.val ++ second'.val ∨ first'.val ++ second'.val = [] ∧
      ConnectionLog config key cookieKey deviceMtu (l ++ es) nm fun _ log => ended (proj (entries log)) = true := by
  have gives := gave.waited rel rel' ⟨numbered, row, read, owned⟩ runs
  refine waits_less rel rel' read read' owned numbered held (gave.received rel.1 rel'.1) runs runs'
    (waits.imp_left fun front => ?_)
  rcases Nat.le_total taken.length octets.length with less | more
  · obtain ⟨rest, is⟩ := List.prefix_of_prefix_length_le gives front less
    rw [← is, List.drop_left, is]
    exact front
  · rw [List.drop_eq_nil_of_le more, List.append_nil]
    exact gives

#print axioms Gave.waited
#print axioms waits_after

end TcpTop
