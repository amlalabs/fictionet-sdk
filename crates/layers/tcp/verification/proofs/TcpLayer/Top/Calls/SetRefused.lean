import TcpLayer.Top.Answers.Host
import TcpLayer.Top.Answers.InPlace
import TcpLayer.Top.Calls.IoAnswersCore
import TcpLayer.Top.Calls.OpenNow
import TcpLayer.Top.Calls.UnheardOver

/-! # A SET that TCP refused

TCP takes a SET on every connection that is not over and that the program did not release (`set_answer`). So the record
of a connection that refused one has what ended it (`Stopped`, `set_refused`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin
open fictionet_interface_streams.tcp (TcpName TcpSetting TcpHostAnswer)

set_option autoImplicit false

namespace TcpTop

/-- TCP logged the end of the connection. -/
def Closes {Message : Type} : TcpProtoSpec.Ev Message → Prop
  | .entry (.wire (.closed ..)) => True
  | _ => False

/-- The record has what ended its connection: a segment or an ICMP error that came, the end that TCP logged, or the
RELEASE. -/
def Stopped {Message : Type} (record : List (Tagged Message)) : Prop :=
  ∃ x ∈ record, Heard x.ev ∨ Closes x.ev ∨ ∃ t, x.ev = .entry (.user t .release)

theorem Stopped.append {l : List TcpSettleEv} {id : Nat} (stopped : Stopped (subLog id (toHostLog (project l))))
    (es : List TcpSettleEv) : Stopped (subLog id (toHostLog (project (l ++ es)))) := by
  rw [project_append, subLog_hostLog_append]
  exact stopped.imp fun _ there => ⟨List.mem_append_left _ there.1, there.2⟩

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {nm : TcpName}

/-- The record of a connection that is over and heard nothing has its end. -/
theorem closes_of_over {Message Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag} {id : Nat}
    (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies) (named : id ∈ names log)
    (unheard : ∀ x ∈ subLog id log, ¬ Heard x.ev) {c : Inc Message} (member : c ∈ cs id)
    (over : ended c.proto = true) : ∃ x ∈ subLog id log, Closes x.ev := by
  obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨t, cause, closed⟩ := AnswersOnly.closed (a := c.agreed) (.of_unheard (proto_unheard reads named unheard at_)) over
  obtain ⟨e, inside, read⟩ := List.mem_filterMap.mp closed
  obtain ⟨x, there, is⟩ := entry_of_unheard reads named unheard at_ inside
  refine ⟨x, there, ?_⟩
  rw [is]
  cases e with
  | wire w => obtain rfl := Option.some.inj read; trivial
  | user _ call => cases call <;> cases read
  | _ => cases read

/-- A connection that refused a SET, and that the program did not release, is over. -/
theorem closed_of_set_refused (laws : TcpStorageLaws mem) {now : U64} {mtu : U32} {setting : TcpSetting} {data : Slice U8}
    {why : fictionet_interface_streams.tcp.TcpError} {out : List U8}
    (run : (tcpHostApiWithSettleOn mem memoryOf mtu).call s now (.inl (.Set nm setting, data)) =
      ok (.inl (.Refused why, out), s')) {row : conn.Conn Bf Rn} (slot : SlotSome mem s nm.row row)
    (same : row.generation = nm.generation) (owned : row.orphaned = false) : row.incarnation.state = .Closed := by
  obtain ⟨⟨⟨_, _⟩, _⟩, inner, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).1
  by_contra open_
  obtain ⟨entry, back, read, readMut⟩ := laws.rows.1 s.rows nm.row
  obtain rfl := Library.ok_inj (read.symm.trans slot.choose_spec.2.2)
  cases (TcpLayerAnswers.set_answer (by rw [TcpLayerStepClock.stepped_eq]; exact readMut)
    (TcpLayerAnswers.in_place_call inner)).2 ⟨open_, same, owned⟩

theorem set_refused (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (named : tcpNameId nm ∈ names (toHostLog (project l))) {now : U64} {mtu : U32} {setting : TcpSetting}
    {data : Slice U8} {why : fictionet_interface_streams.tcp.TcpError} {out : List U8}
    (run : (tcpHostApiWithSettleOn mem memoryOf mtu).call s now (.inl (.Set nm setting, data)) =
      ok (.inl (.Refused why, out), s')) : Stopped (subLog (tcpNameId nm) (toHostLog (project l))) := by
  by_cases gone : ∃ row, SlotSome mem s nm.row row ∧ row.generation = nm.generation ∧ row.orphaned = true
  · obtain ⟨row, slot, same, owner⟩ := gone
    obtain ⟨-, _, base, names, -⟩ := rel
    obtain ⟨x, there, t, is⟩ := (names.rows nm.row row slot).released.mp owner
    have here : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId; rw [same]
    exact ⟨x, here ▸ there, .inr (.inr ⟨t, is⟩)⟩
  · by_cases heard : ∃ x ∈ subLog (tcpNameId nm) (toHostLog (project l)), Heard x.ev
    · exact heard.imp fun _ there => ⟨there.1, .inl there.2⟩
    obtain ⟨cs, c, log, -, reads, now, -, over⟩ := unheld_connectionLog rel named fun row slot same =>
      closed_of_set_refused laws run slot same (Bool.eq_false_iff.mpr fun owner => gone ⟨row, slot, same, owner⟩)
    obtain ⟨member, rfl⟩ := open_now reads named now
    obtain ⟨x, there, closes⟩ := closes_of_over reads named (fun x there has => heard ⟨x, there, has⟩) member over
    exact ⟨x, there, .inr (.inl closes)⟩

end TcpTop
