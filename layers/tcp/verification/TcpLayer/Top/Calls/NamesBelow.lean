import TcpLayer.Lemmas.Close.Pull
import TcpLayer.Top.Calls.HostAnswers
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.ResolutionHost

/-! # An OPEN gives a name above those of the log, and a report is on a name of the log

RFC 9293 3.9.1.1: the "local connection name" an OPEN returns is the user's way to name the connection; here its number
is above that of every connection the log has (`opened_above`), and no other call is answered with a name
(`named_opens`). A report the host hands up is on the name of the row that owes it (`pulled_named`), so none handed up
before an OPEN is on the name the OPEN gives. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu mtu : U32} {before after : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
  {now : U64}

/-- Only an OPEN is answered with a name. -/
theorem named_opens {nm : TcpName} {call : fictionet_interface_streams.tcp.TcpHostCall} {data : Slice U8}
    {out : List U8}
    (run : (tcpHostApiWithSettleOn mem mtu).call before now (.inl (call, data)) = ok (.inl (.Named nm, out), after)) :
    opensCall call = true := by
  obtain ⟨⟨_, _⟩, made, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).1
  change inPlaceCall mem before now (call, data) = _ at made
  cases call with
  | OpenActive | OpenPassive => rfl
  | SendWritten | ReceiveRead =>
    obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
    obtain ⟨⟨_, _⟩, ran, same⟩ := Library.bind_ok_inv made
    cases (Library.ok_pair_inj same).1
    exact (host_call_named_opens ran :)
  | _ =>
    obtain ⟨⟨_, _⟩, ran, same⟩ := Library.bind_ok_inv made
    cases (Library.ok_pair_inj same).1
    exact (host_call_named_opens ran :)

theorem opened_above (rel : TcpRel mem laws config key cookieKey deviceMtu before l h) {nm : TcpName}
    {call : fictionet_interface_streams.tcp.TcpHostCall} {data : Slice U8} {out : List U8} (opens : opensCall call = true)
    (run : (tcpHostApiWithSettleOn mem mtu).call before now (.inl (call, data)) = ok (.inl (.Named nm, out), after)) :
    nm.generation ≠ 0#u64 ∧ ∀ was : TcpName, tcpNameId was ∈ HostForm.names (toHostLog (project l)) →
      was.generation.val < nm.generation.val := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, -, rows, -⟩ := base.witness
  obtain ⟨⟨_, _⟩, made, run⟩ := Library.bind_ok_inv run
  obtain ⟨is, rfl⟩ := Library.ok_pair_inj run
  cases is
  have later : before.generation.val < nm.generation.val := by
    have advanced := callRows_in_place laws (rows.rows.count_ok.imp fun _ => And.left) made
    cases advanced with
    | kept _ unnamed => exact (unnamed opens nm rfl).elim
    | opened answered later =>
      cases answered
      exact later
    | released _ answered => cases answered
  refine ⟨fun zero => ?_, fun was named => lt_of_le_of_lt (rows.rows.gen_mono was.row was.generation named).2 later⟩
  simpa [zero] using later

/-- The name of a report is in the log, but for the number 0, which is that of no connection. -/
theorem pulled_named (rel : TcpRel mem laws config key cookieKey deviceMtu before l h) {q : TcpSettleCall}
    {report : fictionet_interface_streams.tcp.TcpRowReport}
    (run : (tcpHostApiWithSettleOn mem mtu).call before now q = ok (.inr (.inr (.Up (.Report report))), after)) :
    report.name.generation = 0#u64 ∨ tcpNameId report.name ∈ HostForm.names (toHostLog (project l)) := by
  obtain rfl : q = .inr (.inr ()) := by
    rcases q with q | at_ | u
    · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).1
    · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).1
    · rfl
  obtain ⟨-, _, base, names, -⟩ := rel
  obtain ⟨_, -, rows, -⟩ := base.witness
  obtain ⟨⟨_, _⟩, made, run⟩ := Library.bind_ok_inv run
  obtain ⟨is, rfl⟩ := Library.ok_pair_inj run
  cases is
  obtain ⟨count, counted, -⟩ := rows.rows.count_ok
  have spec := TcpLayerTopClosePull.takes_pull_spec mem before now
  change (tcpTakes mem).pull before now = _ at spec
  rw [made] at spec
  split at spec
  · obtain ⟨_, _, _, pulled, out⟩ := TcpLayerTopClosePull.pull_report_spec mem laws.rows
      (if before.clock.val < (TcpLayerStepClock.clockAt now).val then
        { before with clock := TcpLayerStepClock.clockAt now } else before) count (by split <;> exact counted)
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj (spec.trans pulled)
    rcases out with ⟨none_, -⟩ | ⟨i, row, _, _, _, _, _, _, read, _, _, _, _, _, _, _, _, is⟩
    · cases none_
    · cases is
      by_cases zero : row.generation = 0#u64
      · exact .inl zero
      · refine .inr (names.named (slotSome_of_read laws ⟨count, counted⟩ ?_) zero)
        split at read <;> exact read
  · cases (Library.ok_pair_inj spec).1

end TcpTop

#print axioms TcpTop.named_opens
#print axioms TcpTop.opened_above
#print axioms TcpTop.pulled_named
