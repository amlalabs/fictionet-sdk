import TcpLayer.Effect.User.AbortRefusal
import TcpLayer.Top.Answers.Host
import TcpLayer.Top.Answers.InPlace
import TcpLayer.Top.Calls.HostAnswers
import TcpLayer.Top.Calls.NameOver

/-! # The row of a name after an ABORT or a RELEASE of it, taken or refused

An ABORT of a connection the program holds leaves its row CLOSED: it is taken where the row is not CLOSED, and closes
it (RFC 9293 3.10.5: "all other states: ... enter CLOSED state"), and refused in CLOSED.

A RELEASE is taken where the row holds the connection and is not CLOSED, and queues its FIN (3.10.4). It is refused
in CLOSED, where the program released the name, and where no row has it. After it no row holds the name with an open
send side. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerAcceptance TcpLayerStepClock
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {before after : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
  {nm : TcpName}

/-- ABORT, as the host runs it. -/
theorem NameClosed.of_host_abort (laws : TcpStorageLaws mem)
    (owned : ∀ row, SlotSome mem before nm.row row → row.orphaned = false)
    {now : U64} {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_abort mem before now nm = ok (x, after)) : NameClosed mem after nm := by
  intro row slot same
  obtain ⟨was, prior, -⟩ := (rowsKept_host_abort laws run).1.back _ row slot
  rw [TcpEffect.Tcp.host_abort_eq] at run
  obtain ⟨⟨o, back⟩, select, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases o with
  | none =>
    obtain ⟨entry, _, seen, readMut⟩ := laws.rows.1 before.rows nm.row
    obtain rfl : entry = none := congrArg Prod.fst (Library.ok_inj (readMut.symm.trans select))
    exact nomatch Library.ok_inj (seen.symm.trans prior.choose_spec.2.2)
  | some old =>
    obtain ⟨current, matches_, run⟩ := Library.bind_ok_inv run
    rw [conn.Conn.matches_name_eq] at matches_
    obtain rfl := Library.ok_inj matches_
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨row1, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨res, row2⟩, aborted, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases res with
      | Ok u =>
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        obtain ⟨rfl, -⟩ := (slot_write laws select rfl).2.1 row slot
        exact (TcpEffect.abort_closed aborted).1
      | Err e =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        obtain ⟨rfl, -⟩ := (slot_write laws select rfl).2.1 row slot
        cases (TcpEffect.abort_effect _ _ _ _ _ _).mp aborted with
        | refused refusal =>
          rw [TcpEffect.abort_refusal_eq] at refusal
          have refusal := Library.ok_inj refusal
          unfold TcpEffect.abortRefusal at refusal
          cases state : row.incarnation.state <;> simp_all
    · next other =>
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      obtain ⟨rfl, prior⟩ := (slot_write laws select rfl).2.1 row slot
      exact (other ((TcpEffect.matchesName_iff row nm.generation).mpr ⟨same, owned row prior⟩)).elim

/-- ABORT, as a call of the host's table, of a name whose row the program has not released, whatever it is
answered. -/
theorem NameClosed.of_abort (laws : TcpStorageLaws mem) {now : U64} {mtu : U32} {data : Slice U8} {a : TcpSettleAnswer}
    {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows nm.row = ok (some row))
    (owned : row.orphaned = false)
    (run : (tcpHostApiWithSettleOn mem memoryOf mtu).call before now (.inl (.Abort nm, data)) = ok (a, after)) :
    NameClosed mem after nm := by
  obtain ⟨⟨⟨_, _⟩, _⟩, inner, run⟩ := Library.bind_ok_inv run
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
  refine NameClosed.of_host_abort laws (fun other slot => ?_) (TcpLayerAnswers.in_place_call inner)
  have seen := slot.choose_spec.2.2
  rw [stepped_eq] at seen
  obtain rfl := Option.some.inj (Library.ok_inj (seen.symm.trans read))
  exact owned

/-- RELEASE, as a call of the host's table, whatever it is answered. -/
theorem NameShut.of_release (rel : TcpRel mem laws config key cookieKey deviceMtu before l h) {l' : List TcpSettleEv}
    {h' : List LayerEvSettle} (rel' : TcpRel mem laws config key cookieKey deviceMtu after l' h') {now : U64}
    {mtu : U32} {data : Slice U8} {a : TcpSettleAnswer}
    (run : (tcpHostApiWithSettleOn mem memoryOf mtu).call before now (.inl (.Release nm, data)) = ok (a, after)) :
    NameShut mem after nm := by
  obtain ⟨-, _, base, names, -⟩ := rel
  obtain ⟨_, -, rows, -⟩ := base.witness
  obtain ⟨-, _, _, names', -⟩ := rel'
  obtain ⟨⟨_, _⟩, inner, run⟩ := Library.bind_ok_inv run
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
  obtain ⟨⟨answer, _⟩, host, inner⟩ := Library.bind_ok_inv inner
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj inner
  have answers := host_call_release_answer host
  intro row slot same
  cases callRows_host_call laws (rows.rows.count_ok.imp fun _ => And.left) host with
  | opened answered =>
    subst answered
    rcases answers with is | is <;> cases is
  | released asked _ _ _ _ left holder _ =>
    cases asked
    exact names'.released _ row slot (SlotSome.unique left slot ▸ holder.1)
  | kept held _ over =>
    obtain ⟨old, prior, as_, -⟩ := held.back _ row slot
    cases owner : old.orphaned with
    | true => exact as_.1.shut (names.released _ old prior owner)
    | false =>
      refine .inl (as_.1.closed ?_)
      by_contra open_
      rw [TcpEffect.Tcp.host_call_eq] at host
      obtain ⟨⟨_, _⟩, clock, host⟩ := Library.bind_ok_inv host
      simp only [uncurry_apply_pair] at host
      obtain ⟨_, _, read, lent⟩ := laws.rows.1 before.rows nm.row
      obtain rfl := Library.ok_inj (read.symm.trans prior.choose_spec.2.2)
      rw [← (step_clock_rows clock).1] at lent
      have taken := (TcpLayerAnswers.release_answer lent host).2 ⟨open_, as_.1.generation.symm.trans same, owner⟩
      exact nomatch (over nm rfl taken).1

end TcpTop

#print axioms TcpTop.NameClosed.of_abort
#print axioms TcpTop.NameShut.of_release
