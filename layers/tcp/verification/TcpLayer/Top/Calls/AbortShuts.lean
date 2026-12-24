import TcpLayer.Effect.User.AbortRefusal
import TcpLayer.Top.Calls.NameOver

/-! # After an ABORT of a name, taken or refused, no row holds it with an open send side

An ABORT is taken where the row holds the connection and is not CLOSED, and closes it (RFC 9293 3.10.5: "all other
states: ... enter CLOSED state"). It is refused where no row has the name, where the program released it, and in
CLOSED. A released row had its FIN queued or sent. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerAcceptance
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {before after : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
  {nm : TcpName}

private theorem of_host_abort (laws : TcpStorageLaws mem)
    (released : ∀ i row, SlotSome mem before i row → row.orphaned = true → TcpEffect.SendShut row)
    {now : U64} {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_abort mem before now nm = ok (x, after)) : NameShut mem after nm := by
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
        exact .inl (TcpEffect.abort_closed aborted).1
      | Err e =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        obtain ⟨rfl, -⟩ := (slot_write laws select rfl).2.1 row slot
        cases (TcpEffect.abort_effect _ _ _ _ _ _).mp aborted with
        | refused refusal =>
          rw [TcpEffect.abort_refusal_eq] at refusal
          have refusal := Library.ok_inj refusal
          unfold TcpEffect.abortRefusal at refusal
          left
          cases state : row.incarnation.state <;> simp_all
    · next other =>
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      obtain ⟨rfl, prior⟩ := (slot_write laws select rfl).2.1 row slot
      refine released _ row prior ?_
      by_contra held
      exact other ((TcpEffect.matchesName_iff row nm.generation).mpr ⟨same, by simpa using held⟩)

/-- ABORT, as a call of the host's table, whatever it is answered. -/
theorem NameShut.of_abort (rel : TcpRel mem laws config key cookieKey deviceMtu before l h) {now : U64} {mtu : U32}
    {data : Slice U8} {a : TcpSettleAnswer}
    (run : (tcpHostApiWithSettleOn mem mtu).call before now (.inl (.Abort nm, data)) = ok (a, after)) :
    NameShut mem after nm := by
  obtain ⟨-, _, base, names, -⟩ := rel
  obtain ⟨⟨_, _⟩, inner, run⟩ := Library.bind_ok_inv run
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
  obtain ⟨⟨_, _⟩, host, inner⟩ := Library.bind_ok_inv inner
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj inner
  rw [TcpEffect.Tcp.host_call_eq] at host
  obtain ⟨⟨_, clocked⟩, clock, host⟩ := Library.bind_ok_inv host
  simp only [uncurry_apply_pair] at host
  refine of_host_abort laws (fun i row slot gone => ?_) host
  obtain ⟨old, prior, held⟩ := (rowsKept_step_clock clock).back i row slot
  exact held.shut (names.released i old prior (held.orphaned.symm.trans gone))

/-- An ABORT that was taken leaves the row to the name it was asked for, CLOSED and with nothing to read: it is taken
only where a row that is not CLOSED holds the name, and it flushes what was received (RFC 9293 3.10.5). -/
theorem aborted_row (rel : TcpRel mem laws config key cookieKey deviceMtu before l h) {now : U64} {mtu : U32}
    {data : Slice U8} {out : List U8}
    (run : (tcpHostApiWithSettleOn mem mtu).call before now (.inl (.Abort nm, data)) =
      ok (.inl (.Taken, out), after)) :
    nm.generation ≠ 0#u64 ∧ ∃ row, SlotSome mem after nm.row row ∧ TcpEffect.ownsName row nm.generation ∧
      row.incarnation.state = .Closed ∧ row.recv_buffer.len = 0#usize := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, -, rows, -⟩ := base.witness
  obtain ⟨⟨_, _⟩, inner, run⟩ := Library.bind_ok_inv run
  obtain ⟨is, rfl⟩ := Library.ok_pair_inj run
  cases is
  obtain ⟨⟨_, _⟩, host, inner⟩ := Library.bind_ok_inv inner
  obtain ⟨is, rfl⟩ := Library.ok_pair_inj inner
  cases is
  rw [TcpEffect.Tcp.host_call_eq] at host
  obtain ⟨⟨_, clocked⟩, clock, host⟩ := Library.bind_ok_inv host
  simp only [uncurry_apply_pair] at host
  obtain ⟨keptAbort, emptied⟩ := rowsKept_host_abort laws host
  have kept := (rowsKept_step_clock clock).trans keptAbort
  have sameRows : clocked.rows = before.rows := by
    rw [TcpLayerStepClock.step_clock_ite] at clock
    split at clock <;> (obtain ⟨-, rfl⟩ := Library.ok_pair_inj clock; rfl)
  obtain ⟨old, prior, owned, open_⟩ : ∃ old, SlotSome mem before nm.row old ∧ TcpEffect.ownsName old nm.generation ∧
      old.incarnation.state ≠ .Closed := by
    rw [TcpEffect.Tcp.host_abort_eq] at host
    obtain ⟨⟨o, back⟩, select, host⟩ := Library.bind_ok_inv host
    simp only [uncurry_apply_pair] at host
    cases o with
    | none => cases (Library.ok_pair_inj host).1
    | some found =>
      obtain ⟨entry, _, seen, readMut⟩ := laws.rows.1 clocked.rows nm.row
      obtain rfl : entry = some found := congrArg Prod.fst (Library.ok_inj (readMut.symm.trans select))
      rw [sameRows] at seen
      obtain ⟨_, matches_, host⟩ := Library.bind_ok_inv host
      rw [conn.Conn.matches_name_eq] at matches_
      obtain rfl := Library.ok_inj matches_
      split at host
      · next owned =>
        refine ⟨found, slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) seen,
          (TcpEffect.matchesName_iff found nm.generation).mp owned, fun closed => ?_⟩
        obtain ⟨_, _, host⟩ := Library.bind_ok_inv host
        obtain ⟨_, _, host⟩ := Library.bind_ok_inv host
        obtain ⟨row1, ticked, host⟩ := Library.bind_ok_inv host
        have first : TcpEffect.Keeps row1 found := by
          split at ticked
          · exact (TcpEffect.tick_waiter ticked).trans (.refl _)
          · obtain rfl := Library.ok_inj ticked
            keeps_row
        obtain ⟨⟨res, _⟩, aborted, host⟩ := Library.bind_ok_inv host
        simp only [uncurry_apply_pair] at host
        obtain ⟨_, _, host⟩ := Library.bind_ok_inv host
        cases res with
        | Ok _ =>
          cases (TcpEffect.abort_effect _ _ _ _ _ _).mp aborted with
          | aborted refusal =>
            rw [TcpEffect.abort_refusal_eq] at refusal
            have refusal := Library.ok_inj refusal
            unfold TcpEffect.abortRefusal at refusal
            rw [(SameHolder.of_waiter first).closed closed] at refusal
            cases refusal
        | Err _ =>
          obtain ⟨_, _, host⟩ := Library.bind_ok_inv host
          cases (Library.ok_pair_inj host).1
      · cases (Library.ok_pair_inj host).1
  have positive := (active_of_open rows.rows prior open_).choose_spec.2
  obtain ⟨row, slot, held⟩ := kept.forth nm.row old prior
  refine ⟨fun zero => ?_, row, slot, ⟨held.generation.trans owned.1, held.orphaned.trans owned.2⟩,
    emptied rfl row slot⟩
  rw [owned.1, zero] at positive
  exact absurd positive (by decide)

end TcpTop

#print axioms TcpTop.NameShut.of_abort
#print axioms TcpTop.aborted_row
