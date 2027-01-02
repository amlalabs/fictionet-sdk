import TcpLayer.Effect.Stream.CloseAt
import TcpLayer.Lemmas.Close.Spec.AbortAtSpec
import TcpLayer.Top.Calls.Relation

/-! # CLOSE and ABORT of a place return

`close_at` and `abort_at` are the CLOSE and the ABORT of `host_call` (RFC 9293 3.10.4, 3.10.5) for the connection at a
place. Like those they answer on every reached host, whatever the place holds. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin
open fictionet_interface_streams.tcp (TcpHostAnswer TcpHostCall TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow}
  {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- A call by place returns where the host's call for the name of the row does, and at a CLOSED row. -/
private theorem place_returns (laws : TcpStorageLaws mem) {O : Type} {now : U64} {place : Usize}
    {byPlace : Result (O × Tcp M Bf Rn Rw Ow)} {said : O → TcpHostAnswer} {call : TcpName → TcpHostCall}
    (returns : ∀ nm, ∃ r, Tcp.host_call mem s now (call nm) = ok r)
    (vacant : ∀ {back} generation, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
        (TcpLayerStepClock.stepped s now).rows place = ok (none, back) →
      Tcp.host_call mem s now (call ⟨place, generation⟩) = (do let (o, next) ← byPlace; ok (said o, next)))
    (seated : ∀ {row back}, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
        (TcpLayerStepClock.stepped s now).rows place = ok (some row, back) →
      (row.incarnation.state = .Closed → row.orphaned = true) →
      Tcp.host_call mem s now (call ⟨place, row.generation⟩) = (do let (o, next) ← byPlace; ok (said o, next)))
    (closed : ∀ {row back}, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
        (TcpLayerStepClock.stepped s now).rows place = ok (some row, back) → row.incarnation.state = .Closed →
      ∃ r, byPlace = ok r) : ∃ answer next, byPlace = ok (answer, next) := by
  have through {nm} (same : Tcp.host_call mem s now (call nm) = (do let (o, next) ← byPlace; ok (said o, next))) :
      ∃ answer next, byPlace = ok (answer, next) :=
    let ⟨_, ran⟩ := returns nm
    let ⟨(answer, next), is, _⟩ := Library.bind_ok_inv (same.symm.trans ran)
    ⟨answer, next, is⟩
  obtain ⟨found, _, -, select⟩ := laws.rows.1 (TcpLayerStepClock.stepped s now).rows place
  cases found with
  | none => exact through (vacant 0#u64 select)
  | some row =>
    by_cases is : row.incarnation.state = .Closed
    · exact let ⟨(answer, next), ran⟩ := closed select is; ⟨answer, next, ran⟩
    · exact through (seated select fun no => absurd no is)

/-- The host's CLOSE and ABORT return. -/
private theorem named_returns (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (now : U64) {call : TcpHostCall}
    (admitted : tcpAdmits deviceMtu (call, Slice.new U8))
    (plain : inPlaceCall mem s now (call, Slice.new U8) = (do
      let (answer, next) ← Tcp.host_call mem s now call
      ok ((answer, []), next))) : ∃ r, Tcp.host_call mem s now call = ok r := by
  obtain ⟨_, _, _, ran, _⟩ := (tcp_meets_open_resolution_with_settle (memoryOf := fun _ => none) (laws := laws)).call now
    (.inl (call, Slice.new U8)) admitted rel
  obtain ⟨_, inner, _⟩ := Library.bind_ok_inv ran
  obtain ⟨r, own, _⟩ := Library.bind_ok_inv (plain ▸ inner)
  exact ⟨r, own⟩

theorem close_at_returns (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (now : U64) (place : Usize) :
    ∃ answer next, stream.Tcp.close_at mem s now place = ok (answer, next) :=
  place_returns laws (call := .Close) (fun _ => named_returns rel now trivial rfl) (TcpEffect.close_at_vacant mem s now place)
    (TcpEffect.close_at_seated mem s now place) fun select is => ⟨_, TcpEffect.close_at_gone mem s now place select (.inl is)⟩

theorem abort_at_returns (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (now : U64) (place : Usize) :
    ∃ answer next, stream.Tcp.abort_at mem s now place = ok (answer, next) :=
  place_returns laws (call := .Abort) (fun _ => named_returns rel now trivial rfl) (TcpEffect.abort_at_vacant mem s now place)
    (TcpEffect.abort_at_seated mem s now place) fun select is => ⟨_, TcpEffect.abort_at_gone mem s now place select (.inl is)⟩

end TcpTop
