import TcpLayer.Effect.Stream.CloseAt
import TcpLayer.Lemmas.Close.Spec.AbortAtSpec
import TcpLayer.Lemmas.Frame.SendHeldWrite
import TcpLayer.Top.Ran.RowStep
import TcpLayer.Top.Ran.StatusRow

/-! # CLOSE and ABORT by place, as a step of a run -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerStepClock (stepped stepped_eq)
open TcpLayerTopInv TcpLayerTopJoin TcpProtoSpec.HostCalls
open fictionet_interface_streams.tcp (TcpName TcpStatus TcpHostAnswer TcpHostCall)

set_option autoImplicit false

namespace TcpRan

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {opens : Usize → Prop} {now : U64}
  {host next : Tcp M Bf Rn Rw Ow} {nm : TcpName} {data : Slice U8} {log : List TcpSettleEv} {events : List LayerEvSettle}

/-- The call by place is the host's call on the name of the row, and a refusal at a row that is CLOSED or released. -/
private theorem place_step {O : Type} {byPlace : Result (O × Tcp M Bf Rn Rw Ow)} {said : O → TcpHostAnswer} {answer : O}
    {call : TcpName → TcpHostCall} (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events)
    (asks : call nm = .Close nm ∨ call nm = .Abort nm)
    (vacant : ∀ {back} generation, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
        (stepped host now).rows nm.row = ok (none, back) →
      Tcp.host_call mem host now (call ⟨nm.row, generation⟩) = (do let (o, next) ← byPlace; ok (said o, next)))
    (seated : ∀ {row back}, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
        (stepped host now).rows nm.row = ok (some row, back) →
      (row.incarnation.state = .Closed → row.orphaned = true) →
      Tcp.host_call mem host now (call ⟨nm.row, row.generation⟩) = (do let (o, next) ← byPlace; ok (said o, next)))
    (gone : ∀ {row back}, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
        (stepped host now).rows nm.row = ok (some row, back) →
      row.incarnation.state = .Closed ∨ row.orphaned = true →
      ∃ o, byPlace = ok (o, { stepped host now with rows := back (some row) }) ∧
        said o = .Refused .ConnectionDoesNotExist)
    (ran : byPlace = ok (answer, next))
    (named : ∀ generation, generation ≠ nm.generation → stream.Tcp.status mem host ⟨nm.row, generation⟩ = ok none) :
    RowStep mem laws deviceMtu opens now host [(.inl (call nm, data), .inl (said answer, []))] next := by
  have rows : (stepped host now).rows = host.rows := by rw [stepped_eq]
  have through (same : Tcp.host_call mem host now (call nm) = (do let (o, next) ← byPlace; ok (said o, next))) :
      RowStep mem laws deviceMtu opens now host [(.inl (call nm, data), .inl (said answer, []))] next := by
    rw [ran, bind_ok] at same
    rcases asks with is | is <;> rw [is] at same ⊢ <;>
      exact .call (memoryOf := fun _ => none) trivial (fun _ => nofun)
        (by simp only [inPlaceCall, same, bind_ok, uncurry_apply_pair])
  obtain ⟨seat, back, read, select⟩ := laws.rows.1 host.rows nm.row
  cases seat with
  | none => exact through (vacant nm.generation (rows ▸ select))
  | some row =>
    by_cases over : row.incarnation.state = .Closed ∨ row.orphaned = true
    · obtain ⟨_, same, refused⟩ := gone (rows ▸ select) over
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans same)
      rw [refused, stepped_eq]
      exact .refused asks (fun _ => TcpTop.status_none read fun _ is owned => Option.some.inj is ▸
        over.resolve_right (Option.some.inj is ▸ Bool.eq_false_iff.mp owned.2)) (.of_write select (.refl row))
    · obtain ⟨open_, held⟩ := not_or.mp over
      obtain ⟨_, told⟩ := status_of_row live read open_ (Bool.eq_false_of_not_eq_true held)
      obtain ⟨_, generation⟩ := nm
      obtain rfl : row.generation = generation := by_contra fun other =>
        nomatch Library.ok_inj (told.symm.trans (named _ other))
      exact through (seated (rows ▸ select) fun closed => absurd closed open_)

theorem close_step (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events) {said}
    (ran : stream.Tcp.close_at mem host now nm.row = ok (said, next))
    (named : ∀ generation, generation ≠ nm.generation → stream.Tcp.status mem host ⟨nm.row, generation⟩ = ok none) :
    RowStep mem laws deviceMtu opens now host [(.inl (.Close nm, data), .inl (TcpEffect.closeSaid said, []))] next :=
  place_step (call := .Close) live (.inl rfl) (TcpEffect.close_at_vacant mem host now nm.row)
    (TcpEffect.close_at_seated mem host now nm.row)
    (fun select over => ⟨_, TcpEffect.close_at_gone mem host now nm.row select over, rfl⟩) ran named

theorem abort_step (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events) {said}
    (ran : stream.Tcp.abort_at mem host now nm.row = ok (said, next))
    (named : ∀ generation, generation ≠ nm.generation → stream.Tcp.status mem host ⟨nm.row, generation⟩ = ok none) :
    RowStep mem laws deviceMtu opens now host [(.inl (.Abort nm, data), .inl (TcpEffect.abortSaid said, []))] next :=
  place_step (call := .Abort) live (.inr rfl) (TcpEffect.abort_at_vacant mem host now nm.row)
    (TcpEffect.abort_at_seated mem host now nm.row)
    (fun select over => ⟨_, TcpEffect.abort_at_gone mem host now nm.row select over, rfl⟩) ran named

end TcpRan
