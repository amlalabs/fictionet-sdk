import TcpLayer.Lemmas.NoHangs.Keeps
import TcpLayer.Lemmas.Settle.SettleKeeps
import TcpLayer.Top.Join.SettleRel

/-! # What a call of the API with settlement keeps of each row

The host's calls and the pull of a report keep the host as `Keeps.lean` says, and so does `Tcp::settle`
(`settle_kept`). `Tcp::refit` puts other memory in a row, which has no part in its mark and its number. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {scope : Scope} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {deviceMtu : U32}

/-- Every row after a call of that API that does not offer ECN was in its place before, with its mark, and with its number
or one that such a call may give. -/
theorem settle_call_rows {s s' : Tcp M Bf Rn Rw Ow} {l h now q x}
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpHostApiWithSettleOn mem memoryOf deviceMtu).call s now q = ok (x, s'))
    (noEcn : ∀ call, q = .inl call → ¬ OffersEcn call.1)
    (opens : ∀ call, q = .inl call → Dials call.1 → scope.opens) :
    SameChoice s s' ∧ ∀ i row, SlotSome mem s' i row → ∃ old, SlotSome mem s i old ∧
      TcpRowKept.MarkKept row old ∧ TcpRowKept.NumberKept (callSeat scope s s') row old := by
  have of_kept {next} (kept : HostKept mem scope s next) {i row} : SlotSome mem next i row → ∃ old, SlotSome mem s i old ∧
      TcpRowKept.MarkKept row old ∧ TcpRowKept.NumberKept (callSeat scope s next) row old := fun ⟨n, counted, inside, read⟩ =>
    have ⟨old, prior, mark, _, number⟩ := kept.table.rows i row read
    ⟨old, ⟨n, kept.table.count.symm.trans counted, inside, prior⟩, mark, number⟩
  rcases q with q | ⟨place, sizes⟩ | ⟨⟩ <;> obtain ⟨⟨_, _⟩, call, run⟩ := Library.bind_ok_inv run <;>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
  · have kept := call_kept rel call (noEcn _ rfl) (opens _ rfl)
    exact ⟨kept.choice, fun _ _ => of_kept kept⟩
  · have settled {did mid} (settle : Tcp.settle mem s place = ok (did, mid)) :=
      TcpLayerSettle.settle_kept (scope := scope) laws settle (.refl _)
    have refitted {mid next} (kept : HostKept mem scope s mid) (step : Refitted mem place mid next) :
        SameChoice s next ∧ ∀ i row, SlotSome mem next i row → ∃ old, SlotSome mem s i old ∧
          TcpRowKept.MarkKept row old ∧ TcpRowKept.NumberKept (callSeat scope s next) row old := by
      obtain ⟨⟨_, rfl⟩, step⟩ := step
      refine ⟨{ kept.choice with }, fun i row slot => ?_⟩
      obtain ⟨old, prior, rfl | ⟨-, _, _, _, rfl⟩⟩ := step.back i row slot
      · exact of_kept kept prior
      · exact (of_kept kept prior).imp fun _ found => found.imp_right fun kept => ⟨kept.1, kept.2.written⟩
    rcases settleWith_cases laws call with ⟨-, rfl, -⟩ | ⟨_, settle, rfl | ⟨-, step⟩⟩ | ⟨-, -, -, step⟩
    · exact ⟨.refl _, fun _ _ => of_kept (.refl _)⟩
    · exact ⟨(settled settle).choice, fun _ _ => of_kept (settled settle)⟩
    · exact refitted (settled settle) step
    · exact refitted (.refl _) step
  · obtain ⟨_, _, rows, _, _⟩ := rel.toRel.witness
    have kept := pull_kept (scope := scope) laws rows.count_ok.choose_spec.1 (.refl _) call
    exact ⟨kept.choice, fun _ _ => of_kept kept⟩

end TcpLayerNoHangs
