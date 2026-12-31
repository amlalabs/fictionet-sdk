import LayerTcpAcceptance.SettleAnswersHold

/-! # Each call brings memory of its own

In `SettleAnswers` the memory that comes with a call of the API is found from its size by a function `memoryOf`, and one
relation `Rel` holds for every such function. So the function may be another one at each call:
`every_refit_answers` speaks of `Tcp::refit` itself, with any memory at all, in every state that calls reach. Two
calls of one run may bring buffers of one length with different octets (`two_refits_of_one_size`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- One relation holds from the start on, over every call of the layer and every refit, whatever memory each brings. -/
theorem every_refit_answers (laws : TcpStorageLaws mem) (counts : Counts mem) :
    ∃ Rel : TcpInit M Bf Rn Rw Ow → Tcp M Bf Rn Rw Ow → List TcpSettleEv → List LayerEvSettle → Prop,
      Starts (startTcp mem) Rel ∧
      ∀ c, (∀ memoryOf, MeetsRfc (tcpTakes mem) (settlesBy mem memoryOf c.deviceMtu.val Tcp.settle Tcp.refit)
          (settleForm (c.host mem) c.key c.cookieKey c.deviceMtu.val) tcpReadingWithSettle
          TcpProtoSpec.maxIpPayload tcpBack (fun _ _ => True) (Rel c)
          (arrivalEvidence := some (tcpArrivalEvidence c.deviceMtu.val))) ∧
        ∀ replacement, RefitAnswers mem c (Rel c) replacement := by
  obtain ⟨Rel, starts, meets⟩ := tcp_settle_answers mem laws counts
  refine ⟨Rel, starts, fun c => ⟨fun memoryOf => (meets memoryOf c).1, fun replacement s l h rel at_ sizes has => ?_⟩⟩
  obtain ⟨settled, answers⟩ := meets (fun _ => some replacement) c
  have sized : SettleSized mem (fun _ => some replacement) (some sizes) := ⟨replacement, rfl, has⟩
  obtain ⟨_, _, es, run, next, -⟩ := settled.call 0#u64 (.inr (.inl (at_, some sizes))) sized rel
  obtain ⟨⟨did, s'⟩, refit, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  exact ⟨did, s', es, refit, next, (answers s l h rel at_ did s').2 replacement sizes has refit⟩

/-- Two refits, one after the other, with memory of one size: the octets in the two need not be the same. -/
theorem two_refits_of_one_size {c : TcpInit M Bf Rn Rw Ow}
    {Rel : Tcp M Bf Rn Rw Ow → List TcpSettleEv → List LayerEvSettle → Prop} {first second : memory.RowMemory Bf Rn}
    (one : RefitAnswers mem c Rel first) (other : RefitAnswers mem c Rel second) {s l h} (rel : Rel s l h)
    {sizes : RowPlaces} (at_ next : Usize)
    (has : MemoryHas mem first.receive first.send first.early first.scoreboard sizes)
    (too : MemoryHas mem second.receive second.send second.early second.scoreboard sizes) :
    ∃ did mid again last es, Tcp.refit mem s at_ first = ok (did, mid) ∧ Tcp.refit mem mid next second = ok (again, last) ∧
      Rel last (l ++ es) (h ++ (refitCrosses at_ sizes did ++ refitCrosses next sizes again)) := by
  obtain ⟨did, mid, es, ran, rel, -⟩ := one rel at_ sizes has
  obtain ⟨again, last, more, then_, rel, -⟩ := other rel next sizes too
  exact ⟨did, mid, again, last, es ++ more, ran, then_, by simpa only [List.append_assoc] using rel⟩

end TcpLayerAcceptance
