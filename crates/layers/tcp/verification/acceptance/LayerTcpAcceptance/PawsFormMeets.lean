import LayerTcpAcceptance.PawsFormSteps

/-! # TCP meets the form in which every segment PAWS refused is answered -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {laws : TcpStorageLaws mem}
  {c : TcpInit M Bf Rn Rw Ow}

/-- The release theorem of TCP over `pawsForm`. -/
theorem tcp_meets_paws_form :
    MeetsRfc (tcpTakes mem) (tcpHostApiWithSettleOn mem memoryOf c.deviceMtu.val) (pawsForm mem c)
      tcpReadingWithSettle TcpProtoSpec.maxIpPayload tcpBack (fun _ _ => True) (GivesOf mem laws c)
      (arrivalEvidence := some (tcpArrivalEvidence c.deviceMtu.val)) := by
  have base := tcp_meets_settle_form (mem := mem) (memoryOf := memoryOf) (laws := laws) (config := c.host mem)
    (key := c.key) (cookieKey := c.cookieKey) (deviceMtu := c.deviceMtu.val)
  refine {
    kept := fun given => have kept := given.kept; ⟨kept.allowed, kept.below, kept.above, kept.up, kept.down⟩
    arrive := fun {s l h} now b given evidence => ?_
    call := fun {s l h} now q admits given => ?_
    pull := fun {s l h} now given => ?_
    header := fun rq _ => nomatch rq
    want := fun _ rq _ => nomatch rq
    prepare := fun {s l h} now given => ?_
    unblocked := base.unblocked
    wake := fun {s l h} given => ?_
    progress := ?_ }
  all_goals try simp only [pawsForm_clock]
  · obtain ⟨a, s', run, hands, steps⟩ := base.arrive now b given evidence
    have done := TcpEffect.takes_arrive_answer_done run
    subst a
    refine ⟨.Done, s', run, hands, steps.imp ?_ ?_⟩
    · rintro ⟨es, rel, at_, onTime, -, -⟩
      exact ⟨es, rel, at_, paws_onTime given (rel nofun) at_ onTime, nofun, nofun⟩
    · rintro ⟨_, owes, control, es, rel, at_, onTime⟩
      exact ⟨rfl, owes, control, es, rel, at_, paws_onTime given rel at_ onTime⟩
  · obtain ⟨x, s', es, run, rel, at_, onTime⟩ := base.call now q admits given
    exact ⟨x, s', es, run, rel, at_, paws_onTime given rel at_ onTime⟩
  · obtain ⟨p, s', es, run, rel, at_, onTime, refused⟩ := base.pull now given
    refine ⟨p, s', es, run, rel, at_, paws_onTime given rel at_ onTime, fun x up why back => ?_⟩
    obtain ⟨last, es', run', rel', at', onTime'⟩ := refused x up why back
    exact ⟨last, es', run', rel', at', paws_onTime rel rel' at' onTime'⟩
  · obtain ⟨o, prepared, es, read, rel, at_, some_, none_⟩ := base.prepare now given
    refine ⟨o, prepared, es, read, rel, at_, fun hd selected => ?_, fun quiet => ?_⟩
    · obtain ⟨bound, sized, onTime, emit, unsent, deferred⟩ := some_ hd selected
      refine ⟨bound, sized, paws_onTime given rel at_ onTime, fun out len => ?_, fun why => ?_, ?_⟩
      · obtain ⟨next, out', es', run, sameLen, rel', at', onTime'⟩ := emit out len
        exact ⟨next, out', es', run, sameLen, rel', at', paws_onTime rel rel' at' onTime'⟩
      · obtain ⟨next, es', run, rel', at', onTime'⟩ := unsent why
        exact ⟨next, es', run, rel', at', paws_onTime rel rel' at' onTime'⟩
      · obtain ⟨next, es', run, ⟨rel', defers⟩, at', onTime'⟩ := deferred
        exact ⟨next, es', run, ⟨rel', by rw [pawsForm_clock]; exact defers⟩, at',
          paws_onTime rel rel' at' onTime'⟩
    · subst quiet
      obtain ⟨onTime, rest⟩ := none_ rfl
      refine ⟨paws_onTime_rest given rel read at_ onTime, fun done => ⟨(rest done).1, fun w wake last recovered => ?_⟩⟩
      rw [pawsForm_latest] at recovered
      obtain ⟨settled, due⟩ := (paws_recoverable_iff rel (Nat.le_refl _)).mp recovered
      exact paws_finished_of_rest given rel read wake last ((rest done).2 w wake last settled) due
  · obtain ⟨w, run, before⟩ := base.wake given
    exact ⟨w, run, fun recovered => paws_wake given run before (by rw [pawsForm_latest] at recovered; exact recovered)⟩
  · exact base.progress

end TcpLayerAcceptance
