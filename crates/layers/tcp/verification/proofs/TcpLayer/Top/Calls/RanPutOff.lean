import TcpLayer.Top.Calls.PutOffOnlyKept
import TcpLayer.Top.Ran.Walk

/-! # A run of calls puts nothing off

What holds of all that the layers below put off (`PutOffOnly`) holds after a run in which no SET offers ECN. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerNoHangs TcpLayerTopInv TcpLayerTopJoin TcpProtoSpec.HostCalls
open TcpLayerStepClock (effNow)
open TcpRan (RowStep)

set_option autoImplicit false

namespace TcpTop

local notation "Ran" => List (TcpSettleCall × TcpSettleAnswer)

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {opens : Usize → Prop} {now : U64}
  {host last : Tcp M Bf Rn Rw Ow} {calls : Ran} {log : List TcpSettleEv} {events : List LayerEvSettle} {t : Nat}
  {Q : Option Owed → fictionet_proto_tcp.segment.Network → U8 → Prop}

private theorem put_off_step {one : Ran} {next : Tcp M Bf Rn Rw Ow} (did : RowStep mem laws deviceMtu opens now host one next)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events)
    (noEcn : ∀ call answer, (Sum.inl call, answer) ∈ one → ¬ OffersEcn call.1) (put : PutOffOnly mem t Q host) :
    PutOffOnly mem t Q next := by
  cases did with
  | call _ _ ran => exact put.call laws live ran fun call is => noEcn call _ (by rw [← is]; exact List.mem_singleton_self _)
  | room held => exact put.of_rows_held laws held
  | sent room place _ ran _ same => exact ((put.of_rows_held laws room).send_in_place laws place ran).of_rows_held laws same
  | received place _ _ _ consumed => exact put.consume_in_place laws place consumed
  | refused _ _ same =>
    have put : PutOffOnly mem t Q { host with clock := effNow host now } :=
      put.kept ((HostKept.refl _).of_frame (.refl _))
    exact put.of_rows_held laws same

theorem CallsRan.put_off (ran : CallsRan mem deviceMtu opens now host calls last)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events)
    (noEcn : ∀ call answer, (Sum.inl call, answer) ∈ calls → ¬ OffersEcn call.1) (put : PutOffOnly mem t Q host) :
    PutOffOnly mem t Q last :=
  ran.walk live (P := fun host _ _ calls => (∀ call answer, (Sum.inl call, answer) ∈ calls → ¬ OffersEcn call.1) →
      PutOffOnly mem t Q host → PutOffOnly mem t Q last) (fun _ _ => id)
    (fun live did _ _ _ ih noEcn put => ih
      (fun call answer here => noEcn call answer (List.mem_append_right _ here))
      (put_off_step did live (fun call answer here => noEcn call answer (List.mem_append_left _ here)) put)) noEcn put

#print axioms CallsRan.put_off

end TcpTop
