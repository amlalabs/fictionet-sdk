import TcpLayer.Lemmas.Late.Rest.ArriveOpen
import TcpLayer.Lemmas.Late.Rest.Reported
import TcpLayer.Top.Join.ResolutionArrival
import TcpLayer.Top.Wake.TextPredicted
import TcpLayer.Top.Wake.TextWaited

/-! # `arrive` keeps the time from which text waits

Each write of `arrive` to a row keeps it (`ArriveSteps.rests`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLate

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h h' : List LayerEvSettle} {now : U64} {nm since : Nat}

/-- The segment, which opens no CLOSED row. -/
private def Taken (old row : conn.Conn Bf Rn) : Prop :=
  (old.incarnation.state = .Closed → row.incarnation.state = .Closed) ∧ Received old row

private theorem ArriveSteps.rests (laws : TcpStorageLaws mem) : ArriveSteps mem Readied Taken where
  refl := .refl
  trans := .trans
  weaken ready := ⟨ready.1, ready.toReceived⟩
  after ready taken := ⟨taken.1 ∘ ready.1, ready.received taken.1 taken.2⟩
  clocked later := .of_same rfl rfl rfl fun _ => .of_clock later
  ticked := .of_tick
  seated same listens := .of_not (fun stands => stands.not_opening.2.1 listens) same.closed
  ended _ closed := ⟨fun _ => closed, fun _ => .inl closed⟩
  segment same run finish := by
    refine ⟨same.closed, ?_⟩
    cases finish with
    | none | other => exact .of_row run
    | synRecv _ _ opening refresh =>
      obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq _ _ _ _ _
      obtain rfl := Library.ok_inj (refresh.symm.trans shaped)
      exact fun _ rests => (rests.stands.not_opening.2.2.2 opening).elim
  predicted kept run := (kept.mono fun _ _ _ same => same.closed).and (predicted_received laws run)
  reported same run kept := ⟨same.closed, .of_reported run kept⟩

/-- `arrive`, for whatever comes from below. -/
theorem TextSince.of_arrive (from_ : TextSince mem s nm since)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {b} {answer}
    (run : (tcpTakes mem).arrive s now b = ok (answer, s'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h')
    (waited : WaitedOn config key cookieKey deviceMtu l es nm) : TextSince mem s' nm since := by
  refine from_.of_rows rel' waited fun i old row slot slot' called _ rests => ?_
  obtain ⟨_, prior, -, received⟩ := ((ArriveSteps.rests laws).arrive laws (.of_rows (fun _ => .refl) rfl) run).back i row slot'
  obtain rfl := SlotSome.unique slot prior
  obtain ⟨stands, resting⟩ := waited.before rel rel' slot called
  obtain ⟨text, kept⟩ := received stands rests
  exact kept (resting text) since

#print axioms TextSince.of_arrive

end TcpTop
