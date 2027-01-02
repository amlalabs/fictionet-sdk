import TcpLayer.Lemmas.Late.Rest.ArriveOpen
import TcpLayer.Lemmas.Late.Rest.Flushed
import TcpLayer.Lemmas.Late.Rest.Reported
import TcpLayer.Top.Join.ResolutionArrival
import TcpLayer.Top.Wake.TextPredicted
import TcpLayer.Top.Wake.TextTimed
import TcpLayer.Effect.Tcp.MarkKept

/-! # `arrive` keeps the time from which text waits

Each write of `arrive` to a row keeps it (`ArriveSteps.rests`). For text that rests only after the segment, the row that
took the segment starts the wait (`ArriveSteps.carried`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLate

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h h' : List LayerEvSettle} {now : U64} {nm since : Nat}

/-- The segment, which opens no CLOSED row. -/
private def Taken (laws : TcpStorageLaws mem) (old row : conn.Conn Bf Rn) : Prop :=
  (old.incarnation.state = .Closed → row.incarnation.state = .Closed) ∧ Received (runsLaw laws) old row

private theorem ArriveSteps.rests (laws : TcpStorageLaws mem) {micros : U64} :
    ArriveSteps mem False key micros now (fun _ => Readied (runsLaw laws)) (fun _ => Taken laws) where
  refl _ := .refl
  trans := .trans
  weaken ready := ⟨ready.1, ready.toReceived⟩
  after ready taken := ⟨taken.1 ∘ ready.1, ready.received taken.1 taken.2⟩
  clocked later := .of_same rfl rfl rfl rfl fun _ => .of_clock later
  ticked := .of_tick
  seated _ _ same listens _ _ := .of_not (fun stands => stands.not_opening.2.1 listens) same.closed
  flushed _ := .of_flushed
  ended _ closed _ := ⟨fun _ => closed, fun _ => .inl closed⟩
  segment _ _ same _ run settle := by
    refine ⟨same.closed, ?_⟩
    obtain rfl | opening := TcpEffect.settle_taken_syn_opening settle
    · exact .of_row run
    · exact fun _ rests => (opening.elim rests.not_opening.2.2.1 rests.not_opening.2.2.2).elim
  predicted kept run := (kept.mono fun _ _ _ same => same.closed).and ((predicted_rows laws run).mono fun _ _ _ => And.left)
  reported same run kept _ := ⟨same.closed, .of_reported run kept⟩

private theorem ArriveSteps.carried (laws : TcpStorageLaws mem) {micros : U64} :
    ArriveSteps mem False key micros now (fun _ => Resting) (fun _ => Carried) where
  refl _ := .refl
  trans := .trans
  weaken := Resting.carried
  after := Resting.then
  clocked later := (SameSend.resting { kept := .of_clock later })
  ticked := .of_tick
  seated _ _ _ _ opening _ := .of_not (by simp [TcpEffect.Opened, opening])
  flushed _ := .of_flushed
  ended _ closed _ := .of_closed closed
  segment _ _ _ _ run settle := by
    obtain rfl | opening := TcpEffect.settle_taken_syn_opening settle
    · rw [TcpEffect.arrive_row_with_mtu_eq] at run
      obtain ⟨_, -, waits⟩ := TcpEffect.thenWaits_inv run
      exact .of_waited (waits ▸ waitedRow_twice _)
    · exact (Resting.of_not (by rcases opening with opening | opening <;> simp [TcpEffect.Opened, opening])).carried
  predicted _ run := (predicted_rows laws run).mono fun _ _ _ => And.right
  reported _ run kept gone := (Resting.of_reported run kept fun abort => by
    rcases gone abort with is | is <;> simp [TcpEffect.Opened, is]).carried

/-- `arrive`, for whatever comes from below. -/
theorem TextSince.of_arrive (from_ : TextSince mem s nm since)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {b} {answer}
    (run : (tcpTakes mem).arrive s now b = ok (answer, s'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h')
    (waited : WaitedOn config key cookieKey deviceMtu l es nm) : TextSince mem s' nm since := by
  refine from_.of_rows rel' waited fun i old row slot slot' called _ rests => ?_
  obtain ⟨_, prior, -, received⟩ :=
    (TcpLayerTopJoin.ArriveSteps.arrive laws (ArriveSteps.rests laws) nofun (.of_rows (fun _ => .refl) rfl) run).back i row slot'
  obtain rfl := SlotSome.unique slot prior
  obtain ⟨stands, resting⟩ := waited.before rel rel' slot called
  obtain ⟨text, kept⟩ := received stands rests
  exact kept (resting text) since

theorem TextTimed.of_arrive (timed : TextTimed mem s) (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {b}
    {answer} (run : (tcpTakes mem).arrive s now b = ok (answer, s'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') : TextTimed mem s' :=
  timed.of_carried rel rel' (TcpEffect.PathLesson.arrive_keeps_mark mem run)
    (TcpLayerTopJoin.ArriveSteps.arrive laws (ArriveSteps.carried laws) nofun (.of_rows (fun _ => .refl) rfl) run)

#print axioms TextSince.of_arrive
#print axioms TextTimed.of_arrive

end TcpTop
