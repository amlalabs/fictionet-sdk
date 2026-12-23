import TcpLayer.Step.Data.Send.CallSendPlus
import TcpLayer.Step.RowsInvPlus.Host.Active
import TcpLayer.Step.RowsInvPlus.Host.Passive
import TcpLayer.Step.RowsInvPlus.Host.Set
import TcpLayer.Step.RowsInvPlus.Host.Status
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.ReceiveStep

/-! # What a call puts in the log, named from the run

A caller that has run a call knows the host before it, the time, the question and the answer. These
decide the steps of the log. Their time is the clock of the host after the call (`effNow`), which is
the time the form gives the call, so no step reads the log before it. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusHost
open TcpLayerStepClock (effNow effNow_val)
open fictionet_interface_streams.tcp (TcpName TcpSetting TcpBound)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {a : TcpSettleAnswer}
  {now : U64} {data : Slice U8}

/-- The steps of a call of the application at `now`: `steps` at the clock of the host after it. The
second case is no answer to such a call. -/
def loggedAt (steps : Nat → HostA → List (CallsEv Msg)) (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    TcpSettleAnswer → List TcpSettleEv
  | .inl x => (steps (effNow s now).val x).map .base
  | .inr _ => []

/-- A call whose steps are named over the invariant of the host and its names has them over `TcpRel`. -/
theorem TcpRel.of_named (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {q : HostQ}
    {steps : Nat → HostA → List (CallsEv Msg)}
    (step : ∀ {settled l h}, WithNames mem settled (TcpTopInvPlus mem laws config key cookieKey deviceMtu) s l h →
      let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
      let t := r.clock l now
      ∃ x s', inPlaceCall mem s now q = ok (x, s') ∧
        TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ steps t x)
          (h ++ [.above (.call q), .up (.answer x)]) ∧
        r.At t (steps t x) ∧
        ∀ nm count, q.1 = .ReceiveRead nm count → ∀ e ∈ steps t x, e.receiveQuiet = false →
          steps t x = [e] ∧ ∀ row,
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) →
            TcpEffect.ownsName row nm.generation → tcpNameId nm ∉ HostForm.names (toHostLog l))
    (run : (tcpHostApiWithSettleOn mem deviceMtu).call s now (.inl q) = ok (a, s')) :
    TcpRel mem laws config key cookieKey deviceMtu s' (l ++ loggedAt steps s now a)
      (h ++ [.above (.call (.inl q)), .up (.answer a)]) := by
  obtain ⟨kept, hBase, base⟩ := rel
  obtain ⟨x, next, made, after, timed, receive⟩ := step ⟨base.1, base.2.1⟩
  dsimp only [tcpHostApiWithSettleOn] at run
  rw [made, bind_ok] at run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  have clock : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (project l) now =
      (effNow s now).val := by
    rw [effNow_val, base.1.clock_inv.clock_eq]
    rfl
  rw [clock] at after timed receive
  obtain ⟨_, -, inv, -⟩ := base.1.witness
  have rows := callRows_in_place laws (inv.1.count_ok.imp fun _ found => found.1) made
  have names := base.2.1.of_call (lasting_settledBefore l) base.1.toRel after.toRel rows receive
    (base.2.1.opened.of_call base.1.toRel after.toRel made timed)
  have both := base.of_ordinary ⟨after, names⟩ rfl (·.of_waiterKept (.of_callRows rows))
    (·.of_callRows · inv.1.gen_mono rows)
  exact step_base kept base both

/-- `TcpRel.of_named` for a call that is no RECEIVE, whose steps read no names. -/
theorem TcpRel.of_call (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {q : HostQ}
    {steps : Nat → HostA → List (CallsEv Msg)} (other : ∀ nm count, q.1 ≠ .ReceiveRead nm count)
    (step : ∀ {l h}, TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
      CallSteps mem laws config key cookieKey deviceMtu s l h now q steps)
    (run : (tcpHostApiWithSettleOn mem deviceMtu).call s now (.inl q) = ok (a, s')) :
    TcpRel mem laws config key cookieKey deviceMtu s' (l ++ loggedAt steps s now a)
      (h ++ [.above (.call (.inl q)), .up (.answer a)]) :=
  rel.of_named (fun before =>
    let ⟨x, next, made, after, timed, _⟩ := step before.1
    ⟨x, next, made, after, timed, fun nm count is => (other nm count is).elim⟩) run

/-- STATUS puts in the log what `statusSteps` says of its answer. -/
theorem status_logged (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm : TcpName}
    (run : (tcpHostApiWithSettleOn mem deviceMtu).call s now (.inl (.Status nm, data)) = ok (a, s')) :
    TcpRel mem laws config key cookieKey deviceMtu s' (l ++ loggedAt (statusSteps nm data) s now a)
      (h ++ [.above (.call (.inl (.Status nm, data))), .up (.answer a)]) :=
  rel.of_call nofun (call_status_plus now nm data) run

/-- A setting puts in the log what `setSteps` says of its answer. -/
theorem set_logged (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm : TcpName}
    {setting : TcpSetting}
    (run : (tcpHostApiWithSettleOn mem deviceMtu).call s now (.inl (.Set nm setting, data)) = ok (a, s')) :
    TcpRel mem laws config key cookieKey deviceMtu s' (l ++ loggedAt (setSteps nm setting data) s now a)
      (h ++ [.above (.call (.inl (.Set nm setting, data))), .up (.answer a)]) :=
  rel.of_call nofun (call_set_plus now nm setting data) run

/-- A passive OPEN puts in the log what `openPassiveSteps` says of the row and the answer. -/
theorem open_passive_logged (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {at_ : Usize}
    {port : U16} {bound : TcpBound}
    (run : (tcpHostApiWithSettleOn mem deviceMtu).call s now (.inl (.OpenPassive at_ port bound, data)) =
      ok (a, s')) :
    TcpRel mem laws config key cookieKey deviceMtu s'
      (l ++ loggedAt (openPassiveSteps mem s at_ port bound data) s now a)
      (h ++ [.above (.call (.inl (.OpenPassive at_ port bound, data))), .up (.answer a)]) :=
  rel.of_call nofun (call_open_passive_plus now at_ port bound data) run

/-- An active OPEN that the host admits (`tcpAdmits`) puts in the log what `openActiveSteps` says of
the row and the answer. -/
theorem open_active_logged (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {at_ : Usize}
    {la ra : fictionet_core.addresses.Address} {lp rp : U16}
    (admitted : tcpAdmits deviceMtu (.OpenActive at_ la lp ra rp, data))
    (run : (tcpHostApiWithSettleOn mem deviceMtu).call s now (.inl (.OpenActive at_ la lp ra rp, data)) =
      ok (a, s')) :
    TcpRel mem laws config key cookieKey deviceMtu s'
      (l ++ loggedAt (openActiveSteps mem s at_ la lp ra rp data) s now a)
      (h ++ [.above (.call (.inl (.OpenActive at_ la lp ra rp, data))), .up (.answer a)]) :=
  rel.of_call nofun (call_open_active_plus now at_ la lp ra rp data admitted) run

/-- SEND puts in the log what `sendSteps` says of the row and the answer. -/
theorem send_logged (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm : TcpName}
    {count : Usize} {urgent : Bool}
    (run : (tcpHostApiWithSettleOn mem deviceMtu).call s now (.inl (.SendWritten nm count urgent, data)) =
      ok (a, s')) :
    TcpRel mem laws config key cookieKey deviceMtu s'
      (l ++ loggedAt (sendSteps mem s nm count urgent data) s now a)
      (h ++ [.above (.call (.inl (.SendWritten nm count urgent, data))), .up (.answer a)]) :=
  rel.of_call nofun (TcpLayerTopDataSend.call_send_plus now nm count urgent data) run

/-- RECEIVE puts in the log what `receiveSteps` says of the row and the answer. -/
theorem receive_logged (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm : TcpName}
    {count : Usize}
    (run : (tcpHostApiWithSettleOn mem deviceMtu).call s now (.inl (.ReceiveRead nm count, data)) =
      ok (a, s')) :
    TcpRel mem laws config key cookieKey deviceMtu s'
      (l ++ loggedAt (receiveSteps mem s nm (.ReceiveRead nm count, data)) s now a)
      (h ++ [.above (.call (.inl (.ReceiveRead nm count, data))), .up (.answer a)]) :=
  rel.of_named (fun before => by
    obtain ⟨x, next, _, rfl, made, after, timed, -, alone⟩ := receive_meets now nm count data before
    refine ⟨x, next, made, after, timed, fun _ _ is => ?_⟩
    cases is
    exact alone) run

end TcpTop

#print axioms TcpTop.TcpRel.of_named
#print axioms TcpTop.status_logged
#print axioms TcpTop.set_logged
#print axioms TcpTop.open_passive_logged
#print axioms TcpTop.open_active_logged
#print axioms TcpTop.send_logged
#print axioms TcpTop.receive_logged
