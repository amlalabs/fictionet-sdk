import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.EstAdvKeptJoinReactionOk
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EnterSackRecoveryRk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.Fw1JoinGeomCase
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants

/-! # Accepted text outside `TailGeometry` reaches the retained FIN (`TcpLayerTopDataArriveOtherGoKeptGeom`)

RFC 9293 section 3.10.7.4, eighth check. On a row that takes text and keeps no FIN of its own
(`recv.fin = false`), a segment outside `TcpLayerTopDataGeneralGo.TailGeometry` has a retained
FIN (`KeptFin`), text, text that reaches RCV.NXT in order (not `KeptFinOffNext`), and a capped
take that does not stop before the FIN's backing run (not `CappedTextBeforeFinRun`); the backing
run exists (`RowMatchesInc.kept_fin_backed`). So its in-order text reaches the FIN's backing run:
the geometry of `KeptJoinText` (ESTABLISHED) and `KeptJoinTextFw` (FIN-WAIT-1, FIN-WAIT-2).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataArriveOtherGoKeptGeom

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem}

/-- The receive geometry of in-order text whose capped take reaches a retained FIN's backing
run (the last conjuncts of `KeptJoinText` and `KeptJoinTextFw`). -/
abbrev JoinGeom (laws : TcpStorageLaws mem) (c : conn.Conn Bf Rn) (sg : arrive.Seg) : Prop :=
  ∃ position textPosition : U64,
    seq.lift_seq c.recv.next sg.seq = ok position ∧
    position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok textPosition ∧
    textPosition.val ≤ c.recv.next.val ∧
    c.recv.next.val - textPosition.val < sg.text.val ∧
    ∃ held ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val ∧
      held.1 ≤ c.recv.next.val + min
        (min (min (sg.text.val - (c.recv.next.val - textPosition.val))
          (c.recv.edge.val - c.recv.next.val))
          (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))
        (c.recv_cold.early_fin.val - c.recv.next.val)

/-- **A segment outside `TailGeometry` reaches the retained FIN**: on a row with a 4-tuple, no FIN
taken yet, a SYN-free segment and RCV.NXT below 2^62, a segment outside `TailGeometry` has a
retained FIN, and its in-order text's capped take reaches the FIN's backing run (`JoinGeom`). -/
theorem joinGeom_of_not_tailGeometry {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg}
    {c : conn.Conn Bf Rn} {sg : arrive.Seg}
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (hft : HasFourTuple c.state) (hrfin : c.recv.fin = false)
    (hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8) (hB2 : c.recv.next.val < 2 ^ 62)
    (htg : ¬ TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg) :
    TcpLayerArrive.KeptFin c ∧ JoinGeom laws c sg := by
  have kept : TcpLayerArrive.KeptFin c := by
    by_contra h0
    exact htg (Or.inl h0)
  have hasText : sg.text > 0#usize := by
    by_contra h0
    exact htg (Or.inr (Or.inr (Or.inl ⟨kept, h0⟩)))
  obtain ⟨position, run0, value0⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hB2)
  have inOrder : position.val ≤ c.recv.next.val ∧ c.recv.next.val < position.val + sg.text.val := by
    rw [value0]
    by_contra h0
    apply htg (Or.inr (Or.inr (Or.inr ⟨kept, hasText, ?_⟩)))
    omega
  have h0 : (core.convert.num.FromU64Bool.from false).val = 0 := rfl
  have hpb : position.val + (core.convert.num.FromU64Bool.from false).val ≤
      UScalar.max UScalarTy.U64 := by
    rw [h0]; have := position.hBounds; scalar_tac
  obtain ⟨tp, htp, htpv⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := position)
    (y := core.convert.num.FromU64Bool.from false) hpb)
  have htpe : tp = position := UScalar.eq_of_val_eq (by rw [htpv, h0]; rfl)
  rw [htpe] at htp
  have hflag : ((sg.flags &&& arrive.SYN) != 0#u8) = false := by rw [hsyn0]; rfl
  have hsum : position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok position := by rw [hflag]; exact htp
  have hpos : sg.text.val > 0 := hasText
  obtain ⟨held, member, finish⟩ :=
    hm.kept_fin_backed hft (TcpLayerTopDataGeneralGo.isSome_of_keptFin hrfin kept)
  refine ⟨kept, position, position, run0, hsum, inOrder.1, by omega, held, member, finish, ?_⟩
  by_contra hlt
  exact htg (Or.inr (Or.inl ⟨kept, position, position, run0, hsum, inOrder.1, by omega,
    held, member, finish, by omega⟩))

/-- **ESTABLISHED accepted text outside `TailGeometry` is `KeptJoinText`.** -/
theorem keptJoinText_of_not_tailGeometry {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg}
    {c : conn.Conn Bf Rn} {arv : Arrival} {sg : arrive.Seg}
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (hest : c.state = .Established) (hacc : rxVerd c arv.segment = .accept)
    (hrfin : c.recv.fin = false)
    (hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8) (hB2 : c.recv.next.val < 2 ^ 62)
    (htg : ¬ TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg) :
    TcpLayerTopDataArriveOtherGoKeptFin.KeptJoinText laws c arv sg := by
  obtain ⟨kept, geom⟩ :=
    joinGeom_of_not_tailGeometry hm (by rw [hest]; trivial) hrfin hsyn0 hB2 htg
  exact ⟨hest, kept, hacc, geom⟩

/-- **FIN-WAIT-1 / FIN-WAIT-2 accepted text outside `TailGeometry` is `KeptJoinTextFw`.** -/
theorem keptJoinTextFw_of_not_tailGeometry {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg}
    {c : conn.Conn Bf Rn} {arv : Arrival} {sg : arrive.Seg}
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (hfw : c.state = .FinWait1 ∨ c.state = .FinWait2) (hacc : rxVerd c arv.segment = .accept)
    (hrfin : c.recv.fin = false)
    (hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8) (hB2 : c.recv.next.val < 2 ^ 62)
    (htg : ¬ TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg) :
    TcpLayerTopDataArriveOtherGoKeptFinWait.KeptJoinTextFw laws c arv sg := by
  have hft : HasFourTuple c.state := by rcases hfw with e | e <;> rw [e] <;> trivial
  obtain ⟨kept, geom⟩ := joinGeom_of_not_tailGeometry hm hft hrfin hsyn0 hB2 htg
  exact ⟨hfw, kept, hacc, geom⟩

/-- **The ESTABLISHED accepted segments outside `TailGeometry` are `KeptJoinCase`**: on an
ESTABLISHED row that keeps no FIN of its own, accepted SYN-free text outside `TailGeometry`
reaches the retained FIN (`keptJoinText_of_not_tailGeometry`), so by URG and by whether SEG.ACK
passes SND.UNA it is `KeptJoinSlice`, `KeptJoinQuietSlice` or `KeptJoinUrgSlice`. -/
theorem keptJoinCase_of_not_tailGeometry {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg}
    {rs0 : ReceiveState} {c c2 c' : conn.Conn Bf Rn} {arv : Arrival} {sg : arrive.Seg}
    {ack : U64}
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment) (hsyn : arv.segment.header.flags.syn = false)
    (hest : c.state = .Established) (hacc : rxVerd c arv.segment = .accept)
    (hrfin : c.recv.fin = false)
    (htg : ¬ TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg) :
    TcpLayerTopDataArriveQuietResidual.KeptJoinCase laws c c2 c' arv sg ack := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim
    rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at this
    exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_syn sg.flags)
      (by rw [← hfl]; exact hsyn)
  obtain ⟨-, kept, -, geom⟩ :=
    keptJoinText_of_not_tailGeometry (arv := arv) hm hest hacc hrfin hsyn0 hB2 htg
  cases hurg : arv.segment.header.flags.urg
  · rcases Nat.lt_or_ge c.send.una.val ack.val with hadv | hle
    · exact Or.inl ⟨hest, kept, hacc, hurg, hadv, geom⟩
    · exact Or.inr (Or.inl ⟨hest, kept, hacc, hurg, hle, geom⟩)
  · rcases Nat.lt_or_ge c.send.una.val ack.val with hadv | hle
    · exact Or.inr (Or.inr ⟨hest, kept, hacc, hurg, Or.inl hadv, geom⟩)
    · exact Or.inr (Or.inr ⟨hest, kept, hacc, hurg, Or.inr hle, geom⟩)

/-- `keptJoinCase_of_not_tailGeometry` as the dispatcher's premise
(`TcpLayerTopDataArriveQuietResidual.EstJoinGeomCase`). -/
theorem estJoinGeomCase_holds : TcpLayerTopDataArriveQuietResidual.EstJoinGeomCase deviceMtu :=
  fun hm env hseg hsyn hest hacc hrfin htg =>
    keptJoinCase_of_not_tailGeometry hm env hseg hsyn hest hacc hrfin htg

#print axioms estJoinGeomCase_holds

/-- `keptJoinTextFw_of_not_tailGeometry` on FIN-WAIT-1 past our SYN as the dispatcher's premise
(`TcpLayerTopDataArriveQuietResidual.Fw1JoinGeomCase`). -/
theorem fw1JoinGeomCase_holds : TcpLayerTopDataArriveQuietResidual.Fw1JoinGeomCase deviceMtu :=
  by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ arv sg _ hm env hseg hsyn hfw1 hiu hacc hrfin htg
    have hB2 : _ := env.next_lim
    rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at hB2
    have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
    have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
      TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_syn sg.flags)
        (by rw [← hfl]; exact hsyn)
    exact ⟨hfw1, hiu, keptJoinTextFw_of_not_tailGeometry hm (Or.inl hfw1) hacc hrfin hsyn0 hB2 htg⟩

#print axioms fw1JoinGeomCase_holds

/-- `keptJoinTextFw_of_not_tailGeometry` on FIN-WAIT-2 as the dispatcher's premise
(`TcpLayerTopDataArriveQuietResidual.Fw2JoinGeomCase`). -/
theorem fw2JoinGeomCase_holds : TcpLayerTopDataArriveQuietResidual.Fw2JoinGeomCase deviceMtu :=
  by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ arv sg _ hm env hseg hsyn hfw2 hacc htg
    have hB2 : _ := env.next_lim
    rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at hB2
    have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
    have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
      TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_syn sg.flags)
        (by rw [← hfl]; exact hsyn)
    exact ⟨hfw2, keptJoinTextFw_of_not_tailGeometry hm (Or.inr hfw2) hacc
      (TcpLayerTopDataGeneralGoTakesText.finWait2_recv_fin hm hfw2) hsyn0 hB2 htg⟩

#print axioms fw2JoinGeomCase_holds

/-- `keptJoinTextFw_of_not_tailGeometry` on FIN-WAIT-1 at SND.UNA = ISS as the dispatcher's premise
(`TcpLayerTopDataArriveQuietResidual.Fw1IssJoinGeomCase`). -/
theorem fw1IssJoinGeomCase_holds : TcpLayerTopDataArriveQuietResidual.Fw1IssJoinGeomCase deviceMtu := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ arv sg _ hm env hseg hsyn hfw1 hui hacc hrfin htg
  have hB2 : _ := env.next_lim
  rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at hB2
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_syn sg.flags)
      (by rw [← hfl]; exact hsyn)
  exact ⟨hfw1, hui, keptJoinTextFw_of_not_tailGeometry hm (Or.inl hfw1) hacc hrfin hsyn0 hB2 htg⟩

#print axioms fw1IssJoinGeomCase_holds

end TcpLayerTopDataArriveOtherGoKeptGeom
