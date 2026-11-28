import TcpLayerTopDataPhaseSelect
import TcpLayerTopRowsInvPlusSteps

open Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopDataGeneralDefs TcpLayerTopRowsInvPlus

set_option autoImplicit false

/-! # The selected-row transport arrival over the carried relation

`arrive_selected_of_general_step_unicast_plus` is
`TcpLayerTopDataPhaseSelect.arrive_selected_of_general_step_unicast` with the carried
relation `TcpTopInvPlus` in place of `TcpTopRel`: the step receives the carried relation
of the state it starts from (the host itself, or the host after the clock tick read
through `TcpObsEq`), so a step can read the row records of its witness. The rows do not
change before the step, so the records do not either.
-/

namespace TcpLayerTopDataPhaseSelectPlus

section
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Array U8 32#usize}

/-- The carried relation of the state a general step starts from: the host itself
(`ce`), or the host after the clock tick, read through `TcpObsEq`. -/
theorem tcpTopInvPlus_prelude {s base : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now effective : U64} {ce : Bool}
    (H : TcpTopInvPlus mem laws config key s l h)
    (hbase : if ce then base = s ∧ effective = now
      else TcpObsEq mem base (if now > s.clock then { s with clock := now } else s) ∧
        effective = (if now > s.clock then now else s.clock)) :
    TcpTopInvPlus mem laws config key base
      (l ++ (if ce then [] else [.clockTick ((tcpHostForm config.receive_bytes key).clock l now)]))
      h := by
  cases ce with
  | true =>
    simp only [↓reduceIte] at hbase
    obtain ⟨rfl, -⟩ := hbase
    simpa only [↓reduceIte, List.append_nil] using H
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    obtain ⟨obs, -⟩ := hbase
    obtain ⟨cs, reads, rows, notBefore, due, records⟩ := H.witness_records
    obtain ⟨clockRel, -, -, clockReads, clockRows, clockNb, clockDue⟩ :=
      TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core_with now [] (by simp [tookBelow])
        (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) H.toRel reads rows notBefore due
    have clockRel' := clockRel
    rw [List.append_nil] at clockRel'
    have sameRows : (if now > s.clock then { s with clock := now } else s).rows = s.rows := by
      split <;> rfl
    obtain ⟨baseRel, baseRows, baseNb, baseDue⟩ :=
      TcpLayerTopRowsInvPlusSteps.tcpTopRel_of_obsEq_with_records_plus obs clockRel' clockReads
        ⟨clockRows, recordsInv_of_rows_eq records sameRows⟩ clockNb clockDue
    exact ⟨baseRel.kept, baseRel.clock_inv, baseRel.host_queue,
      ⟨cs, clockReads, baseRows, baseNb, baseDue⟩, baseRel.no_wire_close, baseRel.open_first⟩

/-- **The carried selected-row arrival.** `arrive_selected_of_general_step_unicast` whose
step receives the carried relation of the state it starts from. -/
theorem arrive_selected_of_general_step_unicast_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (H : TcpTopInvPlus mem laws config key s l h) (target : TargetsRow mem s b at_ row hasFin)
    (step : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective,
      let r := tcpHostForm config.receive_bytes key
      let t := r.clock l now
      let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf net)).localGroup) = false →
      syns_of dg = ok sy → ce_of net dg = ok ce →
      (if ce then base = s ∧ effective = now
       else TcpObsEq mem base (if now > s.clock then { s with clock := now } else s) ∧
         effective = (if now > s.clock then now else s.clock)) →
      TcpTopInvPlus mem laws config key base (l ++ prelude) h →
      r.clock (l ++ prelude) effective = t →
      TargetsRow mem base b at_ row hasFin →
      ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
        TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
        r.At t es ∧ OnTime r (l ++ prelude) es t t) :
    ArriveObl mem laws config key s l h now b :=
  TcpLayerTopDataPhaseSelect.arrive_selected_of_general_step_unicast H.toRel target
    fun proto dg src dst net bytes sy ce base effective hb addresses network datagram unicast
      syns hce hbase _ clock baseTarget =>
    step proto dg src dst net bytes sy ce base effective hb addresses network datagram unicast
      syns hce hbase (tcpTopInvPlus_prelude H hbase) clock baseTarget

end

#print axioms tcpTopInvPlus_prelude
#print axioms arrive_selected_of_general_step_unicast_plus

end TcpLayerTopDataPhaseSelectPlus
