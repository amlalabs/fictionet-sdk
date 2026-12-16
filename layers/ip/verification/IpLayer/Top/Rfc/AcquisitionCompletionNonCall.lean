import IpLayer.Top.Rfc.AcquisitionCompletionSteps

/-! Unchanged native non-call results after extending the IP answer history. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open Machines Machines.Calls FictionetSpec.Ip.Host IpLayerHost RfcFormIpReading

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {hosts : Whole.Hosts}
variable {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
variable {ct : Whole.State → Prop} {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
variable {log : List Whole.Ev} {calls : List IpEvWithCompletion}

private abbrev nativeLayer (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :=
  Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem

theorem ipRelWithCompletion_want
    (configured : HostsOf hosts c₀ e4 g4 g6)
    (timeout : c₀.reassembly_timeout_ms.val ≤ U64.max / 2)
    (now : U64) (request : fictionet_interface_datagrams.IpSend U32 Unit)
    (live : IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct ip log calls) :
    ∃ written events, (nativeLayer mem).LayerInst.want ip now request = ok written ∧
      IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct written (log ++ events) calls ∧
      let rfc := ipRfcWithCompletion hosts ipChoices
      rfc.At (rfc.clock log now) events ∧
        OnTime rfc log events (rfc.clock log now) (rfc.clock log now) := by
  obtain ⟨written, events, ran, reached, atTime, onTime⟩ :=
    (ip_meets_rfc_aux mem hosts c₀ e4 g4 g6 configured timeout).want now request live.1
  have prior : IpRelHosts mem hosts c₀ e4 g4 g6 ct written (log ++ events)
      (calls.filterMap forgetIpUnitEvent ++ []) := by simpa using reached
  have extended := ipRelWithCompletion_replay live prior (by simp [tookAbove])
  refine ⟨written, events, ran, ?_, ?_, ?_⟩
  · simpa using extended
  · rw [ipRfcWithCompletion_clock]
    exact atTime
  · rw [ipRfcWithCompletion_clock]
    exact onTime

theorem ipRelWithCompletion_unblocked
    (configured : HostsOf hosts c₀ e4 g4 g6)
    (timeout : c₀.reassembly_timeout_ms.val ≤ U64.max / 2)
    (live : IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct ip log calls) :
    ∃ written, (nativeLayer mem).LayerInst.unblocked ip = ok written ∧
      IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct written log calls := by
  obtain ⟨written, ran, reached⟩ :=
    (ip_meets_rfc_aux mem hosts c₀ e4 g4 g6 configured timeout).unblocked live.1
  exact ⟨written, ran, reached, live.2⟩

theorem ipRelWithCompletion_pull
    (configured : HostsOf hosts c₀ e4 g4 g6)
    (timeout : c₀.reassembly_timeout_ms.val ≤ U64.max / 2)
    (now : U64) (live : IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct ip log calls) :
    ∃ p written events, (nativeLayer mem).pull ip now = ok (p, written) ∧
      IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct written (log ++ events) (calls ++ pulled p) ∧
      let rfc := ipRfcWithCompletion hosts ipChoices
      rfc.At (rfc.clock log now) events ∧
        OnTime rfc log events (rfc.clock log now) (rfc.clock log now) ∧
        ∀ x, p = .Up x → ∀ why, ipBackUp why x →
          ∃ refused extra, (nativeLayer mem).refused written now why = ok refused ∧
            IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct refused (log ++ events ++ extra)
              (calls ++ [.up (.record x), .above (.refusal why)]) ∧
            rfc.At (rfc.clock (log ++ events) now) extra ∧
            OnTime rfc (log ++ events) extra
              (rfc.clock (log ++ events) now) (rfc.clock (log ++ events) now) := by
  obtain ⟨p, written, events, ran, reached, atTime, onTime, refuse⟩ :=
    (ip_meets_rfc_aux mem hosts c₀ e4 g4 g6 configured timeout).pull now live.1
  have extended := ipRelWithCompletion_replay live reached (by cases p <;> simp [pulled, tookAbove])
  refine ⟨p, written, events, ran, ?_, ?_, ?_, ?_⟩
  · cases p <;> exact extended
  · rw [ipRfcWithCompletion_clock]
    exact atTime
  · rw [ipRfcWithCompletion_clock]
    exact onTime
  · intro x isUp why goesBack
    obtain ⟨refused, extra, ranRefusal, reachedRefusal, atRefusal, onRefusal⟩ :=
      refuse x isUp why goesBack
    have joined : IpRelHosts mem hosts c₀ e4 g4 g6 ct refused (log ++ (events ++ extra))
        (calls.filterMap forgetIpUnitEvent ++ [.up (.record x), .above (.refusal why)]) := by
      simpa only [List.append_assoc] using reachedRefusal
    have extendedRefusal := ipRelWithCompletion_replay live joined (by
      intro enabled
      cases why with
      | Neither up =>
        cases up with
        | Upward delivered => cases delivered <;> simp [tookAbove, ipReading]
        | ProbeDue _ _ => simp [tookAbove, ipReading]
      | Refused port => simp [tookAbove, ipReading])
    refine ⟨refused, extra, ranRefusal, ?_, ?_, ?_⟩
    · rw [List.append_assoc]
      exact extendedRefusal
    · rw [ipRfcWithCompletion_clock]
      exact atRefusal
    · rw [ipRfcWithCompletion_clock]
      exact onRefusal

end IpLayerTop
