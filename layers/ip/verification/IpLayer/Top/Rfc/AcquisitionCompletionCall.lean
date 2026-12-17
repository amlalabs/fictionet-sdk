import IpLayer.Top.Rfc.AcquisitionCompletionSteps

/-! The exact ordinary call law for the total IP API. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open Machines Machines.Calls FictionetSpec.Ip.Host IpLayerHost RfcFormIpReading

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Every request has the ordinary call receipt, with its actual answer in
the extended trace and the native post-state in the reached relation. -/
theorem ipRelWithCompletion_call
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {hosts : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {log : List Whole.Ev} {calls : List IpEvWithCompletion}
    (configured : HostsOf hosts c₀ e4 g4 g6)
    (timeout : c₀.reassembly_timeout_ms.val ≤ U64.max / 2)
    (now : U64) (request : IpCall)
    (live : IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct ip log calls) :
    ∃ answer written events, (ipTotalApi mem).call ip now request = ok (answer, written) ∧
      IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct written (log ++ events)
        (calls ++ [.above (.call request), .up (.answer answer)]) ∧
      let rfc := ipRfcWithCompletion hosts ipChoices
      rfc.At (rfc.clock log now) events ∧
        OnTime rfc log events (rfc.clock log now) (rfc.clock log now) := by
  have transport (admitted : (ipTransportApi mem).admits ip request) :
      ∃ answer written events, (ipTotalApi mem).call ip now request = ok (answer, written) ∧
        IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct written (log ++ events)
          (calls ++ [.above (.call request), .up (.answer answer)]) ∧
        let rfc := ipRfcWithCompletion hosts ipChoices
        rfc.At (rfc.clock log now) events ∧
          OnTime rfc log events (rfc.clock log now) (rfc.clock log now) := by
    obtain ⟨answer, written, events, run, reached, atTime, onTime⟩ :=
      (ip_meets_rfc_aux mem hosts c₀ e4 g4 g6 configured timeout).call now request admitted live.1
    have extended := ipRelWithCompletion_replay live reached (by
      intro enabled
      cases request with
      | maxSizes request => simp [tookAbove, ipReading]
      | pathTooBig report => simp [tookAbove, ipReading]
      | acquiring _ => exact (show False from admitted).elim)
    refine ⟨.inl answer, written, events, ?_, extended, ?_, ?_⟩
    · rw [ipTotalApi_call_transport mem ip now request admitted, run]
      exact bind_tc_ok (answer, written) (fun (a, s) => ok ((Sum.inl a : IpAnswerWithCompletion), s))
    · rw [ipRfcWithCompletion_clock]
      exact atTime
    · rw [ipRfcWithCompletion_clock]
      exact onTime
  cases request with
  | maxSizes _ => exact transport trivial
  | pathTooBig _ => exact transport trivial
  | acquiring enabled =>
    obtain ⟨written, run, reached, atTime, onTime⟩ :=
      ipRelWithCompletion_set_acquiring4 live (hostsOf_timed configured) now enabled
    exact ⟨.inr (), written, [.setAcquiring4 enabled], run, reached, atTime, onTime⟩

end IpLayerTop
