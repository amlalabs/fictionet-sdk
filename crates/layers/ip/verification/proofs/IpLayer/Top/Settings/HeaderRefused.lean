import IpLayer.Top.HeaderReady
import IpLayer.Top.Rfc.IpReadingBridge
import IpLayer.Top.Rfc.PreparedRefusal
import IpLayer.Top.Settings.CallsAt
import IpLayer.Top.Settings.HeaderRefused4
import IpLayer.Top.Settings.HeaderRefused6

/-! # IP or the layer below refuses a datagram of a transport -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_interface_datagrams fictionet_interface_packets fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c₀ : Config}
  {limits : memory.Limits} {h : Hosted} {k : Carried} {s prepared : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState}
  {request : IpSend U32 fictionet_interface_datagrams.Leading} {head : layer.Header (Frame U32)}

/-- **IP refuses a datagram** of a transport when it is asked for the header, and keeps its state. For one too long it names
the longest payload that the path carries. -/
theorem CallsAt.header_never (here : CallsAt mem c₀ limits h k s st) {why : SendRefusal}
    (header : (ipCompletionNativeLayer mem).LayerInst.header s request = ok (.Never why, prepared)) :
    prepared = s ∧ (∃ ev, RefusedRequest c₀ st request [] [] (sendRefusalOf why) ev) ∧
      ∀ most, why = .TooLarge most →
        most.val + (if (RfcFormIpReading.ipRequestOf request).ipv6 then 40 else 20) = pathCarries c₀ st request := by
  obtain ⟨ran, rfl⟩ := header_ready.mp header
  refine ⟨rfl, ?_, ?_⟩
  · cases to_ : request.destination with
    | V4 => exact here.at_.header_never4 here.aged to_ ran
    | V6 => exact here.at_.header_never6 here.aged to_ ran
  · rintro most rfl
    obtain ⟨-, limit⟩ := here.at_.inv.header_limit here.aged ran
    unfold pathCarries
    rw [here.at_.host]
    cases to_ : request.destination <;> rw [to_] at limit
    case V4 =>
      have four : (RfcFormIpReading.ipRequestOf request).ipv6 = false ∧
          (sendKey (RfcFormIpReading.ipSendOf request [])).ipv6 = false := by
        simp [RfcFormIpReading.ipRequestOf, RfcFormIpReading.ipSendOf, sendKey, to_]
      dsimp only
      rw [four.1, four.2]
      exact limit.trans (congrArg (st.q.pmtu4.limit _) (destination4_of to_ []).symm)
    case V6 => simpa [RfcFormIpReading.ipRequestOf, RfcFormIpReading.ipSendOf, sendKey, to_, ipAddrOf_eq, addrOf, Hosted.host,
      ← u128_from_be_bytes_wire] using limit (addrOf request.source) request.tos.val

/-- **The layer below refuses a datagram** that IP gave a header: the transport gets the same refusal, and IP keeps its state.
`selected` is whether the link had been chosen by then. -/
theorem CallsAt.header_refused (here : CallsAt mem c₀ limits h k s st)
    (header : (ipCompletionNativeLayer mem).LayerInst.header s request = ok (.Now head, prepared)) (why : SendRefusal)
    (selected : Bool) :
    prepared = s ∧ ∃ answer ev,
      Machines.Calls.headerRefusal (ipCompletionNativeLayer mem).LayerInst s head.len selected why = ok answer ∧
      sendRefusalOf answer = sendRefusalOf why ∧
      RefusedRequest c₀ st request [.unsent (sendRefusalOf why)]
        [.request (addrOf head.requested.next_hop) head.requested.bytes.val head.requested.tos.val] (sendRefusalOf why) ev := by
  obtain ⟨ran, rfl⟩ := header_ready.mp header
  obtain ⟨answer, refused, same⟩ := headerRefusal_same mem prepared head.len selected why
  suffices ∃ ev, RefusedRequest c₀ st request _ _ _ ev from ⟨rfl, answer, this.choose, refused, same, this.choose_spec⟩
  cases to_ : request.destination with
  | V4 => exact here.at_.header_refused4 here.aged to_ ran why
  | V6 => exact here.at_.header_refused6 here.aged to_ ran why

end IpLayerTop
