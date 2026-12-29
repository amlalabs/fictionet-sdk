import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollNetTraceLinkStationModelReads
import StackProofs.Top.Glue.PollPublicLinkStationAddressReachedCalls
import StackProofs.Top.Glue.PollPublicLinkStationAddressReachedTcp

/-! # Every frame written has the address its history gives

Also a frame for what was owed before the last setter, and the TCP frames the
stack writes itself. The frames written before a setter are in the device: no
later call reaches them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open _root_.Ip.Calls (IpMemory)
open LinkLayerState
open LinkLayerForm

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {c₀ : _root_.Link.Calls.Config} {l : List LinkConfigEv}

/-- The source of a frame as the rule reads octets. -/
def frameSourceRead (octets : Slice U8) : _root_.Link.Bytes := (frameSource octets).map _root_.Link.ofWire

/-- Any call of the Link leaves the address, and each frame it writes has it. -/
theorem LinkAddressAt.call {link after : lm.State} {written : List (Slice U8)} (at_ : LinkAddressAt c₀ l link)
    (ran : StationLinkCall link after written) :
    LinkAddressAt c₀ l after ∧ ∀ octets ∈ written, frameSourceRead octets = (linkAddress c₀ l).hw := by
  have same := ran.later.address
  refine ⟨by rwa [LinkAddressAt, same], fun octets held => ?_⟩
  rw [frameSourceRead, ran.source octets held, at_.1]

/-- The stack's own writer of a TCP frame on Ethernet: the buffer as it was, or a frame with the address. -/
theorem LinkAddressAt.emit_tcp_eth {im : IpMemory} {M B G C O : Type}
    (memory : fictionet_layer_tcp.memory.Memory M B G C O) {before after : stackOn! lm im}
    {tcp tcp' : fictionet_layer_tcp.Tcp M B G C O} {plan : tx.EthPlan} {buffer octets : Slice U8}
    (at_ : LinkAddressAt c₀ l before.link) (ethernet : before.link.medium = .Ethernet)
    (ran : tx.Stack.emit_tcp_eth lm.mem im.mem memory before tcp plan buffer = ok (after, tcp', octets)) :
    LinkAddressAt c₀ l after.link ∧
      (octets.val = buffer.val ∨ frameSourceRead octets = (linkAddress c₀ l).hw) := by
  obtain ⟨later, wrote⟩ := emit_tcp_eth_station memory ethernet ran
  refine ⟨by rwa [LinkAddressAt, later.address], wrote.imp_right fun source => ?_⟩
  rw [frameSourceRead, source, at_.1]

/-- The native list of settings and the Link history name the same address now. -/
theorem LinkAddressAt.last_setting {changes : List StationAddressChange} {frames : List StationFrame}
    {link : lm.State} (at_ : LinkAddressAt c₀ l link) (reached : StationAddressReached changes frames link) :
    ∃ earlier last, changes = earlier ++ [last] ∧ (linkAddress c₀ l).mac = macOf last.address := by
  obtain ⟨earlier, last, same, address, _⟩ := reached.current
  exact ⟨earlier, last, same, address ▸ at_.2⟩

#print axioms LinkAddressAt.call
#print axioms LinkAddressAt.emit_tcp_eth
#print axioms LinkAddressAt.last_setting

end StackGlue.Poll
