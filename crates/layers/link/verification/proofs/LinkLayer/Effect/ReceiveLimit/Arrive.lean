import LinkLayer.Effect.ReceiveLimit.Discovery

/-! The actual receive and its comparison Link reading. Oversized frames keep
the outer device receive and affect only the native Link clock on Ethernet. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkReceiveLimit

variable {lm : _root_.Link.Calls.LinkMemory}

local notation "FrameIn" => fictionet_interface_frames.Wire (Slice U8)
local notation "LinkAnswer" =>
  layer.Arrival (fictionet_interface_packets.ToIp (Slice U8)) fictionet_interface_frames.Device

/-- The policy decision on the exact input frame and real returned Link. -/
inductive PublicLinkReceive (before : lm.State) (now : U64) (frame : FrameIn) :
    LinkAnswer → lm.State → Prop
  | fitting {answer : LinkAnswer} {after : lm.State}
      (fits : frame.bytes.length ≤ before.receive_limit.val)
      (compared : lm.takes.arrive (unboundedReceive before) now frame =
        ok (answer, unboundedReceive after))
      (kept : after.receive_limit = before.receive_limit) :
      PublicLinkReceive before now frame answer after
  | oversizedIp (over : before.receive_limit.val < frame.bytes.length)
      (medium : before.medium = .Ip) :
      PublicLinkReceive before now frame .Done before
  | oversizedEthernet (over : before.receive_limit.val < frame.bytes.length)
      (medium : before.medium = .Ethernet) :
      PublicLinkReceive before now frame .Done (LinkEffect.advancedLink before (Machines.callNow now))

theorem public_link_receive_of_run {before after : lm.State} {now : U64}
    {frame : FrameIn} {answer : LinkAnswer}
    (run : lm.takes.arrive before now frame = ok (answer, after)) :
    PublicLinkReceive before now frame answer after := by
  by_cases over : before.receive_limit.val < frame.bytes.length
  · obtain ⟨rfl, outcome⟩ := public_receive_over_limit over run
    rcases outcome with ⟨medium, rfl⟩ | ⟨medium, rfl⟩
    · exact .oversizedIp over medium
    · exact .oversizedEthernet over medium
  · have fits := Nat.le_of_not_lt over
    obtain ⟨compared, kept⟩ := public_receive_fitting_of_run fits run
    exact .fitting fits compared kept

/-- The Ethernet policy-refusal branch executes precisely the native clock
advance when read on the comparison Link. -/
theorem public_oversized_ethernet_comparison {before after : lm.State} {now : U64}
    {frame : FrameIn} {answer : LinkAnswer}
    (medium : before.medium = .Ethernet) (over : before.receive_limit.val < frame.bytes.length)
    (run : lm.takes.arrive before now frame = ok (answer, after)) :
    answer = .Done ∧
      Link.advance lm.mem (unboundedReceive before) (Machines.callNow now) =
        ok (unboundedReceive after) := by
  obtain ⟨done, outcome⟩ := public_receive_over_limit over run
  rcases outcome with ⟨bare, _⟩ | ⟨_, rfl⟩
  · rw [medium] at bare
    cases bare
  · refine ⟨done, ?_⟩
    rw [LinkEffect.advance_eq]
    rfl

end LinkReceiveLimit
