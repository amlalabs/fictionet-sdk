import StackProofs.Acceptance.HeldBack.Host
import StackProofs.Acceptance.WrongDatagramSizes

/-! # Records that the theorems on datagram sizes refuse

Each example applies a theorem of `WrongDatagramSizes` to one record, so its premises hold together. The records are written by
hand: they are no runs of our code. The device takes packets of 1500 octets. -/

open Aeneas Aeneas.Std
open IpLayerHost IpLayerTop FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackAccept.WrongSizes

open HeldBack (settings)

variable {o : Offsets}

/-- 1,473 octets of data, one more than fits in a packet for the link. -/
private def asked : SendRequest where
  ipv6 := false
  source := [10, 0, 0, 1]
  destination := [10, 0, 0, 2]
  protocol := 17
  tos := 0
  hopLimit := none
  dfMode := .Do
  optionLength := 0
  length := 1481

private def frame (octets : Nat) : StackBoundary.Frame := ⟨asked.destination, List.replicate octets 0, 0⟩
private noncomputable def sent (frames : List StackBoundary.Frame) : IpNativeRoutedEv :=
  .evolved (.routedWrap4 (.send4 0 0 (asked.send []) .refused frames .sent) 0 {} none none)
private def refused : IpNativeRoutedEv := .evolved (.normal (.send4Refused 0 0 asked .tooLarge))

example : ¬ RecordsHold o settings { ipLog := [sent [frame 1500, frame 21]] } :=
  in_parts_refuted rfl (List.mem_singleton_self _) rfl

example : ¬ RecordsHold o settings { ipLog := [sent [frame 1501]] } := by
  refine too_long_refuted (i := 0) rfl rfl rfl fun ⟨_, run, fits⟩ => ?_
  beta_reduce at fits
  rw [takes_at_start run rfl rfl, frame, List.length_replicate] at fits
  exact absurd fits (by decide)

example : ¬ RecordsHold o settings { ipLog := [refused] } :=
  silent_refuted (List.mem_singleton_self _) rfl rfl

example : ¬ RecordsHold o settings { ended := [(0, .reported (.TooLarge 1480#u32))] } :=
  made_up_refuted (List.forall_mem_nil _) (List.cons_ne_nil _ _)

example : ¬ RecordsHold o settings { ipLog := [refused], ended := [(0, .reported (.TooLarge 1500#u32))] } :=
  whole_mtu_refuted rfl rfl rfl rfl rfl (by decide) rfl

end StackAccept.WrongSizes
