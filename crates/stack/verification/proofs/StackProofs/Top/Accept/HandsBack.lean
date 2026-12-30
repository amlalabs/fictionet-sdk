import StackProofs.Lemmas.LinkedRecords
import StackProofs.Lemmas.MergeDowns
import StackProofs.Lemmas.TookMem
import StackProofs.Top.Accept.ReadsStored
import StackProofs.Top.Glue.PollNetTraceReached

/-! # TCP hands no datagram back

IP takes a datagram back from UDP, for a port without a socket, or because neither transport has its protocol. So the header of each
names another protocol than TCP (`hands_no_tcp_back`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackGlue.Poll IpLayerTop
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {m : PublicModel p}

/-- A datagram that the transports handed back is one that IP handed them, for another protocol than TCP. -/
private theorem refused_from_ip (crossed : PublicCrossed p m) {why} (told : .above (.refusal why) ∈ m.ipEvents) :
    (∃ n d, why = .Neither (.Upward (.Transport n d)) ∧ n ≠ 6#u8 ∧ .up (.record (.Upward (.Transport n d))) ∈ m.ipEvents) ∨
      (∃ b, why = .Neither b ∧ ∀ n d, b ≠ .Upward (.Transport n d)) ∨
      ∃ n back, why = .Refused back ∧ n ≠ 6#u8 ∧ .up (.record (.Upward (.Transport n back.datagram))) ∈ m.ipEvents := by
  obtain ⟨_, H, udp, -, linked, merged, -⟩ := crossed.upper
  have up {b} (came : b ∈ arrivals H) :=
    (List.mem_filter.mp (StackJoinParts.handed_up_of_came linked (StackJoinParts.came_of_arrivals came))).1
  obtain ⟨item, down, is⟩ := StackJoinParts.down_of_above linked (List.mem_filter.mpr ⟨told, rfl⟩)
  obtain ⟨b, n, rfl, came, known, other⟩ | ⟨own, rfl, handed⟩ := StackJoinParts.Merge.down merged down
  · cases is
    by_cases datagram : ∃ n d, b = .Upward (.Transport n d)
    · obtain ⟨n', d, rfl⟩ := datagram
      obtain rfl : n' = n := Library.ok_inj known
      exact .inl ⟨n', d, rfl, by unfold fictionet_layer_tcp.PROTOCOL at other; exact other,
          up (List.mem_filterMap.mpr ⟨_, came, rfl⟩)⟩
    · exact .inr (.inl ⟨b, rfl, fun n d is => datagram ⟨n, d, is⟩⟩)
  cases own <;> cases is
  rename_i back
  rcases handed with tcp | refused
  · obtain ⟨o, -, reads⟩ := forall₂_left_mem crossed.tcp.down (List.mem_filterMap.mpr ⟨_, tcp, rfl⟩)
    cases o <;> exact reads.elim
  · obtain ⟨_, came, n, rfl⟩ := udp.refused_came refused
    have here : _ ∈ arrivals _ := List.mem_filterMap.mpr ⟨_, came, rfl⟩
    rw [merged.arrivals_second] at here
    obtain ⟨offered, known⟩ := List.mem_filter.mp here
    classical
    obtain rfl : n = fictionet_layer_udp.PROTOCOL := Library.ok_inj (of_decide_eq_true known).1
    exact .inr (.inr ⟨_, back, rfl, by unfold fictionet_layer_udp.PROTOCOL; decide, up offered⟩)

/-- **A datagram that IP took back names another protocol than TCP.** -/
theorem hands_no_tcp_back {state : p.State} (there : PublicReached p state m) (q : List UInt8) (link : StackBoundary.LinkCast)
    (why : Whole.HandBack) (back : .handBack q link why ∈ m.ipLog.flatMap (ipNativeRoutedAbove m.base.ipCfg)) :
    ∃ protocol ≠ 6, NamesProtocol protocol q := by
  obtain ⟨_, _, _, _, _, _, at_⟩ := StackAcceptJoin.reached_ip there
  have named {n : U8} {d : fictionet_interface_datagrams.Datagram (Slice U8)} (other : n ≠ 6#u8)
      (up : .up (.record (.Upward (.Transport n d))) ∈ m.ipEvents) :
      ∃ protocol ≠ 6, NamesProtocol protocol (RfcFormIpReading.ipWire d.packet.val) :=
    ⟨n.val, fun is => other (UScalar.eq_of_val_eq is), at_.passed.named (.Upward (.Transport n d)) up⟩
  have took := there.crossed.ip.above ▸ back
  obtain ⟨w, told, _, is⟩ | is := mem_tookAbove took
  swap
  · cases Option.mem_some.mp is
  obtain ⟨e, told, same⟩ := List.mem_filterMap.mp told
  cases e <;> cases same
  cases w with
  | refusal why =>
    obtain ⟨n, d, rfl, other, up⟩ | ⟨b, rfl, other⟩ | ⟨n, pu, rfl, other, up⟩ := refused_from_ip there.crossed told
    · cases is; exact named other up
    · rcases b with (⟨n, d⟩ | _) | _ <;> first | exact absurd rfl (other _ _) | cases is
    · cases is; exact named other up
  | call q => cases q <;> cases is
  | _ => cases is

end StackAccept
