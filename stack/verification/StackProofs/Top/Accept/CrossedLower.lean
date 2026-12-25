import StackProofs.Top.Accept.LinkLogKept
import StackProofs.Top.Accept.CrossedRulesRun

/-! # `Crossed.lower` of the whole-stack statement, and what it takes to say it of Link's log

Link takes from above only what IP hands down, so its log has no event of its own that gives or takes an address, and
the two readings of such a log are the same. `CrossedLowerLeftOut.lean` proves the clause. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack Machines Machines.Calls

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept LinkLayerForm

variable {p : PublicProfile}

private theorem handed_down_no_address {i : Item (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken}
    {told} :
    let a := _root_.Link.Calls.linkReading.above told i.asked
    (∀ asked, a ≠ .address4 asked) ∧ ∀ asked, a ≠ .request asked := by
  cases i <;> exact ⟨fun _ => nofun, fun _ => nofun⟩

private theorem tookAbove_mem {done h : List PollLinkEv} {a : _root_.Link.Calls.Above}
    (member : a ∈ tookAbove _root_.Link.Calls.linkReading done h) :
    (∃ told, ∃ w ∈ aboves h, a = _root_.Link.Calls.linkReading.above told w) ∨
      a ∈ _root_.Link.Calls.linkReading.released.toList := by
  induction h generalizing done with
  | nil => cases member
  | cons e es ih =>
    rcases List.mem_append.mp member with here | later
    · cases e with
      | above w => exact .inl ⟨_, w, by simp [aboves, Ev.asAbove], List.mem_singleton.mp here⟩
      | released => exact .inr here
      | _ => cases here
    · refine (ih later).imp_left ?_
      rintro ⟨told, w, there, rfl⟩
      obtain ⟨e', member', is⟩ := List.mem_filterMap.mp there
      exact ⟨told, w, List.mem_filterMap.mpr ⟨e', .tail _ member', is⟩, rfl⟩

/-- Link takes from above only what IP hands down, and that gives and takes no address. -/
theorem noAddressCall_of_linked {linkEvents : List PollLinkEv} {ipEvents : List PollIpEv}
    (linked : LinkedRecords linkEvents ipEvents) : NoAddressCall linkEvents := by
  intro a member
  rcases tookAbove_mem member with ⟨told, w, there, rfl⟩ | released
  · rw [linked.down] at there
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp there
    exact handed_down_no_address
  · cases released

/-- The four octets of an address, as IP and as Link write them. -/
private theorem four_octets (a : U32) : FictionetSpec.Ip.natBytes 4 a.val = LinkLayerState.bytes4 a := by
  have octet (n : Nat) : UInt8.ofNat (n % 256) = _root_.Link.ofWire (Wire.byte n) :=
    UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (Nat.mod_mod n 256))
  simp [FictionetSpec.Ip.natBytes, LinkLayerState.bytes4, Wire.beBytes, List.range_succ, octet]

/-- The two readings of a log on which no address came as an event of Link's own. -/
theorem linkEventOf_eq {log : List LinkConfigEv} (setters : BySetters log) : log.map linkEventOf = log.map .of :=
  List.map_congr_left fun e there => by
    cases e with
    | normal own => cases own <;> first | rfl | exact absurd (setters _ there) (by simp [_root_.Link.Calls.Ev.asks])
    | directLearn4 address _ _ =>
      exact congrArg (LinkEvent.neighbour · _) (four_octets address)
    | _ => rfl

/-- `Crossed.lower`, of the records `r`. -/
abbrev LowerKept (s : Settings) (r : Records) : Prop :=
  Joined (linkRules s) _root_.Link.Calls.linkReading (ipRules s) RfcFormIpReading.ipReading
    r.linkLog r.linkEvents r.ipLog r.ipEvents

end StackAcceptJoin
