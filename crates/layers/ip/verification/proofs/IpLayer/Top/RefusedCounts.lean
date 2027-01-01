import IpLayer.Lemmas.Arrive.SlotsMove
import IpLayer.Top.Join.OwedSameLimit4
import IpLayer.Lemmas.Host.IsDirect4Loop
import IpLayer.Top.Report4

/-! # What a refusal does to IP's count of ICMPv4 errors

A transport refuses a datagram that came in a frame (`Ip::refused`) or one that reassembly completed (`Ip::release`).
IP then counts at most one ICMPv4 error, and only for an IPv4 packet that carries no ICMP message. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4
open IpLayerMoves (SlotOf slot_read)
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {n : Nat}

/-- `Ip::refused` counts at most one error, and only for an IPv4 packet that carries no ICMP message. -/
theorem refused_counts {why}
    (run : Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.refused
      mem ip now why = ok ip')
    (within : ErrorsWithin ip.host.limit4 n) :
    ErrorsWithin ip'.host.limit4 n ∨ (ErrorsWithin ip'.host.limit4 (n + 1) ∧ ∃ d which,
      refusal_of why = ok (some (d, which)) ∧ WellFormed4 (wire d.packet.val) ∧ v4Protocol (wire d.packet.val) ≠ 1) := by
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.refused at run
  obtain ⟨back, reads, run⟩ := Library.bind_ok_inv run
  cases back with
  | none => cases Library.ok_inj run; exact .inl within
  | some back =>
    obtain ⟨d, which⟩ := back
    obtain ⟨_, _, tick⟩ := host_tick_val mem ip.host now
    obtain rfl := tick.host_eq
    simp only [Std.uncurry_apply_pair] at run
    rw [tick.run, bind_ok] at run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    split at run <;> obtain ⟨_, answered, run⟩ := Library.bind_ok_inv run <;> cases Library.ok_inj run
    · exact .inl (by rw [v6_refused_keeps_limit4 answered]; exact within)
    · exact (v4_refused_counts answered within).imp_right fun more => ⟨more.2.1, _, _, reads, more.2.2⟩

/-- `Ip::release` counts at most one error, and none for the datagram of an IPv6 reassembly. -/
theorem release_counts {why : Option (Option Refused)}
    (run : Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem ip now why = ok ip')
    (within : ErrorsWithin ip.host.limit4 n) :
    ErrorsWithin ip'.host.limit4 n ∨
      (ErrorsWithin ip'.host.limit4 (n + 1) ∧ ¬ SlotOf mem ip.reasm.slots ip.reasm.holding.val .V6) := by
  unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release at run
  obtain ⟨_, answered, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  split at answered
  · obtain ⟨slot, read, answered⟩ := Library.bind_ok_inv answered
    obtain ⟨_, -, answered⟩ := Library.bind_ok_inv answered
    rcases why with _ | _ | which
    · cases Library.ok_inj answered; exact .inl within
    · cases Library.ok_inj answered; exact .inl within
    obtain ⟨_, _, tick⟩ := host_tick_val mem ip.host now
    obtain rfl := tick.host_eq
    dsimp only at answered
    rw [tick.run, bind_ok] at answered
    simp only [Std.uncurry_apply_pair] at answered
    split at answered
    · rename_i four
      refine (v4_refused_counts answered within).imp_right fun more => ⟨more.2.1, fun ⟨held, there, _, six⟩ => ?_⟩
      unfold reasm.Reassembly.slot at read
      obtain ⟨_, taken, index⟩ := Library.bind_ok_inv read
      cases (slot_read taken index).unique there
      rw [four] at six; cases six
    · exact .inl (by rw [v6_refused_keeps_limit4 answered]; exact within)
  · cases Library.ok_inj answered; exact .inl within

/-- A lesson about a path leaves the reassemblies as they are. -/
theorem path_too_big_reasm {lesson : fictionet_interface_datagrams.TooBig} (run : Ip.path_too_big mem ip now lesson = ok ip') :
    ip'.reasm = ip.reasm := by
  unfold Ip.path_too_big at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run; rfl
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run; rfl
    · cases Library.ok_inj run; rfl

end IpLayerTop
