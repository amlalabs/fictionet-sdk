import UdpLayer.Effect.Own
import UdpLayer.Effect.SocketReceivePort
import UdpLayer.Lemmas.Sim.Errored
import UdpLayer.Lemmas.Sim.Quoted
import WireProofs.Effect.Core.Address

/-! The native report returns, including when it discards an incoherent quote. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

set_option linter.unusedSimpArgs false in
theorem report_returns
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ answer, Udp.report mem s e = ok answer := by
  unfold Udp.report
  split
  · exact ⟨.Done, rfl⟩
  obtain ⟨header, readHeader, _⟩ := errored_header_total e
  obtain ⟨bytes, readBytes, _⟩ := errored_bytes_total e
  obtain ⟨original, readOriginal, _⟩ := errored_original_header_total e
  obtain ⟨quoted, readQuoted, _⟩ := errored_quoted_total e
  simp only [readHeader, readBytes, readOriginal, readQuoted, bind_ok]
  cases control : e.control_endpoints <;> cases endpoints : e.quoted_endpoints <;>
    simp [control, endpoints, bind_ok, uncurry_apply_pair]
  all_goals
    rw [← control, ← endpoints]
    obtain ⟨⟨src, dst⟩, readAddresses⟩ :
        ∃ pair, fictionet_interface_datagrams.DatagramEndpoints.addresses e.quoted_endpoints = ok pair := by
      cases e.quoted_endpoints with
      | V4 source destination =>
        exact ⟨(.V4 (core.num.U32.to_be_bytes source), .V4 (core.num.U32.to_be_bytes destination)), by
          simp only [fictionet_interface_datagrams.DatagramEndpoints.addresses,
            WireEffectCore.address_v4_eq, bind_ok]⟩
      | V6 source destination =>
        exact ⟨(.V6 (core.num.U128.to_be_bytes source), .V6 (core.num.U128.to_be_bytes destination)), by
          simp only [fictionet_interface_datagrams.DatagramEndpoints.addresses,
            WireEffectCore.address_v6_eq, bind_ok]⟩
    have own := UdpEffect.own_eq mem s hs.config.addresses src
    by_cases localSource : UdpEffect.holdsOf s.source4 s.source6 c.addrs src = true
    swap
    · exact ⟨.Done, by simp [errored_message_total, readAddresses, own, localSource]⟩
    by_cases short : quoted.length < 4
    · exact ⟨.Done, by simp [errored_message_total, readAddresses, own, localSource, short]⟩
    have length : 4 ≤ quoted.length := Nat.le_of_not_gt short
    obtain ⟨zero, readZero⟩ : ∃ zero, zero_checksum quoted = ok zero := ⟨_, zero_checksum_spec quoted⟩
    cases zero <;> by_cases quench : e.icmp.kind = 4#u8 <;>
      simp [errored_message_total, readAddresses, own, localSource, short, readZero, quench]
  all_goals
    have index (i : Usize) (within : i.val < 4) : ∃ byte, Slice.index_usize quoted i = ok byte :=
      ⟨_, index_ok quoted i (within.trans_le length)⟩
    obtain ⟨b0, at0⟩ := index 0#usize (by decide)
    obtain ⟨b1, at1⟩ := index 1#usize (by decide)
    obtain ⟨b2, at2⟩ := index 2#usize (by decide)
    obtain ⟨b3, at3⟩ := index 3#usize (by decide)
    have shift (byte : U8) : ∃ high, (core.convert.num.FromU16U8.from byte <<< 8#i32) = ok high := by
      obtain ⟨high, read, _⟩ := shift8 (core.convert.num.FromU16U8.from byte) (by
        rw [core.convert.num.FromU16U8.from_val_eq]
        scalar_tac)
      exact ⟨high, read⟩
    obtain ⟨hi0, shifted0⟩ := shift b0
    obtain ⟨hi2, shifted2⟩ := shift b2
    obtain ⟨slot, sender, _⟩ := sender_spec (X := X) mem s
      (hi0 ||| core.convert.num.FromU16U8.from b1) src dst
      (hi2 ||| core.convert.num.FromU16U8.from b3) n hs.count (fun i => by
        obtain ⟨value, _, access⟩ := hRows.law.agree s.rows i
        exact ⟨value, access.row⟩)
    simp only [at0, at1, at2, at3, bind_ok, lift, shifted0, shifted2, sender]
    cases slot with
    | none => exact ⟨.Done, rfl⟩
    | some slot =>
      obtain ⟨row, _, access⟩ := hRows.law.agree s.rows slot
      simp only [access.row, bind_ok]
      cases row with
      | none => exact ⟨.Done, rfl⟩
      | some row =>
        obtain ⟨_, srcRead, _⟩ := errored_source_total e
        obtain ⟨_, dstRead, _⟩ := errored_destination_total e
        obtain ⟨_, specificRead, _⟩ := errored_specific_destination_total e
        simp only [srcRead, dstRead, specificRead, UdpEffect.socket_receive_port_eq, bind_ok]
        exact ⟨_, rfl⟩

end UdpLayerSim
