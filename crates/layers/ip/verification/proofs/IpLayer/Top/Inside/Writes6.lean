import IpLayer.Top.Built6
import IpLayer.Top.Inside.Receives
import IpLayer.Top.Inside.Send6
import IpLayer.Top.Inside.Wrap
import IpLayer.Top.Inside.Written6
import IpLayer.Top.Inside.WrittenInside
import IpLayer.Top.Settings.CallsAt
import IpLayer.Top.Routed.Wrap6
import IpLayer.Top.Settings.Sends6
import IpLayer.Top.Wrap

/-! # IP writes an IPv6 packet for the host itself -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_interface_datagrams fictionet_interface_packets fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerId4 IpLayerSend IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {st : IpEvolvedState} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {rq : IpSend U32 fictionet_interface_datagrams.Leading} {now : U64}

/-- **IP writes an IPv6 packet to the host itself.** -/
theorem RoutedAt.writes_inside6 (at_ : RoutedAt mem c₀ h s st) (aged : st.q.aged = s.host.now.val)
    (there : st.clock now = s.host.now.val) {sa da : Std.Array U8 16#usize}
    (args : Arguments6 h.config.loopback rq sa da) {view : IpHostView} (reads : IpReads mem s view)
    (from_ : SendsFrom6 view.toIpAdmissionView rq (core.num.U128.from_be_bytes sa) (core.num.U128.from_be_bytes da))
    (self : st.ToSelf c₀ s.host.now.val (addrOf rq.destination)) {out : Slice U8} (size : out.length = 40 + rq.payload.val)
    (fits : out.length ≤ receives6 h.host st.q) :
    ∃ host out' ev q, WrittenInside mem c₀ h st s rq now 40 out host out' ev q := by
  obtain ⟨config, addresses, -⟩ := at_.inv.reads6 reads
  obtain ⟨_, out', wrote, built⟩ := args.written from_ h.addresses4 h.groups4 h.groups6 (core.num.U128.from_be_bytes da) out
    (by omega) (by unfold receives6 at fits; omega)
  rw [addresses] at built
  obtain ⟨host, run, inv, redirect, ident4⟩ := at_.inv.wraps6 args.source args.destination args.bare wrote.write_eq now
  have clock : host.now = s.host.now := by
    obtain ⟨_, _, _, _, _, _, later, -, same⟩ := IpEffect.wrap_writes (wrap_iff.mpr ⟨host, rfl, run⟩)
    have same := congrArg (·.host.now) same
    exact UScalar.eq_of_val_eq ((congrArg _ same).trans (later.trans (by rw [Nat.max_comm, ← aged]; exact there.trans aged.symm)))
  have whole : chainHasFragment (v6NextHeader (wire out'.val)) (v6Payload (wire out'.val)) = false := by
    rw [wrote.next_header_eq]
    exact chainHasFragment_nonext _ _ args.p0 args.p43 args.p44 args.p51 args.p60
  have key : Whole.key6 (wire out'.val) = sendKey (sendOf rq (wire (out.val.drop 40))) := by
    simp [Whole.key6, wrote.source_eq, wrote.destination_eq, wrote.traffic_class_eq, sendKey, sendOf, RfcFormIpReading.ipSendOf,
      args.source, args.destination, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire]
  have to_ : natBytes 16 (core.num.U128.from_be_bytes da).val = RfcFormIpReading.ipAddrOf rq.destination := by
    rw [args.destination, ipAddrOf_eq, u128_from_be_bytes_wire]; rfl
  rw [to_] at built
  obtain ⟨-, -, -, -, _, _, encodes, -⟩ := id built
  have step := inHost_send6 (now := s.host.now) aged.le (at_.taking6 reads _)
    (show st.ToSelf _ _ (RfcFormIpReading.ipAddrOf _) from ipAddrOf_eq _ ▸ self) (by rw [at_.host]; exact built)
    (fun _ _ => .inl ⟨rfl, by simp, fun _ inside => by cases List.mem_singleton.mp inside; exact whole⟩)
    (fun _ _ _ inside => by cases List.mem_singleton.mp inside; exact whole) key
    (by rw [at_.host, wire_length]; exact wrote.length_eq.trans_le fits) wrote.traffic_class_eq.symm
  rw [← at_.takenFrom6 reads args.source args.destination] at step
  exact ⟨host, out', _, _, {
    run := (wrap_inside_six args.source args.destination).trans run
    length := wrote.length_eq
    payload := by simpa [args.bare] using wrote.drop_eq
    clock, redirect
    event := .inr ⟨args.bare, rfl⟩
    plain := .inr ⟨wrote.next_header_eq ▸ simple6_of_encodes encodes (by
      rw [wrote.next_header_eq]
      simp [IpLayerOwedSource.UpperHeader, args.p0, args.p43, args.p44, args.p50, args.p51, args.p59, args.p60]),
      ipAddrOf_eq _ ▸ congrArg PathKey.source key, ipAddrOf_eq _ ▸ congrArg PathKey.destination key⟩
    step
    ids := .kept rfl ident4 clock
    left := { at_ with
      inv := routedInv_frame inv [] [.sent6] (by ip_frame_same) (by ip_frame_same) (by routed_frame_rest)
      entries4 := by have entries := at_.entries4; rw [← redirect] at entries; exact entries }
    kept := rfl }⟩

end IpLayerTop
