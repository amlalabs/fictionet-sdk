import IpLayer.Top.Arguments4
import IpLayer.Top.HostView
import IpLayer.Top.Inside.Receives
import IpLayer.Top.Inside.Send4
import IpLayer.Top.Inside.Wrap
import IpLayer.Top.Inside.Written4
import IpLayer.Top.Inside.WrittenInside
import IpLayer.Top.Settings.Wraps4
import IpLayer.Top.Settings.Sends4
import IpLayer.Top.Wrap

/-! # IP writes an IPv4 datagram for the host itself -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_interface_datagrams fictionet_interface_packets fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerId4 IpLayerSend IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {st : IpEvolvedState} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {rq : IpSend U32 fictionet_interface_datagrams.Leading} {now : U64}

/-- **IP writes an IPv4 datagram to the host itself.** Its header has 20 octets when it has no options, and only UDP gives it
some. -/
theorem RoutedAt.writes_inside4 (at_ : RoutedAt mem c₀ h s st) (aged : st.q.aged = s.host.now.val)
    (there : st.clock now = s.host.now.val) {sa da : Std.Array U8 4#usize}
    (args : Arguments4 h.config.hop_limit rq sa da) {view : IpHostView} (reads : IpReads mem s view)
    (from_ : SendsFrom4 view.toIpAdmissionView rq (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))
    (self : st.ToSelf c₀ s.host.now.val (addrOf rq.destination))
    (bare : rq.protocol.val ≠ 17 → rq.options.len = 0#u8) {out : Slice U8} (size : out.length = 20 + rq.payload.val)
    (fits : out.length ≤ receives4 h.host st.q) :
    ∃ host out' ev q, WrittenInside mem c₀ h st s rq now 20 out host out' ev q := by
  have most := at_.inv.receives4_le
  change receives4 h.host st.q ≤ _ at most
  obtain ⟨host, out', dg, _, _, _, _, _, run, clock, wrote, built, -, ids, redirect, inv⟩ := at_.writes4
    (rq := wholeInside rq) aged reads
    ⟨args.source, args.destination, args.lives, args.defined, args.outside⟩ from_ (out := out) (by omega) (by omega) now
  rw [there] at clock ids inv
  replace built := built_inside built
  have fields := built.fields
  have first (none_ : rq.options.len = 0#u8) : byteAt (wire out'.val) 0 = 69 := first_of_encodes wrote.encodes (by
    rw [fields.payload_eq, ipSendOf_payload none_, wire_length, wire_length, List.length_drop]
    exact wrote.length_eq.trans (by change out.val.length = _ at size ⊢; omega))
  obtain ⟨plain, protocol, source, destination⟩ := simple4_of_encodes wrote.encodes
    (fun other => first (bare (fields.protocol_eq.symm.trans_ne other))) fields.mf_clear fields.offset_zero
  have step := inHost_send4 (now := s.host.now) aged.le (at_.taking4 reads _ _) (ipAddrOf_eq _ ▸ self)
    (by rw [at_.host]; exact built)
    (frame := ⟨RfcFormIpReading.ipAddrOf rq.destination, wire out'.val, rq.tos.val⟩)
    (by rw [at_.host]; rfl) (by rw [at_.host, wrote.total_length]; exact fits)
    ⟨rfl, fun _ inside => by
      obtain rfl := List.mem_singleton.mp inside
      exact ⟨rfl, wrote.encodes, by rw [at_.host]; exact ((wire_length _).trans wrote.length_eq).trans_le fits, wrote.tos_eq.symm⟩⟩
    (by rw [at_.host]; exact hostOf_mdl_pos h.config h.addresses4 h.addresses6 h.groups4 h.groups6)
  rw [← at_.takenFrom4 reads args.source args.destination] at step
  exact ⟨host, out', _, _, {
    run := by
      obtain ⟨_, is, ran⟩ := wrap_iff.mp run
      cases is
      exact wrap_inside_eq.trans ran
    length := wrote.length_eq
    payload := wrote.drop_eq
    clock := UScalar.eq_of_val_eq clock
    redirect
    event := .inl ⟨dg, rfl⟩
    plain := .inl ⟨plain, first, protocol.trans fields.protocol_eq, by
      rw [source, fields.src_eq]; exact natBytes_addr4 _ fields.source_len, by
      rw [destination, fields.dst_eq]; exact natBytes_addr4 _ fields.destination_len⟩
    step
    ids := by
      have := ids (sendOf rq (wire (out.val.drop 20))) (addrOf rq.destination) ⟨addrOf rq.destination, wire out'.val, rq.tos.val⟩
      rw [IdsStep, counterOf, at_.idKey] at this
      rw [at_.host]
      exact this
    left := { at_ with
      inv := by rw [at_.host]; exact inv
      entries4 := by have entries := at_.entries4; rw [← redirect] at entries; exact entries }
    kept := rfl }⟩

end IpLayerTop
