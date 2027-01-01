import IpLayer.Top.Rfc.AcquisitionCompletionSteps

/-! Header, wrap and the native refusal alternatives with the expanded IP history. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open Machines Machines.Calls FictionetSpec.Ip.Host IpLayerHost RfcFormIpReading

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {hosts : Whole.Hosts}
variable {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
variable {ct : Whole.State → Prop} {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
variable {log : List Whole.Ev} {calls : List IpEvWithCompletion}

theorem ipRelWithCompletion_header
    (configured : HostsOf hosts c₀ e4 g4 g6)
    (request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (live : IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct ip log calls) :
    let m := ipCompletionNativeLayer mem
    let r := ipRfcWithCompletion (Whole.wholeAnyIds4 hosts ipChoices)
    let Rel := IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct
    ∃ o prepared, m.LayerInst.header ip request = ok (o, prepared) ∧ Rel prepared log calls ∧
      m.LayerInst.header prepared request = ok (o, prepared) ∧
      (∀ hd, o = .Now hd → hd.len.val ≤ ipMaxPacketLen ∧ hd.least.val ≤ ipMaxPacketLen ∧
        (∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length →
          out.length - hd.len.val = request.payload.val →
          ∃ written out' events, m.LayerInst.wrap prepared now request out = ok (written, out') ∧
            out'.length = out.length ∧
            out'.val.drop (hd.len.val + request.options.len.val) = out.val.drop (hd.len.val + request.options.len.val) ∧
            (pad hd.least.val out'.val).length = hd.requested.bytes.val ∧
            Rel written (log ++ events) (calls ++ [.above (.unit request (out.val.drop hd.len.val)),
              .down (.unit hd.requested (pad hd.least.val out'.val))]) ∧
            r.At (r.clock log now) events ∧ OnTime r log events (r.clock log now) (r.clock log now)) ∧
        ∀ (f : fictionet_interface_datagrams.SendRefusal) (selected : Bool),
          ∃ g, headerRefusal m.LayerInst prepared hd.len selected f = ok g ∧ ∀ now : U64, ∃ events,
            Rel prepared (log ++ events) (calls ++ [.above (.request request),
              .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
            r.At (r.clock log now) events ∧ OnTime r log events (r.clock log now) (r.clock log now)) ∧
      (o = .Later → ∀ (now : U64) written, m.LayerInst.want prepared now request = ok written →
        ((∃ s₀, m.LayerInst.prepare s₀ now = ok (none, ip)) ∨
          ∃ waiting, m.LayerInst.header written request = ok (.Later, waiting)) →
        Busy m written now ∧ ∀ after, m.LayerInst.prepare written now = ok (none, after) →
          ∃ w, m.LayerInst.wake after = ok w ∧ w.val ≠ U64.max) ∧
      (∀ f, o = .Never f → ∀ now : U64, ∃ events,
        Rel prepared (log ++ events) (calls ++ [.above (.request request), .up (.never f)]) ∧
        r.At (r.clock log now) events ∧ OnTime r log events (r.clock log now) (r.clock log now)) := by
  obtain ⟨o, prepared, ran, reached, repeats, sends, waits, never⟩ :=
    (ip_meets_rfc_aux mem hosts c₀ e4 g4 g6 configured).header request live.1
  refine ⟨o, prepared, ran, ⟨reached, live.2⟩, repeats, ?_, waits, ?_⟩
  · intro hd isNow
    obtain ⟨bound, least, wrap, refusal⟩ := sends hd isNow
    refine ⟨bound, least, ?_, ?_⟩
    · intro now out fits bytes
      obtain ⟨written, out', events, writes, length, payload, size, readback, atTime, onTime⟩ :=
        wrap now out fits bytes
      have extended := ipRelWithCompletion_replay live readback (by simp [tookAbove, ipReading])
      refine ⟨written, out', events, writes, length, payload, size, extended, ?_, ?_⟩
      · rw [ipRfcWithCompletion_clock]
        exact atTime
      · rw [ipRfcWithCompletion_clock]
        exact onTime
    · intro f selected
      obtain ⟨g, rejects, refused⟩ := refusal f selected
      refine ⟨g, rejects, ?_⟩
      intro now
      obtain ⟨events, readback, atTime, onTime⟩ := refused now
      have extended := ipRelWithCompletion_replay live readback (by simp [tookAbove, ipReading])
      refine ⟨events, extended, ?_, ?_⟩
      · rw [ipRfcWithCompletion_clock]
        exact atTime
      · rw [ipRfcWithCompletion_clock]
        exact onTime
  · intro f isNever now
    obtain ⟨events, readback, atTime, onTime⟩ := never f isNever now
    have extended := ipRelWithCompletion_replay live readback (by simp [tookAbove, ipReading])
    refine ⟨events, extended, ?_, ?_⟩
    · rw [ipRfcWithCompletion_clock]
      exact atTime
    · rw [ipRfcWithCompletion_clock]
      exact onTime

end IpLayerTop
