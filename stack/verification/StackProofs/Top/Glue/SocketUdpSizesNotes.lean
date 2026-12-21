import StackProofs.Top.Glue.SocketUdpDrains

/-! # What `set_sizes` notes in the sockets' entries

`set_sizes` drains UDP's refusals before the new sizes and again after them. Both drains note
their refusals in the entries, in the order of the pulls. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue

variable {UM UE U P Rows Addr : Type}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "UdpSet" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "UdpState" => fictionet_layer_udp.Udp UM U P Rows Addr
local notation "mem" => udp.fictionet_layer_udpmemoryMemoryInst

/-- `note_error` does not read the payload limits. -/
theorem note_error_other_payloads (s : UdpSet) (p4 p6 : Usize) (slot : Usize) (error : sockets.udp.UdpError) :
    sockets.udp.UdpSockets.note_error udp { s with payload4_max := p4, payload6_max := p6 } slot error =
      (do let s' ← sockets.udp.UdpSockets.note_error udp s slot error
          ok { s' with payload4_max := p4, payload6_max := p6 }) := by
  unfold sockets.udp.UdpSockets.note_error
  simp only [Std.bind_assoc]
  congr 1; funext ⟨_, _⟩
  simp only [uncurry_apply_pair, Std.bind_assoc]
  congr 1; funext ⟨o, _⟩
  cases o with
  | none => simp only [uncurry_apply_pair, Std.bind_ok]
  | some e => cases state : e.state <;> simp [uncurry_apply_pair, state]

theorem udpNoted_other_payloads (p4 p6 : Usize) (notes : List UdpNote) : ∀ {s s' : UdpSet},
    udpNoted udp s notes = ok s' →
      udpNoted udp { s with payload4_max := p4, payload6_max := p6 } notes =
        ok { s' with payload4_max := p4, payload6_max := p6 } := by
  induction notes with
  | nil => intro s s' run; cases Library.ok_inj run; rfl
  | cons note rest ih =>
    intro s s' run
    obtain ⟨m, one, run⟩ := Library.bind_ok_inv (show (do
      let m ← sockets.udp.UdpSockets.note_error udp s note.1 note.2; udpNoted udp m rest) = ok s' from run)
    change (do let m ← sockets.udp.UdpSockets.note_error udp
                 { s with payload4_max := p4, payload6_max := p6 } note.1 note.2
               udpNoted udp m rest) = _
    rw [note_error_other_payloads, one, Std.bind_ok]
    exact (Std.bind_ok _ _).trans (ih run)

/-- New payload limits move over the notes. -/
theorem UdpSetAfter.payloads {s s' : UdpSet} {out : UdpState} {reports : List UdpLayerSim.Ab} (p4 p6 : Usize)
    (after : UdpSetAfter udp s s' out reports) :
    UdpSetAfter udp { s with payload4_max := p4, payload6_max := p6 }
      { s' with payload4_max := p4, payload6_max := p6 } out reports :=
  udpNoted_other_payloads p4 p6 _ after

/-- A later UDP state moves over the notes. -/
theorem UdpSetAfter.with_udp {s s' : UdpSet} {out : UdpState} {reports : List UdpLayerSim.Ab}
    (after : UdpSetAfter udp s s' out reports) (next : UdpState) :
    UdpSetAfter udp s { s' with udp := next } next reports := by
  have moved := udpNoted_other_udp (udp := udp) (udpReportNotes reports) { s with udp := out } next
  rw [after, Std.bind_ok] at moved
  exact moved

/-- `set_sizes`: the refusals pulled before the new sizes and after them, and the set with all of
them noted. -/
theorem set_sizes_noted {s next : UdpSet} {size4 size6 : Usize} {now : U64}
    (run : sockets.udp.UdpSockets.set_sizes udp s size4 size6 now = ok next) :
    ∃ uPre uSized preReports postReports,
      UdpRefusalPulls mem now s.udp preReports uPre ∧
      fictionet_layer_udp.Udp.set_sizes mem uPre size4 size6 = ok uSized ∧
      UdpRefusalPulls mem now uSized postReports next.udp ∧
      sockets.udp.payload_max size4 fictionet_layer_udp.LENGTH4_MAX = ok next.payload4_max ∧
      sockets.udp.payload_max size6 fictionet_layer_udp.LENGTH6_MAX = ok next.payload6_max ∧
      UdpSetAfter udp { s with payload4_max := next.payload4_max, payload6_max := next.payload6_max } next
        next.udp (preReports ++ postReports) := by
  obtain ⟨mid, uSized, p4, p6, ⟨pre, prePulls, preNoted⟩, sized, max4, max6, ⟨post, postPulls, postNoted⟩⟩ :=
    set_sizes_drained run
  have same4 : next.payload4_max = p4 := postNoted.payload4_max_eq
  have same6 : next.payload6_max = p6 := postNoted.payload6_max_eq
  refine ⟨mid.udp, uSized, pre, post, prePulls, sized, postPulls, same4 ▸ max4, same6 ▸ max6, ?_⟩
  rw [same4, same6]
  exact (preNoted.payloads p4 p6).trans postNoted.of_other_udp

#print axioms set_sizes_noted

end StackGlue
