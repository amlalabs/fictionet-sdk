import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Quiet.BuildSome
import TcpLayer.Lemmas.Timers.Reset.SendOfOwedFields
import TcpLayer.Lemmas.Timers.Row.Emit.ChosenRow
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec

/-! # The segment that `prepare` chose, as an emit would write it -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopTimersRowEmit (ChosenRow rowNet rowSendMore)
open TcpLayerTopTimersBurstHost (build_header_and_len)

set_option autoImplicit false

namespace TcpLayerTopAssemblyDischarges

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)} {at_ : Usize}
  {row : conn.Conn Bf Rn}

/-- The octets and the segment of the chosen row's plan, and the request that asks IP to take it. -/
theorem chosen_segment (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (chosen : ChosenRow mem s at_ hd row) (ring : 0 < s.built.plan.text.val → RingWf (bufLaw laws) row.send_buffer)
    {pair : Pair Address} (ends : endsToPair row.ends = pair) :
    ∃ (out out' : Slice U8) (seg : TcpProtoSpec.Segment), out'.length = hd.len.val ∧
      output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row s.built out =
        ok (true, out') ∧ out.length = hd.len.val ∧
      TcpProtoSpec.Encodes (rowNet row.ends.network) seg (tcpOcts out'.val) ∧
      seg.header.seq = UInt32.ofNat s.built.plan.seq.val ∧
      (seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val) ∧
      seg.data.length = s.built.plan.text.val ∧
      seg.header.flags.syn = s.built.plan.flags.val.testBit 1 ∧
      seg.header.flags.fin = s.built.plan.flags.val.testBit 0 ∧
      tcpReading.down (.request hd.requested)
        (.conn pair.localSocket.address pair.remoteSocket.address (.segment (tcpOcts out'.val)
          ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1)) true (rowSendMore row pair))) := by
  have ready := chosen.ready
  obtain ⟨tos, _, send, class_⟩ := chosen.send
  let out : Slice U8 := Slice.from (List.replicate hd.len.val 0#u8) (by rw [List.length_replicate]; scalar_tac)
  have room : out.length = hd.len.val := by
    show out.val.length = hd.len.val
    simp [out]
  obtain ⟨out', wrote, full⟩ := TcpLayerTopTimersRowEmit.write_total_of_ready
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw laws) row s.built hd.len out ready ring chosen.span room
  obtain ⟨seg, encodes, _, seq, ack, text, syn, fin, _⟩ :=
    TcpLayerTopTimersRowEmit.row_wire_spec hd at_ row pair out out' rows chosen.slot ready chosen.span tos send
      class_ ends full wrote
  refine ⟨out, out', seg, full, wrote, room, encodes, seq, ack, text, syn, fin, ?_⟩
  have sizes := build_header_and_len _ _ _ _ row s.built.plan s.built
    ready.cold_tx_sound ready.tx_ok ready.built_ok
  have fits : hd.len.val ≤ 4294967295 := by have := ready.len_eq; have := sizes.1; have := sizes.2.2.1; omega
  obtain ⟨source, destination, protocol, bare, tosRead, hop, whole, payload⟩ :=
    TcpLayerTopTimersReset.send_of_owed_fields
      ⟨row.ends, 0#u32, 0#u32, 0#u8, 0#u16, tos, row.settings.hop_limit, false, 0#u32, 0#u32, false⟩
      hd.len fits hd.requested send
  simp only [tcpReading]
  refine ⟨?_, ?_, protocol, bare, whole, ?_, fun v set_ => ?_, trivial, ?_⟩
  · rw [source, ← ends]; dsimp only [endsToPair]; cases row.ends.network <;> rfl
  · rw [destination, ← ends]; dsimp only [endsToPair]; cases row.ends.network <;> rfl
  · rw [tosRead, class_]; rfl
  · have limit : row.settings.hop_limit = some v := hop.symm.trans set_
    simp only [rowSendMore, limit]
  · rw [payload, ← full]; simp [tcpOcts]

/-- A chosen SYN is short. -/
theorem chosen_syn_short (chosen : ChosenRow mem s at_ hd row) (syn : s.built.plan.flags.val.testBit 1 = true) :
    hd.len.val ≤ 40 := by
  have none_ := (chosen.plan.flags.syn_at_iss syn).2.1
  rw [chosen.ready.len_eq, none_]
  simpa using TcpLayerTopTimersQuiet.syn_header_le chosen.ready.built_ok syn

/-- Only a plan that occupies sequence space makes a segment that does. -/
theorem planOccupies_of_segLen {plan : output.Plan} {seg : TcpProtoSpec.Segment}
    (text : seg.data.length = plan.text.val) (syn : seg.header.flags.syn = plan.flags.val.testBit 1)
    (fin : seg.header.flags.fin = plan.flags.val.testBit 0) (occupies : seg.segLen ≠ 0) :
    TcpLayerTopTimersBurst.planOccupies plan = true := by
  by_contra quiet
  simp only [TcpLayerTopTimersBurst.planOccupies, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or,
    not_not] at quiet
  obtain ⟨empty, bits⟩ := quiet
  have clear {k : Nat} (set_ : (arrive.SYN ||| arrive.FIN).val.testBit k = true) : plan.flags.val.testBit k = false := by
    have none_ := congrArg (·.val.testBit k) bits
    simpa only [UScalar.val_and, Nat.testBit_and, set_, Bool.and_true, Nat.zero_testBit,
      show (0#u8 : U8).val = 0 from rfl] using none_
  rw [clear (by rw [arrive.SYN_eq, arrive.FIN_eq]; decide)] at syn fin
  have none_ : plan.text.val = 0 := by scalar_tac
  exact occupies (by simp [Segment.segLen, text, syn, fin, none_])

end TcpLayerTopAssemblyDischarges
