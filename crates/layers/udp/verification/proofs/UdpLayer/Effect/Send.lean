import FictionetLayerUdp
import UdpLayer.Effect.Fits
import Library
import CoreProofs.Effect.Addresses.V4
import UdpLayer.Record.Build.IpSend

/-! # Effect of `Udp::send` and `Udp::queue_anywhere`

`SendRun`: every run of `send`: its refusals, a datagram queued on the first
socket with room, and one queued on the socket that holds the bootstrap
permission. The only proofs that unfold the two. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc
open fictionet_interface_datagrams_with_ports (SendRequest SendRefusal FromUdp)

set_option autoImplicit false

namespace UdpEffect

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- `queue_anywhere` is its loop over all rows. -/
theorem queue_anywhere_of_loop {s : Udp X M P R AD} {source remote : fictionet_core.addresses.Address}
    {port : U16} {entry : Entry} {data : Slice U8} {n : Usize} {queued : Bool} {rows : R}
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)
    (loop : Udp.queue_anywhere_loop mem s.rows source remote port entry data n 0#usize = ok (queued, rows)) :
    Udp.queue_anywhere mem s source remote port entry data = ok (queued, { s with rows := rows }) := by
  unfold Udp.queue_anywhere
  rw [count, bind_ok, loop, bind_ok]
  rfl

/-- The TOS a send carries: the one asked for, else zero. -/
def tosOf (req : SendRequest (Slice U8)) : U8 :=
  match req.tos with | some tos => tos | none => 0#u8

/-- The entry a send queues, its source check `check`. -/
abbrev sendEntry (req : SendRequest (Slice U8)) (check : SourceCheck) : Entry :=
  .Outbound req.src_port check (tosOf req) req.ttl (UdpBuild.explicitDfMode req.dont_fragment)

/-- The answer to a datagram taken from `source`. -/
abbrev sentFrom (req : SendRequest (Slice U8)) (source : fictionet_core.addresses.Address)
    (initializing : Bool) : FromUdp Usize Usize fictionet_interface_datagrams.IcmpMessage :=
  .Sent (.Sent (UdpBuild.ipSend source req.destination PROTOCOL (tosOf req) req.ttl
    (UdpBuild.explicitDfMode req.dont_fragment) () () (initializing := initializing)) (some source))

/-- The unspecified IPv4 address. -/
abbrev unspecified4 : fictionet_core.addresses.Address := .V4 (core.num.U32.to_be_bytes 0#u32)

/-- A send that asks for no IP options, for a datagram that is not too long. -/
structure SendFitsLayer (req : SendRequest (Slice U8)) : Prop where
  /-- No options. -/
  no_options : core.slice.Slice.is_empty req.options = ok true
  /-- It is no longer than the Length fields can say. -/
  fits : LengthAllowed req.destination (Slice.len req.data)

/-- The runs of `send`. -/
inductive SendRun (s : Udp X M P R AD) (req : SendRequest (Slice U8)) :
    FromUdp Usize Usize fictionet_interface_datagrams.IcmpMessage → Udp X M P R AD → Prop
  /-- IP options are asked for. -/
  | options (some_ : core.slice.Slice.is_empty req.options = ok false) :
      SendRun s req (.Sent (.Refused .OptionsUnsupported)) s
  /-- The datagram is longer than the Length fields can say. -/
  | too_big (no_options : core.slice.Slice.is_empty req.options = ok true)
      (over : ¬ LengthAllowed req.destination (Slice.len req.data)) :
      SendRun s req (.Sent (.Refused .DoesNotFit)) s
  /-- No source can be chosen. -/
  | no_source {why : SendRefusal} (takes : SendFitsLayer req)
      (ordinary : Udp.acquiring_of mem s req.source req.src_port req.destination = ok none)
      (none_ : Udp.choose_source mem s req.source req.destination = ok (.Err why)) :
      SendRun s req (.Sent (.Refused why)) s
  /-- An ordinary send, offered to the queues. -/
  | ordinary {source : fictionet_core.addresses.Address} {checked : SourceCheck} {queued : Bool}
      {next : Udp X M P R AD} (takes : SendFitsLayer req)
      (ordinary : Udp.acquiring_of mem s req.source req.src_port req.destination = ok none)
      (chosen : Udp.choose_source mem s req.source req.destination = ok (.Ok source))
      (check : fictionet_layer_udp.check mem.AddressListInst s.source4 s.source6 s.addresses source = ok checked)
      (queue : Udp.queue_anywhere mem s source req.destination req.dst_port (sendEntry req checked) req.data =
        ok (queued, next)) :
      SendRun s req (if queued then sentFrom req source false else .Sent (.Refused .BufferFull)) next
  /-- A send under the bootstrap permission of row `row`, offered to that row. -/
  | bootstrap {row : Usize} {sock : Socket M P} {back : Option (Socket M P) → R} {queued : Bool}
      {tx : Queue M P} (takes : SendFitsLayer req)
      (holder : Udp.acquiring_of mem s req.source req.src_port req.destination = ok (some row))
      (slot : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows row = ok (some sock, back))
      (push : Queue.push mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
        sock.tx unspecified4 req.destination req.dst_port (sendEntry req .Unspecified) req.data = ok (queued, tx)) :
      SendRun s req (if queued then sentFrom req unspecified4 true else .Sent (.Refused .BufferFull))
        { s with rows := back (some { sock with tx := tx }) }
  /-- The row with the permission holds no socket. -/
  | vanished {row : Usize} {back : Option (Socket M P) → R} (takes : SendFitsLayer req)
      (holder : Udp.acquiring_of mem s req.source req.src_port req.destination = ok (some row))
      (slot : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows row = ok (none, back)) :
      SendRun s req (.Sent (.Refused .BufferFull)) { s with rows := back none }

/-- `send`'s answers are its runs. -/
theorem send_effect (s next : Udp X M P R AD) (req : SendRequest (Slice U8))
    (answer : FromUdp Usize Usize fictionet_interface_datagrams.IcmpMessage) :
    Udp.send mem s req = ok (answer, next) ↔ SendRun mem s req answer next := by
  constructor
  · intro run
    unfold Udp.send at run
    dsimp only at run
    obtain ⟨empty, options, run⟩ := Library.bind_ok_inv run
    cases empty with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      cases Library.ok_inj run
      exact .options options
    | true =>
      simp only [↓reduceIte] at run
      rw [fits_eq, bind_ok] at run
      by_cases fit : LengthAllowed req.destination (Slice.len req.data)
      case neg =>
        simp only [fit, decide_false, Bool.false_eq_true, ↓reduceIte] at run
        cases Library.ok_inj run
        exact .too_big options fit
      case pos =>
        simp only [fit, decide_true, ↓reduceIte] at run
        have takes : SendFitsLayer req := { no_options := options, fits := fit }
        obtain ⟨holder, acquiring, run⟩ := Library.bind_ok_inv run
        cases holder with
        | none =>
          dsimp only at run
          obtain ⟨chosen, source, run⟩ := Library.bind_ok_inv run
          cases chosen with
          | Err why =>
            cases Library.ok_inj run
            exact .no_source takes acquiring source
          | Ok loc =>
            dsimp only at run
            obtain ⟨tos, readTos, run⟩ := Library.bind_ok_inv run
            obtain rfl : tosOf req = tos := by
              unfold tosOf; cases asked : req.tos <;> rw [asked] at readTos <;> exact Library.ok_inj readTos
            rw [UdpBuild.dfMode_result, bind_ok] at run
            obtain ⟨checked, check, run⟩ := Library.bind_ok_inv run
            obtain ⟨⟨queued, after⟩, queue, run⟩ := Library.bind_ok_inv run
            have found := SendRun.ordinary takes acquiring source check queue
            cases queued
            all_goals
              simp only [Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair] at run found
              cases Library.ok_inj run
              exact found
        | some row =>
          dsimp only at run
          rw [CoreEffect.Addresses.v4_eq, bind_ok] at run
          obtain ⟨tos, readTos, run⟩ := Library.bind_ok_inv run
          obtain rfl : tosOf req = tos := by
            unfold tosOf; cases asked : req.tos <;> rw [asked] at readTos <;> exact Library.ok_inj readTos
          rw [UdpBuild.dfMode_result, bind_ok] at run
          obtain ⟨⟨place, back⟩, slot, run⟩ := Library.bind_ok_inv run
          cases place with
          | none =>
            simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair] at run
            cases Library.ok_inj run
            exact .vanished takes acquiring slot
          | some sock =>
            simp only [uncurry_apply_pair] at run
            obtain ⟨⟨rows, queued⟩, pushed, run⟩ := Library.bind_ok_inv run
            obtain ⟨⟨queued', tx⟩, push, pushed⟩ := Library.bind_ok_inv pushed
            simp only [uncurry_apply_pair] at pushed
            cases Library.ok_inj pushed
            have found := SendRun.bootstrap takes acquiring slot push
            cases queued
            all_goals
              simp only [Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair] at run found
              cases Library.ok_inj run
              exact found
  · intro run
    unfold Udp.send
    dsimp only
    cases run with
    | options some_ => rw [some_, bind_ok]; simp
    | too_big no_options over => rw [no_options, bind_ok]; simp [fits_eq, over]
    | no_source takes ordinary none_ => rw [takes.no_options, bind_ok]; simp [fits_eq, takes.fits, ordinary, none_]
    | @ordinary source checked queued _ takes ordinary chosen check queue =>
      rw [takes.no_options, bind_ok]
      cases asked : req.tos <;> cases queued <;>
        simp only [sendEntry, tosOf, asked] at queue <;>
        simp [fits_eq, takes.fits, ordinary, chosen, check, asked, UdpBuild.dfMode_result, queue, tosOf]
    | @bootstrap row sock back queued tx takes holder slot push =>
      rw [takes.no_options, bind_ok]
      cases asked : req.tos <;> cases queued <;>
        simp only [sendEntry, tosOf, asked] at push <;>
        simp [fits_eq, takes.fits, holder, slot, CoreEffect.Addresses.v4_eq, asked, UdpBuild.dfMode_result, push, tosOf]
    | vanished takes holder slot =>
      rw [takes.no_options, bind_ok]
      cases asked : req.tos <;>
        simp [fits_eq, takes.fits, holder, slot, CoreEffect.Addresses.v4_eq, UdpBuild.dfMode_result]

end UdpEffect
