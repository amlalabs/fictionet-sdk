import FictionetLayerUdp
import UdpLayer.Effect.Fits
import Library
import CoreProofs.Effect.Addresses.V4
import DatagramsInterface.Effect.Options4Padded
import UdpLayer.Record.Build.IpSend

/-! # Effect of `Udp::send`, `Udp::queue_at` and `Udp::queue_anywhere`

`SendRun`: every run of `send`: its refusals, a datagram queued on the first
socket with room, and one queued on the socket that holds the bootstrap
permission. The only proofs that unfold the three. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc
open fictionet_interface_datagrams (Leading Options4)
open fictionet_interface_datagrams_with_ports (SendRequest SendRefusal FromUdp)

set_option autoImplicit false

namespace UdpEffect

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- `queue_anywhere` is its loop over all rows. -/
theorem queue_anywhere_of_loop {s : Udp X M P R AD} {source remote : fictionet_core.addresses.Address}
    {port : U16} {entry : Entry} {options data : Slice U8} {n : Usize} {queued : Bool} {rows : R}
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)
    (loop : Udp.queue_anywhere_loop mem s.rows source remote port entry options data n 0#usize = ok (queued, rows)) :
    Udp.queue_anywhere mem s source remote port entry options data = ok (queued, { s with rows := rows }) := by
  unfold Udp.queue_anywhere
  rw [count, bind_ok, loop, bind_ok]
  rfl

/-- The TOS a send carries: the one asked for, else zero. -/
def tosOf (req : SendRequest (Slice U8)) : U8 :=
  match req.tos with | some tos => tos | none => 0#u8

/-- The entry a send queues with `count` octets of IP options, its source check `check`. -/
abbrev sendEntry (req : SendRequest (Slice U8)) (check : SourceCheck) (count : Leading) : Entry :=
  .Outbound req.src_port check (tosOf req) req.ttl (UdpBuild.explicitDfMode req.dont_fragment) count

/-- The answer to a datagram taken from `source` with the IP options `options`. -/
abbrev sentFrom (req : SendRequest (Slice U8)) (source : fictionet_core.addresses.Address) (options : Options4)
    (initializing : Bool) : FromUdp Usize Usize fictionet_interface_datagrams.IcmpMessage :=
  .Sent (.Sent (UdpBuild.ipSend source req.destination PROTOCOL (tosOf req) req.ttl
    (UdpBuild.explicitDfMode req.dont_fragment) options () (initializing := initializing)) (some source))

/-- The unspecified IPv4 address. -/
abbrev unspecified4 : fictionet_core.addresses.Address := .V4 (core.num.U32.to_be_bytes 0#u32)

/-- Whether a send asks for IPv4 options toward an IPv6 address. -/
def optionsToward6 (req : SendRequest (Slice U8)) : Bool :=
  match req.destination with
  | .V4 _ => false
  | .V6 _ => !decide (req.options.length = 0)

private theorem options_toward6_eq (req : SendRequest (Slice U8)) : (match req.destination with
    | .V4 _ => ok (req.destination, false)
    | .V6 _ => do
      let empty ← core.slice.Slice.is_empty req.options
      ok (req.destination, decide ¬ empty) : Result (fictionet_core.addresses.Address × Bool)) =
      ok (req.destination, optionsToward6 req) := by
  unfold optionsToward6
  cases req.destination with
  | V4 _ => rfl
  | V6 _ =>
    obtain ⟨empty, ran, is⟩ := Library.ok_of_spec (core.slice.Slice.is_empty_spec req.options)
    simp only [ran, bind_ok]
    cases empty <;> simp_all

/-- The octets that `req` queues with `count` octets of IP options in front. -/
def sendLen (req : SendRequest (Slice U8)) (count : Leading) : Usize :=
  core.num.Usize.saturating_add (UScalar.cast .Usize count.len) (Slice.len req.data)

/-- A send that is not too long with its IP options, the octets `front`. -/
structure SendFitsLayer (req : SendRequest (Slice U8)) (options : Options4) (count : Leading) (front : Slice U8) : Prop where
  /-- No IPv4 options toward an IPv6 address. -/
  toward4 : optionsToward6 req = false
  /-- An IPv4 header holds the options. -/
  padded : Options4.padded req.options = ok (some (options, count))
  /-- Their octets. -/
  octets : Options4.bytes options = ok front
  /-- With the data they are no longer than the Length fields can say. -/
  fits : LengthAllowed req.destination (sendLen req count)

/-- The runs of `send`. -/
inductive SendRun (s : Udp X M P R AD) (req : SendRequest (Slice U8)) :
    FromUdp Usize Usize fictionet_interface_datagrams.IcmpMessage → Udp X M P R AD → Prop
  /-- IPv4 options are asked for toward an IPv6 address. -/
  | options (toward6 : optionsToward6 req = true) :
      SendRun s req (.Sent (.Refused .OptionsUnsupported)) s
  /-- No IPv4 header holds the options. -/
  | too_many (toward4 : optionsToward6 req = false) (none_ : Options4.padded req.options = ok none) :
      SendRun s req (.Sent (.Refused .DoesNotFit)) s
  /-- With its options the datagram is longer than the Length fields can say. -/
  | too_big {options : Options4} {count : Leading} (toward4 : optionsToward6 req = false)
      (padded : Options4.padded req.options = ok (some (options, count)))
      (over : ¬ LengthAllowed req.destination (sendLen req count)) :
      SendRun s req (.Sent (.Refused .DoesNotFit)) s
  /-- No source can be chosen. -/
  | no_source {why : SendRefusal} {options : Options4} {count : Leading} {front : Slice U8}
      (takes : SendFitsLayer req options count front)
      (ordinary : Udp.acquiring_of mem s req.source req.src_port req.destination = ok none)
      (none_ : Udp.choose_source mem s req.source req.destination = ok (.Err why)) :
      SendRun s req (.Sent (.Refused why)) s
  /-- An ordinary send, offered to the queues. -/
  | ordinary {source : fictionet_core.addresses.Address} {checked : SourceCheck} {queued : Bool}
      {next : Udp X M P R AD} {options : Options4} {count : Leading} {front : Slice U8}
      (takes : SendFitsLayer req options count front)
      (ordinary : Udp.acquiring_of mem s req.source req.src_port req.destination = ok none)
      (chosen : Udp.choose_source mem s req.source req.destination = ok (.Ok source))
      (check : fictionet_layer_udp.check mem.AddressListInst s.source4 s.source6 s.addresses source = ok checked)
      (queue : Udp.queue_anywhere mem s source req.destination req.dst_port (sendEntry req checked count) front
        req.data = ok (queued, next)) :
      SendRun s req (if queued then sentFrom req source options false else .Sent (.Refused .BufferFull)) next
  /-- A send under the bootstrap permission of row `row`, offered to that row. -/
  | bootstrap {row : Usize} {sock : Socket M P} {back : Option (Socket M P) → R} {queued : Bool}
      {tx : Queue M P} {options : Options4} {count : Leading} {front : Slice U8}
      (takes : SendFitsLayer req options count front)
      (holder : Udp.acquiring_of mem s req.source req.src_port req.destination = ok (some row))
      (slot : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows row = ok (some sock, back))
      (push : Queue.push mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx unspecified4
        req.destination req.dst_port (sendEntry req .Unspecified count) front req.data = ok (queued, tx)) :
      SendRun s req (if queued then sentFrom req unspecified4 options true else .Sent (.Refused .BufferFull))
        { s with rows := back (some { sock with tx := tx }) }
  /-- The row with the permission holds no socket. -/
  | vanished {row : Usize} {back : Option (Socket M P) → R} {options : Options4} {count : Leading} {front : Slice U8}
      (takes : SendFitsLayer req options count front)
      (holder : Udp.acquiring_of mem s req.source req.src_port req.destination = ok (some row))
      (slot : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows row = ok (none, back)) :
      SendRun s req (.Sent (.Refused .BufferFull)) { s with rows := back none }

/-- `send`'s answers are its runs. -/
theorem send_effect (s next : Udp X M P R AD) (req : SendRequest (Slice U8))
    (answer : FromUdp Usize Usize fictionet_interface_datagrams.IcmpMessage) :
    Udp.send mem s req = ok (answer, next) ↔ SendRun mem s req answer next := by
  have readsTos : (match req.tos with | none => ok 0#u8 | some tos => ok tos : Result U8) = ok (tosOf req) := by
    unfold tosOf; cases req.tos <;> rfl
  constructor
  · intro run
    have body := (Udp.send.eq_def mem s req).symm.trans run
    replace run := (congrArg (Std.bind · _) (options_toward6_eq req)).symm.trans body
    clear body
    rw [bind_ok] at run
    simp only [uncurry_apply_pair] at run
    cases toward : optionsToward6 req with
    | true =>
      simp only [toward, ↓reduceIte] at run
      cases Library.ok_inj run
      exact .options toward
    | false =>
      simp only [toward, Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨held, padded, run⟩ := Library.bind_ok_inv run
      cases held with
      | none =>
        cases Library.ok_inj run
        exact .too_many toward padded
      | some held =>
        obtain ⟨options, count⟩ := held
        simp only [uncurry_apply_pair, Leading.octets, lift, bind_ok] at run
        rw [fits_eq, bind_ok] at run
        by_cases fit : LengthAllowed req.destination (sendLen req count)
        case neg =>
          unfold sendLen at fit
          simp only [fit, decide_false, Bool.false_eq_true, ↓reduceIte] at run
          cases Library.ok_inj run
          exact .too_big toward padded fit
        case pos =>
          have is_ := fit
          unfold sendLen at is_
          simp only [is_, decide_true, ↓reduceIte] at run
          obtain ⟨front, octets, -⟩ := Library.ok_of_spec (DatagramsEffect.Options4.bytes_of_padded padded)
          have takes : SendFitsLayer req options count front := { toward4 := toward, padded, octets, fits := fit }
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
              obtain rfl := Library.ok_inj (readsTos.symm.trans readTos)
              rw [UdpBuild.dfMode_result, bind_ok] at run
              obtain ⟨checked, check, run⟩ := Library.bind_ok_inv run
              rw [octets, bind_ok] at run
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
            obtain ⟨⟨_, tos⟩, readTos, run⟩ := Library.bind_ok_inv run
            obtain rfl : tosOf req = tos := by
              unfold tosOf; cases asked : req.tos <;> rw [asked] at readTos <;> exact (Library.ok_pair_inj readTos).2
            simp only [uncurry_apply_pair] at run
            rw [UdpBuild.dfMode_result, bind_ok, octets, bind_ok] at run
            obtain ⟨⟨queued, after⟩, offered, run⟩ := Library.bind_ok_inv run
            unfold Udp.queue_at at offered
            obtain ⟨⟨place, back⟩, slot, offered⟩ := Library.bind_ok_inv offered
            cases place with
            | none =>
              cases Library.ok_inj offered
              cases Library.ok_inj run
              exact .vanished takes acquiring slot
            | some sock =>
              simp only [uncurry_apply_pair] at offered
              obtain ⟨⟨_, tx⟩, push, offered⟩ := Library.bind_ok_inv offered
              cases Library.ok_inj offered
              have found := SendRun.bootstrap takes acquiring slot push
              cases queued
              all_goals
                simp only [Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair] at run found
                cases Library.ok_inj run
                exact found
  · intro run
    refine (Udp.send.eq_def mem s req).trans ((congrArg (Std.bind · _) (options_toward6_eq req)).trans ?_)
    rw [bind_ok]
    simp only [uncurry_apply_pair]
    cases run with
    | options toward6 => simp [toward6]
    | too_many toward4 none_ => simp [toward4, none_]
    | too_big toward4 padded over =>
      unfold sendLen at over
      simp [fits_eq, toward4, padded, Leading.octets, lift, over]
    | no_source takes ordinary none_ =>
      have fits := takes.fits; unfold sendLen at fits
      simp [fits_eq, takes.toward4, takes.padded, Leading.octets, lift, fits, ordinary, none_]
    | @ordinary source checked queued _ _ _ _ takes ordinary chosen check queue =>
      have fits := takes.fits; unfold sendLen at fits
      cases asked : req.tos <;> cases queued <;>
        simp only [sendEntry, tosOf, asked] at queue <;>
        simp [fits_eq, takes.toward4, takes.padded, takes.octets, Leading.octets, lift, fits, ordinary, chosen, check, asked,
          UdpBuild.dfMode_result, queue, tosOf]
    | @bootstrap row sock back queued tx _ _ _ takes holder slot push =>
      have fits := takes.fits; unfold sendLen at fits
      cases asked : req.tos <;> cases queued <;>
        simp only [sendEntry, tosOf, asked] at push <;>
        simp [fits_eq, takes.toward4, takes.padded, takes.octets, Leading.octets, lift, fits, holder, slot,
          CoreEffect.Addresses.v4_eq, asked, UdpBuild.dfMode_result, Udp.queue_at, push, tosOf]
    | vanished takes holder slot =>
      have fits := takes.fits; unfold sendLen at fits
      cases asked : req.tos <;>
        simp [fits_eq, takes.toward4, takes.padded, takes.octets, Leading.octets, lift, fits, holder, slot,
          CoreEffect.Addresses.v4_eq, UdpBuild.dfMode_result, Udp.queue_at]

end UdpEffect
