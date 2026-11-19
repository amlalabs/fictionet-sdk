import ChecksumSpec
import Commands
import UdpHeader
import ProtoBridge

/-! # Sending

`header_for_spec`: the eight header octets a send writes, followed by its
data, are the spec's `datagramFor` (RFC 768 Format and Checksum, RFC 8200
8.1). `send_refines`: `send` takes the spec's `send` transition, for every
answer `sendResult` gives. `command_refines` and `user_step_refines`: every
command, and a user step that takes one, as its spec transition. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_udp UdpRefines UdpEngine Wire UdpChecksum
open fictionet_core.net.header fictionet_core.endpoints

namespace UdpSend

local notation "PutBe2" =>
  fictionet_codec.emit.PutUint.Insts.Fictionet_codecEmitEmit 2#usize
    fictionet_codec.parse.Be.Insts.Fictionet_codecParseEndian

variable {P B : Type} {N M : Usize}

/-- A computed checksum of zero goes out as all ones (RFC 768): the field is
the spec's `65535 - S % 65535` for the plain sum `S`. -/
theorem field_eq (S : Nat) :
    (if 65535 - foldCarries S = 0 then 65535 else 65535 - foldCarries S) =
      65535 - S % 65535 := by
  rw [foldCarries_eq]
  split <;> split <;> omega

/-- Two network-order octets of a number, as the spec writes its low 16
bits. -/
theorem octets_eq (v : Nat) :
    (beBytes 2 v).map octet = UdpSpec.octets ⟨v % 65536, Nat.mod_lt _ (by decide)⟩ := by
  simp only [beBytes, List.map_cons, List.map_nil, UdpSpec.octets, Nat.div_one,
    pow_zero, pow_one, List.cons.injEq, and_true]
  constructor <;> apply Fin.ext <;> simp [octet, byte_val]
  omega

theorem port_mod (p : U16) : (⟨p.val % 65536, Nat.mod_lt _ (by decide)⟩ : UdpSpec.Word) = port p :=
  Fin.ext (Nat.mod_eq_of_lt p.hmax)

/-- The header `send` writes for a send from `source` whose data fits the
Length field: with the data after it, the spec's `datagramFor`. -/
theorem header_for_spec (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes) (c : Send B)
    (source : Address) (hlen : (bytes c.payload).length + 8 ≤ 65535) :
    ∃ out, Udp.header_for N M ipI asRef c source = ok out ∧
      out.val.map octet ++ bytes c.payload =
        UdpSpec.datagramFor (sendOf bytes c) (addr source) := by
  obtain ⟨sl, hsl, hslv⟩ := hasRef c.payload
  have hsll : sl.val.length = (bytes c.payload).length := by rw [← hslv, List.length_map]
  obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.add_spec (x := Slice.len sl)
    (y := fictionet_proto_udp.udp.HEADER_LEN) (by rw [Slice.len_val, header_len_val]; scalar_tac))
  rw [Slice.len_val, header_len_val] at hi1v
  have hlv : (UScalar.cast .U16 i1).val = (bytes c.payload).length + 8 := by
    simp only [UScalar.cast, UScalar.val, UScalarTy.numBits, BitVec.toNat_setWidth]
    rw [show i1.bv.toNat = i1.val from rfl, hi1v, show sl.length = (bytes c.payload).length from hsll]
    omega
  generalize hlen16 : UScalar.cast .U16 i1 = length at hlv
  -- The checksum field.
  have hfield : ∃ field : U16,
      (if c.checksum then do
          let computed ← checksum source c.destination (c.binding.port, c.destination_port)
            length 0#u16 sl
          if computed = 0#u16 then ok 65535#u16 else ok computed
        else ok 0#u16) = ok field ∧
      field.val = (if c.checksum then 65535 - (UdpSpec.pseudoSum (addr source)
        (addr c.destination) ((bytes c.payload).length + 8) + c.binding.port.val +
        c.destination_port.val + ((bytes c.payload).length + 8) +
        UdpSpec.words (bytes c.payload)) % 65535 else 0) := by
    cases hc : c.checksum
    · exact ⟨0#u16, rfl, rfl⟩
    · obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (UdpChecksumSpec.checksum_refines source
        c.destination (c.binding.port, c.destination_port) length 0#u16 sl)
      simp only [hv, bind_ok, ↓reduceIte]
      rw [hslv, hlv, show (0#u16 : U16).val = 0 from rfl, Nat.add_zero] at hvv
      by_cases hz : v = 0#u16
      · refine ⟨65535#u16, by simp [hz], ?_⟩
        have hz' : v.val = 0 := by rw [hz]; rfl
        rw [← field_eq]
        rw [hz'] at hvv
        simp only [← hvv, ↓reduceIte]
        rfl
      · refine ⟨v, by simp [hz], ?_⟩
        have hz' : v.val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq h)
        rw [← field_eq, ← hvv]
        simp [hz']
  obtain ⟨field, hf, hfv⟩ := hfield
  have hfl : field.val < 65536 := field.hmax
  -- The emitter.
  have hem := UdpHeader.header_emitter
    { source := c.binding.port, destination := c.destination_port, length, checksum := field }
    (Array.to_slice (Std.Array.empty Std.U8))
  simp only [hlv, show 8 ≤ (bytes c.payload).length + 8 by omega, ↓reduceIte] at hem
  obtain ⟨e, he, hw⟩ := hem
  generalize hW : beBytes 2 c.binding.port.val ++ (beBytes 2 c.destination_port.val ++
    (beBytes 2 ((bytes c.payload).length + 8) ++ beBytes 2 field.val)) = W at hw
  have hWl : W.length = 8 := by rw [← hW]; simp [beBytes]
  obtain ⟨n, done, e', out', hemit, hn, hout, -, -⟩ :=
    hw 1 (Array.to_slice (Array.repeat 8#usize 0#u8))
  have hrep : (Array.to_slice (Array.repeat 8#usize 0#u8)).val.length = 8 := by
    simp [Array.to_slice, Array.repeat_val]
  rw [hrep, hWl, Nat.min_self] at hn
  have hout8 : out'.val = W := by
    rw [hout, List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega),
      List.append_nil]
  refine ⟨Array.from_slice (Array.repeat 8#usize 0#u8) out', ?_, ?_⟩
  · have hemit2 : fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit PutBe2
        (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit PutBe2
          (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit PutBe2 PutBe2)) e
        (Array.repeat 8#usize 0#u8).to_slice = ok ((n, done), e', out') := hemit
    unfold Udp.header_for
    simp only [hsl, bind_ok, hi1, lift, hlen16, hf, he]
    generalize (8#usize : Usize) = E at hemit2 ⊢
    simp [Array.to_slice_mut, hemit2]
  · rw [Array.from_slice_val _ _ (by rw [hout8, hWl]; rfl), hout8, ← hW]
    simp only [UdpSpec.datagramFor, sendOf, List.map_append, List.append_assoc]
    rw [hfv, octets_eq, octets_eq, octets_eq, octets_eq, port_mod, port_mod]
    rfl

/-- A send, as the spec's `send` with the answer `sendResult` gives (RFC 768
User Interface, RFC 1122 4.1.4): a refused send changes only the answer; an
accepted one also leaves the datagram `datagramFor` builds, its addresses
and what RFC 1122 4.1.4 passes to IP, waiting for IP. -/
theorem send_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    (s : Udp P B N M) (a : UdpSpec.State) (h : Rel bytes s a)
    (hip : IpLaw ipI s.ip a.addresses a.ip) (c : Send B)
    (room : UdpSpec.userRoom a = true) :
    ∃ s', Udp.send ipI asRef s c = ok s' ∧
      Rel bytes s' (UdpSpec.send a (sendOf bytes c) (UdpSpec.sendResult a (sendOf bytes c))) ∧
      s'.ip = s.ip := by
  cases hres : UdpSpec.sendResult a (sendOf bytes c) with
  | error e => exact UdpCommands.send_refused_refines bytes ipI asRef hasRef s a h hip c e hres room
  | ok x =>
    obtain ⟨r, hr, hrv⟩ := send_result_spec bytes ipI asRef hasRef s a h hip c
    rw [hres] at hrv
    cases r with
    | Err err => cases hrv
    | Ok src =>
      have hx : addr src = x := Except.ok.inj hrv
      have hfit := UdpBridge.accepted_fits a _ x hres
      obtain ⟨out, hout, hdg⟩ := header_for_spec (N := N) (M := M) bytes ipI asRef hasRef c src
        (by simpa [sendOf] using hfit)
      let o : Outgoing B :=
        ⟨src, c.destination, out, c.payload, c.options, c.ttl, c.tos, c.id, c.dont_fragment⟩
      refine ⟨{ s with answer := some (.Sent (.Ok src)), pending := some (.Send o) }, ?_, ?_, rfl⟩
      · simp only [Udp.send, hr, bind_ok, hout]
        rfl
      · have hp : a.pending = none := by
          simp only [UdpSpec.userRoom, Bool.and_eq_true, Option.isNone_iff_eq_none] at room
          exact room.1
        have hrel := h.reply bytes (.Sent (.Ok src)) (some (.Send o)) (.sent (.ok x))
          (by simp [answerOf, hx])
        have ho : outgoing bytes o = UdpSpec.outgoing (sendOf bytes c) x := by
          rw [← hx]
          simp only [outgoing, UdpSpec.outgoing, o, hdg]
          rfl
        simpa [UdpSpec.send, request, ho] using hrel

/-- Every command, as its spec transition. -/
theorem command_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    (s : Udp P B N M) (a : UdpSpec.State) (h : Rel bytes s a)
    (hip : IpLaw ipI s.ip a.addresses a.ip) (c : Command B)
    (room : UdpSpec.userRoom a = true) :
    ∃ s' a', Udp.command ipI asRef s c = ok s' ∧ Rel bytes s' a' ∧
      UdpSpec.Transition a (.userStep (some (UdpCommands.commandOf bytes c))) (.stepped true) a' ∧
      s'.ip = s.ip := by
  cases c with
  | Bind address p =>
    obtain ⟨s', r, hs, hr, hrel, hsip⟩ := bind_refines bytes ipI asRef s a h hip address p
    exact ⟨s', _, hs, hrel, .userBind a _ _ r room hr, hsip⟩
  | Unbind b =>
    obtain ⟨s', hs, hrel, hsip⟩ := unbind_refines bytes ipI asRef s a h b
    exact ⟨s', _, hs, hrel, .userUnbind a _ room, hsip⟩
  | Send c =>
    obtain ⟨s', hs, hrel, hsip⟩ := send_refines bytes ipI asRef hasRef s a h hip c room
    exact ⟨s', _, hs, hrel, .userSend a _ _ room rfl, hsip⟩
  | SourceAddress r t =>
    obtain ⟨s', hs, hrel, hsip⟩ := command_source_refines bytes ipI asRef s a h hip r t
    exact ⟨s', _, hs, hrel, .userSource a _ _ room, hsip⟩
  | MaxSizes l r t =>
    obtain ⟨s', hs, hrel, hsip⟩ := command_max_sizes_refines bytes ipI asRef s a h hip l r t
    exact ⟨s', _, hs, hrel, .userMaxSizes a _ _ _ room, hsip⟩
  | Advise adv =>
    obtain ⟨s', hs, hrel, hsip⟩ := command_advise_refines bytes ipI asRef s a h adv
    exact ⟨s', _, hs, hrel, .userAdvise a _ room, hsip⟩

/-- A user step that takes a command returns the current time and takes the
command's spec transition. -/
theorem user_step_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    (s : Udp P B N M) (a : UdpSpec.State) (h : Rel bytes s a)
    (hip : IpLaw ipI s.ip a.addresses a.ip) (c : Command B) (room : UdpSpec.userRoom a = true)
    {I : Type} (src : fictionet_core.Source I (fictionet_core.stack.Down (Command B))) (now : fictionet_core.Time) (i i' : I)
    (hn : src.next i = ok (some c, i')) :
    ∃ s' a', Udp.Insts.Fictionet_coreSMDownCommand.step ipI asRef src s now i =
        ok (some now, s', i') ∧ Rel bytes s' a' ∧
      UdpSpec.Transition a (.userStep (some (UdpCommands.commandOf bytes c))) (.stepped true) a' ∧
      s'.ip = s.ip := by
  obtain ⟨s', a', hs, hrel, ht, hsip⟩ := command_refines bytes ipI asRef hasRef s a h hip c room
  exact ⟨s', a', by simp [Udp.Insts.Fictionet_coreSMDownCommand.step,
    UdpCommands.user_room_refines bytes ipI asRef s a h, room, hn, hs], hrel, ht, hsip⟩

/-- Protocol and engine joined, for sending: a send the engine accepts
leaves for IP a datagram that is an allowed encoding under the UDP protocol
spec (`Udp.Encodes`, RFC 768 and RFC 8200 8.1) of the send's ports and
data, from the source it chose to the destination, with the checksum the
send asked for. `SourceSound` is the spec's environment law for IP's
GET_SRCADDR. -/
theorem send_wire (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    (s : Udp P B N M) (a : UdpSpec.State) (h : Rel bytes s a)
    (hip : IpLaw ipI s.ip a.addresses a.ip) (hs : UdpSpec.SourceSound a.ip a.addresses)
    (c : Send B) (room : UdpSpec.userRoom a = true) (x : UdpSpec.Address)
    (hres : UdpSpec.sendResult a (sendOf bytes c) = .ok x) :
    ∃ s' o addrs, Udp.send ipI asRef s c = ok s' ∧ s'.pending = some (.Send o) ∧
      UdpBridge.addrsOf x (addr c.destination) = some addrs ∧
      Udp.Encodes { addrs, checksumOff := !c.checksum }
        ⟨c.binding.port.val, c.destination_port.val, (bytes c.payload).map UdpSpec.toU⟩
        ((outgoing bytes o).bytes.map UdpSpec.toU) := by
  obtain ⟨s', hs', hrel, -⟩ := send_refines bytes ipI asRef hasRef s a h hip c room
  obtain ⟨addrs, ha, henc⟩ := UdpBridge.send_encodes a hs (sendOf bytes c) x hres
  have hp := hrel.ip.1
  rw [hres] at hp
  simp only [UdpSpec.send] at hp
  cases hq : s'.pending with
  | none => rw [hq] at hp; cases hp
  | some r =>
    rw [hq] at hp
    cases r with
    | Advise adv => simp [request] at hp
    | Send o =>
      simp only [Option.map_some, request, Option.some.injEq, UdpSpec.Request.send.injEq] at hp
      refine ⟨s', o, addrs, hs', hq, ha, ?_⟩
      rw [hp]
      exact henc

#print axioms header_for_spec
#print axioms send_wire
#print axioms send_refines
#print axioms command_refines
#print axioms user_step_refines

end UdpSend
