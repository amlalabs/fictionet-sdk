import FictionetLayerIp
import Library
import IpLayer.Effect.V4.Echo
import IpLayer.Lemmas.Arrive.IpMoves
import IpLayer.Lemmas.Reassemble.ReasmFreeWfExc
import IpLayer.Lemmas.Reassemble.SlotCalls
import IpLayer.Lemmas.Reassemble.ReasmUnitMut
import IpLayer.Lemmas.V4.Deliver.HandleRedirect
import IpLayer.Lemmas.EchoRoom
import Ipv4Rejoin

/-! The IPv4 reassembly result after header reconstruction.

A completed datagram is held when it has an upper recipient. Otherwise IP
processes local ICMP where applicable and frees the completed slot. A
datagram longer than Total Length can say is not made: its slot is freed
(`reassembled_long`). These two are the only proofs that unfold
`v4.reassembled`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "Above" => fictionet_interface_datagrams.Up
  (fictionet_interface_datagrams.Datagram (Slice U8))
  (fictionet_interface_datagrams.Errored (Slice U8))

def castNot (cast : v4.Cast4) : Result Bool :=
  match cast with
  | .Ours => ok false
  | .Broadcast => ok false
  | .Multicast => ok false
  | .Not => ok true
  | .Acquiring => ok false

def castOurs (cast : v4.Cast4) : Result Bool :=
  match cast with
  | .Ours => ok true
  | .Broadcast => ok false
  | .Multicast => ok false
  | .Not => ok false
  | .Acquiring => ok false

theorem reassembled_eq
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (idx : Usize)
    {slot : reasm.Slot} {unit unit1 : Slice U8}
    {back : Slice U8 → reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {r_mut : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {first ecn : U8} {ou : Option Above}
    (hslot : reasm.Reassembly.slot mem s.reasm idx = ok slot)
    (hmut : reasm.Reassembly.unit_mut mem s.reasm idx = ok (unit, back))
    (hfirst : Slice.index_usize unit 1#usize = ok first)
    (hecn : reasm.ecn_of slot.ecn first = ok ecn)
    (hjoin : fictionet_proto_ip.ipv4.rejoin unit slot.head ecn = ok (true, unit1))
    (hback : back unit1 = r_mut)
    (hread : reasm.Reassembly.unit mem r_mut idx = ok unit1)
    (hheld : v4.held mem s.host slot.cast unit1 = ok ou) :
    v4.reassembled mem s now idx =
      (if core.option.Option.is_some ou then do
        let r1 ← reasm.Reassembly.hold mem r_mut idx
        ok (.Held, { s with reasm := r1 })
      else do
        let o1 ← v4.taken unit1
        let h ← match o1 with
          | none => ok s.host
          | some h1 =>
            if h1.protocol = v4.ICMP then do
              let cast ← v4.Host.addressed4 mem s.host h1.source h1.destination slot.cast
              let b2 ← castNot cast
              if b2 then ok s.host
              else do
                let message ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                  unit1 { start := h1.header_len, «end» := h1.total_len }
                let i4 := Slice.len message
                let i5 ← fictionet_codec.checksum.internet message
                if (i4 >= 8#usize) && (i5 = 0#u16) then do
                  let kind ← Slice.index_usize message 0#usize
                  let b3 ← castOurs cast
                  if (kind = 8#u8) && b3 then do
                    let i7 ← Slice.index_usize message 4#usize
                    let i8 ← Slice.index_usize message 5#usize
                    let i9 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [i7, i8]))
                    let i10 ← Slice.index_usize message 6#usize
                    let i11 ← Slice.index_usize message 7#usize
                    let i12 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [i10, i11]))
                    let len ← v4.HEADER + i4
                    let (room, h2) ← Host.room_for_answer mem s.host now len
                    if room then v4.echo mem h2 h1 { identifier := i9, sequence := i12 } unit1 else ok h2
                  else if kind = 5#u8 then v4.handle_redirect mem s.host h1.source message
                  else ok s.host
                else ok s.host
            else ok s.host
        let r1 ← reasm.Reassembly.free mem r_mut idx
        ok (.Done, { s with host := h, reasm := r1 })) := by
  subst r_mut
  unfold v4.reassembled
  rw [hslot, bind_ok, hmut, Library.bind_ok_pair,
    hfirst, bind_ok, hecn, bind_ok, hjoin, Library.bind_ok_pair]
  simp only [↓reduceIte]
  rw [hread, bind_ok, hheld, bind_ok]
  rfl

/-- A completed datagram of more than 65,535 octets (RFC 791 section 3.1) is dropped: its slot is freed. -/
theorem reassembled_long
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (idx : Usize)
    {slot : reasm.Slot} {unit : Slice U8}
    {back : Slice U8 → reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {freed : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {first ecn : U8}
    (hslot : reasm.Reassembly.slot mem s.reasm idx = ok slot)
    (hmut : reasm.Reassembly.unit_mut mem s.reasm idx = ok (unit, back))
    (hfirst : Slice.index_usize unit 1#usize = ok first)
    (hecn : reasm.ecn_of slot.ecn first = ok ecn)
    (long : 65535 < unit.length)
    (frees : reasm.Reassembly.free mem (back unit) idx = ok freed) :
    v4.reassembled mem s now idx = ok (.Done, { s with reasm := freed }) := by
  obtain ⟨⟨fits, made⟩, joined, iff_, kept, -⟩ := Library.ok_of_spec (Ipv4Rejoin.ipv4_rejoin unit slot.head ecn)
  cases fits with
  | true => exact absurd (iff_.mp rfl).2.2.2 (Nat.not_le.mpr long)
  | false =>
    obtain rfl : made = unit := kept rfl
    unfold v4.reassembled
    simp only [hslot, hmut, hfirst, hecn, joined, frees, bind_ok, Std.uncurry, Bool.false_eq_true, ↓reduceIte]

end IpEffect

/-! ### What these calls may do to IP -/

namespace IpLayerMoves

open IpLayerWire

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

theorem v4_reassembled_moves (laws : MemLaws mem) {i : Usize} {version : reasm.Version} {out}
    (used : SlotOf mem ip.reasm.slots i.val version)
    (ran : v4.reassembled mem ip now i = ok out) : IpMoves mem now ip out.2 (out.1 = .Done) := by
  unfold v4.reassembled at ran
  obtain ⟨slot, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, back⟩, unit, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  have same := reasm_unit_mut_slots unit
  have freed : ∀ {new r}, reasm.Reassembly.free mem (back new) i = ok r →
      SlotsKept mem ip.reasm.slots r.slots := fun {new _} free =>
    (same new).1 ▸ (reasm_free_slots laws free).1
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, new⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  split at ran
  · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    split at ran
    · obtain ⟨_, hold, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran
      exact .of_kept (.refl _) ((same new).1 ▸ (reasm_hold_slots laws ((same new).1 ▸ used) hold).1)
    · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨h, host, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, free, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran
      refine .of_kept ?_ (freed free)
      refine ((?_ : ∀ r, _ = Result.ok r → HostMoves now ip.host r True) _ host).imp fun _ => rfl
      answer_steps
      all_goals first
        | exact .refl _
        | exact fun _ ran => .trans (answer_room_moves (by assumption)) (.of_owed (v4_echo_owed ..) ran)
        | exact (answer_room_moves (by assumption)).imp fun _ => trivial
        | exact fun _ ran => (v4_handle_redirect_moves ran).imp fun _ => trivial
  · obtain ⟨_, free, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact .of_kept (.refl _) (freed free)

end IpLayerMoves
