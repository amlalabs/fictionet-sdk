import IpRustFinish4

/-! # `packet4`'s step theorem

`receive::Ip::packet4` on any IPv4 packet (RFC 791 3.2, RFC 1122 3.2.1 and
3.2.2, RFC 815): it takes the packet and is a spec step. This file joins the
fragment arm (`fragment4_refines`) to `packet4_refines_of_open`; the one input
left open is the Fragmentation Needed arm of `dispatch4` (`tooBig4`,
RFC 1191 6.2). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip

namespace IpRust

section Step

variable {B : Type} (bytes : B → List U8)

/-- `packet4_refines_of_open` with the fragment arm proved: every fragment
goes to `fragment4_refines`, with the `dispatch4` arms built from the proved
Echo Request and Redirect arms, `Kept.pathNormal` and `tooBig4`. What is left
open is the Fragmentation Needed arm (`tooBig4`). -/
theorem packet4_refines_of_too_big4 {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (kept : IpSpec.Kept (conf s.config Q S F H) m) (packet : B)
    (link : types.LinkCast) (serial : s.next_serial.val + 1 < 2 ^ 64)
    (tooBig4 : Icmp4Arm bytes inst s m (fun p => FictionetSpec.Ip.byteAt p 0 = 3 ∧
      FictionetSpec.Ip.byteAt p 1 = 4 ∧ (conf s.config Q S F H).discover4 = true)) :
    ∃ s', receive.Ip.packet4 inst s packet link = ok (true, s') ∧
      LowerStep bytes s m (.packet4 (octets (bytes packet)) (linkCast link)) s' :=
  packet4_refines_of_open bytes laws s m rel kept packet link serial tooBig4
    (fun ihl total wf addressed clean fragmented ihlV totalV =>
      fragment4_refines bytes laws s m rel kept packet ihl total link
        ⟨wf, addressed, clean, fragmented, ihlV, totalV⟩
        (dispatch4_arms bytes laws s m rel serial kept.pathNormal
          (echo4_arm_proved bytes laws s m rel) (redirect4_arm bytes laws s m rel) tooBig4))

/-- `Kept` survives erasing a reassembly: every slot field is over
`m.slots`, which `put k none` filters, and the other fields read parts of
the machine `put` leaves alone. -/
theorem kept_put_none {cfg : IpSpec.Config} {m : IpSpec.Machine} (k : IpSpec.Key)
    (kept : IpSpec.Kept cfg m) : IpSpec.Kept cfg (m.put k none) := by
  have mem : ∀ e ∈ (m.put k none).slots, e ∈ m.slots := by
    intro e he
    simp only [IpSpec.Machine.put_eq, List.append_nil, List.mem_filter] at he
    exact he.1
  exact
    { zeroStored := fun e he => kept.zeroStored e (mem e he)
      ecn := fun e he => kept.ecn e (mem e he)
      delivered6 := kept.delivered6
      pathNormal := kept.pathNormal
      zero4 := fun e he => kept.zero4 e (mem e he)
      zero6 := fun e he => kept.zero6 e (mem e he)
      ends := fun e he => kept.ends e (mem e he)
      fragmentEnd := fun e he => kept.fragmentEnd e (mem e he)
      icmpOptions4 := kept.icmpOptions4
      sentLength := kept.sentLength
      sentOptions4 := kept.sentOptions4
      apart6 := fun e he => kept.apart6 e (mem e he)
      field6 := fun e he => kept.field6 e (mem e he)
      known := fun e he => kept.known e (mem e he) }

/-- `Kept` for the machine `Frees` leaves. -/
theorem kept_frees {cfg : IpSpec.Config} {Q S F H : Usize} {s : engine.Ip B Q S F H}
    {m m1 : IpSpec.Machine}
    {release : Usize} (fr : Frees s m release m1) (kept : IpSpec.Kept cfg m) :
    IpSpec.Kept cfg m1 := by
  rcases fr with ⟨-, rfl⟩ | ⟨p, k, -, -, rfl⟩
  · exact kept
  · exact kept_put_none k kept

/-- The Fragmentation Needed arm (RFC 1191 6.2, I4's `dispatch4_too_big4`)
in the `Icmp4Arm` form, at the machine `Frees` leaves. -/
theorem too_big4_arm {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (kept : IpSpec.Kept (conf s.config Q S F H) m) :
    Icmp4Arm bytes inst s m (fun p => FictionetSpec.Ip.byteAt p 0 = 3 ∧
      FictionetSpec.Ip.byteAt p 1 = 4 ∧ (conf s.config Q S F H).discover4 = true) := by
  intro release m1 fr src dst proto header payload invoking rep fragmented inp ic _ valid kind
  have kept1 := kept_frees fr kept
  exact dispatch4_frees bytes inst s m rel release m1 fr src dst proto header payload invoking rep
    fragmented fun s1 freed rel1 => by
      obtain ⟨c, l, ch, f, v, -, -, -, rfl, -⟩ := freed
      exact dispatch4_too_big4 bytes laws _ m1 rel1 inp fragmented rep ic kind valid kept1
        kept1.sentOptions4

/-- **The step theorem of `packet4`** (RFC 791 3.2, RFC 1122 3.2.1 and 3.2.2,
RFC 815, RFC 1191 6.2), in the form `steps_of_open` takes: from any state
related to a spec machine that keeps `Kept`, below the last delivery
serial, `receive::Ip::packet4` takes any IPv4 packet on any link and is a
spec step. -/
theorem packet4_refines {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft) :
    ∀ (s : engine.Ip B Q S F H) (m : IpSpec.Machine), Rel bytes s m →
      IpSpec.Kept (conf s.config Q S F H) m → ∀ (b : B) (link : types.LinkCast),
      s.next_serial.val + 1 < 2 ^ 64 →
      ∃ s', receive.Ip.packet4 inst s b link = ok (true, s') ∧
        LowerStep bytes s m (.packet4 (octets (bytes b)) (linkCast link)) s' :=
  fun s m rel kept b link serial =>
    packet4_refines_of_too_big4 bytes laws s m rel kept b link serial
      (too_big4_arm bytes laws s m rel kept)

end Step

end IpRust

#print axioms IpRust.packet4_refines_of_too_big4
#print axioms IpRust.kept_put_none
#print axioms IpRust.too_big4_arm
#print axioms IpRust.packet4_refines
