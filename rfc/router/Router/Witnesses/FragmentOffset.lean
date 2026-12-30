import Router.Witnesses.Fixtures

/-! # A fragment near the last Fragment Offset, on a link of 1,500 octets

It has 1,600 octets, so its second part starts 185 blocks after it. -/

namespace FictionetSpec.Router.FragmentOffset

open FictionetSpec.Ip FictionetSpec.Router.Satisfiable

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the examples).
-/
def data : Bytes := List.replicate 1580 0

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the examples).
-/
def fragment (offset : BitVec 13) (ttl : BitVec 8) : Ipv4Datagram :=
  ⟨⟨5, 0, 1600, 111, false, false, false, offset, ttl, 17, 0, 0xc0000201, 0xc6336402, []⟩, data⟩

theorem forwarded (offset : BitVec 13) (dec : Decision) :
    Forwarded4 cfg dec (fragment offset 64) 0xc6336402 none (fragment offset 63) := by
  refine ⟨?_, ⟨rfl, by simp [fragment]⟩, rfl, rfl⟩
  simp only [Ipv4TtlForward, fragment]; decide

/-- The second part would start at 8,192: the fragment may be dropped in
silence. -/
theorem no_offset_dropped (dec : Decision) (fate : dec.fate = .discard .tooBig)
    (silent : dec.origin = .nothing ∧ dec.originated = []) :
    Forward4 cfg st0 a1 (fragment 8007 64) 0xc6336402 none false dec 1 [] := by
  unfold Forward4
  rw [fate]
  refine ⟨by decide, ?_, ?_, ?_, fragment 8007 63, _, forwarded 8007 dec,
    by unfold NextHop4; decide, rfl, by decide, .inr ⟨rfl, ⟨0, by decide, by decide⟩, silent⟩⟩
  · simp [cfg, Switches.rfcDefaults]
  · simp only [v4IsLimitedBroadcast, v4IsZeroBroadcast, v4IsMulticast]; decide
  · simp only [cfg, Switches.rfcDefaults, Martian4, fragment, v4IsThisNetwork, v4IsLoopback,
      v4IsLimitedBroadcast, v4IsMulticast, v4IsClassE]
    decide

/-- It ends past octet 65,535, but its second part starts at 8,191: a router
that drops it is wrong. -/
theorem past_the_end_kept (st : State) (dec : Decision) (wires : List (Nat × Bytes))
    (fate : dec.fate = .discard .tooBig) :
    ¬ Forward4 cfg st a1 (fragment 8006 64) 0xc6336402 none false dec 1 wires := by
  unfold Forward4
  rw [fate]
  rintro ⟨-, -, -, -, d', pc, ⟨-, -, -, header⟩, -, port, -, h⟩
  cases port
  rcases h with ⟨df, -⟩ | ⟨-, ⟨n, more, past⟩, -⟩
  · cases df
  · rw [header] at more past
    simp only [fragment, BitVec.reduceToNat] at more past
    omega

/-- No part after the first has an offset: a router that sends the fragment in
parts is wrong, whatever offset and flags it writes. -/
theorem no_offset_not_sent (st : State) (dec : Decision) (wires : List (Nat × Bytes))
    (fate : dec.fate = .forward) :
    ¬ Forward4 cfg st a1 (fragment 8191 64) 0xc6336402 none false dec 1 wires := by
  unfold Forward4
  rw [fate]
  rintro ⟨-, -, -, -, -, -, -, -, -, -, -, d', ⟨-, -, same, header⟩, pc, port, out⟩
  cases port
  have long : ¬ d'.header.totalLength.toNat ≤ 1500 := by
    rw [header]; change ¬ 1600 ≤ 1500; decide
  simp only [long, ↓reduceIte] at out
  obtain ⟨-, parts, -, ⟨-, some, -, -, whole, each⟩, -⟩ := out
  match parts, some with
  | [part], _ =>
    obtain ⟨-, -, -, -, -, -, fits, length, -⟩ := each 0 part rfl
    have : part.payload = data := (List.append_nil _).symm.trans (whole.trans same)
    have : part.payload.length = 1580 := by rw [this]; exact List.length_replicate
    change part.header.totalLength.toNat ≤ 1500 at fits
    omega
  | part :: next :: _, _ =>
    have filled := (each 0 part rfl).2.1 (by simp)
    obtain ⟨-, -, aligned, start, -⟩ := each 1 next rfl
    rw [header] at start
    change (0 + part.payload.length) % 8 = 0 at aligned
    change next.header.fragmentOffset.toNat * 8 = 8191 * 8 + (0 + part.payload.length) at start
    have := List.length_pos_iff.mpr filled
    have := next.header.fragmentOffset.isLt
    omega

end FictionetSpec.Router.FragmentOffset
