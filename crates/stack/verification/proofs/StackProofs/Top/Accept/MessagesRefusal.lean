import StackProofs.Top.Accept.MessagesEcho

/-! # What IP's rules say of a plain packet that no transport takes

`HandBack4` leaves nothing owed for it, or exactly one frame, the Destination Unreachable about it (`Unreachable4`). -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open RfcFormIpReading (ipWire)

set_option autoImplicit false

namespace StackAccept

variable {held : List (Nat × Nat)} {most : Nat} {p : List U8} {cfg : HostConfig} {link : StackBoundary.LinkCast}

/-- The datagram of a packet goes to its total length. -/
theorem datagram_cut (p : List U8) : datagram4 (ipWire p) = ipWire (p.take (word p 2)) := by
  rw [datagram4, v4TotalLength, be16_ipWire, ipWire_take]

theorem datagram_plain (plain : PlainPacket held most p) : datagram4 (ipWire p) = ipWire p := by
  rw [datagram_cut, plain.uncut]

/-- The code that says why no transport took the packet (RFC 792). -/
def refusalCode : HandBack → Nat
  | .noTransport => 2
  | .noPort => 3

/-- The error about a refused plain packet is one frame, from the address the packet went to. -/
theorem refusal_owed {st : HostPaths} {why : HandBack} {owe : List StackBoundary.Frame}
    (plain : PlainPacket held most p) (answer : HandBack4 cfg st (ipWire p) link why owe)
    (room : ∀ key, key.ipv6 = false → 68 ≤ min cfg.mtu4 (st.sendLimit cfg key)) (one : owe.length ≤ 1)
    (heads : ∀ f ∈ owe, OwedHead f)
    (from_ : ∀ f ∈ owe, source4 f.bytes = destination4 (ipWire p) ∧ f.bytes.length ≤ 576) :
    owe = [] ∨ ∃ f, owe = [f] ∧ ∀ b, f.bytes = ipWire b → Unreachable4 (refusalCode why) p b := by
  rcases answer with none_ | ⟨full, out, x, cut, carried, error⟩
  · exact .inl none_
  have header := headerLen_plain plain.1
  rw [datagram_plain plain] at cut error
  obtain rfl : out = full := by
    refine cut.resolve_right fun shorter => ?_
    have := room (key4Datagram full) rfl
    have := shorter.1
    omega
  obtain ⟨-, -, -, -, -, may, uncut, -, protocol, dst, message, cause, quoted⟩ := error
  dsimp only at dst cause quoted
  have code : ∃ code : BitVec 8, code.toNat = refusalCode why ∧ ∃ q, x = .destinationUnreachable code none q := by
    cases why with
    | noTransport => exact ⟨2, rfl, cause.2.2.2⟩
    | noPort => exact ⟨3, rfl, cause.2.2⟩
  obtain ⟨code, codeIs, q, rfl⟩ := code
  obtain ⟨part, least⟩ := quoted
  have quoteIs : q = ipWire (p.take q.length) := by rw [ipWire_take]; exact List.prefix_iff_eq_take.mp part
  rw [quoteIs] at message
  rw [header, ipWire_length] at least
  obtain ⟨f, d, rfl, encodes, whole, ihl, tos, same, ttl', protocol', src', dst', -⟩ :=
      one_frame carried one uncut protocol heads
  rw [← same] at message
  refine .inr ⟨f, rfl, fun b bytes => ?_⟩
  obtain ⟨source, short⟩ := from_ f (List.mem_singleton_self f)
  have src : d.header.src.toNat = long p 16 := by
    have same : v4Src f.bytes = long p 16 := by
      rw [v4Src, ← beNat_slice4, show slice f.bytes 12 4 = slice (ipWire p) 16 4 from source, beNat_slice4, be32_ipWire]
    rw [(meaning_header encodes.2.2.2.2).2.1, same]
    exact Nat.mod_eq_of_lt (long_lt p 16)
  rw [← codeIs]
  refine unreachable4_of_encodes (bytes ▸ encodes) whole ihl tos (by rw [ttl']; exact may.1)
    (by rw [protocol', protocol]) src ?_ ?_ message
    (List.take_prefix _ _) (by rw [List.length_take]; omega) (by rw [← ipWire_length b, ← bytes]; exact short)
  · rw [dst', dst, v4Src, be32_ipWire]; exact Nat.mod_eq_of_lt (long_lt p 12)
  · rw [codeIs]; cases why <;> simp [refusalCode]

end StackAccept
