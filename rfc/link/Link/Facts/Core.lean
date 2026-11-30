import Link.Facts.Wire
import Link.Spec.Core

section

namespace Link
namespace Nd
/-- Pad1 is skipped. -/
theorem optionsSkip_pad1 (rest : Bytes) : optionsSkip (0 :: rest) = optionsSkip rest := by
  rw [optionsSkip.eq_def]; rfl

/-- Any other option: its action bits, its length, then the options after it. -/
theorem optionsSkip_option (t len : UInt8) (data : Bytes) (ht : t.toNat ≠ 0) :
    optionsSkip (t :: len :: data) =
      (decide (t.toNat / 64 = 0) && decide (len.toNat ≤ data.length) &&
        optionsSkip (data.drop len.toNat)) := by
  rw [optionsSkip]; simp [ht]

/-- An Options area of Pad1 octets only is skipped. -/
theorem optionsSkip_replicate_zero (n : Nat) : optionsSkip (List.replicate n 0) = true := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, optionsSkip_pad1, ih]

/-- A chain with no extension header and no security provider has no option
to act on. -/
theorem ExtensionChain.skips_of_no_headers {packet icmp : Bytes} {sending first : Bool}
    {next : Nat} {wire : Bytes} {route : Option Ip6}
    (c : ExtensionChain ({} : Ipv6Layer) packet icmp sending first next wire [] 0 route) :
    c.Skips := by
  generalize hh : ([] : Bytes) = hs at c
  generalize he : (0 : Nat) = ex at c
  cases c with
  | upper => exact .upper _
  | options _ _ h _ _ _ _ _ _ size _ _ =>
    have := congrArg List.length hh
    simp only [List.length_append, List.length_nil] at this
    omega
  | routing _ h _ _ _ _ _ size _ _ _ =>
    have := congrArg List.length hh
    simp only [List.length_append, List.length_nil] at this
    omega
  | authentication _ _ _ _ _ _ _ _ _ _ hauth _ => simp at hauth
  | esp _ _ _ _ _ _ _ hauth _ _ _ => simp at hauth

/-- Extension and security accounting is forced by the chain, rather than
an independent MTU assertion (RFC 8200 sections 3 and 8.1). -/
theorem ExtensionChain.length_eq (h : ExtensionChain layer packet icmp sending
    first next wire headers extra route) :
    wire.length = headers.length + extra + icmp.length := by
  induction h <;> simp_all [List.length_append] <;> omega

/-- RFC 6980 section 5 forbids even an atomic Fragment header. -/
theorem ExtensionChain.no_fragment :
    ¬ ExtensionChain layer packet icmp sending first 44 wire headers extra route := by
  intro h
  cases h; simp_all

/-- An 8-octet extension header (Hdr Ext Len 0) is the first eight octets of
the chain it starts. -/
theorem header_of_wire {h rest w : Bytes} (hw : h ++ rest = w)
    (size : h.length = 8 * (byteAt h 1 + 1)) (h1 : byteAt w 1 = 0) :
    h = w.take 8 := by
  have hlen : 2 ≤ h.length := by omega
  have hb : byteAt h 1 = byteAt w 1 := by
    subst hw
    simp only [byteAt, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega : 1 < h.length)]
  rw [hb, h1] at size
  subst hw
  simp [size]

/-- RFC 8200 section 4.2, positive: on reception, a Hop-by-Hop header with
an option the node does not recognize whose action is "skip over this
option" (type 0x1E, bits 00) binds the ND message after it. -/
theorem hopByHop_skip_binds (layer : Ipv6Layer) (packet icmp : Bytes) :
    ExtensionChain layer packet icmp false true 0
      ([58, 0, 0x1e, 4, 0, 0, 0, 0] ++ icmp) [58, 0, 0x1e, 4, 0, 0, 0, 0] 0 none := by
  have h := @ExtensionChain.options layer packet icmp false true 0
    [58, 0, 0x1e, 4, 0, 0, 0, 0] icmp [] 0 none (Or.inl rfl) (fun _ => rfl) (by decide)
    (fun _ => by rw [List.drop, List.drop, List.drop, optionsSkip_option _ _ _ (by decide)]; simp)
    (ExtensionChain.upper false)
  simpa using h

/-- RFC 8200 section 4.2, negative: on reception, a Hop-by-Hop header whose
option 0x41 has the action "discard the packet" (bits 01) binds no ND
message, whatever follows it. -/
theorem hopByHop_discard_unbound (layer : Ipv6Layer) (packet icmp : Bytes) (first : Bool)
    (headers : Bytes) (extra : Nat) (route : Option Ip6) :
    ¬ ExtensionChain layer packet icmp false first 0
      ([58, 0, 0x41, 4, 0, 0, 0, 0] ++ icmp) headers extra route := by
  intro h
  generalize hw : ([58, 0, 0x41, 4, 0, 0, 0, 0] ++ icmp : Bytes) = w at h
  cases h with
  | options _ _ h' rest _ _ _ _ _ size rcvSkip _ =>
    have hh := header_of_wire hw.symm size rfl
    simp only [List.take_append_of_le_length
        (by simp : 8 ≤ ([58, 0, 0x41, 4, 0, 0, 0, 0] : Bytes).length),
      List.take_of_length_le (by simp : ([58, 0, 0x41, 4, 0, 0, 0, 0] : Bytes).length ≤ 8)] at hh
    subst hh
    have := rcvSkip rfl
    simp at this
    rw [optionsSkip_option _ _ _ (by decide)] at this
    simp at this

end Nd
end Link

end
