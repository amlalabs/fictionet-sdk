import DnsLiteral

namespace DnsEngine.Interface

def headerUpper (h : Dns.Header) : Nat :=
  (if h.qr then 128 else 0) + h.opcode.val * 8 +
    (if h.aa then 4 else 0) + (if h.tc then 2 else 0) + (if h.rd then 1 else 0)

def headerLower (h : Dns.Header) : Nat :=
  (if h.ra then 128 else 0) + h.z.val * 16 + h.rcode.val

def flatHeader (h : Dns.Header) (questions answers authority additional : Nat) : Dns.Bytes :=
  Dns.beBytes 2 h.id.val ++ [headerUpper h |>.toUInt8, headerLower h |>.toUInt8] ++
    Dns.beBytes 2 questions ++ Dns.beBytes 2 answers ++
    Dns.beBytes 2 authority ++ Dns.beBytes 2 additional

theorem flatHeader_length (h : Dns.Header) (qd an ns ar : Nat) :
    (flatHeader h qd an ns ar).length = 12 := by
  simp [flatHeader, Dns.beBytes]

theorem headerUpper_bound (h : Dns.Header) : headerUpper h < 256 := by
  have hop := h.opcode.isLt
  unfold headerUpper
  split <;> split <;> split <;> split <;> omega

theorem headerLower_bound (h : Dns.Header) : headerLower h < 256 := by
  have hz := h.z.isLt
  have hr := h.rcode.isLt
  unfold headerLower
  split <;> omega

theorem flatHeader_id (h : Dns.Header) (qd an ns ar : Nat) (after : Dns.Bytes) :
    Dns.be16 (flatHeader h qd an ns ar ++ after) 0 = h.id.val := by
  simpa only [flatHeader, List.append_assoc] using Dns.Interface.be16_beBytes_two h.id.isLt
    ([headerUpper h |>.toUInt8, headerLower h |>.toUInt8] ++ Dns.beBytes 2 qd ++
      Dns.beBytes 2 an ++ Dns.beBytes 2 ns ++ Dns.beBytes 2 ar ++ after)

theorem flatHeader_flags (h : Dns.Header) (qd an ns ar : Nat) (after : Dns.Bytes) :
    Dns.octet (flatHeader h qd an ns ar ++ after) 2 = headerUpper h ∧
    Dns.octet (flatHeader h qd an ns ar ++ after) 3 = headerLower h := by
  have upper := octet_after_prefix (Dns.beBytes 2 h.id.val) (headerUpper h).toUInt8
    ((headerLower h).toUInt8 :: (Dns.beBytes 2 qd ++ Dns.beBytes 2 an ++
      Dns.beBytes 2 ns ++ Dns.beBytes 2 ar ++ after))
  have lower := octet_after_prefix (Dns.beBytes 2 h.id.val ++ [(headerUpper h).toUInt8])
    (headerLower h).toUInt8 (Dns.beBytes 2 qd ++ Dns.beBytes 2 an ++
      Dns.beBytes 2 ns ++ Dns.beBytes 2 ar ++ after)
  have hu : (headerUpper h).toUInt8.toNat = headerUpper h := by
    simp only [Nat.toUInt8, UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (headerUpper_bound h)
  have hl : (headerLower h).toUInt8.toNat = headerLower h := by
    simp only [Nat.toUInt8, UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (headerLower_bound h)
  constructor
  · simpa [flatHeader, List.append_assoc, Dns.beBytes, hu] using upper
  · simpa [flatHeader, List.append_assoc, Dns.beBytes, hl] using lower

set_option maxHeartbeats 2000000 in
theorem decodeHeader_flat (h : Dns.Header) (qd an ns ar : Nat) (after : Dns.Bytes) :
    Dns.decodeHeader (flatHeader h qd an ns ar ++ after) = h := by
  have hid := flatHeader_id h qd an ns ar after
  obtain ⟨hu, hl⟩ := flatHeader_flags h qd an ns ar after
  simp only [Dns.decodeHeader, hid, hu, hl]
  clear hid hu hl qd an ns ar after
  rcases h with ⟨id, qr, opcode, aa, tc, rd, ra, z, rcode⟩
  have hi := id.isLt
  have ho := opcode.isLt
  have hz := z.isLt
  have hr := rcode.isLt
  congr 1
  all_goals first | apply Fin.ext | skip
  all_goals simp only [Dns.bits, headerUpper, headerLower]
  all_goals repeat' split
  all_goals try simp_all
  all_goals omega

theorem flatHeader_counts (h : Dns.Header) (qd an ns ar : Fin (2^16)) (after : Dns.Bytes) :
    Dns.be16 (flatHeader h qd.val an.val ns.val ar.val ++ after) 4 = qd.val ∧
    Dns.be16 (flatHeader h qd.val an.val ns.val ar.val ++ after) 6 = an.val ∧
    Dns.be16 (flatHeader h qd.val an.val ns.val ar.val ++ after) 8 = ns.val ∧
    Dns.be16 (flatHeader h qd.val an.val ns.val ar.val ++ after) 10 = ar.val := by
  have hq := be16_after_prefix
    (Dns.beBytes 2 h.id.val ++ [(headerUpper h).toUInt8, (headerLower h).toUInt8])
    (Dns.beBytes 2 an.val ++ Dns.beBytes 2 ns.val ++ Dns.beBytes 2 ar.val ++ after) qd
  have ha := be16_after_prefix
    (Dns.beBytes 2 h.id.val ++ [(headerUpper h).toUInt8, (headerLower h).toUInt8] ++
      Dns.beBytes 2 qd.val)
    (Dns.beBytes 2 ns.val ++ Dns.beBytes 2 ar.val ++ after) an
  have hn := be16_after_prefix
    (Dns.beBytes 2 h.id.val ++ [(headerUpper h).toUInt8, (headerLower h).toUInt8] ++
      Dns.beBytes 2 qd.val ++ Dns.beBytes 2 an.val)
    (Dns.beBytes 2 ar.val ++ after) ns
  have hr := be16_after_prefix
    (Dns.beBytes 2 h.id.val ++ [(headerUpper h).toUInt8, (headerLower h).toUInt8] ++
      Dns.beBytes 2 qd.val ++ Dns.beBytes 2 an.val ++ Dns.beBytes 2 ns.val) after ar
  simpa [flatHeader, List.append_assoc, Dns.beBytes] using And.intro hq ⟨ha, hn, hr⟩

#print axioms decodeHeader_flat
#print axioms flatHeader_counts

end DnsEngine.Interface
