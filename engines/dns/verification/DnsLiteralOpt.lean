import DnsLiteralMessage

namespace DnsEngine.Interface

def optTtl (o : Dns.Opt) : Nat :=
  o.extendedRcode.val * 2^24 + o.version.val * 2^16 +
    (if o.dnssecOk then 2^15 else 0) + o.z.val

theorem optTtl_bound (o : Dns.Opt) : optTtl o < 2^32 := by
  have he := o.extendedRcode.isLt
  have hv := o.version.isLt
  have hz := o.z.isLt
  unfold optTtl
  split <;> omega

def flatEmptyOpt (o : Dns.Opt) : Dns.Bytes :=
  Dns.Name.flat [] ++ Dns.beBytes 2 Dns.RRType.opt ++
    Dns.beBytes 2 o.udpPayloadSize.val ++ Dns.beBytes 4 (optTtl o) ++ Dns.beBytes 2 0

theorem flatEmptyOpt_length (o : Dns.Opt) : (flatEmptyOpt o).length = 11 := by
  simp [flatEmptyOpt, Dns.Name.flat, beBytes_length]

theorem optTtl_fields (o : Dns.Opt) :
    Dns.bits 8 (optTtl o / 2^24) = o.extendedRcode ∧
    Dns.bits 8 (optTtl o / 2^16) = o.version ∧
    (optTtl o / 2^15 % 2 == 1) = o.dnssecOk ∧
    Dns.bits 15 (optTtl o) = o.z := by
  have he := o.extendedRcode.isLt
  have hv := o.version.isLt
  have hz := o.z.isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Fin.ext
    simp only [Dns.bits, optTtl, Fin.val_mk]
    split <;> omega
  · apply Fin.ext
    simp only [Dns.bits, optTtl, Fin.val_mk]
    split <;> omega
  · cases hd : o.dnssecOk
    · simp only [optTtl, hd, Bool.false_eq_true, ite_false]
      apply Bool.eq_false_iff.mpr
      intro hh
      have heq := Nat.eq_of_beq_eq_true hh
      omega
    · simp only [optTtl, hd, ite_true, beq_iff_eq]
      omega
  · apply Fin.ext
    simp only [Dns.bits, optTtl, Fin.val_mk]
    split <;> omega

theorem decodeRecord_flatEmptyOpt (o : Dns.Opt) (ho : o.options = [])
    (before after : Dns.Bytes) (tbl : Dns.Table) :
    ∃ entries, Dns.decodeRecord (before ++ flatEmptyOpt o ++ after) false tbl before.length =
      .ok (.opt o, before.length + (flatEmptyOpt o).length, entries) := by
  let fields := Dns.beBytes 2 Dns.RRType.opt ++ Dns.beBytes 2 o.udpPayloadSize.val ++
    Dns.beBytes 4 (optTtl o) ++ Dns.beBytes 2 0
  let msg := before ++ flatEmptyOpt o ++ after
  let ownerEnd := before.length + 1
  have hroot : Dns.Name.Valid [] := by constructor <;> simp [Dns.Name.wireLength]
  obtain ⟨entries, howner⟩ := decodeName_flat_with_limit [] hroot before (fields ++ after) tbl msg.length (by
    simp [msg, flatEmptyOpt_length, List.length_append, Dns.Name.flat]
    omega)
  have hn : Dns.decodeName msg tbl msg.length before.length = .ok ([], ownerEnd, entries) := by
    simpa [msg, flatEmptyOpt, fields, ownerEnd, Dns.Name.flat, List.append_assoc] using howner
  have ht : Dns.be16 msg ownerEnd = Dns.RRType.opt := by
    have hh := be16_after_prefix (before ++ Dns.Name.flat [])
      (Dns.beBytes 2 o.udpPayloadSize.val ++ Dns.beBytes 4 (optTtl o) ++ Dns.beBytes 2 0 ++ after)
      (⟨Dns.RRType.opt, by decide⟩ : Fin (2^16))
    simpa [msg, flatEmptyOpt, ownerEnd, Dns.Name.flat, List.append_assoc] using hh
  have hc : Dns.be16 msg (ownerEnd + 2) = o.udpPayloadSize.val := by
    have hh := be16_after_prefix (before ++ Dns.Name.flat [] ++ Dns.beBytes 2 Dns.RRType.opt)
      (Dns.beBytes 4 (optTtl o) ++ Dns.beBytes 2 0 ++ after) o.udpPayloadSize
    simpa [msg, flatEmptyOpt, ownerEnd, Dns.Name.flat, List.append_assoc, beBytes_length] using hh
  have httl : Dns.be32 msg (ownerEnd + 4) = optTtl o := by
    have hh := be32_after_prefix (before ++ Dns.Name.flat [] ++ Dns.beBytes 2 Dns.RRType.opt ++
      Dns.beBytes 2 o.udpPayloadSize.val) (Dns.beBytes 2 0 ++ after) ⟨optTtl o, optTtl_bound o⟩
    simpa [msg, flatEmptyOpt, ownerEnd, Dns.Name.flat, List.append_assoc, beBytes_length, Nat.add_assoc] using hh
  have hl : Dns.be16 msg (ownerEnd + 8) = 0 := by
    have hh := be16_after_prefix (before ++ Dns.Name.flat [] ++ Dns.beBytes 2 Dns.RRType.opt ++
      Dns.beBytes 2 o.udpPayloadSize.val ++ Dns.beBytes 4 (optTtl o)) after (⟨0, by decide⟩ : Fin (2^16))
    simpa [msg, flatEmptyOpt, ownerEnd, Dns.Name.flat, List.append_assoc, beBytes_length, Nat.add_assoc] using hh
  have hz : Dns.octet msg before.length = 0 := by
    have hh := octet_after_prefix before 0 (fields ++ after)
    simpa [msg, flatEmptyOpt, fields, Dns.Name.flat, List.append_assoc] using hh
  obtain ⟨he, hv, hd, hzero⟩ := optTtl_fields o
  have hopts : Dns.decodeOptions msg (ownerEnd + 10) (ownerEnd + 10) = .ok [] := by
    rw [Dns.decodeOptions]
    simp
  refine ⟨entries, ?_⟩
  change Dns.decodeRecord msg false tbl before.length = _
  simp only [Dns.decodeRecord, hn, bind, Except.bind]
  rw [ite_eq_right (by simp only [msg, flatEmptyOpt_length, List.length_append, ownerEnd]; omega)]
  rw [ht, hc, httl, hl]
  rw [ite_eq_right (by simp only [msg, flatEmptyOpt_length, List.length_append, ownerEnd]; omega)]
  simp only [ite_true, hz, ne_eq, not_true_eq_false, ite_false, Nat.add_zero,
    hopts, pure, Except.pure, bits_value,
    he, hv, hd, hzero]
  have hopt : Dns.Opt.mk o.udpPayloadSize o.extendedRcode o.version o.dnssecOk o.z [] = o := by
    cases o
    simp_all
  rw [hopt, flatEmptyOpt_length]

#print axioms optTtl_bound
#print axioms flatEmptyOpt_length
#print axioms optTtl_fields
#print axioms decodeRecord_flatEmptyOpt

end DnsEngine.Interface
