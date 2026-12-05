import MptcpProofs.Lemmas.Subtypes

/-! # The MPTCP option decoder against `MptcpSpec.decode`

`decode_rel`: for an option whose Kind (30) and Length (3 to 40, the
octets it has) the parser has checked, the translated `decode` returns, and
`Rel` holds of what it returns: a value exactly when `MptcpSpec.decode`
accepts the octets, on the segments `Fits` names, as `abs` of it; an error
exactly when it accepts them on no segment. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_mptcp MptcpOptionBytes

namespace MptcpOptionDecode

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

theorem capable_rel {buf : Std.Array U8 40#usize} {k len b2 : U8} {rest : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: rest)) (hL : L.val = rest.length + 3)
    (h40 : rest.length + 3 ≤ 40) (ver : U8) (hv : ver.val = b2.val % 16) :
    ∃ r, mptcp.capable buf L ver (rest.headD 0#u8) = ok r ∧
      RelOf (k :: len :: b2 :: rest)
        (fun ctx => MptcpSpec.decodeCapable ctx (b2.val % 16) (wire rest)) .Capable r := by
  rw [← hv]
  cases rest with
  | nil =>
    have F := capFlags 0#u8
    refine ⟨.Err .Value, ?_, ?_⟩
    · unfold mptcp.capable mptcp.capable_keys
      by_cases hv0' : ver.val = 0
      · have hv0 : (ver = 0#u8) = True := by rw [u8_eq_zero]; simp; omega
        simp only [lift, bind_ok, hv0, ↓reduceIte, F.b, F.a, F.c, u8_eq_zero, F.all, F.all0]
        simp
      · have hv0 : (ver = 0#u8) = False := by rw [u8_eq_zero]; simp; omega
        simp only [lift, bind_ok, hv0, ↓reduceIte, F.b, F.a, F.c, u8_eq_zero, F.all, F.all0]
        simp
    · simp only [RelOf]
      intro ctx o
      simp [MptcpSpec.decodeCapable]
  | cons fl body =>
    simp only [List.length_cons] at hL h40
    replace hL : L.val = body.length + 4 := by omega
    simp only [List.headD_cons]
    rcases (show fl.val / 64 % 2 = 0 ∨ fl.val / 64 % 2 = 1 by omega) with hB | hB
    · by_cases hv0 : ver.val = 0
      · by_cases halg : fl.val % 64 = 0
        · exact cap_alg0 h hB (by simp [hv0, halg])
        · by_cases h12 : body.length = 8
          · exact cap_v0_12 h hL h12 hv0 hB halg
          · by_cases h20 : body.length = 16
            · exact cap_v0_20 h hL h20 hv0 hB halg
            · exact cap_v0_bad h hL hv0 hB halg (by omega) (by omega)
      · by_cases halg : fl.val % 32 = 0
        · exact cap_alg0 h hB (by simp [hv0, halg])
        · by_cases hv1 : ver.val = 1
          · by_cases h4 : body.length = 0
            · exact cap_v1_4 h hL h4 hv1 hB halg
            · by_cases h12 : body.length = 8
              · exact cap_v1_12 h hL h12 hv1 hB halg
              · by_cases h20 : body.length = 16
                · exact cap_v1_20 h hL h20 hv1 hB halg
                · by_cases h22 : body.length = 18
                  · exact cap_v1_22 h hL h22 hv1 hB halg
                  · by_cases h24 : body.length = 20
                    · exact cap_v1_24 h hL h24 hv1 hB halg
                    · exact cap_v1_bad h hL hv1 hB halg (by omega) (by omega) (by omega)
                        (by omega) (by omega)
          · by_cases h4 : body.length = 0
            · exact cap_vn_4 h hL h4 (by omega) hB halg
            · exact cap_vn_bad h hL (by omega) hB halg (by omega)
    · exact cap_B h hB

/-! ## The subtype octet and the flags octet -/

theorem shr4 (x : U8) : x >>> 4#i32 = ok ⟨x.bv.ushiftRight 4⟩ := by
  show UScalar.shiftRight_IScalar x 4#i32 = _
  rfl

theorem shr4_val (x : U8) : (⟨x.bv.ushiftRight 4⟩ : U8).val = x.val / 16 := by
  show (x.bv >>> 4).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem low_eq (x : U8) : ((x &&& mptcp.LOW_FLAG) != 0#u8) = (x.val % 16 % 2 == 1) := by
  rw [u8_bit_and x _ 0 (by simp [mptcp.LOW_FLAG]) (by decide)]
  have : x.val % 16 % 2 = x.val % 2 := Nat.mod_mod_of_dvd _ (by decide)
  simp [this]

theorem nibble_val (x : U8) : (x &&& 15#u8).val = x.val % 16 :=
  u8_and_mod x _ 4 (by rfl)

theorem index2 {buf : Std.Array U8 40#usize} {k len b2 : U8} {rest : List U8}
    (h : Holds buf (k :: len :: b2 :: rest)) : Std.Array.index_usize buf 2#usize = ok b2 := by
  rw [at_holds h 2#usize (by simp)]
  rfl

theorem index3 {buf : Std.Array U8 40#usize} {k len b2 : U8} {rest : List U8}
    (h : Holds buf (k :: len :: b2 :: rest)) (h40 : rest.length + 3 ≤ 40) :
    Std.Array.index_usize buf 3#usize = ok (rest.headD 0#u8) := by
  rw [arr_index buf 3#usize (by decide), h]
  cases rest with
  | nil => simp
  | cons a l => simp

/-- The spec's decoder past Kind and Length, by subtype. -/
theorem spec_frame (ctx : MptcpSpec.SegFlags) {k len b2 : U8} {rest : List U8} (hk : k.val = 30)
    (hlen : len.val = rest.length + 3) (h40 : rest.length + 3 ≤ 40) (st : Nat)
    (hst : b2.val / 16 = st) :
    MptcpSpec.decode ctx (wire (k :: len :: b2 :: rest)) =
      if st = 0 then MptcpSpec.decodeCapable ctx (b2.val % 16) (wire rest)
      else if st = 1 then MptcpSpec.decodeJoin ctx (b2.val % 16) (wire rest)
      else if st = 2 then MptcpSpec.decodeDss (wire rest)
      else if st = 3 then MptcpSpec.decodeAddAddr (b2.val % 16) (wire rest)
      else if st = 4 then
        (if (wire rest).length ≥ 1 then .ok (.removeAddr (wire rest)) else .error .removeAddrBadLength)
      else if st = 5 then
        (if (wire rest).length = 0 then .ok (.prio (b2.val % 16 % 2 == 1)) else .error .prioBadLength)
      else if st = 6 then
        (match wire rest with
          | _ :: dsn => if dsn.length = 8 then .ok (.fail (MptcpSpec.u64 dsn)) else .error .failBadLength
          | [] => .error .failBadLength)
      else if st = 7 then
        (match wire rest with
          | _ :: key =>
            if key.length = 8 then .ok (.fastClose (MptcpSpec.u64 key)) else .error .fastCloseBadLength
          | [] => .error .fastCloseBadLength)
      else if st = 8 then
        (match wire rest with
          | [r] => .ok (.tcpRst (b2.val % 16 % 2 == 1) (MptcpSpec.TcpRstReason.ofCode r))
          | _ => .error .tcpRstBadLength)
      else if st = 15 then .ok (.experimental (b2.val % 16) (wire rest))
      else .error (.unassignedSubtype st) := by
  subst hst
  simp only [wire, List.map_cons, MptcpSpec.decode]
  have e1 : (UInt8.ofBitVec k.bv).toNat = 30 := hk
  have e2 : (UInt8.ofBitVec len.bv).toNat = rest.length + 3 := hlen
  have e3 : (UInt8.ofBitVec b2.bv).toNat = b2.val := rfl
  simp only [e1, e2, e3, List.length_cons, List.length_map, MptcpSpec.mptcpKind, MptcpSpec.stCapable,
    MptcpSpec.stJoin, MptcpSpec.stDss, MptcpSpec.stAddAddr, MptcpSpec.stRemoveAddr,
    MptcpSpec.stPrio, MptcpSpec.stFail, MptcpSpec.stFastClose, MptcpSpec.stTcpRst,
    MptcpSpec.stExperimental]
  simp only [show rest.length + 1 + 1 + 1 = rest.length + 3 by omega, ne_eq, not_true_eq_false,
    ↓reduceIte, show ¬ (rest.length + 3 > 40) by omega]
  rfl

theorem decode_rel {buf : Std.Array U8 40#usize} {k len b2 : U8} {rest : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: rest)) (hk : k.val = 30) (hL : L.val = rest.length + 3)
    (hlen : len.val = rest.length + 3) (h40 : rest.length + 3 ≤ 40) :
    ∃ r, mptcp.decode buf L = ok r ∧ Rel (k :: len :: b2 :: rest) r := by
  have hfr := fun ctx st (hst : b2.val / 16 = st) => spec_frame (b2 := b2) ctx hk hlen h40 st hst
  unfold mptcp.decode
  simp only [index2 h, index3 h h40, bind_ok, lift, shr4, low_eq]
  generalize hi1 : (⟨b2.bv.ushiftRight 4⟩ : U8) = i1
  have hst : i1.val = b2.val / 16 := by rw [← hi1, shr4_val]
  split
  · -- MP_CAPABLE
    have hs : b2.val / 16 = 0 := by simp at hst; omega
    obtain ⟨r, hr, hrel⟩ := capable_rel h hL h40 (b2 &&& 15#u8) (nibble_val b2)
    rw [hr]
    cases r with
    | Ok c =>
      refine ⟨_, by simp only [bind_ok] <;> rfl, ?_⟩
      intro ctx o
      rw [hfr ctx 0 hs]
      exact hrel ctx o
    | Err e =>
      refine ⟨_, by simp only [bind_ok] <;> rfl, ?_⟩
      intro ctx o
      rw [hfr ctx 0 hs]
      exact hrel ctx o
  · -- MP_JOIN
    have hs : b2.val / 16 = 1 := by simp at hst; omega
    obtain ⟨r, hr, hrel⟩ := join_rel h hL h40
    rw [hr]
    cases r with
    | Ok c =>
      refine ⟨_, by simp only [bind_ok] <;> rfl, ?_⟩
      intro ctx o
      rw [hfr ctx 1 hs]
      exact hrel ctx o
    | Err e =>
      refine ⟨_, by simp only [bind_ok] <;> rfl, ?_⟩
      intro ctx o
      rw [hfr ctx 1 hs]
      exact hrel ctx o
  · -- DSS
    have hs : b2.val / 16 = 2 := by simp at hst; omega
    obtain ⟨r, hr, hrel⟩ := dss_rel h hL h40
    rw [hr]
    cases r with
    | Ok c =>
      refine ⟨_, by simp only [bind_ok] <;> rfl, ?_⟩
      intro ctx o
      rw [hfr ctx 2 hs]
      exact hrel ctx o
    | Err e =>
      refine ⟨_, by simp only [bind_ok] <;> rfl, ?_⟩
      intro ctx o
      rw [hfr ctx 2 hs]
      exact hrel ctx o
  · -- ADD_ADDR
    have hs : b2.val / 16 = 3 := by simp at hst; omega
    obtain ⟨r, hr, hrel⟩ := add_addr_rel h hL h40
    rw [hr]
    cases r with
    | Ok c =>
      refine ⟨_, by simp only [bind_ok] <;> rfl, ?_⟩
      intro ctx o
      rw [hfr ctx 3 hs]
      exact hrel ctx o
    | Err e =>
      refine ⟨_, by simp only [bind_ok] <;> rfl, ?_⟩
      intro ctx o
      rw [hfr ctx 3 hs]
      exact hrel ctx o
  · -- REMOVE_ADDR
    have hs : b2.val / 16 = 4 := by simp at hst; omega
    by_cases h0 : rest.length = 0
    · refine ⟨.Err .Length, by simp [show L.val < 4 by omega], ?_⟩
      intro ctx o
      rw [hfr ctx 4 hs]
      simp [h0]
    · refine ⟨_, by simp [show ¬ L.val < 4 by omega] <;> rfl, ?_⟩
      intro ctx o
      rw [hfr ctx 4 hs]
      simp [show 1 ≤ rest.length by omega, Fits, abs, spanned, core.convert.num.FromUsizeU8.from_val_eq, hL,
        List.take_of_length_le]
      exact ⟨fun e => e.symm, fun e => e.symm⟩
  · -- MP_PRIO
    have hs : b2.val / 16 = 5 := by simp at hst; omega
    by_cases h0 : rest.length = 0
    · refine ⟨_, by simp [show L.val = 3 by omega] <;> rfl, ?_⟩
      intro ctx o
      rw [hfr ctx 5 hs]
      simp [h0, Fits, abs]
      exact ⟨fun e => e.symm, fun e => e.symm⟩
    · refine ⟨.Err .Length, by simp [show L.val ≠ 3 by omega], ?_⟩
      intro ctx o
      rw [hfr ctx 5 hs]
      simp [h0]
  · -- MP_FAIL
    have hs : b2.val / 16 = 6 := by simp at hst; omega
    by_cases h9 : rest.length = 9
    · obtain ⟨r0, dsn, rfl, hd⟩ := cons_of_length (show rest.length = 8 + 1 by omega)
      refine ⟨_, by simp [show L.val = 12 by omega, be_eq] <;> rfl, ?_⟩
      intro ctx o
      rw [hfr ctx 6 hs]
      simp [hd, Fits, abs, window h, List.take_of_length_le]
      try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u64, beNat_wire, and_self,
        and_true, true_and]
      exact ⟨fun e => e.symm, fun e => e.symm⟩
    · refine ⟨.Err .Length, by simp [show L.val ≠ 12 by omega], ?_⟩
      intro ctx o
      rw [hfr ctx 6 hs]
      cases rest with
      | nil => simp
      | cons a l =>
        have hl8 : l.length ≠ 8 := by simp at h9; omega
        simp [wire, hl8]
  · -- MP_FASTCLOSE
    have hs : b2.val / 16 = 7 := by simp at hst; omega
    by_cases h9 : rest.length = 9
    · obtain ⟨r0, key, rfl, hd⟩ := cons_of_length (show rest.length = 8 + 1 by omega)
      refine ⟨_, by simp [show L.val = 12 by omega, be_eq] <;> rfl, ?_⟩
      intro ctx o
      rw [hfr ctx 7 hs]
      simp [hd, Fits, abs, window h, List.take_of_length_le]
      try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u64, beNat_wire, and_self,
        and_true, true_and]
      exact ⟨fun e => e.symm, fun e => e.symm⟩
    · refine ⟨.Err .Length, by simp [show L.val ≠ 12 by omega], ?_⟩
      intro ctx o
      rw [hfr ctx 7 hs]
      cases rest with
      | nil => simp
      | cons a l =>
        have hl8 : l.length ≠ 8 := by simp at h9; omega
        simp [wire, hl8]
  · -- MP_TCPRST
    have hs : b2.val / 16 = 8 := by simp at hst; omega
    by_cases h1 : rest.length = 1
    · obtain ⟨r0, tl, rfl, hd⟩ := cons_of_length (show rest.length = 0 + 1 by omega)
      have : tl = [] := List.eq_nil_of_length_eq_zero hd
      subst this
      refine ⟨_, by simp [show L.val = 4 by omega] <;> rfl, ?_⟩
      intro ctx o
      rw [hfr ctx 8 hs]
      simp [Fits, abs]
      exact ⟨fun e => e.symm, fun e => e.symm⟩
    · refine ⟨.Err .Length, by simp [show L.val ≠ 4 by omega], ?_⟩
      intro ctx o
      rw [hfr ctx 8 hs]
      match rest, h1 with
      | [], _ => simp
      | [_], h1 => simp at h1
      | _ :: _ :: _, _ => simp
  · -- MP_EXPERIMENTAL
    have hs : b2.val / 16 = 15 := by simp at hst; omega
    refine ⟨_, by simp <;> rfl, ?_⟩
    intro ctx o
    rw [hfr ctx 15 hs]
    have hn : b2.val &&& 15 = b2.val % 16 := Nat.and_two_pow_sub_one_eq_mod b2.val 4
    simp [Fits, abs, spanned, nibble_val, core.convert.num.FromUsizeU8.from_val_eq, hL,
      List.take_of_length_le, hn]
    exact ⟨fun e => e.symm, fun e => e.symm⟩
  · -- unassigned
    rename_i n0 n1 n2 n3 n4 n5 n6 n7 n8 n15
    have hs := hst
    have m0 := lit_ne n0 (by decide)
    have m1 := lit_ne n1 (by decide)
    have m2 := lit_ne n2 (by decide)
    have m3 := lit_ne n3 (by decide)
    have m4 := lit_ne n4 (by decide)
    have m5 := lit_ne n5 (by decide)
    have m6 := lit_ne n6 (by decide)
    have m7 := lit_ne n7 (by decide)
    have m8 := lit_ne n8 (by decide)
    have m15 := lit_ne n15 (by decide)
    refine ⟨.Err .Subtype, rfl, ?_⟩
    intro ctx o
    rw [hfr ctx (b2.val / 16) rfl]
    simp only [show b2.val / 16 ≠ 0 by omega, show b2.val / 16 ≠ 1 by omega,
      show b2.val / 16 ≠ 2 by omega, show b2.val / 16 ≠ 3 by omega, show b2.val / 16 ≠ 4 by omega,
      show b2.val / 16 ≠ 5 by omega, show b2.val / 16 ≠ 6 by omega, show b2.val / 16 ≠ 7 by omega,
      show b2.val / 16 ≠ 8 by omega, show b2.val / 16 ≠ 15 by omega, ↓reduceIte]
    simp

end MptcpOptionDecode
