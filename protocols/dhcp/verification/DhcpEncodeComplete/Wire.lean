import DhcpEncodeWitness

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpArea DhcpSpecFacts DhcpRead DhcpDecode DhcpOptionKind

namespace DhcpEncode

/-! ## Completeness of `encode_message` and `Dhcp.EncoderCorrect`

Combines `write_fixed_spec`, `validate_options_complete`, `emit_direct_spec`,
`dp_witness_of_areas`, `pack_overload_complete`, and `emit_allocated_spec` to prove:

1. `encode_message_complete`: if `out.val.length = 65507`, the inputs satisfy
   `FixedInputsOk` and `OptionsValid`, and some conforming payload `b` encodes
   `targetMessage fixed sname file options values`, then `dhcp.encode_message`
   returns `ok (.Ok len, out')`.
2. `translatedEncoder : Dhcp.Message → Option Dhcp.Bytes`: the canonical encoder
   built from `dhcp.encode_message` on a 65507-byte output buffer.
3. `encoder_correct : Dhcp.EncoderCorrect translatedEncoder`. -/

private theorem bind_ok₂ {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  rw [bind_ok]; rfl

private theorem bind_ok₃ {α β γ δ : Type} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ) :
    (do let (x, y, z) ← ok (a, b, c); f x y z) = f a b c := by
  rw [bind_ok]; rfl

private theorem sum_len_add2 (l : List (UInt8 × Dhcp.Bytes)) :
    (l.map (fun p => p.2.length + 2)).sum = (l.map (fun p => p.2.length)).sum + l.length * 2 := by
  induction l with
  | nil => simp
  | cons p rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

private theorem arith_hfit {c1 tc base : Nat} (h1 : tc = base + 3) (h2 : 65266 < tc)
    (h3 : c1 + (tc - 65266) ≤ base) : 243 + c1 ≤ 65507 - 1 := by omega


namespace DhcpEncodeCompleteInternal
def ovByteVal : dhcp.Overload → UInt8
  | .None => 0 | .File => 1 | .Sname => 2 | .Both => 3


end DhcpEncodeCompleteInternal
open DhcpEncodeCompleteInternal

namespace DhcpEncodeCompleteInternal
theorem ovByteVal_eq (o : dhcp.Overload) :
    [ovByteVal o] = [match o with | .None => 0 | .File => 1 | .Sname => 2 | .Both => 3] := by
  cases o <;> rfl


end DhcpEncodeCompleteInternal

namespace DhcpEncodeCompleteInternal
theorem overloadOf_some_byte (os : List (UInt8 × Dhcp.Bytes)) (ov : dhcp.Overload)
    (hne : ov ≠ .None) (hov_os : Dhcp.overloadOf os = .ok (ovOf ov)) :
    Dhcp.collect os 52 = some [ovByteVal ov] := by
  unfold Dhcp.overloadOf at hov_os
  cases h52o : Dhcp.collect os 52 with
  | none =>
    rw [h52o] at hov_os; dsimp only at hov_os; injection hov_os with hov_os
    cases ov <;> simp [ovOf] at hov_os hne
  | some v =>
    rw [h52o] at hov_os; dsimp only at hov_os
    cases hd : Dhcp.Kind.overload.decode v with
    | none => rw [hd] at hov_os; cases hov_os
    | some val =>
      cases val with
      | overload o =>
        rw [hd] at hov_os; dsimp only at hov_os; injection hov_os with hov_os
        unfold Dhcp.Kind.decode Dhcp.Kind.lengthOk at hd
        cases v with
        | nil => simp at hd
        | cons x xs =>
          cases xs with
          | cons _ _ => simp at hd
          | nil =>
            simp only [List.length_cons, List.length_nil, Nat.reduceAdd, beq_self_eq_true,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte, Dhcp.byteAt, List.getD, List.getElem?_cons_zero,
              Option.getD_some] at hd
            cases ov with
            | None => exact absurd rfl hne
            | File =>
              simp [ovOf] at hov_os; subst hov_os
              have hx : x = 1 := by
                by_cases h1 : x.toNat = 1
                · exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using h1))
                · by_cases h2 : x.toNat = 2
                  · simp [h2] at hd
                  · by_cases h3 : x.toNat = 3
                    · simp [h3] at hd
                    · simp at hd
              subst hx; rfl
            | Sname =>
              simp [ovOf] at hov_os; subst hov_os
              have hx : x = 2 := by
                by_cases h1 : x.toNat = 1
                · simp [h1] at hd
                · by_cases h2 : x.toNat = 2
                  · exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using h2))
                  · by_cases h3 : x.toNat = 3
                    · simp [h3] at hd
                    · simp at hd
              subst hx; rfl
            | Both =>
              simp [ovOf] at hov_os; subst hov_os
              have hx : x = 3 := by
                by_cases h1 : x.toNat = 1
                · simp [h1] at hd
                · by_cases h2 : x.toNat = 2
                  · simp [h2] at hd
                  · by_cases h3 : x.toNat = 3
                    · exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using h3))
                    · simp at hd
              subst hx; rfl
      | _ => rw [hd] at hov_os; cases hov_os


end DhcpEncodeCompleteInternal
private theorem takeWhile_ne0_lt (raw : Dhcp.Bytes) (h0 : (0 : UInt8) ∈ raw) :
    (raw.takeWhile (· != 0)).length < raw.length ∧ (0 : UInt8) ∉ raw.takeWhile (· != 0) := by
  induction raw with
  | nil => cases h0
  | cons x xs ih =>
    by_cases hx : x = 0
    · subst hx; simp [List.takeWhile]
    · have hne : (x != (0 : UInt8)) = true := bne_iff_ne.mpr hx
      have h0' : (0 : UInt8) ∈ xs := by
        rcases List.mem_cons.mp h0 with rfl | h'
        · exact absurd rfl hx
        · exact h'
      have ⟨hlen, hnot⟩ := ih h0'
      simp only [List.takeWhile, hne, List.length_cons, List.mem_cons, not_or]
      exact ⟨by omega, fun h => hx h.symm, hnot⟩

/-! ### Extracting wire-level facts from `Dhcp.Conforms b m` -/

/-- Deconstructs a conforming payload `b` for `m` into its three scanned option areas
and all wire-level invariants required for encoder completeness. -/
theorem conforms_extract (b : Dhcp.Bytes) (m : Dhcp.Message) (hconf : Dhcp.Conforms b m) :
    ∃ ov os fs ss,
      240 ≤ b.length ∧ b.length ≤ 65507 ∧
      m.hlen.toNat ≤ 16 ∧
      m.reservedFlags.toNat < 32768 ∧
      m.chaddr.length = 16 ∧
      (∀ p ∈ os, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.2.length ≤ 255) ∧
      (∀ p ∈ fs, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.1 ≠ 52 ∧ p.2.length ≤ 255) ∧
      (∀ p ∈ ss, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.1 ≠ 52 ∧ p.2.length ≤ 255) ∧
      (os.map (fun p => p.2.length + 2)).sum + 1 ≤ b.length - 240 ∧
      (if Dhcp.usesFile ov then (fs.map (fun p => p.2.length + 2)).sum ≤ 127 else fs = []) ∧
      (if Dhcp.usesSname ov then (ss.map (fun p => p.2.length + 2)).sum ≤ 63 else ss = []) ∧
      Dhcp.overloadOf os = .ok ov ∧
      (Dhcp.usesFile ov = true → m.file = .options) ∧
      (Dhcp.usesFile ov = false → ∃ t, m.file = .text t ∧ t.length ≤ 127 ∧ 0 ∉ t) ∧
      (Dhcp.usesSname ov = true → m.sname = .options) ∧
      (Dhcp.usesSname ov = false → ∃ t, m.sname = .text t ∧ t.length ≤ 63 ∧ 0 ∉ t) ∧
      m.opts = Dhcp.collect (os ++ fs ++ ss) ∧
      (∃ t : Dhcp.MessageType,
        (∃ v, m.opts 53 = some v ∧ Dhcp.Kind.messageType.decode v = some (.messageType t)) ∧
        (m.op == .bootRequest) = t.fromClient) ∧
      (∀ c : UInt8, c ∈ Dhcp.allCodes → ∀ v k, m.opts c = some v → Dhcp.kindOf c = some k →
        (k.decode v).isSome) ∧
      Dhcp.crossDeviations (os ++ fs ++ ss) = [] := by
  obtain ⟨rd, hdec, hmsg, hdev⟩ := hconf
  by_cases h1 : b.length < Dhcp.optionsOffset + 4
  · rw [decode_tooShort b h1] at hdec; cases hdec
  by_cases h2 : 65507 < b.length
  · rw [decode_tooLong b h1 h2] at hdec; cases hdec
  by_cases hop : OpOk b
  swap
  · rw [decode_badOp b h1 h2 hop] at hdec; cases hdec
  by_cases hh : 16 < (Dhcp.byteAt b 2).toNat
  · rw [decode_badHlen b h1 h2 hop hh] at hdec; cases hdec
  by_cases hc : Dhcp.slice b Dhcp.optionsOffset 4 = Dhcp.cookie
  swap
  · rw [decode_badCookie b h1 h2 hop hh hc] at hdec; cases hdec
  have hf : FixedOk b := ⟨h1, h2, hop, hh, hc⟩
  by_cases hst : (Dhcp.scan (b.drop (Dhcp.optionsOffset + 4))).stop = .overrun
  · rw [decode_optionsOverrun b hf hst] at hdec; cases hdec
  cases hov : Dhcp.overloadOf (Dhcp.scan (b.drop (Dhcp.optionsOffset + 4))).insts with
  | error e => rw [decode_badOverload b hf hst ⟨e, hov⟩] at hdec; cases hdec
  | ok ov =>
    have hoo : OptionsOk b ov := ⟨hst, hov⟩
    have hf_ok : Dhcp.usesFile ov = true → (Dhcp.scan (Dhcp.slice b Dhcp.fileOffset 128)).stop ≠ .overrun := by
      intro hu hfo
      have he : Dhcp.scanOverloaded .file .fileOverrun (Dhcp.slice b Dhcp.fileOffset 128) = .error .fileOverrun := by
        simp [Dhcp.scanOverloaded, hfo]
      rw [decode_fileOverrun b hf ov hoo _ hu he] at hdec; cases hdec
    obtain ⟨fs_rec, hfs⟩ := fileIs_of b ov hf_ok
    have hs_ok : Dhcp.usesSname ov = true → (Dhcp.scan (Dhcp.slice b Dhcp.snameOffset 64)).stop ≠ .overrun := by
      intro hu hso
      have he : Dhcp.scanOverloaded .sname .snameOverrun (Dhcp.slice b Dhcp.snameOffset 64) = .error .snameOverrun := by
        simp [Dhcp.scanOverloaded, hso]
      rw [decode_snameOverrun b hf ov hoo fs_rec hfs _ hu he] at hdec; cases hdec
    obtain ⟨ss_rec, hss⟩ := snameIs_of b ov hs_ok
    have ha : AreasOk b ov fs_rec ss_rec := ⟨hoo, hfs, hss⟩
    cases h52 : (fs_rec.insts ++ ss_rec.insts).any (fun p => p.1 == 52) with
    | true => rw [decode_outside b hf ov fs_rec ss_rec ha h52] at hdec; cases hdec
    | false =>
      cases h53 : Dhcp.collect (instsOf b fs_rec ss_rec) 53 with
      | none => rw [decode_noType b hf ov fs_rec ss_rec ha h52 h53] at hdec; cases hdec
      | some v53 =>
        by_cases hmt : ∃ t, Dhcp.Kind.messageType.decode v53 = some (.messageType t)
        swap
        · push Not at hmt; rw [decode_badType b hf ov fs_rec ss_rec ha h52 v53 h53 hmt] at hdec; cases hdec
        obtain ⟨t, ht⟩ := hmt
        -- Unfold Dhcp.decode to equate rd explicitly
        set osScan := Dhcp.scan (b.drop (Dhcp.optionsOffset + 4))
        have hlen240 : 240 ≤ b.length := by simp [Dhcp.optionsOffset] at h1; omega
        have hlen65 : b.length ≤ 65507 := by omega
        -- Extract fields from hdec
        have hdec_body :
            ∃ optDevs,
              (match osScan.stop with
                | .ended _ => optDevs = []
                | .unterminated => optDevs = [.unterminated .options]
                | .overrun => False) ∧
              rd.msg.op = (if (Dhcp.byteAt b 0).toNat = 1 then .bootRequest else .bootReply) ∧
              rd.msg.hlen = Dhcp.byteAt b 2 ∧
              rd.msg.reservedFlags = UInt16.ofNat (((Dhcp.byteAt b 10).toNat % 128) * 256 + (Dhcp.byteAt b 11).toNat) ∧
              rd.msg.chaddr = Dhcp.slice b 28 16 ∧
              rd.msg.file = (if Dhcp.usesFile ov then .options else (Dhcp.textField .file (Dhcp.slice b Dhcp.fileOffset 128)).1) ∧
              rd.msg.sname = (if Dhcp.usesSname ov then .options else (Dhcp.textField .sname (Dhcp.slice b Dhcp.snameOffset 64)).1) ∧
              rd.msg.opts = Dhcp.collect (osScan.insts ++ fs_rec.insts ++ ss_rec.insts) ∧
              rd.deviations =
                (if ((if (Dhcp.byteAt b 0).toNat = 1 then Dhcp.Op.bootRequest else .bootReply) == .bootRequest) == t.fromClient then [] else [.opMismatch]) ++
                optDevs ++ fs_rec.devs ++ ss_rec.devs ++
                (if Dhcp.usesSname ov then [] else (Dhcp.textField .sname (Dhcp.slice b Dhcp.snameOffset 64)).2) ++
                (if Dhcp.usesFile ov then [] else (Dhcp.textField .file (Dhcp.slice b Dhcp.fileOffset 128)).2) ++
                Dhcp.optionDeviations (osScan.insts ++ fs_rec.insts ++ ss_rec.insts) ++
                Dhcp.crossDeviations (osScan.insts ++ fs_rec.insts ++ ss_rec.insts) := by
          unfold Dhcp.decode at hdec
          simp only [hf.long, hf.short, ↓reduceIte] at hdec
          unfold FileIs at hfs; unfold SnameIs at hss; unfold instsOf at h53
          by_cases hfu : Dhcp.usesFile ov = true <;> simp only [hfu, ↓reduceIte] at hfs <;>
          by_cases hsu : Dhcp.usesSname ov = true <;> simp only [hsu, ↓reduceIte] at hss <;>
          (try rw [hfs] at h52 h53 ⊢) <;> (try rw [hss] at h52 h53 ⊢) <;>
          rcases hf.op with hop | hop <;>
            simp only [hop, hf.hlen, hf.cookie, ne_eq, not_true_eq_false, ↓reduceIte, pure_bind] at hdec <;>
            cases hst' : osScan.stop with
            | overrun => exact absurd hst' hst
            | unterminated =>
              simp only [osScan] at hst' hov
              simp only [hst', hov, hfu, hsu, ok_bind, hfs, hss, h52, h53, ht] at hdec
              injection hdec with hdec; subst hdec
              exact ⟨[.unterminated .options], rfl, by simp [hop], rfl, rfl, rfl, by simp [hfu], by simp [hsu], rfl, by simp [hop, hfu, hsu, osScan]⟩
            | ended rest =>
              simp only [osScan] at hst' hov
              simp only [hst', hov, hfu, hsu, ok_bind, hfs, hss, h52, h53, ht] at hdec
              injection hdec with hdec; subst hdec
              exact ⟨[], rfl, by simp [hop], rfl, rfl, rfl, by simp [hfu], by simp [hsu], rfl, by simp [hop, hfu, hsu, osScan]⟩
        obtain ⟨optDevs, hoptDevs, hop_eq, hhlen_eq, hres_eq, hch_eq, hfile_eq, hsname_eq, hopts_eq, hdev_eq⟩ := hdec_body
        rw [hdev] at hdev_eq
        -- Split empty list of appends!
        have happ : ∀ {α : Type} {a b : List α}, a ++ b = [] → a = [] ∧ b = [] := by
          intro _ a b h; exact List.append_eq_nil_iff.mp h
        obtain ⟨hdev1, hcross_nil⟩ := happ hdev_eq.symm
        obtain ⟨hdev2, hoptdev_nil⟩ := happ hdev1
        obtain ⟨hdev3, hfiledev_nil⟩ := happ hdev2
        obtain ⟨hdev4, hsnamedev_nil⟩ := happ hdev3
        obtain ⟨hdev5, hssdev_nil⟩ := happ hdev4
        obtain ⟨hdev6, hfsdev_nil⟩ := happ hdev5
        obtain ⟨hopdev_nil, hoptDevs_nil⟩ := happ hdev6
        -- osScan.stop must be .ended
        have hos_ended : ∃ rest, osScan.stop = .ended rest := by
          cases hst' : osScan.stop with
          | overrun => exact absurd hst' hst
          | unterminated => rw [hst'] at hoptDevs; rw [hoptDevs_nil] at hoptDevs; cases hoptDevs
          | ended rest => exact ⟨rest, rfl⟩
        have hos_cost : (osScan.insts.map (fun p => p.2.length + 2)).sum + 1 ≤ b.length - 240 := by
          have hsc := scan_cost_le (b.drop (Dhcp.optionsOffset + 4))
          obtain ⟨rest, hrest⟩ := hos_ended
          simp only [osScan] at hrest
          rw [hrest, List.length_drop] at hsc
          have hsum := sum_len_add2 osScan.insts
          dsimp only [osScan] at hsum ⊢
          simp only [Dhcp.optionsOffset] at hsc hsum ⊢
          omega
        -- fs and ss bounds + no code 52
        have hno52 : ∀ p ∈ fs_rec.insts ++ ss_rec.insts, p.1 ≠ 52 := by
          intro p hp heq
          have : (fs_rec.insts ++ ss_rec.insts).any (fun p => p.1 == 52) = true :=
            List.any_eq_true.mpr ⟨p, hp, by simp [heq]⟩
          rw [h52] at this; cases this
        have hfs_props : (∀ p ∈ fs_rec.insts, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.1 ≠ 52 ∧ p.2.length ≤ 255) ∧
            (if Dhcp.usesFile ov then (fs_rec.insts.map (fun p => p.2.length + 2)).sum ≤ 127 else fs_rec.insts = []) := by
          unfold FileIs at hfs
          by_cases hfu : Dhcp.usesFile ov = true
          · simp only [hfu, ↓reduceIte] at hfs ⊢
            unfold Dhcp.scanOverloaded at hfs
            cases hstf : (Dhcp.scan (Dhcp.slice b Dhcp.fileOffset 128)).stop with
            | overrun => simp [hstf] at hfs
            | unterminated =>
              simp only [hstf, Except.ok.injEq] at hfs
              rw [← hfs] at hfsdev_nil; simp at hfsdev_nil
            | ended rest =>
              simp only [hstf, Except.ok.injEq] at hfs
              have hsc := scan_cost_le (Dhcp.slice b Dhcp.fileOffset 128)
              rw [hstf] at hsc; dsimp only at hsc
              have hlen128 : (Dhcp.slice b Dhcp.fileOffset 128).length = 128 := by
                simp [Dhcp.slice, Dhcp.fileOffset]; omega
              rw [← hfs]; dsimp only
              refine ⟨fun p hp => ?_, by omega⟩
              have h1 := scan_inst_codes (Dhcp.slice b Dhcp.fileOffset 128) p hp
              have h2 := hno52 p (List.mem_append_left _ (hfs ▸ hp))
              exact ⟨h1.1, h1.2.1, h2, h1.2.2⟩
          · simp only [hfu] at hfs
            rw [hfs]; simp [hfu]
        have hss_props : (∀ p ∈ ss_rec.insts, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.1 ≠ 52 ∧ p.2.length ≤ 255) ∧
            (if Dhcp.usesSname ov then (ss_rec.insts.map (fun p => p.2.length + 2)).sum ≤ 63 else ss_rec.insts = []) := by
          unfold SnameIs at hss
          by_cases hsu : Dhcp.usesSname ov = true
          · simp only [hsu, ↓reduceIte] at hss ⊢
            unfold Dhcp.scanOverloaded at hss
            cases hsts : (Dhcp.scan (Dhcp.slice b Dhcp.snameOffset 64)).stop with
            | overrun => simp [hsts] at hss
            | unterminated =>
              simp only [hsts, Except.ok.injEq] at hss
              rw [← hss] at hssdev_nil; simp at hssdev_nil
            | ended rest =>
              simp only [hsts, Except.ok.injEq] at hss
              have hsc := scan_cost_le (Dhcp.slice b Dhcp.snameOffset 64)
              rw [hsts] at hsc; dsimp only at hsc
              have hlen64 : (Dhcp.slice b Dhcp.snameOffset 64).length = 64 := by
                simp [Dhcp.slice, Dhcp.snameOffset]; omega
              rw [← hss]; dsimp only
              refine ⟨fun p hp => ?_, by omega⟩
              have h1 := scan_inst_codes (Dhcp.slice b Dhcp.snameOffset 64) p hp
              have h2 := hno52 p (List.mem_append_right _ (hss ▸ hp))
              exact ⟨h1.1, h1.2.1, h2, h1.2.2⟩
          · simp only [hsu] at hss
            rw [hss]; simp [hsu]
        -- Helper: textField with devs = [] implies length < raw.length ∧ 0 ∉ text
        have htext_ok : ∀ (a : Dhcp.Area) (raw : Dhcp.Bytes),
            (Dhcp.textField a raw).2 = [] →
            0 < raw.length →
            ∃ t, (Dhcp.textField a raw).1 = .text t ∧ t.length ≤ raw.length - 1 ∧ 0 ∉ t := by
          intro a raw htd hpos
          unfold Dhcp.textField at htd ⊢
          dsimp only at htd ⊢
          have hany : raw.any (· == 0) = true := by
            by_contra hn; simp [Bool.eq_false_iff.mpr hn] at htd
          obtain ⟨x, hx, hx0⟩ := List.any_eq_true.mp hany
          have hx0' : x = 0 := by simpa using hx0
          subst hx0'
          have ⟨hlt, hnot0⟩ := takeWhile_ne0_lt raw hx
          exact ⟨raw.takeWhile (· != 0), rfl, by omega, hnot0⟩
        -- Substitute m = rd.msg
        rw [← hmsg]
        refine ⟨ov, osScan.insts, fs_rec.insts, ss_rec.insts, hlen240, hlen65, ?_, ?_, ?_,
          scan_inst_codes _, hfs_props.1, hss_props.1, hos_cost, hfs_props.2, hss_props.2, hov,
          ?_, ?_, ?_, ?_, hopts_eq, ?_, ?_, hcross_nil⟩
        · rw [hhlen_eq]; omega
        · rw [hres_eq]
          have h1 : (Dhcp.byteAt b 10).toNat % 128 < 128 := Nat.mod_lt _ (by decide)
          have h2 : (Dhcp.byteAt b 11).toNat < 256 := (Dhcp.byteAt b 11).toNat_lt
          have hlt : ((Dhcp.byteAt b 10).toNat % 128) * 256 + (Dhcp.byteAt b 11).toNat < 32768 := by omega
          simp [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega : ((Dhcp.byteAt b 10).toNat % 128) * 256 + (Dhcp.byteAt b 11).toNat < 65536), hlt]
        · rw [hch_eq]; simp [Dhcp.slice]; omega
        · intro hfu; rw [hfile_eq, hfu]; rfl
        · intro hnf
          rw [hfile_eq, hnf]
          rw [hnf] at hfiledev_nil
          simp only [Bool.false_eq_true, ↓reduceIte] at hfiledev_nil ⊢
          have hlen128 : (Dhcp.slice b Dhcp.fileOffset 128).length = 128 := by
            simp [Dhcp.slice, Dhcp.fileOffset]; omega
          have ⟨t, ht1, ht2, ht3⟩ := htext_ok .file (Dhcp.slice b Dhcp.fileOffset 128) hfiledev_nil (by omega)
          exact ⟨t, ht1, by omega, ht3⟩
        · intro hsu; rw [hsname_eq, hsu]; rfl
        · intro hns
          rw [hsname_eq, hns]
          rw [hns] at hsnamedev_nil
          simp only [Bool.false_eq_true, ↓reduceIte] at hsnamedev_nil ⊢
          have hlen64 : (Dhcp.slice b Dhcp.snameOffset 64).length = 64 := by
            simp [Dhcp.slice, Dhcp.snameOffset]; omega
          have ⟨t, ht1, ht2, ht3⟩ := htext_ok .sname (Dhcp.slice b Dhcp.snameOffset 64) hsnamedev_nil (by omega)
          exact ⟨t, ht1, by omega, ht3⟩
        · refine ⟨t, ⟨v53, by rw [hopts_eq]; exact h53, ht⟩, ?_⟩
          rw [hop_eq]
          by_contra hne
          have hfalse : (((if (Dhcp.byteAt b 0).toNat = 1 then Dhcp.Op.bootRequest else .bootReply) == .bootRequest) == t.fromClient) = false :=
            beq_eq_false_iff_ne.mpr hne
          simp [hfalse] at hopdev_nil
        · intro c hc v k hv hk
          by_contra hnone
          have hf_false : (k.decode v).isSome = false := Bool.eq_false_iff.mpr hnone
          have hmem : Dhcp.Deviation.badValue c ∈ Dhcp.optionDeviations (osScan.insts ++ fs_rec.insts ++ ss_rec.insts) := by
            unfold Dhcp.optionDeviations
            rw [List.mem_filterMap]
            refine ⟨c, hc, ?_⟩
            rw [← hopts_eq, hv, hk]
            simp [hf_false]
          rw [hoptdev_nil] at hmem; cases hmem

/-! ### Completeness of `dhcp.encode_message` on a 65507-byte output buffer -/

/-- Helper: relating `baseOptCost` to `(options.val.map ...).sum` when option 52 has length 1. -/
private theorem totalCost_eq_baseOptCost_add_3 (options : Slice dhcp.OptionEntry)
    (hnodup : (options.val.map (·.code)).Nodup)
    (k : Nat) (hk : k < options.val.length)
    (hc52 : (options.val[k]'hk).code = 52#u8)
    (hlen52 : (options.val[k]'hk).len.val = 1) :
    (options.val.map (fun e => minTlvCost e.len.val)).sum =
      baseOptCost options options.val.length + 3 := by
  suffices h : ∀ m (hm : m ≤ options.val.length),
      ((options.val.take m).map (fun e => minTlvCost e.len.val)).sum =
        baseOptCost options m + if k < m then 3 else 0 by
    have hfull := h options.val.length (le_refl _)
    rw [List.take_length] at hfull
    simp only [hk, ↓reduceIte] at hfull
    exact hfull
  intro m
  induction m with
  | zero => intro _; simp [baseOptCost_zero]
  | succ m ih =>
    intro hm
    have hlt : m < options.val.length := by omega
    rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, baseOptCost_succ options m hlt, ih (by omega)]
    by_cases hkm : k = m
    · subst hkm
      have h52b : ((options.val[k]'hlt).code != 52#u8) = false := by simp [hc52]
      have hmc : minTlvCost (options.val[k]'hlt).len.val = 3 := by rw [hlen52]; rfl
      simp only [h52b, Bool.false_eq_true, ↓reduceIte, hmc, Nat.lt_irrefl, Nat.lt_succ_self, Nat.add_zero]
    · have hne52 : (options.val[m]'hlt).code ≠ 52#u8 := by
        intro heq
        have hnd := hnodup; rw [List.nodup_iff_injective_getElem] at hnd
        have := @hnd ⟨m, by simp; omega⟩ ⟨k, by simp; omega⟩ (by simpa [hc52] using heq)
        simp at this; omega
      have h52b : ((options.val[m]'hlt).code != 52#u8) = true := bne_iff_ne.mpr hne52
      simp only [h52b, ↓reduceIte]
      by_cases hkl : k < m
      · have hkl' : k < m + 1 := by omega
        simp only [hkl, hkl', ↓reduceIte]; omega
      · have hkl' : ¬ k < m + 1 := by omega
        simp only [hkl, hkl', ↓reduceIte]; omega

/-- Helper: `baseOptCost` equals `natSum` of `minTlvCost` over non-52 entries. -/
private theorem baseOptCost_eq_natSum (options : Slice dhcp.OptionEntry) :
    baseOptCost options options.val.length =
      natSum (fun j => if h : j < options.val.length then
        if (options.val[j]'h).code ≠ 52#u8 then minTlvCost (options.val[j]'h).len.val else 0 else 0)
        options.val.length := by
  suffices ∀ m (hm : m ≤ options.val.length),
      baseOptCost options m =
        natSum (fun j => if h : j < options.val.length then
          if (options.val[j]'h).code ≠ 52#u8 then minTlvCost (options.val[j]'h).len.val else 0 else 0) m from
    this options.val.length (le_refl _)
  intro m; induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have hlt : m < options.val.length := by omega
    rw [baseOptCost_succ options m hlt, natSum_succ, ih (by omega)]
    simp only [hlt, ↓reduceDIte]
    by_cases h52 : (options.val[m]'hlt).code = 52#u8
    · simp [h52]
    · have hb : ((options.val[m]'hlt).code != 52#u8) = true := bne_iff_ne.mpr h52
      simp [h52, hb]

/-- Main completeness theorem for `dhcp.encode_message`: whenever the inputs satisfy
`FixedInputsOk` and `OptionsValid`, `out.val.length = 65507`, and some conforming wire
message encodes `targetMessage fixed sname file options values`, `dhcp.encode_message`
succeeds with `ok (.Ok len, out')`. -/
theorem encode_message_complete
    (fixed : dhcp.Fixed) (sname file : Slice U8)
    (options : Slice dhcp.OptionEntry) (values out : Slice U8)
    (hout_len : out.val.length = 65507)
    (hfix : FixedInputsOk fixed sname file out)
    (hval : OptionsValid fixed options values)
    (hwit : ∃ b, Dhcp.Conforms b (targetMessage fixed sname file options values)) :
    ∃ len out', dhcp.encode_message fixed sname file options values out = ok (.Ok len, out') := by
  obtain ⟨b, hconf⟩ := hwit
  obtain ⟨ov, os, fs, ss, hb240, hb65, _, _, _, hos255, hfs255, hss255,
    hos_cost, hfs_cost, hss_cost, hov_os, hfu_m, hfn_m, hsu_m, hsn_m,
    hopts_eq, _, _, _⟩ := conforms_extract b _ hconf
  -- Show ov = ovOf fixed.overload!
  have hov_eq : ov = ovOf fixed.overload := by
    have hfu_eq : Dhcp.usesFile ov = Dhcp.usesFile (ovOf fixed.overload) := by
      cases h1 : Dhcp.usesFile ov with
      | true =>
        have hm := hfu_m h1
        dsimp only [targetMessage] at hm
        cases h2 : Dhcp.usesFile (ovOf fixed.overload) with
        | true => rfl
        | false => simp [h2] at hm
      | false =>
        obtain ⟨_, hm, _, _⟩ := hfn_m h1
        dsimp only [targetMessage] at hm
        cases h2 : Dhcp.usesFile (ovOf fixed.overload) with
        | true => simp [h2] at hm
        | false => rfl
    have hsu_eq : Dhcp.usesSname ov = Dhcp.usesSname (ovOf fixed.overload) := by
      cases h1 : Dhcp.usesSname ov with
      | true =>
        have hm := hsu_m h1
        dsimp only [targetMessage] at hm
        cases h2 : Dhcp.usesSname (ovOf fixed.overload) with
        | true => rfl
        | false => simp [h2] at hm
      | false =>
        obtain ⟨_, hm, _, _⟩ := hsn_m h1
        dsimp only [targetMessage] at hm
        cases h2 : Dhcp.usesSname (ovOf fixed.overload) with
        | true => simp [h2] at hm
        | false => rfl
    cases ov with
    | none =>
      cases hov_f : fixed.overload <;>
        simp [ovOf, Dhcp.usesFile, Dhcp.usesSname, Dhcp.Overload.usesFile, Dhcp.Overload.usesSname, hov_f] at hfu_eq hsu_eq ⊢
    | some o =>
      cases o <;> cases hov_f : fixed.overload <;>
        simp [ovOf, Dhcp.usesFile, Dhcp.usesSname, Dhcp.Overload.usesFile, Dhcp.Overload.usesSname, hov_f] at hfu_eq hsu_eq ⊢
  subst hov_eq
  -- Unfold encode_message -> encode_message_padded
  unfold dhcp.encode_message dhcp.encode_message_padded
  obtain ⟨r0, out1, hwf, hl1, hwf_post⟩ := write_fixed_spec fixed sname file out
  cases r0 with
  | Err e => exact absurd hfix hwf_post
  | Ok u =>
    rw [hwf, bind_ok₂, Library.result_branch_ok, bind_ok]
    obtain ⟨tc, hvo, htcv⟩ := validate_options_complete fixed options values hval
    rw [hvo, bind_ok, Library.result_branch_ok, bind_ok]
    have hmax65 : dhcp.MAX_MESSAGE.val = 65507 := by simp [dhcp.MAX_MESSAGE]
    have hmin240 : dhcp.MIN_MESSAGE.val = 240 := by simp [dhcp.MIN_MESSAGE]
    have hlim_not_gt : ¬ (Slice.len out1 > dhcp.MAX_MESSAGE) := by
      change ¬ (dhcp.MAX_MESSAGE.val < out1.val.length); omega
    have hlim_val : (Slice.len out1).val = 65507 := by change out1.val.length = 65507; omega
    have hnot_noroom : ((Slice.len out1 <= dhcp.MIN_MESSAGE) || (0#usize > Slice.len out1)) = false := by
      rw [Bool.eq_false_iff]; intro ht
      simp only [Bool.or_eq_true, decide_eq_true_eq] at ht
      rcases ht with h1 | h2
      · have : out1.val.length ≤ 240 := by have := h1; change out1.val.length ≤ dhcp.MIN_MESSAGE.val at this; omega
        omega
      · have : out1.val.length < 0 := h2; omega
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := Slice.len out1) (y := dhcp.MIN_MESSAGE) (by
      change dhcp.MIN_MESSAGE.val ≤ out1.val.length; omega))
    have hi1v' : i1.val = 65267 := by
      have h1 := hi1v.1; change i1.val = out1.val.length - dhcp.MIN_MESSAGE.val at h1; omega
    obtain ⟨opt_cap, hoc, hocv⟩ := Library.ok_of_spec (Usize.sub_spec (x := i1) (y := 1#usize) (by scalar_tac))
    have hocv' : opt_cap.val = 65266 := by simpa [hi1v'] using hocv.1
    dsimp only
    simp only [hlim_not_gt, ↓reduceIte, bind_ok, hnot_noroom, Bool.false_eq_true, hi1, hoc]
    by_cases hdir : tc <= opt_cap
    · -- Direct path!
      have htc_le : tc.val ≤ 65266 := by have : tc.val ≤ opt_cap.val := hdir; omega
      simp only [hdir, ↓reduceIte]
      obtain ⟨dlen, out2, hdirect, hdlenv, hl2, _, _, _, _⟩ :=
        emit_direct_spec fixed.overload options values out1 hval.bounds (by omega)
      rw [hdirect, bind_ok₂]
      have hnot_pad : ¬ (0#usize > dlen) := by change ¬ (dlen.val < 0); omega
      simp only [hnot_pad, ↓reduceIte]
      exact ⟨dlen, out2, rfl⟩
    · -- Overload path!
      have htc_gt : 65266 < tc.val := by have : ¬ tc.val ≤ opt_cap.val := hdir; omega
      simp only [hdir, ↓reduceIte, overload_file_spec, bind_ok, overload_sname_spec]
      have hroom : ¬ (opt_cap < 3#usize) := by
        intro h
        have h' := (UScalar.lt_equiv _ _).1 h
        simp at h'
        omega
      simp only [hroom, ↓reduceIte]
      set f_cap : Usize := if Dhcp.usesFile (ovOf fixed.overload) then 127#usize else 0#usize
      set s_cap : Usize := if Dhcp.usesSname (ovOf fixed.overload) then 63#usize else 0#usize
      have hfcap_ev : (if Dhcp.usesFile (ovOf fixed.overload) = true then ok 127#usize else ok 0#usize) = ok f_cap := by
        dsimp only [f_cap]; split <;> rfl
      have hscap_ev : (if Dhcp.usesSname (ovOf fixed.overload) = true then ok 63#usize else ok 0#usize) = ok s_cap := by
        dsimp only [s_cap]; split <;> rfl
      have hfcap_le : f_cap.val ≤ 127 := by dsimp only [f_cap]; split <;> simp
      have hscap_le : s_cap.val ≤ 63 := by dsimp only [s_cap]; split <;> simp
      obtain ⟨need, hneed, hneedv⟩ := Library.ok_of_spec (Usize.sub_spec (x := tc) (y := opt_cap) (by omega))
      have hneedv' : need.val = tc.val - 65266 := by
        have h1 := hneedv.1; change need.val = tc.val - opt_cap.val at h1; omega
      obtain ⟨cap_sum, hcs, hcsv⟩ := Library.ok_of_spec (Usize.add_spec (x := f_cap) (y := s_cap) (by scalar_tac))
      have hcsv' : cap_sum.val = f_cap.val + s_cap.val := by simpa using hcsv
      rw [hfcap_ev, bind_ok, hscap_ev, bind_ok, hneed, bind_ok, hcs, bind_ok]
      -- Helper: for every j < options.val.length, targetMessage.opts (ofW code) = some (entryBytes ...)
      have hmatch_all : ∀ j (hj : j < options.val.length),
          Dhcp.collect (os ++ fs ++ ss) (ofW (options.val[j]'hj).code) = some (entryBytes (options.val[j]'hj) values) := by
        intro j hj
        have hfind : options.val.find? (fun e => ofW e.code == ofW (options.val[j]'hj).code) = some (options.val[j]'hj) := by
          rw [List.find?_eq_some_iff_getElem]
          refine ⟨by simp, j, hj, rfl, fun j' hj' => ?_⟩
          simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
          intro heq
          have hce : (options.val[j']'(by omega)).code = (options.val[j]'hj).code := (ofW_eq _ _).mp heq
          have hnd := hval.nodup; rw [List.nodup_iff_injective_getElem] at hnd
          have := @hnd ⟨j', by simp; omega⟩ ⟨j, by simp; omega⟩ (by simpa using hce)
          simp at this; omega
        have h1 := congrFun hopts_eq (ofW (options.val[j]'hj).code)
        dsimp only [targetMessage] at h1
        rw [hfind, Option.map_some] at h1
        exact h1.symm
      have hentry_len : ∀ j (hj : j < options.val.length),
          (entryBytes (options.val[j]'hj) values).length = (options.val[j]'hj).len.val := by
        intro j hj
        have hbnd := hval.bounds j hj
        unfold entryBytes
        rw [List.length_map, DhcpValues.slice_length _ _ _ hbnd]; omega
      -- Deduce fixed.overload ≠ .None (if None, fs = ss = [], so tc ≤ os_cost ≤ 65266, contradiction!)
      have hfs_cap_sum : (fs.map (fun p => p.2.length + 2)).sum ≤ f_cap.val := by
        dsimp only [f_cap]
        cases hfu : Dhcp.usesFile (ovOf fixed.overload) with
        | true => simp only [hfu, ↓reduceIte] at hfs_cost ⊢; exact hfs_cost
        | false => simp only [hfu, Bool.false_eq_true, ↓reduceIte] at hfs_cost ⊢; rw [hfs_cost]; simp
      have hss_cap_sum : (ss.map (fun p => p.2.length + 2)).sum ≤ s_cap.val := by
        dsimp only [s_cap]
        cases hsu : Dhcp.usesSname (ovOf fixed.overload) with
        | true => simp only [hsu, ↓reduceIte] at hss_cost ⊢; exact hss_cost
        | false => simp only [hsu, Bool.false_eq_true, ↓reduceIte] at hss_cost ⊢; rw [hss_cost]; simp
      have hcodes_nd : (options.val.map (fun e => ofW e.code)).Nodup := by
        have hmap : options.val.map (fun e => ofW e.code) = (options.val.map (·.code)).map ofW := by
          simp [List.map_map]
        rw [hmap]
        exact hval.nodup.map (fun _ _ h => (ofW_eq _ _).mp h)
      have htc_le_areas : tc.val ≤ (os.map (fun p => p.2.length + 2)).sum + f_cap.val + s_cap.val := by
        have hall255 : ∀ p ∈ os ++ fs ++ ss, p.2.length ≤ 255 := by
          intro p hp
          rcases List.mem_append.mp hp with hp' | hps
          · rcases List.mem_append.mp hp' with hpo | hpf
            · exact (hos255 p hpo).2.2
            · exact (hfs255 p hpf).2.2.2
          · exact (hss255 p hps).2.2.2
        have hstep : (options.val.map (fun e => minTlvCost e.len.val)).sum ≤
            ((options.val.map (fun e => ofW e.code)).map (codeCost (os ++ fs ++ ss))).sum := by
          rw [List.map_map]
          have hlen_eq : options.val.length = options.val.length := rfl
          suffices ∀ l : List dhcp.OptionEntry,
              (∀ e ∈ l, ∃ v, Dhcp.collect (os ++ fs ++ ss) (ofW e.code) = some v ∧ v.length = e.len.val) →
              (l.map (fun e => minTlvCost e.len.val)).sum ≤
                (l.map (fun e => codeCost (os ++ fs ++ ss) (ofW e.code))).sum by
            apply this options.val
            intro e he
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
            exact ⟨entryBytes (options.val[j]'hj) values, hmatch_all j hj, hentry_len j hj⟩
          intro l; induction l with
          | nil => intro _; simp
          | cons e rest ih =>
            intro h
            obtain ⟨v, hv, hvl⟩ := h e List.mem_cons_self
            have h1 := minTlvCost_le_codeCost (os ++ fs ++ ss) (ofW e.code) v hall255 hv
            rw [hvl] at h1
            have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
            simp only [List.map_cons, List.sum_cons]; omega
        have htot := sum_codeCost_le_total _ hcodes_nd (os ++ fs ++ ss)
        simp only [List.map_append, List.sum_append] at htot
        omega
      have hnot_gt_cap : ¬ (need > cap_sum) := by
        change ¬ (cap_sum.val < need.val); omega
      simp only [hnot_gt_cap, ↓reduceIte]
      have hov_ne : fixed.overload ≠ .None := by
        intro hnone
        have hf0 : f_cap.val = 0 := by simp [f_cap, hnone, ovOf, Dhcp.usesFile]
        have hs0 : s_cap.val = 0 := by simp [s_cap, hnone, ovOf, Dhcp.usesSname]
        omega
      -- Option 52 is in options with length 1 (cost 3) and in os with cost ≥ 3!
      obtain ⟨k52, hk52, hc52, hentry52⟩ := hval.ov_52.2 hov_ne
      have hlen52 : (options.val[k52]'hk52).len.val = 1 := by
        have := hentry_len k52 hk52; rw [hentry52] at this; exact this.symm
      have htc_base : tc.val = baseOptCost options options.val.length + 3 := by
        rw [htcv]
        exact totalCost_eq_baseOptCost_add_3 options hval.nodup k52 hk52 hc52 hlen52
      -- Cost of non-52 items in os is ≤ 65263!
      have hos52_ge3 : 3 ≤ codeCost os 52 := by
        have hv52 : Dhcp.collect os 52 = some [match fixed.overload with | .None => 0 | .File => 1 | .Sname => 2 | .Both => 3] := by
          unfold Dhcp.overloadOf at hov_os
          cases h52o : Dhcp.collect os 52 with
          | none =>
            rw [h52o] at hov_os; dsimp only at hov_os
            injection hov_os with hov_os
            cases hov_f : fixed.overload <;> simp [ovOf, hov_f] at hov_os hov_ne
          | some v =>
            rw [h52o] at hov_os; dsimp only at hov_os
            cases hd : Dhcp.Kind.overload.decode v with
            | none => rw [hd] at hov_os; cases hov_os
            | some val =>
              cases val with
              | overload o =>
                rw [hd] at hov_os; dsimp only at hov_os
                injection hov_os with hov_os
                cases hov_f : fixed.overload <;> simp only [hov_f, ovOf, Option.some.injEq] at hov_os
                · exact absurd hov_f hov_ne
                · subst hov_os
                  unfold Dhcp.Kind.decode Dhcp.Kind.lengthOk at hd
                  cases v with
                  | nil => simp at hd
                  | cons x xs =>
                    cases xs with
                    | cons _ _ => simp at hd
                    | nil =>
                      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, beq_self_eq_true,
                        Bool.not_true, Bool.false_eq_true, ↓reduceIte, Dhcp.byteAt, List.getD, List.getElem?_cons_zero,
                        Option.getD_some] at hd
                      have hx1 : x = 1 := by
                        by_cases h1 : x.toNat = 1
                        · exact UInt8.eq_of_toBitVec_eq (by apply BitVec.eq_of_toNat_eq; simpa using h1)
                        · by_cases h2 : x.toNat = 2
                          · simp [h2] at hd
                          · by_cases h3 : x.toNat = 3
                            · simp [h3] at hd
                            · simp at hd
                      subst hx1; rfl
                · subst hov_os
                  unfold Dhcp.Kind.decode Dhcp.Kind.lengthOk at hd
                  cases v with
                  | nil => simp at hd
                  | cons x xs =>
                    cases xs with
                    | cons _ _ => simp at hd
                    | nil =>
                      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, beq_self_eq_true,
                        Bool.not_true, Bool.false_eq_true, ↓reduceIte, Dhcp.byteAt, List.getD, List.getElem?_cons_zero,
                        Option.getD_some] at hd
                      have hx2 : x = 2 := by
                        by_cases h1 : x.toNat = 1
                        · simp [h1] at hd
                        · by_cases h2 : x.toNat = 2
                          · exact UInt8.eq_of_toBitVec_eq (by apply BitVec.eq_of_toNat_eq; simpa using h2)
                          · by_cases h3 : x.toNat = 3
                            · simp [h3] at hd
                            · simp at hd
                      subst hx2; rfl
                · subst hov_os
                  unfold Dhcp.Kind.decode Dhcp.Kind.lengthOk at hd
                  cases v with
                  | nil => simp at hd
                  | cons x xs =>
                    cases xs with
                    | cons _ _ => simp at hd
                    | nil =>
                      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, beq_self_eq_true,
                        Bool.not_true, Bool.false_eq_true, ↓reduceIte, Dhcp.byteAt, List.getD, List.getElem?_cons_zero,
                        Option.getD_some] at hd
                      have hx3 : x = 3 := by
                        by_cases h1 : x.toNat = 1
                        · simp [h1] at hd
                        · by_cases h2 : x.toNat = 2
                          · simp [h2] at hd
                          · by_cases h3 : x.toNat = 3
                            · exact UInt8.eq_of_toBitVec_eq (by apply BitVec.eq_of_toNat_eq; simpa using h3)
                            · simp at hd
                      subst hx3; rfl
              | _ => rw [hd] at hov_os; cases hov_os
        have h1 := minTlvCost_le_codeCost os 52 _ (fun p hp => (hos255 p hp).2.2) hv52
        simpa [minTlvCost] using h1
      have hsum_uo_le : natSum (fun j => if h : j < options.val.length then
            if (options.val[j]'h).code ≠ 52#u8 then codeCost os (ofW (options.val[j]'h).code) else 0 else 0)
            options.val.length ≤ 65263 := by
        have hsum_all := sum_codeCost_le_total _ hcodes_nd os
        have hsplit : natSum (fun j => if h : j < options.val.length then
              if (options.val[j]'h).code ≠ 52#u8 then codeCost os (ofW (options.val[j]'h).code) else 0 else 0)
              options.val.length + codeCost os 52 =
            ((options.val.map (fun e => ofW e.code)).map (codeCost os)).sum := by
          rw [List.map_map]
          suffices ∀ m (hm : m ≤ options.val.length),
              natSum (fun j => if h : j < options.val.length then
                if (options.val[j]'h).code ≠ 52#u8 then codeCost os (ofW (options.val[j]'h).code) else 0 else 0) m +
              (if k52 < m then codeCost os 52 else 0) =
              ((options.val.take m).map (fun e => codeCost os (ofW e.code))).sum by
            have hthis := this options.val.length (le_refl _)
            rw [List.take_length] at hthis
            simp only [hk52, ↓reduceIte] at hthis
            exact hthis
          intro m; induction m with
          | zero => intro _; simp [natSum_zero]
          | succ m ih =>
            intro hm
            have hlt : m < options.val.length := by omega
            rw [natSum_succ, List.take_succ_eq_append_getElem hlt, List.map_append, List.sum_append,
                List.map_singleton, List.sum_singleton, ← ih (by omega)]
            simp only [hlt, ↓reduceDIte]
            by_cases hkm : k52 = m
            · subst hkm
              simp only [hc52, ne_eq, not_true_eq_false, ↓reduceIte, Nat.lt_irrefl, Nat.lt_succ_self, Nat.add_zero]
              have : ofW (52#u8) = (52 : UInt8) := rfl
              rw [this]
            · have hne52 : (options.val[m]'hlt).code ≠ 52#u8 := by
                intro heq
                have hnd := hval.nodup; rw [List.nodup_iff_injective_getElem] at hnd
                have := @hnd ⟨m, by simp; omega⟩ ⟨k52, by simp; omega⟩ (by simpa [hc52] using heq)
                simp at this; omega
              simp only [hne52, ne_eq, not_false_eq_true, ↓reduceIte]
              by_cases hkl : k52 < m
              · have hkl' : k52 < m + 1 := by omega
                simp only [hkl, hkl', ↓reduceIte]; omega
              · have hkl' : ¬ k52 < m + 1 := by omega
                simp only [hkl, hkl', ↓reduceIte]; omega
        omega
      have hneed_le_sav : need.val ≤ natSum (fun j => if h : j < options.val.length then
            if (options.val[j]'h).code ≠ 52#u8 then
              minTlvCost (options.val[j]'h).len.val - codeCost os (ofW (options.val[j]'h).code)
            else 0 else 0) options.val.length := by
        have htri : baseOptCost options options.val.length ≤
            natSum (fun j => if h : j < options.val.length then
              if (options.val[j]'h).code ≠ 52#u8 then codeCost os (ofW (options.val[j]'h).code) else 0 else 0)
              options.val.length +
            natSum (fun j => if h : j < options.val.length then
              if (options.val[j]'h).code ≠ 52#u8 then
                minTlvCost (options.val[j]'h).len.val - codeCost os (ofW (options.val[j]'h).code)
              else 0 else 0) options.val.length := by
          rw [baseOptCost_eq_natSum, ← natSum_add]
          apply natSum_le; intro j hj
          simp only [hj, ↓reduceDIte]
          split <;> omega
        omega
      -- Invoke dp_witness_of_areas + pack_overload_complete!
      have hdp_wit := dp_witness_of_areas options f_cap.val s_cap.val need.val os fs ss
        hfcap_le hscap_le hval.nodup
        (fun p hp => (hos255 p hp).2.2)
        (fun p hp => (hfs255 p hp).2.2.2)
        (fun p hp => (hss255 p hp).2.2.2)
        hfs_cap_sum hss_cap_sum
        (fun j hj _ => ⟨entryBytes (options.val[j]'hj) values, hmatch_all j hj, hentry_len j hj⟩)
        hneed_le_sav
      have hopt_le254 := optionsValid_length_le fixed options values hval
      obtain ⟨af1, as1, hpo, hfc1, hsc1, hcost1⟩ :=
        pack_overload_complete options f_cap s_cap need (Array.repeat 256#usize 0#u8) (Array.repeat 256#usize 0#u8)
          (by omega) hfcap_le hscap_le hdp_wit
      rw [hpo, bind_ok₃]
      simp only [↓reduceIte]
      have hpo_z := pack_overload_zero_cap options f_cap s_cap need _ _ af1 as1 hpo
      have helen_le : ∀ j (hj : j < options.val.length), (options.val[j]'hj).len.val ≤ 65507 := by
        intro j hj
        have hmem : minTlvCost (options.val[j]'hj).len.val ∈ options.val.map (fun e => minTlvCost e.len.val) :=
          List.mem_map.mpr ⟨options.val[j]'hj, List.getElem_mem hj, rfl⟩
        have hle := List.le_sum_of_mem hmem
        have hge := minTlvCost_ge (options.val[j]'hj).len.val
        have := hval.cost_le; omega
      have hov_uses : (Dhcp.usesFile (ovOf fixed.overload) || Dhcp.usesSname (ovOf fixed.overload)) = true := by
        cases hov_f : fixed.overload with
        | None => exact absurd hov_f hov_ne
        | File | Sname | Both => rfl
      obtain ⟨r2, out2, hea, hl2, hea_post⟩ :=
        emit_allocated_spec fixed options values out1 af1 as1 (by omega) hval.bounds helen_le
          (by rw [hov_uses]; simp; omega)
          (fun hnf j hj _ => by
            have hf0 : f_cap.val = 0 := by simp [f_cap, hnf]
            have := hpo_z.1 hf0 j (by omega); omega)
          (fun hns j hj _ => by
            have hs0 : s_cap.val = 0 := by simp [s_cap, hns]
            have := hpo_z.2 hs0 j (by omega); omega)
      rw [hea, bind_ok₂]
      have hfit0 : (if Dhcp.usesFile (ovOf fixed.overload) || Dhcp.usesSname (ovOf fixed.overload) then 243 else 240) +
          (allocatedCosts options af1 as1 0).1 ≤ min out1.val.length 65507 - 1 := by
        rw [hov_uses]; simp only [↓reduceIte]
        have hmin_eq : min out1.val.length 65507 = 65507 := by omega
        rw [hmin_eq]
        generalize (allocatedCosts options af1 as1 0).1 = c1 at hcost1 ⊢
        rcases hcost1 with h0 | hle
        · rw [h0]; decide
        · exact arith_hfit htc_base htc_gt (hneedv' ▸ hle)
      cases r2 with
      | Err e =>
        exfalso; exact hea_post ⟨hfit0, by omega, by omega⟩
      | Ok alen =>
        rw [Library.result_branch_ok, bind_ok]
        have hnot_pad : ¬ (0#usize > alen) := by change ¬ (alen.val < 0); omega
        simp only [hnot_pad, ↓reduceIte]
        exact ⟨alen, out2, rfl⟩


end DhcpEncode
