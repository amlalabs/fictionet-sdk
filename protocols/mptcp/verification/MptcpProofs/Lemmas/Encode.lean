import MptcpProofs.Lemmas.Write

/-! # When `MptcpOption::emitter` refuses

The emitter writes every value it takes (`MptcpOptionWrite`), except:

* a span (REMOVE_ADDR's identifiers, MP_EXPERIMENTAL's payload) that is not
  inside the caller's octets;
* an MP_CAPABLE whose version or C bit the spec's value of it cannot carry:
  a version above 1 (the spec's SYN/ACK and ACK forms are version 1, and a
  SYN of a higher version breaks `capableSenderOk`), or a version-0 option
  with C set (version 0 has no C bit, RFC 6824 §3.1);
* a value whose spec meaning breaks the spec's sender form or value rules
  (`MptcpSpec.SenderForm`, `MptcpSpec.senderValueOk`) on every segment.

`emits` says this of every value: either the emitter writes it
(`Writes`), or it returns an error and the value is one of these
(`Refused`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_mptcp MptcpOptionBytes MptcpOptionDecode MptcpOptionEmit MptcpOptionWrite

namespace MptcpOptionEncode

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-- The values the emitter may refuse. -/
def Refused (bytes : Slice U8) (v : mptcp.MptcpOption) : Prop :=
  (match v with
   | .RemoveAddr sp => ¬ SpanIn sp bytes
   | .Experimental _ sp => ¬ SpanIn sp bytes
   | .Capable c => 1 < c.version.val ∨ (c.version.val = 0 ∧ c.no_new_subflows = true)
   | _ => False) ∨
  ∀ ctx, ¬ (MptcpSpec.SenderForm ctx (abs ctx bytes.val v) ∧
    MptcpSpec.senderValueOk (abs ctx bytes.val v))

/-- The emitter writes `v`, or refuses a value it may refuse. -/
def Emits (bytes : Slice U8) (v : mptcp.MptcpOption) : Prop :=
  Writes v bytes ∨ ∃ err, mptcp.MptcpOption.emitter v bytes = ok (.Err err) ∧ Refused bytes v

theorem span_none {sp : fictionet_codec.parse.Span} {bytes : Slice U8} (h : ¬ SpanIn sp bytes) :
    fictionet_codec.parse.Span.of sp bytes = ok none := by
  have hc : ¬ (sp.start ≤ sp.«end» ∧ sp.«end».val ≤ bytes.length) := h
  unfold fictionet_codec.parse.Span.of
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.get]
  simp only [hc, ↓reduceIte]

/-- The length of the octets an in-bounds span names. -/
theorem spanned_length {sp : fictionet_codec.parse.Span} {bytes : Slice U8} (h : SpanIn sp bytes) :
    (spanned bytes.val sp).length = sp.«end».val - sp.start.val := by
  have := h.2
  simp [spanned, wire] at this ⊢
  omega

/-- The emitter's run up to a refusal, by `simp`. -/
macro "refusal_run" : tactic => `(tactic| (
  unfold mptcp.MptcpOption.emitter
  simp only [lift, bind_ok, enc_nil]
  simp [put_enc, core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]))

theorem emits_remove (sp : fictionet_codec.parse.Span) (bytes : Slice U8) :
    Emits bytes (.RemoveAddr sp) := by
  by_cases h : SpanIn sp bytes
  · by_cases hn : 1 ≤ sp.«end».val - sp.start.val ∧ sp.«end».val - sp.start.val ≤ 37
    · exact Or.inl (write_remove sp bytes h hn.1 hn.2)
    · obtain ⟨s, hs, hsv⟩ := span_of h
      have hlen : s.val.length = sp.«end».val - sp.start.val := by
        rw [hsv]; simp [List.slice]; have := h.2; simp at this; omega
      refine Or.inr ⟨.Length, ?_, Or.inr ?_⟩
      · by_cases he : s.val = []
        · refusal_run
          simp [hs, core.slice.Slice.is_empty, he]
        · have hgt : 37 < s.val.length := by
            have : s.val.length ≠ 0 := fun e => he (List.eq_nil_of_length_eq_zero e)
            omega
          have hsub : (40#usize - 3#usize : Result Usize) = ok 37#usize := by
            obtain ⟨z, hz, hzv⟩ := returns (Usize.sub_spec (x := 40#usize) (y := 3#usize) (by scalar_tac))
            rw [hz]
            congr 1
            exact UScalar.eq_of_val_eq (by simpa using hzv)
          refusal_run
          simp [hs, core.slice.Slice.is_empty, he, mptcp.MAX_REMOVE_IDS, mptcp.MAX_LEN, hsub, Slice.len,
            hgt]
      · rintro ctx ⟨hf, -⟩
        simp only [MptcpOptionDecode.abs, MptcpSpec.SenderForm, spanned_length h] at hf
        omega
  · exact Or.inr ⟨.Span, by refusal_run; simp [span_none h], Or.inl h⟩

theorem emits_experimental (lo : U8) (sp : fictionet_codec.parse.Span) (bytes : Slice U8) :
    Emits bytes (.Experimental lo sp) := by
  by_cases h : SpanIn sp bytes
  · obtain ⟨s, hs, hsv⟩ := span_of h
    have hlen : s.val.length = sp.«end».val - sp.start.val := by
      rw [hsv]; simp [List.slice]; have := h.2; simp at this; omega
    by_cases hlo : lo.val ≤ 15
    · by_cases hm : sp.«end».val - sp.start.val ≤ 37
      · exact Or.inl (write_experimental lo sp bytes h hlo hm)
      · have hgt : ¬ 15 < lo.val := by omega
        refine Or.inr ⟨.Length, ?_, Or.inr ?_⟩
        · obtain ⟨e, he⟩ := put_full (mptcp.KIND :: 0#u8 :: [240#u8 ||| lo]) s (by simp)
            (by simp [Slice.length]; omega)
          refusal_run
          simp [hs, hgt]
          simp [put_enc, he]
        · rintro ctx ⟨hf, -⟩
          simp only [MptcpOptionDecode.abs, MptcpSpec.SenderForm, spanned_length h] at hf
          omega
    · have hgt : 15 < lo.val := by omega
      refine Or.inr ⟨.Value, ?_, Or.inr ?_⟩
      · refusal_run
        simp [hs, hgt]
      · rintro ctx ⟨hf, -⟩
        simp only [MptcpOptionDecode.abs, MptcpSpec.SenderForm] at hf
        omega
  · exact Or.inr ⟨.Span, by refusal_run; simp [span_none h], Or.inl h⟩

theorem emits_dss (d : mptcp.Dss) (bytes : Slice U8) : Emits bytes (.Dss d) := by
  by_cases hv : FinOk d
  · exact Or.inl (write_dss d bytes hv)
  · rcases d with ⟨ack, mp, fin⟩
    unfold FinOk at hv
    simp only at hv
    cases fin
    · exact absurd (fun h => by cases h) hv
    · refine Or.inr ⟨.Value, ?_, Or.inr ?_⟩
      · rcases mp with _ | ⟨dsn, ssn, dll, cs⟩
        · unfold mptcp.MptcpOption.emitter mptcp.Dss.valid_fin
          simp only [lift, bind_ok, enc_nil]
          simp [put_enc, core.result.Result.Insts.CoreOpsTry.branch]
        · have hd : dll.val = 0 := by
            by_contra hne
            exact hv (fun _ => ⟨_, rfl, hne⟩)
          unfold mptcp.MptcpOption.emitter mptcp.Dss.valid_fin
          simp only [lift, bind_ok, enc_nil]
          simp [put_enc, core.result.Result.Insts.CoreOpsTry.branch, u16_bne_zero, hd]
      · rintro ctx ⟨-, hs⟩
        simp only [MptcpOptionDecode.abs, MptcpSpec.senderValueOk] at hs
        obtain ⟨m, hm, hne⟩ := hs trivial
        rcases mp with _ | mp
        · cases hm
        · simp only [Option.map_some, Option.some.injEq] at hm
          subst hm
          apply hv
          intro _
          refine ⟨mp, rfl, fun e => hne ?_⟩
          simp [MptcpOptionDecode.mapping, e]

/-- `Capable::sendable` refuses. -/
macro "capable_refusal_run" : tactic => `(tactic| (
  unfold mptcp.MptcpOption.emitter mptcp.Capable.sendable
  simp only [lift, bind_ok, enc_nil]
  simp_all [put_enc, core.result.Result.Insts.CoreOpsTry.branch, mptcp.VERSION,
    mptcp.algorithm.HMAC_SHA256]))

theorem emits_capable (c : mptcp.Capable) (bytes : Slice U8) : Emits bytes (.Capable c) := by
  rcases c with ⟨ver, csr, nns, alg, keys⟩
  by_cases h1 : 1 < ver.val
  · have hle : ¬ ver ≤ 1#u8 := by scalar_tac
    refine Or.inr ⟨.Value, ?_, Or.inl (Or.inl h1)⟩
    rcases keys <;> capable_refusal_run
  by_cases h2 : ver.val = 0 ∧ nns = true
  · obtain ⟨h0, rfl⟩ := h2
    have hv : ver = 0#u8 := UScalar.eq_of_val_eq (by simpa using h0)
    subst hv
    refine Or.inr ⟨.Value, ?_, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
    rcases keys <;> capable_refusal_run
  have hle : ver ≤ 1#u8 := by scalar_tac
  by_cases ha : alg.val = 1
  · have halg : alg = 1#u8 := UScalar.eq_of_val_eq (by simpa using ha)
    subst halg
    have hv : ver = 0#u8 ∨ ver = 1#u8 := by
      rcases (show ver.val = 0 ∨ ver.val = 1 by omega) with e | e
      · exact Or.inl (UScalar.eq_of_val_eq (by simpa using e))
      · exact Or.inr (UScalar.eq_of_val_eq (by simpa using e))
    rcases hv with rfl | rfl
    · have hn : nns = false := by simpa using h2
      subst hn
      rcases keys with _ | k | ⟨k, r⟩ | ⟨k, r, n, cs⟩
      · refine Or.inr ⟨.Value, by capable_refusal_run, Or.inr ?_⟩
        rintro ctx ⟨-, hs⟩
        simp [MptcpOptionDecode.abs, MptcpOptionDecode.capable, MptcpSpec.senderValueOk,
          MptcpSpec.capableSenderOk] at hs
      · exact Or.inl (write_capable _ _ _ _ bytes (Or.inl rfl) (fun _ => ⟨rfl, Or.inl ⟨k, rfl⟩⟩))
      · exact Or.inl (write_capable _ _ _ _ bytes (Or.inl rfl) (fun _ => ⟨rfl, Or.inr ⟨k, r, rfl⟩⟩))
      · refine Or.inr ⟨.Value, by capable_refusal_run, Or.inr ?_⟩
        rintro ctx ⟨-, hs⟩
        simp [MptcpOptionDecode.abs, MptcpOptionDecode.capable, MptcpSpec.senderValueOk,
          MptcpSpec.capableSenderOk] at hs
    · exact Or.inl (write_capable _ _ _ _ bytes (Or.inr rfl) (fun h => absurd h (by decide)))
  · have halg : ¬ alg = 1#u8 := fun e => ha (by rw [e]; rfl)
    refine Or.inr ⟨.Value, ?_, Or.inr ?_⟩
    · rcases keys <;> capable_refusal_run
    · rintro ⟨syn, ack, rst⟩ ⟨-, hs⟩
      simp only [MptcpOptionDecode.abs, MptcpSpec.senderValueOk, MptcpOptionDecode.capable] at hs
      rcases keys <;> split_ifs at hs <;> cases ack <;>
        simp_all [MptcpSpec.capableSenderOk, MptcpOptionDecode.flags0, MptcpOptionDecode.flags1]

/-- A version-0 MP_CAPABLE without one key or both has no form on any
segment, and `Capable::sendable` refuses it. -/
theorem capable_v0_refused (csr nns : Bool) (alg : U8) (keys : mptcp.Keys) (bytes : Slice U8)
    (hk : ∀ ctx, ¬ Fits ctx (.Capable ⟨0#u8, csr, nns, alg, keys⟩)) :
    mptcp.MptcpOption.emitter (.Capable ⟨0#u8, csr, nns, alg, keys⟩) bytes = ok (.Err .Value) := by
  rcases keys with _ | k | ⟨k, r⟩ | ⟨k, r, n, cs⟩
  · capable_refusal_run
  · exact absurd (hk ⟨true, false, false⟩) (by simp [Fits])
  · exact absurd (hk ⟨false, true, false⟩) (by simp [Fits])
  · capable_refusal_run

/-- Every value the emitter writes has a segment its form belongs to and
whose flags keep the spec's segment rules. -/
theorem writes_segment {v : mptcp.MptcpOption} {bytes : Slice U8} (h : Writes v bytes) :
    ∃ ctx, Fits ctx v ∧ MptcpSpec.senderSegmentOk ctx (abs ctx bytes.val v) := by
  obtain ⟨l, hrun, -, -⟩ := h
  cases v with
  | Capable c =>
    rcases c with ⟨ver, csr, nns, alg, keys⟩
    by_cases h0 : ver.val = 0
    · have hv : ver = 0#u8 := UScalar.eq_of_val_eq (by simpa using h0)
      subst hv
      by_cases hk : ∃ ctx, Fits ctx (.Capable ⟨0#u8, csr, nns, alg, keys⟩)
      · obtain ⟨⟨syn, ack, rst⟩, hf⟩ := hk
        refine ⟨⟨syn, ack, false⟩, ?_, ?_⟩
        · rcases keys <;> exact hf
        · simp [MptcpOptionDecode.abs, MptcpSpec.senderSegmentOk]
      · rw [capable_v0_refused csr nns alg keys bytes (fun ctx h => hk ⟨ctx, h⟩)] at hrun
        simp at hrun
    · rcases keys with _ | k | ⟨k, r⟩ | ⟨k, r, n, cs⟩
      · exact ⟨⟨true, false, false⟩, by simp [Fits, h0], by simp [MptcpOptionDecode.abs, MptcpSpec.senderSegmentOk]⟩
      · exact ⟨⟨true, true, false⟩, by simp [Fits, h0], by simp [MptcpOptionDecode.abs, MptcpSpec.senderSegmentOk]⟩
      · exact ⟨⟨false, true, false⟩, by simp [Fits], by simp [MptcpOptionDecode.abs, MptcpSpec.senderSegmentOk]⟩
      · exact ⟨⟨false, true, false⟩, by simp [Fits, h0], by simp [MptcpOptionDecode.abs, MptcpSpec.senderSegmentOk]⟩
  | Join j =>
    rcases j with ⟨b, id, tok, rnd⟩ | ⟨b, id, hm, rnd⟩ | ⟨hm⟩
    · exact ⟨⟨true, false, false⟩, by simp [Fits], by simp [MptcpOptionDecode.abs, MptcpSpec.senderSegmentOk]⟩
    · exact ⟨⟨true, true, false⟩, by simp [Fits], by simp [MptcpOptionDecode.abs, MptcpSpec.senderSegmentOk]⟩
    · exact ⟨⟨false, true, false⟩, by simp [Fits], by simp [MptcpOptionDecode.abs, MptcpSpec.senderSegmentOk]⟩
  | TcpRst t r =>
    exact ⟨⟨false, false, true⟩, by simp [Fits], by simp [MptcpOptionDecode.abs, MptcpSpec.senderSegmentOk]⟩
  | Dss _ | AddAddr _ | RemoveAddr _ | Prio _ | Fail _ | FastClose _ | Experimental _ _ =>
    exact ⟨⟨false, true, false⟩, by simp [Fits], by simp [MptcpOptionDecode.abs, MptcpSpec.senderSegmentOk]⟩

/-- Every value: the emitter writes it, or refuses a value it may refuse. -/
theorem emits (v : mptcp.MptcpOption) (bytes : Slice U8) : Emits bytes v := by
  cases v with
  | Capable c => exact emits_capable c bytes
  | Join j =>
    rcases j with ⟨b, id, tok, rnd⟩ | ⟨b, id, h, rnd⟩ | ⟨h⟩
    · exact Or.inl (write_join_syn b id tok rnd bytes)
    · exact Or.inl (write_join_synack b id h rnd bytes)
    · exact Or.inl (write_join_ack h bytes)
  | Dss d => exact emits_dss d bytes
  | AddAddr a => exact Or.inl (write_add_addr a bytes)
  | RemoveAddr sp => exact emits_remove sp bytes
  | Prio b => exact Or.inl (write_prio b bytes)
  | Fail n => exact Or.inl (write_fail n bytes)
  | FastClose k => exact Or.inl (write_fastclose k bytes)
  | TcpRst t r => exact Or.inl (write_tcprst t r bytes)
  | Experimental lo sp => exact emits_experimental lo sp bytes

end MptcpOptionEncode
