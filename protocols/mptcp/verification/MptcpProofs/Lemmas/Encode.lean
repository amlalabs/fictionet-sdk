import MptcpProofs.Lemmas.Write

/-! # When `MptcpOption::emitter` refuses

The emitter writes every value it takes (`MptcpOptionWrite`), except:

* a span (REMOVE_ADDR's identifiers, MP_EXPERIMENTAL's payload) that is not
  inside the caller's octets;
* an MP_CAPABLE whose version or C bit the spec's value of it cannot carry:
  a version above 1, or a version-0 option with C set;
* a value whose spec meaning breaks the spec's sender form or value rules
  (`MptcpSpec.SenderForm`, `MptcpSpec.senderValueOk`) on every segment. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_mptcp MptcpOptionBytes MptcpOptionDecode MptcpOptionEmit MptcpOptionWrite
open MptcpProofs.Effect

namespace MptcpOptionEncode

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-- The values the emitter may refuse. -/
def Refused (bytes : Slice U8) (v : mptcp.MptcpOption) : Prop :=
  (match v with
   | .RemoveAddr sp => ¬ MptcpProofs.Effect.SpanIn sp bytes
   | .Experimental _ sp => ¬ MptcpProofs.Effect.SpanIn sp bytes
   | .Capable c => 1 < c.version.val ∨ (c.version.val = 0 ∧ c.no_new_subflows = true)
   | _ => False) ∨
  ∀ ctx, ¬ (MptcpSpec.SenderForm ctx (abs ctx bytes.val v) ∧
    MptcpSpec.senderValueOk (abs ctx bytes.val v))

/-- The emitter writes `v`, or refuses a value it may refuse. -/
def Emits (bytes : Slice U8) (v : mptcp.MptcpOption) : Prop :=
  Writes v bytes ∨ ∃ err, mptcp.MptcpOption.emitter v bytes = ok (.Err err) ∧ Refused bytes v

/-- The length of the octets an in-bounds span names. -/
theorem spanned_length {sp : fictionet_codec.parse.Span} {bytes : Slice U8}
    (h : MptcpProofs.Effect.SpanIn sp bytes) :
    (spanned bytes.val sp).length = sp.«end».val - sp.start.val := by
  have := h.2
  simp [spanned, wire] at this ⊢
  omega

theorem emits_remove (sp : fictionet_codec.parse.Span) (bytes : Slice U8) :
    Emits bytes (.RemoveAddr sp) := by
  by_cases h : MptcpProofs.Effect.SpanIn sp bytes
  · by_cases hn : 1 ≤ sp.«end».val - sp.start.val ∧ sp.«end».val - sp.start.val ≤ 37
    · exact Or.inl (write_remove sp bytes h hn.1 hn.2)
    · refine Or.inr ⟨.Length, emitter_remove_len_err_effect sp bytes h hn, Or.inr ?_⟩
      rintro ctx ⟨hf, -⟩
      simp only [MptcpOptionDecode.abs, MptcpSpec.SenderForm, spanned_length h] at hf
      omega
  · exact Or.inr ⟨.Span, emitter_remove_span_err_effect sp bytes h, Or.inl h⟩

theorem emits_experimental (lo : U8) (sp : fictionet_codec.parse.Span) (bytes : Slice U8) :
    Emits bytes (.Experimental lo sp) := by
  by_cases h : MptcpProofs.Effect.SpanIn sp bytes
  · by_cases hlo : lo.val ≤ 15
    · by_cases hm : sp.«end».val - sp.start.val ≤ 37
      · exact Or.inl (write_experimental lo sp bytes h hlo hm)
      · refine Or.inr ⟨.Length, emitter_experimental_len_err_effect lo sp bytes h hlo (by omega), Or.inr ?_⟩
        rintro ctx ⟨hf, -⟩
        simp only [MptcpOptionDecode.abs, MptcpSpec.SenderForm, spanned_length h] at hf
        omega
    · refine Or.inr ⟨.Value, emitter_experimental_val_err_effect lo sp bytes h (by omega), Or.inr ?_⟩
      rintro ctx ⟨hf, -⟩
      simp only [MptcpOptionDecode.abs, MptcpSpec.SenderForm] at hf
      omega
  · exact Or.inr ⟨.Span, emitter_experimental_span_err_effect lo sp bytes h, Or.inl h⟩

theorem emits_dss (d : mptcp.Dss) (bytes : Slice U8) : Emits bytes (.Dss d) := by
  by_cases hv : FinOk d
  · exact Or.inl (write_dss d bytes hv)
  · refine Or.inr ⟨.Value, emitter_dss_err_effect d bytes hv, Or.inr ?_⟩
    rcases d with ⟨ack, mp, fin⟩
    unfold FinOk finValid at hv
    simp only at hv
    cases fin
    · exact absurd (fun h => by cases h) hv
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

theorem emits_capable (c : mptcp.Capable) (bytes : Slice U8) : Emits bytes (.Capable c) := by
  by_cases hc : capableSendable c
  · exact Or.inl (write_capable c bytes hc)
  · refine Or.inr ⟨.Value, emitter_capable_err_effect c bytes hc, ?_⟩
    by_cases h1 : 1 < c.version.val
    · left; left; exact h1
    by_cases h2 : c.version.val = 0 ∧ c.no_new_subflows = true
    · left; right; exact h2
    right
    by_cases ha : c.algorithms.val = 1
    · have halg : c.algorithms = 1#u8 := UScalar.eq_of_val_eq (by simpa using ha)
      rcases (show c.version.val = 0 ∨ c.version.val = 1 by omega) with hv0 | hv1
      · have hv : c.version = 0#u8 := UScalar.eq_of_val_eq (by simpa using hv0)
        have hn : c.no_new_subflows = false := by simp [hv] at h2; exact h2
        rcases hkeys : c.keys with _ | k | ⟨k, r⟩ | ⟨k, r, n, cs⟩
        · rintro ctx ⟨-, hs⟩
          simp [MptcpOptionDecode.abs, MptcpOptionDecode.capable, MptcpSpec.senderValueOk,
            MptcpSpec.capableSenderOk, hv, hkeys] at hs
        · exact absurd (Or.inl ⟨hv, hn, halg, Or.inl ⟨k, hkeys⟩⟩) hc
        · exact absurd (Or.inl ⟨hv, hn, halg, Or.inr ⟨k, r, hkeys⟩⟩) hc
        · rintro ctx ⟨-, hs⟩
          simp [MptcpOptionDecode.abs, MptcpOptionDecode.capable, MptcpSpec.senderValueOk,
            MptcpSpec.capableSenderOk, hv, hkeys] at hs
      · have hv : c.version = 1#u8 := UScalar.eq_of_val_eq (by simpa using hv1)
        exact absurd (Or.inr ⟨hv, halg⟩) hc
    · rintro ⟨syn, ack, rst⟩ ⟨-, hs⟩
      simp only [MptcpOptionDecode.abs, MptcpSpec.senderValueOk, MptcpOptionDecode.capable] at hs
      rcases hkeys : c.keys with _ | k | ⟨k, r⟩ | ⟨k, r, n, cs⟩ <;>
        rw [hkeys] at hs <;> split_ifs at hs <;> cases ack <;>
        simp_all [MptcpSpec.capableSenderOk, MptcpOptionDecode.flags0, MptcpOptionDecode.flags1]

/-- A version-0 MP_CAPABLE without one key or both has no form on any
segment, and `Capable::sendable` refuses it. -/
theorem capable_v0_refused (c : mptcp.Capable) (bytes : Slice U8)
    (hv : c.version = 0#u8) (hk : ∀ ctx, ¬ Fits ctx (.Capable c)) :
    mptcp.MptcpOption.emitter (.Capable c) bytes = ok (.Err .Value) := by
  apply emitter_capable_err_effect c bytes
  rintro (⟨_, _, _, ⟨k, hks⟩ | ⟨k, r, hks⟩⟩ | ⟨hv1, _⟩)
  · exact hk ⟨true, false, false⟩ (by simp [Fits, hv, hks])
  · exact hk ⟨false, true, false⟩ (by simp [Fits, hks])
  · rw [hv] at hv1; cases hv1

/-- Every value the emitter writes has a segment its form belongs to and
whose flags keep the spec's segment rules. -/
theorem writes_segment {v : mptcp.MptcpOption} {bytes : Slice U8} (h : Writes v bytes) :
    ∃ ctx, Fits ctx v ∧ MptcpSpec.senderSegmentOk ctx (abs ctx bytes.val v) := by
  obtain ⟨l, hrun, -, -⟩ := h
  cases v with
  | Capable c =>
    by_cases h0 : c.version.val = 0
    · have hv : c.version = 0#u8 := UScalar.eq_of_val_eq (by simpa using h0)
      by_cases hk : ∃ ctx, Fits ctx (.Capable c)
      · obtain ⟨⟨syn, ack, rst⟩, hf⟩ := hk
        refine ⟨⟨syn, ack, false⟩, ?_, ?_⟩
        · cases hks : c.keys <;> simp [Fits, hks] at hf ⊢ <;> exact hf
        · simp [MptcpOptionDecode.abs, MptcpSpec.senderSegmentOk]
      · rw [capable_v0_refused c bytes hv (fun ctx h => hk ⟨ctx, h⟩)] at hrun
        simp at hrun
    · cases hks : c.keys
      · exact ⟨⟨true, false, false⟩, by simp [Fits, h0, hks], by simp [MptcpOptionDecode.abs, MptcpSpec.senderSegmentOk]⟩
      · exact ⟨⟨true, true, false⟩, by simp [Fits, h0, hks], by simp [MptcpOptionDecode.abs, MptcpSpec.senderSegmentOk]⟩
      · exact ⟨⟨false, true, false⟩, by simp [Fits, hks], by simp [MptcpOptionDecode.abs, MptcpSpec.senderSegmentOk]⟩
      · exact ⟨⟨false, true, false⟩, by simp [Fits, h0, hks], by simp [MptcpOptionDecode.abs, MptcpSpec.senderSegmentOk]⟩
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
