import RfcAcceptance
import PrefixIntProofs.Lemmas.Top
import PrefixIntProofs.Lemmas.Numbered
import PrefixInt.Facts.Core

/-! # RFC acceptance of the prefix integer codec

The top theorems of `Refines/Top.lean` against `PrefixIntProtoSpec`
(RFC 7541 Section 5.1, RFC 9204 Section 4.1.1). Witnesses and refutations
use the RFC's Appendix C.1 examples: 10 and 1337 with a 5-bit prefix. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_prefix_int
open PrefixInt PrefixIntRefines

/-- C.1.1: the octet 0x0a with a 5-bit prefix is 10, within limits of 1000
and 4 octets, so `DecoderMust` requires the value, not a request for more. -/
theorem c11_not_needMore :
    ¬ DecoderMust N5 ⟨1000, 4⟩ ([10#u8].map fun b => UInt8.ofNat b.val) .needMore := by
  intro h
  have hr : Represents N5 [0x0a] 10 := Represents.inPrefix (N := N5) 0x0a (by decide)
  have := (h.1 [0x0a] 10 [] (by decide) hr).1 (by decide)
  cases this

#rfc_acceptance decode_rfc
  (witness := ⟨N5, 5#u8, rfl, 1000#u64, 4#usize, (Slice.from [10#u8] (by scalar_tac)), trivial⟩)
  (mutant prefix_int.Integer.Insts.Fictionet_codecMachineSourceResultFedU64Error.next :=
    fun s => ok (none, s))
  (refutes := fun claim => by
    obtain ⟨s0, -, n, s1, -, o, s2, hnext, hm⟩ :=
      claim N5 5#u8 rfl 1000#u64 4#usize (Slice.from [10#u8] (by scalar_tac))
    simp only [ok.injEq, Prod.mk.injEq] at hnext
    obtain ⟨rfl, -⟩ := hnext
    exact c11_not_needMore hm)
  (pin := 7963789050595004586)

#rfc_acceptance encode_rfc
  (witness := ⟨N5, 5#u8, rfl, 0#u8, 10#u64, trivial⟩)
  (mutant prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit :=
    fun e out => ok ((0#usize, true), e, out))
  (refutes := fun claim => by
    obtain ⟨e, -, hall⟩ := (claim N5 5#u8 rfl 0#u8 10#u64).2 (by decide)
    obtain ⟨n, e', out', hem, hmay, -⟩ := hall (Slice.from [0#u8] (by scalar_tac)) (by decide)
    simp only [ok.injEq, Prod.mk.injEq] at hem
    obtain ⟨⟨rfl, -⟩, -, rfl⟩ := hem
    exact Properties.empty_fails N5 _ _ (by simpa using hmay))
  (pin := 15933424446513738719)

#rfc_acceptance size_rfc
  (witness := ⟨N5, 5#u8, rfl, 1337#u64, trivial⟩)
  (mutant prefix_int.PutInteger.size := fun _ _ => ok 0#usize)
  (refutes := fun claim => by
    obtain ⟨n, hn, hl⟩ := claim N5 5#u8 rfl 1337#u64
    simp only [ok.injEq] at hn
    subst hn
    have : (rfcEncode N5 0 1337).length = 3 := by decide
    simp [this] at hl)
  (pin := 17257414011818589543)

#rfc_acceptance qpack_rfc
  (witness := ⟨N5, 5#u8, trivial⟩)
  (mutant prefix_int.Integer.new := fun p => prefix_int.Integer.with_limits p 0#u64 prefix_int.MAX_BYTES)
  (refutes := fun claim => by
    have h := (claim N5 5#u8).1
    beta_reduce at h
    obtain ⟨s, hs, inv⟩ := with_limits_spec N5 5#u8 rfl 0#u64 prefix_int.MAX_BYTES
    obtain ⟨s', hs', inv'⟩ := with_limits_spec N5 5#u8 rfl core.num.U64.MAX prefix_int.MAX_BYTES
    rw [hs, hs'] at h
    simp only [ok.injEq] at h
    subst h
    have h0 := inv.2.1.symm.trans inv'.2.1
    have := congrArg UScalar.val h0
    rw [u64_max_val] at this
    simp at this)
  (pin := 16471949525174257946)

#rfc_acceptance roundtrip_rfc
  (witness := ⟨N5, 5#u8, rfl, 0#u8, by decide, 1337#u64, (Slice.from [0#u8, 0#u8, 0#u8] (by scalar_tac)),
    by decide, trivial⟩)
  (mutant prefix_int.Integer.Insts.Fictionet_codecMachineSourceResultFedU64Error.next :=
    fun s => ok (none, s))
  (refutes := fun claim => by
    obtain ⟨e, -, n, e', out', -, s0, -, m, s1, -, s2, hnext, -⟩ :=
      claim N5 5#u8 rfl 0#u8 (by decide) 1337#u64 (Slice.from [0#u8, 0#u8, 0#u8] (by scalar_tac)) (by decide)
    simp at hnext)
  (pin := 4259019530986522022)

#rfc_acceptance encode_flags_rfc
  (witness := ⟨N5, 5#u8, rfl, 1337#u64, 7, by simp [FlagsFit, N5], trivial⟩)
  (mutant prefix_int.PutInteger.new := fun _ _ _ => ok (.Err .Flags))
  (refutes := fun claim => by
    obtain ⟨flags, -, e, he, -⟩ := claim N5 5#u8 rfl 10#u64 0 (by simp [FlagsFit, N5])
    simp at he)
  (pin := 14972757063348351693)

#rfc_acceptance encode_at_rfc
  (witness := ⟨5#u8, by decide, 0#u8, by decide, 10#u64, trivial⟩)
  (mutant prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit :=
    fun e out => ok ((0#usize, true), e, out))
  (refutes := fun claim => by
    obtain ⟨e, -, hall⟩ := claim 5#u8 (by decide) 0#u8 (by decide) 10#u64
    obtain ⟨n, e', out', hem, ⟨_, hmay⟩⟩ := hall (Slice.from [0#u8] (by scalar_tac)) (by decide)
    simp only [ok.injEq, Prod.mk.injEq] at hem
    obtain ⟨⟨rfl, -⟩, -, rfl⟩ := hem
    exact Properties.empty_fails _ _ _ (by simpa using hmay))
  (pin := 7913212346565680877)

#rfc_acceptance decode_at_rfc
  (witness := ⟨5#u8, by decide, 1000#u64, 4#usize, (Slice.from [10#u8] (by scalar_tac)), trivial⟩)
  (mutant prefix_int.Integer.Insts.Fictionet_codecMachineSourceResultFedU64Error.next :=
    fun s => ok (some (.Ok (.Last 0#u64)), s))
  (refutes := fun claim => by
    obtain ⟨s0, -, n, s1, -, o, s2, hnext, hall⟩ :=
      claim 5#u8 (by decide) 1000#u64 4#usize (Slice.from [10#u8] (by scalar_tac))
    simp only [ok.injEq, Prod.mk.injEq] at hnext
    obtain ⟨rfl, -⟩ := hnext
    obtain ⟨hrep, -⟩ := hall 0#u64 rfl
    simp only [Slice.from_val] at hrep
    change RepresentsAt 5 (List.map (fun b : U8 => UInt8.ofNat b.val) (List.take n.val [10#u8])) 0
      at hrep
    generalize n.val = k at hrep
    rcases k with _ | k
    · exact absurd hrep (by decide)
    · simp only [List.take_succ_cons, List.take_nil, List.map_cons, List.map_nil] at hrep
      exact absurd hrep (by decide))
  (pin := 14071121131717774130)

#rfc_coverage (spec := PrefixInt.Spec.ProtoSpec)
  PrefixInt.DecoderMust => decode_rfc
  PrefixInt.HasRep => decode_rfc
  PrefixInt.Within => decode_rfc
  PrefixInt.Represents => decode_rfc
  PrefixInt.EncoderMay => encode_rfc
  PrefixInt.IsMinimal => encode_rfc
  PrefixInt.QpackLimits => qpack_rfc
  PrefixInt.FlagsFit => encode_flags_rfc
  PrefixInt.RepresentsShape => decode_at_rfc
  PrefixInt.PrefixSize.Valid => encode_at_rfc
  PrefixInt.RepresentsAt => decode_at_rfc
  PrefixInt.EncoderMayAt => encode_at_rfc
