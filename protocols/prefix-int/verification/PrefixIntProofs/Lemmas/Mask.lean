module

public import PrefixIntProofs.Effect.Constants
public import PrefixInt.Facts.ProtoSpec
public import PrefixIntProofs.Lemmas.SpecFacts
public import PrefixIntProofs.Lemmas.Octets
public import PrefixIntProofs.Lemmas.PrefixSize

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_prefix_int
open PrefixInt
open PrefixIntFacts

namespace PrefixIntRefines

/-- Mask outcome together with prefix preservation on valid inputs. -/
structure MaskSpecOutcome (p m q : U8) : Prop where
  call : prefix_int.mask p = ok m
  preserves : 1 ≤ p.val → p.val ≤ 8 → q = p
  valEq : m.val = 2 ^ q.val - 1

theorem mask_spec (p : U8) : ∃ m q, MaskSpecOutcome p m q := by
  obtain ⟨q, hq⟩ := prefix_size_effect p
  obtain ⟨m, hm⟩ := mask_effect hq.call hq.oneLe hq.leEight
  exact ⟨m, q, { call := hm.call, preserves := hq.preserves, valEq := hm.valEq }⟩

end PrefixIntRefines
