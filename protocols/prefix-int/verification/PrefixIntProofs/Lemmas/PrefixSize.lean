module

public import PrefixIntProofs.Effect.Constants
public import PrefixInt.Facts.ProtoSpec
public import PrefixIntProofs.Lemmas.SpecFacts

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_prefix_int
open PrefixInt
open PrefixIntFacts

namespace PrefixIntRefines

/-! ## The prefix mask -/

theorem prefix_size_spec (p : U8) : ∃ q, PrefixSizeOutcome p q :=
  prefix_size_effect p

end PrefixIntRefines
