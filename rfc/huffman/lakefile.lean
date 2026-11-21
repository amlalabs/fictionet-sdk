import Lake
open Lake DSL

require protoPrefixIntSpec from "../prefix-int"

package protoHuffmanSpec where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib HuffmanProtoSpec
@[default_target] lean_lib HuffmanIntWork
-- The integer definitions the prefix-int spec replaced, kept as they were,
-- and their equivalence with the shared ones.
@[default_target] lean_lib HuffmanIntEquivalence
-- Properties of the spec by itself: satisfiable, wire format, agreement with prefix-int.
@[default_target] lean_lib HuffmanProperties
