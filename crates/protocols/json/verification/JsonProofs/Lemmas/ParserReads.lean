module

public import JsonProofs.Lemmas.NumberBridge
public import JsonProofs.Lemmas.ParserProgress
public import JsonProofs.Effect.Parser.Members

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- The translated number scan always returns a parsed number or its Rust
error. Its checked additions and exponent accumulation stay in range. -/
theorem scan_number_total (input : Slice U8) (start : Usize) :
    WP.spec (lex.scan_number input start) (fun _ => True) :=
  JsonProtoSpec.scan_number_total input start

end JsonProtoSpec.Runtime
