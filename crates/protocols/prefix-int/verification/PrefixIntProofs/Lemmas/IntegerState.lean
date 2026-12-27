module

public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_fail
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_give
import all FictionetProtoPrefixInt.Groups.prefix_int_Integer_fail
import all FictionetProtoPrefixInt.Groups.prefix_int_Integer_give

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_prefix_int

namespace PrefixIntRefines

theorem fail_spec (s : prefix_int.Integer) :
    prefix_int.Integer.fail s =
      ok { s with phase := .Done, out := some (.Err .Overflow) } := by rfl

theorem give_spec (s : prefix_int.Integer) (v : U64) :
    prefix_int.Integer.give s v =
      ok { s with phase := .Done, out := some (.Ok (.Last v)) } := by rfl

end PrefixIntRefines
