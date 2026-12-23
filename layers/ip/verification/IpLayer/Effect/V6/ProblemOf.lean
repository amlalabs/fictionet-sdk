import FictionetLayerIp

/-! # `v6::problem_of`, the one place proofs read it

`problem_of` turns a refusal of the IPv6 decoder into the ICMPv6 Parameter
Problem it reports, if any: a code, the pointer (the refusal's offset, when
it fits in 32 bits) and whether the problem is an unrecognized option of
group 2. Refusals with no Parameter Problem answer `none`.

`problem_of_eq` states the answer as `problemOf`. It is the only proof that
unfolds `v6.problem_of`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

/-- The Parameter Problem at offset `pos` with `code` and `group`, or none
when the offset does not fit in 32 bits. -/
def problemAt (pos : Usize) (code : U8) (group : Bool) : Option v6.Problem :=
  if pos > UScalar.cast .Usize core.num.U32.MAX then none
  else some { code := code, pointer := UScalar.cast .U32 pos, group := group }

/-- What `v6.problem_of` answers for each refusal. -/
def problemOf : fictionet_proto_ip.ipv6.Error → Option v6.Problem
  | .Truncated => none
  | .BadVersion => none
  | .ExtOverrun _ => none
  | .FragmentCut pos => problemAt pos 0#u8 false
  | .OptionOverrun _ => none
  | .OptionLimit _ => none
  | .OptionUnrecognized pos action =>
    if action < 2#u8 then none else problemAt pos 2#u8 (action = 2#u8)
  | .HopByHopMisplaced pos => problemAt pos 1#u8 false
  | .RoutingUnrecognized pos => problemAt pos 0#u8 false
  | .FragmentMisaligned => problemAt 4#usize 0#u8 false
  | .FragmentTooLong pos => problemAt pos 0#u8 false
  | .FirstFragmentIncomplete => problemAt 0#usize 3#u8 false
  | .IpsecMalformed _ => none
  | .JumboMalformed pos => problemAt pos 0#u8 false

theorem problem_of_eq (refusal : fictionet_proto_ip.ipv6.Error) :
    v6.problem_of refusal = ok (problemOf refusal) := by
  cases refusal <;> first
    | rfl
    | (unfold v6.problem_of problemOf problemAt; simp only [lift, bind_ok]; split <;> rfl)
    | (unfold v6.problem_of problemOf problemAt; simp only [lift, bind_ok]; split_ifs <;> rfl)

end IpEffect
